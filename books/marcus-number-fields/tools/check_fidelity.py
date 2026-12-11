#!/usr/bin/env python3
"""Validate the fidelity records in fidelity/*.json against CONVENTIONS.md §4.

Usage (from books/marcus-number-fields/):
    python3 -I tools/check_fidelity.py                 # all units
    python3 -I tools/check_fidelity.py fidelity/ch2a.json ...
    python3 -I tools/check_fidelity.py --complete      # also require every canonical node

Checks: ids are canonical (nodes/nodes.json) and unique across units; field values and the
status/delta combinations are legal; declarations named in `decls` appear (as declared names)
in some Marcus/**/*.lean file. Elaboration, axioms and signatures are checked separately by
the audit (tools/audit.py).
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STATUSES = {"covered", "partial", "open"}
COVERED_DELTAS = {"equal", "stronger", "representation"}
FIELDS = {"id", "status", "decls", "delta", "lean_summary", "delta_note", "upstream", "gap",
          "transcription_issue"}
DECL_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+"
                     r"([^\s:({\[]+)", re.M)


def declared_names():
    """Fully qualified names declared in Marcus/**/*.lean (namespace-aware, best effort)."""
    names = set()
    for f in (ROOT / "Marcus").rglob("*.lean"):
        stack = []
        for line in f.read_text(encoding="utf-8").splitlines():
            m = re.match(r"^\s*namespace\s+(\S+)", line)
            if m:
                stack.append(m.group(1))
                continue
            m = re.match(r"^\s*end\s+(\S+)\s*$", line)
            if m and stack and stack[-1] == m.group(1):
                stack.pop()
                continue
            m = DECL_RE.match(line)
            if m:
                n = m.group(1)
                if n.startswith("_root_."):
                    names.add(n[len("_root_."):])
                else:
                    names.add(".".join(stack + [n]))
    return names


def main(argv):
    complete = "--complete" in argv
    files = [Path(a) for a in argv if not a.startswith("--")] or sorted((ROOT / "fidelity").glob("*.json"))
    canon = {n["id"] for n in json.loads((ROOT / "nodes" / "nodes.json").read_text())["nodes"]}
    names = declared_names()
    errors, seen = [], {}
    for f in files:
        try:
            recs = json.loads(Path(f).read_text(encoding="utf-8"))
        except Exception as e:  # noqa: BLE001
            errors.append(f"{f}: not valid JSON: {e}")
            continue
        for r in recs:
            rid = r.get("id")
            where = f"{Path(f).name}:{rid}"
            if set(r) - FIELDS:
                errors.append(f"{where}: unknown fields {sorted(set(r) - FIELDS)}")
            if rid not in canon:
                errors.append(f"{where}: not a canonical node id")
            if rid in seen:
                errors.append(f"{where}: duplicate (also in {seen[rid]})")
            seen[rid] = Path(f).name
            ti = r.get("transcription_issue")
            if ti is not None and not (isinstance(ti, str) and ti.strip()):
                errors.append(f"{where}: transcription_issue must be a non-empty string if present")
            st, de = r.get("status"), r.get("delta")
            decls = r.get("decls") or []
            if st not in STATUSES:
                errors.append(f"{where}: bad status {st!r}")
            if st == "covered":
                if de not in COVERED_DELTAS:
                    errors.append(f"{where}: covered needs delta in {sorted(COVERED_DELTAS)}")
                if de != "equal" and not r.get("delta_note"):
                    errors.append(f"{where}: delta {de!r} needs delta_note")
            if st == "partial" and de != "weaker":
                errors.append(f"{where}: partial needs delta 'weaker'")
            if st == "open" and de != "none":
                errors.append(f"{where}: open needs delta 'none'")
            if st in ("covered", "partial"):
                if not decls:
                    errors.append(f"{where}: {st} needs decls")
                if not r.get("lean_summary"):
                    errors.append(f"{where}: {st} needs lean_summary")
            if st in ("partial", "open") and not r.get("gap"):
                errors.append(f"{where}: {st} needs gap")
            for d in decls:
                if d not in names:
                    errors.append(f"{where}: declaration {d} not found in Marcus/**/*.lean")
    if complete:
        missing = sorted(canon - set(seen))
        if missing:
            errors.append(f"{len(missing)} canonical nodes have no record: {missing}")
    for e in errors:
        print("ERROR", e)
    print(f"{len(seen)} records checked, {len(errors)} errors")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
