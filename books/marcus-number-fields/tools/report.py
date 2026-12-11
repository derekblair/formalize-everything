#!/usr/bin/env python3
"""Render the statement-fidelity map, progress and queue from the node, fidelity and audit data.

Usage (from books/marcus-number-fields/):
    python3 -I tools/report.py            # writes FIDELITY.md, PROGRESS.md, QUEUE.md, coverage.json

Inputs:  nodes/nodes.json (canonical nodes, Marcus's wording as transcribed in dossier v3),
         fidelity/*.json (per-node records, CONVENTIONS.md §4),
         audit/audit.json (Lean-checked existence, axioms and signatures; tools/audit.py).
A node counts as covered only if its record says `covered` AND every declaration it names
passed the audit (exists; axioms within propext / Classical.choice / Quot.sound).
"""
import hashlib
import json
import subprocess
import sys
from collections import Counter, OrderedDict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PARTS = OrderedDict([
    ("1", "Chapter 1 — A Special Case of Fermat's Conjecture"),
    ("2", "Chapter 2 — Number Fields and Number Rings"),
    ("3", "Chapter 3 — Prime Decomposition in Number Rings"),
    ("4", "Chapter 4 — Galois Theory Applied to Prime Decomposition"),
    ("5", "Chapter 5 — The Ideal Class Group and the Unit Group"),
    ("6", "Chapter 6 — The Distribution of Ideals in a Number Ring"),
    ("7", "Chapter 7 — The Dedekind Zeta Function and the Class Number Formula"),
    ("8", "Chapter 8 — The Distribution of Primes and an Introduction to Class Field Theory"),
    ("A", "Appendix A — Commutative Rings and Ideals"),
    ("B", "Appendix B — Galois Theory for Subfields of ℂ"),
    ("C", "Appendix C — Finite Fields and Rings"),
    ("D", "Appendix D — Two Pages of Primes"),
])
HARD_NODES = [
    ("Case-I Fermat for regular primes (Ch. 1)", ["C1.D2", "C1.L1", "X8", "X5"]),
    ("Abelian zeta factorisation and even-character log sum (Ch. 7, Thms 44–47)",
     ["T44", "T44.C2", "T45", "T46", "T47", "X50"]),
    ("Kronecker–Weber (exercise theorem)", ["X33"]),
    ("Hilbert's different formula (exercise theorem)", ["X30"]),
    ("Chebotarev (exercise theorem and Ch. 8 statement)", ["T49.C", "X52", "X53"]),
]
GLOBAL = [
    ("G1", "number field = subfield K ⊂ ℂ with [K:ℚ] < ∞",
     "abstract field `K` with `[Field K] [NumberField K]`; embeddings `K →+* ℂ`; places `NumberField.InfinitePlace K`"),
    ("G2", "𝔸 = algebraic integers in ℂ; number ring R = 𝔸 ∩ K", "`IsIntegral ℤ x`; `𝓞 K`"),
    ("G3", "ω = ω_m = e^{2πi/m}",
     "primitive root `ζ` (`IsPrimitiveRoot ζ m`) in `CyclotomicField m ℚ` or any `[IsCyclotomicExtension {m} ℚ K]`"),
    ("G4", "ideals of R; primes are nonzero primes; ‖I‖ = |R/I|",
     "`Ideal (𝓞 K)`; `P.IsPrime ∧ P ≠ ⊥` or `P.IsMaximal`; `Ideal.absNorm`"),
    ("G5", "Q lies over P; e(Q|P), f(Q|P)",
     "`Q.LiesOver P`; `Ideal.ramificationIdx`, `Ideal.inertiaDeg`"),
    ("G6", "Galois theory of subfields of ℂ", "`IsGalois K L`, `L ≃ₐ[K] L`, `IntermediateField`"),
    ("G7", "real s > 1", "complex-variable L-series and zeta restricted to `s = (x : ℂ)`, `1 < x`"),
]


def load():
    nodes = json.loads((ROOT / "nodes" / "nodes.json").read_text(encoding="utf-8"))["nodes"]
    recs = {}
    for f in sorted((ROOT / "fidelity").glob("*.json")):
        for r in json.loads(f.read_text(encoding="utf-8")):
            r["unit"] = f.stem
            recs[r["id"]] = r
    audit_path = ROOT / "audit" / "audit.json"
    audit = json.loads(audit_path.read_text(encoding="utf-8")) if audit_path.exists() else None
    return nodes, recs, audit


def load_build():
    """The clean-slate build record (audit/build.json), or None before it has been made."""
    p = ROOT / "audit" / "build.json"
    return json.loads(p.read_text(encoding="utf-8")) if p.exists() else None


# Everything the Lean build reads from the book directory.
LEAN_INPUTS = ["Marcus", "Marcus.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]


def build_is_current(build):
    """True iff the working tree's Lean inputs are exactly those of the clean-built commit."""
    if not build:
        return False
    changed = subprocess.run(["git", "diff", "--quiet", build["commit"], "--", *LEAN_INPUTS],
                             cwd=ROOT).returncode
    untracked = subprocess.run(["git", "ls-files", "--others", "--exclude-standard", "--",
                                *LEAN_INPUTS], cwd=ROOT, capture_output=True, text=True).stdout
    return changed == 0 and not untracked.strip()


def fingerprint(recs, final, audit, build):
    """Digest of everything the paper prints; paper.py stamps it and report.py checks it."""
    blob = json.dumps({"recs": recs, "final": final, "audit": audit, "build": build},
                      sort_keys=True, ensure_ascii=False)
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


def classify(nodes, recs, audit):
    """Final per-node status: covered/partial/open/pending, with audit enforcement."""
    sig = {d["name"]: d for d in (audit or {}).get("declarations", [])}
    problems = []
    out = OrderedDict()
    for n in nodes:
        r = recs.get(n["id"])
        if r is None:
            out[n["id"]] = {"status": "pending", "delta": "", "audit_ok": False}
            continue
        ok = True
        for d in r.get("decls") or []:
            a = sig.get(d)
            if a is None or not a.get("exists") or set(a.get("axioms", [])) - STANDARD_AXIOMS:
                ok = False
        status = r["status"]
        if status in ("covered", "partial") and not ok:
            problems.append(f"{n['id']}: {status} but audit failed or missing for {r.get('decls')}")
            status = "unverified"
        out[n["id"]] = {"status": status, "delta": r.get("delta", ""), "audit_ok": ok}
    return out, problems


def counts(nodes, final, pred=lambda n: True):
    c = Counter()
    for n in nodes:
        if not pred(n):
            continue
        st = final[n["id"]]
        c["nodes"] += 1
        c[st["status"]] += 1
        if st["status"] == "covered":
            c["covered:" + st["delta"]] += 1
    return c


def part_of(n):
    return n["chapter"]


def md_escape_cell(s):
    return (s or "").replace("|", "\\|").replace("\n", " ")


def fidelity_md(nodes, recs, final, audit):
    sig = {d["name"]: d for d in (audit or {}).get("declarations", [])}
    tot = counts(nodes, final)
    main = counts(nodes, final, lambda n: n["main_text"])
    ex = counts(nodes, final, lambda n: n["kind"] == "Exercise")
    L = ["# Statement-fidelity map — Marcus, *Number Fields* (2nd ed., 2018)", "",
         "Generated by `tools/report.py`; do not edit by hand. Sources: `nodes/nodes.json` "
         "(the book's statements as transcribed in dossier v3 §1, with dossier line numbers), "
         "`fidelity/*.json` (one record per node), and `audit/audit.json` (Lean-checked existence, "
         "axioms and `#check` signature of every declaration named below).", "",
         "**How to read.** *Status*: `covered` (the Lean declarations prove Marcus's statement), "
         "`partial` (they prove a strictly weaker statement; not counted), `open` (nothing proved). "
         "*Delta* against Marcus: `equal` (same statement up to the global conventions below), "
         "`stronger` (the Lean statement implies Marcus's), `representation` (equivalent, "
         "formulated differently), `weaker` (partial only). A node counts as covered only when "
         "its declarations exist and use no axioms beyond `propext`, `Classical.choice`, "
         "`Quot.sound`. The book text itself was not available to this build: \"Marcus\" below "
         "quotes the dossier's transcription, so fidelity is to that transcription.", "",
         f"**Coverage: {tot['covered']} / {tot['nodes']} canonical nodes covered** "
         f"(main text {main['covered']} / {main['nodes']}, flagged exercises "
         f"{ex['covered']} / {ex['nodes']}); partial {tot['partial']}, open {tot['open']}"
         + (f", pending {tot['pending']}" if tot["pending"] else "")
         + (f", unverified {tot['unverified']}" if tot["unverified"] else "") + ".", "",
         "## Global representation conventions (not repeated per node)", "",
         "| Id | Marcus | Lean |", "|---|---|---|"]
    L += [f"| {g} | {m} | {l} |" for g, m, l in GLOBAL]
    L += ["", "## Summary by part", "",
          "| Part | Nodes | Covered | of which equal / stronger / representation | Partial | Open |"
          + (" Pending |" if tot["pending"] else ""),
          "|---|---:|---:|---|---:|---:|" + ("---:|" if tot["pending"] else "")]
    for p, title in PARTS.items():
        c = counts(nodes, final, lambda n, p=p: part_of(n) == p)
        L.append(f"| {title} | {c['nodes']} | {c['covered']} | {c['covered:equal']} / "
                 f"{c['covered:stronger']} / {c['covered:representation']} | {c['partial']} | "
                 f"{c['open']} |" + (f" {c['pending']} |" if tot["pending"] else ""))
    L += [f"| **Total** | **{tot['nodes']}** | **{tot['covered']}** | {tot['covered:equal']} / "
          f"{tot['covered:stronger']} / {tot['covered:representation']} | **{tot['partial']}** | "
          f"**{tot['open']}** |" + (f" {tot['pending']} |" if tot["pending"] else ""), ""]
    L += ["## Brief-designated hard nodes", "", "| Hard node | Node | Status | Outcome |",
          "|---|---|---|---|"]
    for name, ids in HARD_NODES:
        for i in ids:
            r = recs.get(i, {})
            st = final[i]["status"]
            what = r.get("gap") if st in ("open", "partial") else r.get("lean_summary", "")
            L.append(f"| {name} | `{i}` | {st} | {md_escape_cell(what)} |")
    L += ["", "## Deltas (every covered node whose delta is not `equal`)", "",
          "| Node | Delta | What differs from Marcus |", "|---|---|---|"]
    for n in nodes:
        r = recs.get(n["id"])
        if r and final[n["id"]]["status"] == "covered" and r.get("delta") != "equal":
            L.append(f"| `{n['id']}` | {r['delta']} | {md_escape_cell(r.get('delta_note'))} |")
    issues = [n for n in nodes if recs.get(n["id"], {}).get("transcription_issue")]
    L += ["", "## Transcription issues (dossier wording false or ill-formed as written)", "",
          "Statuses of these nodes are judged against the reading named here, which should be "
          "re-checked against the printed book.", ""]
    sc_path = ROOT / "audit" / "source-check.json"
    if sc_path.exists():
        sc = json.loads(sc_path.read_text(encoding="utf-8"))
        L += [f"**Source check ({sc['date']}, `{sc['lane']}`): {sc['result']}.** {sc['rule']} "
              f"{sc['searched']} {sc['consequence']}", ""]
    if issues:
        L += ["| Node | Status | Issue and formalized reading |", "|---|---|---|"]
        L += [f"| `{n['id']}` | {final[n['id']]['status']} | "
              f"{md_escape_cell(recs[n['id']]['transcription_issue'])} |" for n in issues]
    else:
        L.append("None recorded.")
    L += ["", "## Node-by-node map", ""]
    for p, title in PARTS.items():
        L += [f"### {title}", ""]
        for n in (x for x in nodes if part_of(x) == p):
            r = recs.get(n["id"], {})
            st = final[n["id"]]
            label = n.get("exercise", n["label"])
            head = f"#### `{n['id']}` — {label}" + (f" (p. {n['page']})" if n["page"] else "")
            if n["title"]:
                head += f": {n['title']}"
            L += [head, ""]
            L.append(f"- **Status:** {st['status']}"
                     + (f" · **delta:** {r.get('delta')}" if r.get("delta") else ""))
            wording = (n["marcus_wording"] or "").strip() or (
                "*(title-only entry in the dossier: its full text is the heading above)*")
            L.append(f"- **Marcus** (dossier v3 L{n['dossier_line']}): {wording}")
            if r.get("transcription_issue"):
                L.append(f"- **Transcription issue:** {r['transcription_issue']}")
            for d in r.get("decls") or []:
                a = sig.get(d)
                if a and a.get("exists"):
                    L.append(f"- **Lean** `{d}` — axioms: {', '.join(a['axioms']) or 'none'}")
                    L += ["", "  ```lean"] + ["  " + s for s in a["signature"].splitlines()] + ["  ```", ""]
                else:
                    L.append(f"- **Lean** `{d}` — NOT FOUND BY AUDIT")
            if r.get("lean_summary"):
                L.append(f"- **Lean statement in words:** {r['lean_summary']}")
            if r.get("delta_note"):
                L.append(f"- **Delta:** {r['delta_note']}")
            if r.get("upstream"):
                L.append("- **Upstream:** " + ", ".join(f"`{u}`" for u in r["upstream"]))
            if r.get("gap"):
                L.append(f"- **Gap:** {r['gap']}")
            if not r:
                L.append("- *(no fidelity record yet)*")
            L.append("")
    return "\n".join(L)


def deliverables(nodes, recs, final, audit):
    """Status of the brief's four deliverables, read from the files that embody them."""
    d1 = ("done: `nodes/`, `pins/PIN-RECHECK.md`"
          if (ROOT / "nodes" / "NODES.md").exists() and (ROOT / "pins" / "PIN-RECHECK.md").exists()
          else "missing")
    n_rec = sum(1 for n in nodes if n["id"] in recs)
    d2 = (f"done: `FIDELITY.md` ({n_rec} / {len(nodes)} nodes recorded)" if n_rec == len(nodes)
          else f"in progress: {n_rec} / {len(nodes)} nodes recorded")
    build = load_build()
    if audit is None:
        d3 = "not audited yet"
    else:
        probs, hits = len(audit.get("problems", [])), len(audit.get("forbidden_token_hits", []))
        d3 = (f"{len(audit.get('modules', []))} modules audited; problems {probs}; "
              f"forbidden-token hits {hits}")
        if build:
            d3 += (f"; clean-slate build exit {build['exit_code']} at `{build['commit'][:12]}`"
                   + ("" if build_is_current(build) else " (stale: Lean sources changed since)"))
        else:
            d3 += "; clean-slate build not yet recorded"
    pdf, stamp = ROOT / "preprint" / "paper.pdf", ROOT / "preprint" / "generated" / "fingerprint.txt"
    if not pdf.exists() or not stamp.exists():
        d4 = "not built"
    else:
        fresh = (stamp.read_text(encoding="utf-8").strip() == fingerprint(recs, final, audit, build)
                 and pdf.stat().st_mtime >= stamp.stat().st_mtime)
        if not fresh:
            d4 = "stale: `preprint/paper.pdf` does not reflect the current records/audit"
        elif not build_is_current(build):
            d4 = "stale: `preprint/paper.pdf` cites a clean-slate build of older Lean sources"
        else:
            d4 = ("built: `preprint/paper.pdf`, generated from exactly these records, this audit "
                  "and a clean-slate build of these Lean sources")
    return [("1. MILESTONE-1: canonical node list + live pin re-check", d1),
            ("2. Fidelity map covering every canonical node", d2),
            ("3. Lean build (covered nodes + hard nodes)", d3),
            ("4. Paper PDF", d4)]


def progress_md(nodes, recs, final, audit):
    tot = counts(nodes, final)
    main = counts(nodes, final, lambda n: n["main_text"])
    ex = counts(nodes, final, lambda n: n["kind"] == "Exercise")
    L = ["# Progress — Marcus, *Number Fields*", "",
         "Generated by `tools/report.py` from the canonical list (`nodes/NODES.md`), the fidelity "
         "records and the audit; see `FIDELITY.md` for the node-by-node map.", "",
         "| Deliverable (brief order) | Status |", "|---|---|"]
    L += [f"| {k} | {v} |" for k, v in deliverables(nodes, recs, final, audit)]
    L += ["",
         f"**Covered: {tot['covered']} / {tot['nodes']}** canonical nodes (main text "
         f"{main['covered']} / {main['nodes']}; flagged exercises {ex['covered']} / {ex['nodes']}). "
         f"Partial: {tot['partial']}. Open: {tot['open']}."
         + (f" Pending: {tot['pending']}." if tot["pending"] else ""), "",
         "| Part | Covered / nodes | Partial | Open |", "|---|---:|---:|---:|"]
    for p, title in PARTS.items():
        c = counts(nodes, final, lambda n, p=p: part_of(n) == p)
        L.append(f"| {title} | {c['covered']} / {c['nodes']} | {c['partial']} | {c['open']} |")
    if audit:
        decls = audit.get("declarations", [])
        L += ["", f"Audit: {len(audit.get('modules', []))} modules, {len(decls)} node "
              f"declarations, problems: {len(audit.get('problems', []))}, forbidden-token hits: "
              f"{len(audit.get('forbidden_token_hits', []))}."]
    return "\n".join(L) + "\n"


def queue_md(nodes, recs, final):
    L = ["# Queue — open and partial nodes", "",
         "Generated by `tools/report.py`. Each entry names the exact gap; partial nodes also say "
         "what was proved. None of these count towards coverage.", ""]
    for p, title in PARTS.items():
        sel = [n for n in nodes if part_of(n) == p and final[n["id"]]["status"] not in ("covered",)]
        if not sel:
            continue
        L += [f"## {title}", "", "| Node | Status | Proved (partial) | Gap |", "|---|---|---|---|"]
        for n in sel:
            r = recs.get(n["id"], {})
            st = final[n["id"]]["status"]
            proved = r.get("lean_summary", "") if st == "partial" else ""
            L.append(f"| `{n['id']}` | {st} | {md_escape_cell(proved)} | "
                     f"{md_escape_cell(r.get('gap', 'no record yet'))} |")
        L.append("")
    return "\n".join(L)


def main():
    nodes, recs, audit = load()
    final, problems = classify(nodes, recs, audit)
    (ROOT / "FIDELITY.md").write_text(fidelity_md(nodes, recs, final, audit) + "\n", encoding="utf-8")
    (ROOT / "PROGRESS.md").write_text(progress_md(nodes, recs, final, audit), encoding="utf-8")
    (ROOT / "QUEUE.md").write_text(queue_md(nodes, recs, final) + "\n", encoding="utf-8")
    cov = {i: {**final[i], "unit": recs.get(i, {}).get("unit")} for i in final}
    tot = counts(nodes, final)
    (ROOT / "audit" / "coverage.json").parent.mkdir(exist_ok=True)
    (ROOT / "audit" / "coverage.json").write_text(json.dumps(
        {"totals": dict(tot), "main": dict(counts(nodes, final, lambda n: n["main_text"])),
         "exercises": dict(counts(nodes, final, lambda n: n["kind"] == "Exercise")),
         "nodes": cov}, indent=1) + "\n", encoding="utf-8")
    print(f"covered {tot['covered']} / {tot['nodes']}; partial {tot['partial']}; open {tot['open']}; "
          f"pending {tot['pending']}; unverified {tot['unverified']}")
    for p in problems:
        print("PROBLEM", p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
