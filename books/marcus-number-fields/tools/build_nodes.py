#!/usr/bin/env python3
"""Build the canonical Marcus node list from the frozen dossier inventory.

Usage (from books/marcus-number-fields/):
    python3 -I tools/build_nodes.py

Reads  inputs/DOSSIER-MARCUS-v3.md   (sha256 86af53ee..., §1.1-§1.9 = lines 87-462)
Writes nodes/nodes.json              (one record per canonical node, keyed by `id`)
       nodes/NODES.md                (human-readable list + census + reconciliation)

The canonical list is exactly the dossier's §1.1-§1.9 inventory: every bold-labelled
Definition / Theorem / Lemma / Corollary / dagger Fact and every exercise bullet carrying a
`[Flagged Theorem-in-Disguise #N]` tag. Nothing is added or dropped here; the per-chapter
census is recomputed from the parsed records and checked against the frozen totals.

Canonical ids:
  C<ch>.D<k>          chapter definitions ([2.D1] -> C2.D1); appendices A.D1, B.D1, C.D1, D.D1
  C1.L1               Ch. 1 Lemma [1.L1]
  T<n>, T4p           numbered theorems (Theorem 4' -> T4p)
  T<n>.C<k>, T<n>.C   corollaries (numbered / unnumbered) of Theorem n
  T<n>.L<k>, T<n>.L   lemmas attached to Theorem n
  C<ch>.L<k>, C.L<k>  free-standing numbered lemmas (Ch. 5-7, Appendix C)
  C8.F<k>             Ch. 8 dagger survey facts (stated without proof by Marcus)
  X<n>                flagged exercise cluster #n (n = 1..62)
"""
import hashlib
import json
import re
import sys
from collections import Counter, OrderedDict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOSSIER = ROOT / "inputs" / "DOSSIER-MARCUS-v3.md"
DOSSIER_SHA256 = "86af53eee409d46854a7524f3f23d15843d2571baed5f5d6cfbec79206c7c5b1"
FIRST_LINE, LAST_LINE = 87, 462

SECTION_RE = re.compile(r"^### 1\.(\d) ")
APPX_RE = re.compile(r"^#### Appendix ([A-D]) ")
BULLET_RE = re.compile(r"^(\s*)(?:-|\d+\.)\s+\*\*`([^`]+)`(.*)$")
FLAG_RE = re.compile(r"\[Flagged Theorem-in-Disguise #(\d+)\]")
PAGE_RE = re.compile(r"\bpp?\. ([0-9]+(?:[–-][0-9]+)?)")
SECTION_CHAPTER = {"1": "1", "2": "2", "3": "3", "4": "4", "5": "5",
                   "6": "6", "7": "7", "8": "App", "9": "8"}

CHAPTERS = ["1", "2", "3", "4", "5", "6", "7", "A", "B", "C", "D", "8"]
CHAPTER_TITLES = {
    "1": "A Special Case of Fermat's Conjecture",
    "2": "Number Fields and Number Rings",
    "3": "Prime Decomposition in Number Rings",
    "4": "Galois Theory Applied to Prime Decomposition",
    "5": "The Ideal Class Group and the Unit Group",
    "6": "The Distribution of Ideals in a Number Ring",
    "7": "The Dedekind Zeta Function and the Class Number Formula",
    "A": "Appendix A: Commutative Rings and Ideals",
    "B": "Appendix B: Galois Theory for Subfields of C",
    "C": "Appendix C: Finite Fields and Rings",
    "D": "Appendix D: Two Pages of Primes",
    "8": "The Distribution of Primes and an Introduction to Class Field Theory",
}

# Frozen census (dossier v3 §1.0 = PIN-MARCUS-v3 §2): chapter -> (main, flagged exercises).
FROZEN = {"1": (3, 6), "2": (43, 10), "3": (36, 9), "4": (19, 8), "5": (23, 6),
          "6": (14, 5), "7": (24, 6), "App": (17, 0), "8": (12, 12)}

# PIN-MARCUS-v3 §5 mapping rows (keyed by dossier §3.2 line or NB2 entry) -> canonical ids.
# Corollaries/lemmas not named in a row heading follow their parent theorem's row.
PIN_ROWS = OrderedDict([
    ("L639", ["C1.D1", "C1.D2", "X1", "X2", "X3", "X4"]),
    ("L640", ["C1.L1", "X5", "X6"]),
    ("L641", ["T1", "T1.C1", "T1.C2", "T1.L"]),
    ("L642", ["T2", "T2.C1", "T2.C2", "T2.C3"]),
    ("L643", ["T3", "T3.C1", "T3.C2"]),
    ("L644", ["T4", "T4.C1", "T4.C2", "T5", "T4p", "T4p.C"]),
    ("L645", ["T6", "T6.C", "T7", "T8", "T9", "T9.C", "T11", "T13", "C2.D8"]),
    ("L646", ["T10", "T10.L1", "T10.L2", "T12", "T12.L1", "T12.C1", "T12.C2"]),
    ("L647", ["X7", "X9", "X10", "X11", "X13"]),
    ("L648", ["X8", "X12", "X14", "X15", "X16"]),
    ("L649", ["T14", "T15", "T15.L1", "T15.L2", "T15.C1", "T15.C2", "T15.C3", "T16",
              "T16.C", "T17", "T18", "T19", "T20", "X21"]),
    ("L650", ["T21", "T22", "T22.L", "T23", "T23.C"]),
    ("L651", ["T24", "T24.C1", "T24.C2", "T24.C3", "T34", "X24", "X25", "X29"]),
    ("L652", ["T25", "T26", "T26.C", "T27", "X17"]),
    ("L653", ["T28", "T28.C1", "T28.C2", "T29", "T29.C"]),
    ("L654", ["T30", "T30.C", "X26"]),
    ("L655", ["T31", "T31.C", "T32", "T33", "X27"]),
    ("L656", ["X30", "X31", "X32", "X33"]),
    ("NB2-18", ["X18"]), ("NB2-19", ["X19"]), ("NB2-20", ["X20"]),
    ("NB2-22", ["X22"]), ("NB2-23", ["X23"]), ("NB2-28", ["X28"]),
    ("L657", ["T35", "T35.C1", "T35.C2", "C5.L1", "C5.L2", "T36", "T36.C1", "T36.C2",
              "T37", "T37.C1", "T37.C2"]),
    ("L658", ["C5.L3", "C5.L4", "T38"]),
    ("L659", ["X34", "X35", "X36", "X37", "X38", "X39"]),
    ("L660", ["T39", "T39.C", "C6.L1", "C6.L2", "C6.L3", "T40", "T41", "X40", "X41",
              "X42", "X43", "X44"]),
    ("L661", ["C7.L1", "C7.L2", "T42", "X45"]),
    ("L662", ["T43", "T43.C1", "T43.C2", "X46", "X47"]),
    ("L663", ["C7.L3", "C7.L4", "T44.C1", "T44.C3", "X48", "X49"]),
    ("L664", ["T44", "T44.C2", "T45", "T46", "T47", "X50"]),
    ("L665", ["T50", "T51", "T51.C", "T52", "T53", "T54", "T55", "T56", "T56.C",
              "C.L1", "C.L2", "D.D1"]),
    ("L666", ["T48", "T49", "T49.C", "C8.F1", "C8.F2", "C8.F3", "X51", "X52", "X53",
              "X54", "X55", "X56", "X57", "X58", "X59", "X60", "X61", "X62"]),
])

# Dossier v3 §3.1 / PIN-MARCUS-v3 §3 original OPEN inventory and PIN adapter flags.
PIN_OPEN = {"C1.L1", "T44", "T44.C2", "T45", "T46", "T47", "D.D1",
            "X5", "X6", "X8", "X12", "X14", "X15", "X16", "X20", "X35", "X44", "X50",
            "X58", "X59", "X60", "X62"}
PIN_ADAPTER = {"T12": "25-100 LOC", "T13": "25-100 LOC", "T30": "25-75 LOC",
               "T43.C2": "50-100 LOC", "T35.C2": "~30 LOC elementary proof (NB1)",
               "X19": "25-50 LOC", "X22": "10-30 LOC", "X23": "25-50 LOC"}
PIN_SCOPED = {"C8.F1": "Hilbert class field existence, Artin isomorphism, unramifiedness and "
                       "splitting law only; Furtwangler capitulation excluded (NB1)"}


def title_of(rest):
    """The parenthesised title after the bold label, with balanced nested parentheses."""
    s = rest.lstrip()
    if not s.startswith("("):
        return ""
    depth = 0
    for i, ch in enumerate(s):
        depth += {"(": 1, ")": -1}.get(ch, 0)
        if depth == 0:
            t = s[1:i]
            break
    else:
        return ""
    t = re.sub(r",\s*(?:`Ex\. [^`]*`,\s*)?pp?\. [0-9–\-, &]+.*$", "", t).strip()
    if " — " in t and re.match(r"(?:to|for) Theorem", t):
        t = t.split(" — ", 1)[1]  # "to Theorem 30 — **Title**": keep the title
    if re.fullmatch(r"pp?\. [0-9–\-, &]+", t) or re.match(r"(?:to|for) Theorem", t):
        return ""  # page reference or parent pointer, not a title
    return t.replace("**", "").strip()


def exercise_title(raw):
    """Short title of a flagged exercise: its bold heading, else its first clause."""
    body = re.sub(r"^.*?\):\*\*\s*", "", raw.strip(), count=1)
    body = FLAG_RE.sub("", body).replace("**", "").strip()
    m = re.match(r"([^:]{3,120}):", body)
    head = m.group(1) if m else body
    abbrev = re.compile(r"\b(Ex|Exs|Ch|p|pp|e\.g|i\.e|Thm|Cor|cf)\. ")
    head = abbrev.sub(lambda m: m.group(1) + "\x00 ", head)
    head = re.split(r"(?<=[a-z\)\$])\. ", head)[0].replace("\x00", ".")
    return head if len(head) <= 140 else head[:137].rstrip() + "…"


def wording(raw):
    """The dossier's statement text for the node (markdown label stripped)."""
    s = raw.strip()
    m = re.match(r"^(?:-|\d+\.)\s+\*\*`[^`]+`[^\n]*?\):\*\*\s*", s)
    if m:  # label block "**`Label` (title, p. N):**"
        return s[m.end():]
    return re.sub(r"^(?:-|\d+\.)\s+\*\*`[^`]+`.*?\*\*\s*", "", s, count=1)


def parse(lines):
    nodes = []
    chapter = appendix = last_theorem = None
    for idx, raw in enumerate(lines, start=1):
        if idx < FIRST_LINE or idx > LAST_LINE:
            continue
        m = SECTION_RE.match(raw)
        if m:
            chapter, appendix, last_theorem = SECTION_CHAPTER[m.group(1)], None, None
            continue
        m = APPX_RE.match(raw)
        if m:
            appendix = m.group(1)
            continue
        m = BULLET_RE.match(raw)
        if not m:
            continue
        label, rest = m.group(2), m.group(3)
        page = PAGE_RE.search(raw)
        chap = appendix if (chapter == "App" and appendix) else chapter
        node = {"id": None, "kind": None, "chapter": chap, "label": label,
                "title": title_of(rest), "page": page.group(1) if page else None,
                "dossier_line": idx}
        flags = [int(x) for x in FLAG_RE.findall(raw)]
        if label.startswith("Definition"):
            dm = re.search(r"\[([0-9A-D])\.D(\d+)\]", label)
            ch, k = dm.group(1), dm.group(2)
            node["id"] = f"C{ch}.D{k}" if ch.isdigit() else f"{ch}.D{k}"
            node["kind"] = "Table" if node["id"] == "D.D1" else "Definition"
        elif label.startswith("Lemma [1.L1]"):
            node["id"], node["kind"] = "C1.L1", "Lemma"
        elif label.startswith("Theorem"):
            tm = re.match(r"Theorem (\d+)('?)", label)
            n = tm.group(1) + ("p" if tm.group(2) else "")
            node["id"], node["kind"] = f"T{n}", "Theorem"
            last_theorem = n
        elif label.startswith("Corollary"):
            cm = re.match(r"Corollary(?: (\d+))?", label)
            pm = re.search(r"to Theorem (\d+)('?)", rest)
            parent = (pm.group(1) + ("p" if pm.group(2) else "")) if pm else last_theorem
            node["id"] = f"T{parent}.C{cm.group(1)}" if cm.group(1) else f"T{parent}.C"
            node["kind"] = "Corollary"
        elif label.startswith("Lemma"):
            lm = re.match(r"Lemma(?: (\d+))?", label)
            pm = re.search(r"\((?:to|for) Theorem (\d+)", rest)
            k = lm.group(1)
            if pm:
                node["id"] = f"T{pm.group(1)}.L{k}" if k else f"T{pm.group(1)}.L"
            else:
                node["id"] = f"C{chap}.L{k}" if chap.isdigit() else f"{chap}.L{k}"
            node["kind"] = "Lemma"
        elif "Fact" in label:
            node["id"] = "C8.F" + re.search(r"Fact (\d+)", label).group(1)
            node["kind"] = "SurveyFact"
        elif label.startswith("Ex."):
            if not flags:
                continue
            if len(flags) != 1:
                sys.exit(f"line {idx}: expected one flag, got {flags}")
            node["id"], node["kind"] = f"X{flags[0]}", "Exercise"
            node["exercise"] = label
            node["title"] = exercise_title(raw)
        else:
            sys.exit(f"line {idx}: unparsed label {label!r}")
        node["main_text"] = node["kind"] != "Exercise"
        node["mathematical"] = node["kind"] != "Table"
        node["marcus_wording_source"] = f"DOSSIER-MARCUS-v3.md:L{idx}"
        node["marcus_wording"] = wording(raw)
        nodes.append(node)
    return nodes


def attach_pin(nodes):
    where = {}
    for row, ids in PIN_ROWS.items():
        for i in ids:
            if i in where:
                sys.exit(f"{i} mapped to two PIN rows")
            where[i] = row
    known = {n["id"] for n in nodes}
    stray = set(where) - known
    if stray:
        sys.exit(f"PIN row ids not in inventory: {sorted(stray)}")
    for n in nodes:
        row = where.get(n["id"])
        n["pin_row"] = row
        if n["id"] in PIN_OPEN:
            st = "OPEN"
        elif n["id"] in PIN_ADAPTER:
            st = "ADAPTER (" + PIN_ADAPTER[n["id"]] + ")"
        elif n["id"] in PIN_SCOPED:
            st = "COVERED, SCOPED (" + PIN_SCOPED[n["id"]] + ")"
        elif row is None:
            st = "NO ROW PIN (dossier §3.1 aggregate only)"
        else:
            st = "COVERED (PIN row)"
        n["pin_status"] = st


def census(nodes):
    out = OrderedDict()
    for ch in CHAPTERS:
        sel = [n for n in nodes if n["chapter"] == ch]
        c = Counter(n["kind"] for n in sel)
        main = sum(1 for n in sel if n["main_text"])
        out[ch] = {"Definition": c["Definition"] + c["Table"], "Theorem": c["Theorem"],
                   "SurveyFact": c["SurveyFact"], "Lemma": c["Lemma"],
                   "Corollary": c["Corollary"], "main": main,
                   "flagged": c["Exercise"], "combined": len(sel)}
    return out


def check_frozen(cen):
    app = [cen[k] for k in "ABCD"]
    groups = dict((k, cen[k]) for k in "12345678")
    groups["App"] = {"main": sum(a["main"] for a in app),
                     "flagged": sum(a["flagged"] for a in app)}
    for k, (main, fl) in FROZEN.items():
        got = (groups[k]["main"], groups[k]["flagged"])
        if got != (main, fl):
            sys.exit(f"census mismatch in {k}: parsed {got}, frozen {(main, fl)}")


def md(nodes, cen, sha):
    tot_main = sum(1 for n in nodes if n["main_text"])
    tot_ex = sum(1 for n in nodes if n["kind"] == "Exercise")
    L = []
    L.append("# Canonical node list — Marcus, *Number Fields* (2nd ed., 2018)\n")
    L.append("Generated by `tools/build_nodes.py` from `inputs/DOSSIER-MARCUS-v3.md` "
             f"(sha256 `{sha}`, §1.1–§1.9 = L{FIRST_LINE}–L{LAST_LINE}). "
             "Do not edit by hand; edit the generator and re-run it.\n")
    L.append(f"**Canonical count: {len(nodes)} combined nodes = {tot_main} main-text nodes "
             f"(190 mathematical + the Appendix D lookup table `D.D1`) + {tot_ex} flagged "
             "exercise clusters `X1`–`X62`.** Every coverage figure in this book directory "
             "(fidelity map, PROGRESS, paper, DONE) is keyed to these ids.\n")
    L.append("## Count reconciliation (brief condition 1)\n")
    L.append("- The figures `169/243` (§0) and `176/238` (§5.4) quoted in the brief and in the body of "
             "ticket #154 are the **v1** dossier's (`DOSSIER-MARCUS.md`, sha256 `430c4c21…`), which "
             "the first crossed review failed for six mutually contradictory censuses "
             "(`169/243`, `181/244`, `191/253`, `176/238`, `143/194`).")
    L.append("- The remediated dossier **v3** (`86af53ee…`, crossed review PASS WITH ISSUES) and the "
             "frozen pin manifest **PIN-MARCUS-v3** (`fc72b112…`, §2) both state **191 main / 253 "
             "combined** in every section (§0, §1.0, §3.1, §5.1, §5.4); none of the v1 strings "
             "survive in v3.")
    L.append("- This list re-derives the count independently: it parses every labelled node of "
             "§1.1–§1.9 one by one (no totals are read) and recomputes the per-chapter census "
             "below. It matches the frozen census chapter by chapter, so `191/253` is the single "
             "canonical count. `D.D1` (*Two Pages of Primes*) is kept as a node but is not "
             "mathematical; the 62 `X` nodes are exercise *clusters* selected from 303 printed "
             "exercises, as in the dossier.\n")
    L.append("## Census (recomputed from the parsed records)\n")
    L.append("| Part | Defs | Thms | † Facts | Lemmas | Cors | Main | Flagged ex. | Combined |")
    L.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    tot = Counter()
    for ch, c in cen.items():
        L.append(f"| {CHAPTER_TITLES[ch] if not ch.isdigit() else 'Ch. ' + ch} | {c['Definition']} | "
                 f"{c['Theorem']} | {c['SurveyFact']} | {c['Lemma']} | {c['Corollary']} | "
                 f"{c['main']} | {c['flagged']} | {c['combined']} |")
        tot.update(c)
    L.append(f"| **Total** | **{tot['Definition']}** | **{tot['Theorem']}** | "
             f"**{tot['SurveyFact']}** | **{tot['Lemma']}** | **{tot['Corollary']}** | "
             f"**{tot['main']}** | **{tot['flagged']}** | **{tot['combined']}** |\n")
    L.append("## Nodes\n")
    L.append("`PIN status` is the frozen pin manifest's planning status for the node (before this "
             "build). The build status of each node is recorded in `FIDELITY.md`.\n")
    for ch in CHAPTERS:
        sel = [n for n in nodes if n["chapter"] == ch]
        L.append(f"### {'Chapter ' + ch + ' — ' if ch.isdigit() else ''}{CHAPTER_TITLES[ch]}\n")
        L.append("| Id | Kind | Dossier label | Title | p. | Dossier line | PIN row | PIN status |")
        L.append("|---|---|---|---|---|---|---|---|")
        for n in sel:
            lab = n.get("exercise", n["label"])
            L.append(f"| `{n['id']}` | {n['kind']} | {lab} | {n['title']} | {n['page'] or ''} | "
                     f"L{n['dossier_line']} | {n['pin_row'] or '—'} | {n['pin_status']} |")
        L.append("")
    return "\n".join(L)


def main():
    raw = DOSSIER.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if sha != DOSSIER_SHA256:
        sys.exit(f"dossier sha256 {sha} != frozen {DOSSIER_SHA256}")
    nodes = parse(raw.decode("utf-8").split("\n"))
    ids = [n["id"] for n in nodes]
    if len(ids) != len(set(ids)):
        sys.exit("duplicate ids: " + str([i for i, v in Counter(ids).items() if v > 1]))
    if sorted(int(n["id"][1:]) for n in nodes if n["kind"] == "Exercise") != list(range(1, 63)):
        sys.exit("flagged exercises are not exactly #1-#62")
    attach_pin(nodes)
    cen = census(nodes)
    check_frozen(cen)
    out = ROOT / "nodes"
    out.mkdir(exist_ok=True)
    (out / "nodes.json").write_text(json.dumps(
        {"source": "inputs/DOSSIER-MARCUS-v3.md", "source_sha256": sha,
         "count": {"combined": len(nodes), "main": sum(n["main_text"] for n in nodes),
                   "flagged_exercises": sum(n["kind"] == "Exercise" for n in nodes),
                   "mathematical_main": sum(n["main_text"] and n["mathematical"] for n in nodes)},
         "nodes": nodes}, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    (out / "NODES.md").write_text(md(nodes, cen, sha) + "\n", encoding="utf-8")
    print(f"{len(nodes)} nodes; main {sum(n['main_text'] for n in nodes)}; "
          f"flagged {sum(n['kind'] == 'Exercise' for n in nodes)}")


if __name__ == "__main__":
    main()
