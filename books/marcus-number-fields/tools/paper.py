#!/usr/bin/env python3
"""Generate the paper's data-driven LaTeX and build the preprint PDF.

Usage (from books/marcus-number-fields/):
    python3 -I tools/paper.py            # write preprint/generated/*.tex
    python3 -I tools/paper.py --pdf      # ... and build preprint/paper.pdf with Tectonic

Everything numeric or per-node in the paper comes from nodes/nodes.json, fidelity/*.json and
audit/{audit,coverage}.json (run tools/audit.py and tools/report.py first), so the paper and
FIDELITY.md cannot disagree. Tectonic runs with --only-cached: only the LaTeX packages already
in its local cache are used (article, amsmath/amssymb, booktabs, geometry, hyperref, lmodern),
and all non-ASCII text is converted to LaTeX here.
"""
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GEN = ROOT / "preprint" / "generated"
sys.path.insert(0, str(Path(__file__).resolve().parent))
from report import (HARD_NODES, PARTS, load, load_build, build_is_current, classify,  # noqa: E402
                    counts, part_of, fingerprint)

TECTONIC_DEFAULT = Path.home() / ".cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic"

# Unicode -> LaTeX math (used inside or outside math mode; wrapped in $...$ outside math).
MATH = {
    "ℤ": r"\mathbb{Z}", "ℚ": r"\mathbb{Q}", "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}",
    "ℕ": r"\mathbb{N}", "𝔸": r"\mathbb{A}", "𝔽": r"\mathbb{F}", "ℍ": r"\mathbb{H}",
    "𝓞": r"\mathcal{O}", "𝔇": r"\mathfrak{D}", "𝔭": r"\mathfrak{p}", "𝔪": r"\mathfrak{m}",
    "𝔮": r"\mathfrak{q}", "𝔞": r"\mathfrak{a}", "𝔟": r"\mathfrak{b}", "𝔣": r"\mathfrak{f}",
    "α": r"\alpha", "β": r"\beta", "γ": r"\gamma", "δ": r"\delta", "ε": r"\varepsilon",
    "ζ": r"\zeta", "η": r"\eta", "θ": r"\theta", "κ": r"\kappa", "λ": r"\lambda",
    "μ": r"\mu", "ν": r"\nu", "ξ": r"\xi", "π": r"\pi", "ρ": r"\rho", "σ": r"\sigma",
    "τ": r"\tau", "φ": r"\varphi", "ϕ": r"\phi", "χ": r"\chi", "ψ": r"\psi", "ω": r"\omega",
    "Γ": r"\Gamma", "Δ": r"\Delta", "∆": r"\Delta", "Θ": r"\Theta", "Λ": r"\Lambda",
    "Ξ": r"\Xi", "Π": r"\Pi", "Σ": r"\Sigma", "Φ": r"\Phi", "Ψ": r"\Psi", "Ω": r"\Omega",
    "∑": r"\sum", "∏": r"\prod", "∫": r"\int", "∂": r"\partial", "∇": r"\nabla",
    "→": r"\to", "←": r"\leftarrow", "↔": r"\leftrightarrow", "⇒": r"\Rightarrow",
    "⟹": r"\Longrightarrow", "⇔": r"\Leftrightarrow", "↦": r"\mapsto",
    "↪": r"\hookrightarrow", "↠": r"\twoheadrightarrow", "⟶": r"\longrightarrow",
    "≃": r"\simeq", "≅": r"\cong", "≤": r"\le", "≥": r"\ge", "≠": r"\ne", "≡": r"\equiv",
    "∼": r"\sim", "≈": r"\approx", "≪": r"\ll", "≫": r"\gg", "∣": r"\mid", "∤": r"\nmid",
    "∈": r"\in", "∉": r"\notin", "∋": r"\ni", "⊆": r"\subseteq", "⊂": r"\subset",
    "⊇": r"\supseteq", "⊃": r"\supset", "⊊": r"\subsetneq", "∩": r"\cap", "∪": r"\cup",
    "⋂": r"\bigcap", "⋃": r"\bigcup", "∖": r"\setminus", "∅": r"\emptyset",
    "∀": r"\forall", "∃": r"\exists", "¬": r"\neg", "∧": r"\wedge", "∨": r"\vee",
    "×": r"\times", "·": r"\cdot", "∘": r"\circ", "⊗": r"\otimes", "⊕": r"\oplus",
    "∙": r"\bullet", "⊥": r"\bot", "⊤": r"\top", "∞": r"\infty", "√": r"\surd",
    "⟨": r"\langle", "⟩": r"\rangle", "‖": r"\|", "⧸": "/", "⌊": r"\lfloor", "⌋": r"\rfloor",
    "⌈": r"\lceil", "⌉": r"\rceil", "ℓ": r"\ell", "†": r"\dagger", "′": r"^{\prime}",
    "″": r"^{\prime\prime}", "⋯": r"\cdots", "ℜ": r"\Re", "ℑ": r"\Im", "⊢": r"\vdash",
    "≺": r"\prec", "≼": r"\preceq", "∗": "*", "⁻¹": r"^{-1}", "ˣ": r"^{\times}",
    "½": r"\tfrac{1}{2}", "ϖ": r"\varpi", "⇐": r"\Leftarrow", "⁺": "^{+}", "⁻": "^{-}", "⁰": "^{0}", "¹": "^{1}", "²": "^{2}", "³": "^{3}",
    "⁴": "^{4}", "⁵": "^{5}", "⁶": "^{6}", "⁷": "^{7}", "⁸": "^{8}", "⁹": "^{9}",
    "ⁿ": "^{n}", "ᵏ": "^{k}", "ᵐ": "^{m}", "ᵢ": "_{i}", "ⱼ": "_{j}", "ₐ": "_{a}",
    "ₖ": "_{k}", "ₘ": "_{m}", "ₙ": "_{n}", "ₚ": "_{p}", "ᵣ": "_{r}", "ₛ": "_{s}",
    "ₓ": "_{x}", "₀": "_{0}", "₁": "_{1}", "₂": "_{2}", "₃": "_{3}", "₄": "_{4}",
    "₅": "_{5}", "₆": "_{6}", "₇": "_{7}", "₈": "_{8}", "₉": "_{9}", "₊": "_{+}",
    "∠": r"\angle", "∝": r"\propto", "⊔": r"\sqcup", "⨆": r"\bigsqcup", "∐": r"\coprod",
    "−": "-", "⊓": r"\sqcap", "±": r"\pm", "∓": r"\mp", "•": r"\bullet", "ι": r"\iota",
    "↑": r"\uparrow", "⟮": "(", "⟯": ")", "∛": r"{}^{3}\!\surd", "∜": r"{}^{4}\!\surd",
    "↥": r"\uparrow", "⇑": r"\Uparrow", "ᶠ": "^{f}", "ˢ": "^{s}", "ᶜ": "^{c}", "ᵥ": "_{v}",
    "⊴": r"\triangleleft", "𝓀": r"\Bbbk", "≢": r"\not\equiv", "𝔓": r"\mathfrak{P}",
    "⟺": r"\iff", "⊉": r"\not\supseteq", "⟦": r"[\![", "⟧": r"]\!]", "Ĝ": r"\hat{G}",
    "ḡ": r"\bar{g}", "Ḡ": r"\bar{G}",
}
# Combining marks attach to the preceding character: x + U+0304 -> \bar{x}, etc.
COMBINING = {"\u0304": r"\bar", "\u0302": r"\hat", "\u0303": r"\tilde", "\u0307": r"\dot"}


def push(run, t):
    """Append math TeX t to run, merging consecutive subscripts (_{2}_{3} -> _{23}) or superscripts."""
    for mark in ("_{", "^{"):
        if t.startswith(mark) and run and run[-1].startswith(mark) and run[-1].endswith("}"):
            run[-1] = run[-1][:-1] + t[2:]
            return
    run.append(t)


def combined(s, i):
    """If s[i] carries a combining mark, return (math TeX, chars consumed); else None."""
    if i + 1 < len(s) and s[i + 1] in COMBINING:
        ch = s[i]
        base = MATH.get(ch) or (ch if ch.isascii() and ch.isalnum() else None)
        if base is None:
            raise UnmappedChar(s[i:i + 2])
        return f"{COMBINING[s[i + 1]]}{{{base}}}", 2
    return None
TEXT = {"—": "---", "–": "--", "…": r"\ldots{}", "“": "``", "”": "''", "‘": "`", "’": "'",
        "\u00a0": "~", "é": r"\'e", "è": r"\`e", "ü": r'\"u', "ö": r'\"o', "ä": r'\"a',
        "É": r"\'E", "ñ": r"\~n", "ç": r"\c{c}", "à": r"\`a", "â": r"\^a", "ê": r"\^e",
        "ô": r"\^o", "î": r"\^i", "ß": r"\ss{}", "§": r"\S{}", "°": r"$^\circ$",
        "ū": r"\={u}"}
SPECIAL = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "#": r"\#", "%": r"\%",
           "&": r"\&", "_": r"\_", "^": r"\^{}", "~": r"\~{}", "$": r"\$"}


class UnmappedChar(Exception):
    pass


def tex_plain(s, code=False):
    """Escape non-math text (or code) and convert Unicode; consecutive math symbols share $...$."""
    out, math_run = [], []

    def flush():
        if math_run:
            out.append("$" + " ".join(math_run) + "$")
            math_run.clear()
    i = 0
    while i < len(s):
        two = s[i:i + 2]
        if two == "⁻¹":
            push(math_run, MATH[two])
            i += 2
            continue
        c = combined(s, i)
        if c:
            push(math_run, c[0])
            i += c[1]
            continue
        ch = s[i]
        if ch in MATH:
            push(math_run, MATH[ch])
        elif ch in TEXT:
            flush()
            out.append(TEXT[ch])
        elif ch in SPECIAL:
            flush()
            out.append(SPECIAL[ch] + (r"\allowbreak{}" if ch == "_" else ""))
        elif ord(ch) < 128:
            flush()
            # Break points inside identifiers: after . , ( ) [ ] in code; after an
            # identifier dot (one followed by a letter) in prose.
            ident_dot = ch == "." and i + 1 < len(s) and s[i + 1].isalnum()
            out.append(ch + (r"\allowbreak{}" if (code and ch in ".,()[]") or ident_dot else ""))
        else:
            raise UnmappedChar(ch)
        i += 1
    flush()
    return "".join(out)


def tex_math(s):
    """Content already in TeX math ($...$ in the dossier): map stray Unicode only."""
    out = []
    i = 0
    while i < len(s):
        if s[i:i + 2] == "⁻¹":
            push(out, MATH["⁻¹"])
            i += 2
            continue
        c = combined(s, i)
        if c:
            push(out, c[0])
            i += c[1]
            continue
        ch = s[i]
        if ch in MATH:
            push(out, MATH[ch] + ("" if MATH[ch][:1] in "_^" else " "))
        elif ord(ch) < 128:
            out.append(ch)
        else:
            raise UnmappedChar(ch)
        i += 1
    return "".join(out)


def tex(s):
    """Markdown-ish text with $math$, `code`, **bold**, *italic* -> LaTeX."""
    if not s:
        return ""
    parts = re.split(r"(\$[^$]+\$|`[^`]+`)", s)
    out = []
    for p in parts:
        if p.startswith("$") and p.endswith("$") and len(p) > 1:
            out.append("$" + tex_math(p[1:-1]) + "$")
        elif p.startswith("`") and p.endswith("`") and len(p) > 1:
            out.append(r"\texttt{" + tex_plain(p[1:-1], code=True) + "}")
        else:
            q = tex_plain(p)
            q = re.sub(r"\*\*(.+?)\*\*", r"\\textbf{\1}", q)
            q = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"\\emph{\1}", q)
            out.append(q)
    return "".join(out)


def macro_name(key):
    return "".join(w.capitalize() for w in re.split(r"[^A-Za-z]+", key) if w)


def write(name, text):
    GEN.mkdir(parents=True, exist_ok=True)
    (GEN / name).write_text(text + "\n", encoding="utf-8")


def gen(nodes, recs, final, audit):
    tot = counts(nodes, final)
    main = counts(nodes, final, lambda n: n["main_text"])
    mathmain = counts(nodes, final, lambda n: n["main_text"] and n["mathematical"])
    ex = counts(nodes, final, lambda n: n["kind"] == "Exercise")
    m = {"Total": tot["nodes"], "Covered": tot["covered"], "Partial": tot["partial"],
         "Open": tot["open"], "Pending": tot["pending"],
         "CoveredEqual": tot["covered:equal"], "CoveredStronger": tot["covered:stronger"],
         "CoveredRepresentation": tot["covered:representation"],
         "MainTotal": main["nodes"], "MainCovered": main["covered"],
         "MathMainTotal": mathmain["nodes"], "MathMainCovered": mathmain["covered"],
         "ExTotal": ex["nodes"], "ExCovered": ex["covered"],
         "Modules": len((audit or {}).get("modules", [])),
         "Decls": len((audit or {}).get("declarations", [])),
         "AuditProblems": len((audit or {}).get("problems", [])),
         "ForbiddenHits": len((audit or {}).get("forbidden_token_hits", [])),
         "Transcription": sum(1 for n in nodes if recs.get(n["id"], {}).get("transcription_issue"))}
    write("macros.tex", "\n".join(rf"\newcommand{{\N{k}}}{{{v}}}" for k, v in m.items()))

    rows = []
    for p, title in PARTS.items():
        c = counts(nodes, final, lambda n, p=p: part_of(n) == p)
        rows.append(f"{tex(title.split(' — ')[0])} & {c['nodes']} & {c['covered']} & "
                    f"{c['covered:equal']}/{c['covered:stronger']}/{c['covered:representation']} & "
                    f"{c['partial']} & {c['open']} \\\\")
    write("parts.tex", "\n".join([
        r"\begin{tabular}{lrrcrr}", r"\toprule",
        r"Part & Nodes & Covered & equal/stronger/repr. & Partial & Open \\", r"\midrule"]
        + rows + [r"\midrule",
                  rf"Total & {tot['nodes']} & {tot['covered']} & {tot['covered:equal']}/"
                  rf"{tot['covered:stronger']}/{tot['covered:representation']} & {tot['partial']} & "
                  rf"{tot['open']} \\", r"\bottomrule", r"\end{tabular}"]))

    hard = [r"\begin{description}"]
    for name, ids in HARD_NODES:
        hard.append(rf"\item[{tex(name)}.]")
        hard.append(r"\begin{itemize}")
        for i in ids:
            r = recs.get(i, {})
            st = final[i]["status"]
            body = r.get("gap") if st in ("open", "partial", "pending") else r.get("lean_summary")
            decls = ", ".join(r"\texttt{" + tex_plain(d, code=True) + "}" for d in r.get("decls") or [])
            hard.append(rf"\item \texttt{{{tex_plain(i, code=True)}}} --- \textbf{{{st}}}"
                        + (f" ({decls})" if decls else "") + (f": {tex(body)}" if body else ""))
        hard.append(r"\end{itemize}")
    hard.append(r"\end{description}")
    write("hard.tex", "\n".join(hard))

    deltas = [r"\begin{itemize}"]
    for n in nodes:
        r = recs.get(n["id"])
        if r and final[n["id"]]["status"] == "covered" and r.get("delta") != "equal":
            deltas.append(rf"\item \texttt{{{tex_plain(n['id'], code=True)}}} "
                          rf"(\emph{{{r['delta']}}}): {tex(r.get('delta_note'))}")
    deltas.append(r"\end{itemize}")
    write("deltas.tex", "\n".join(deltas) if len(deltas) > 2 else "None.")

    issues = [r"\begin{itemize}"]
    for n in nodes:
        ti = recs.get(n["id"], {}).get("transcription_issue")
        if ti:
            issues.append(rf"\item \texttt{{{tex_plain(n['id'], code=True)}}} "
                          rf"({final[n['id']]['status']}): {tex(ti)}")
    issues.append(r"\end{itemize}")
    write("transcription.tex", "\n".join(issues) if len(issues) > 2 else "None recorded.")
    sc_path = ROOT / "audit" / "source-check.json"
    sc = json.loads(sc_path.read_text(encoding="utf-8")) if sc_path.exists() else None
    write("sourcecheck.tex",
          rf"\emph{{Source check ({tex(sc['date'])}, \texttt{{{tex_plain(sc['lane'], code=True)}}}): "
          rf"{tex(sc['result'])}.}} {tex(sc['rule'])} {tex(sc['searched'])} {tex(sc['consequence'])}"
          if sc else "")

    opens = []
    for p, title in PARTS.items():
        sel = [n for n in nodes if part_of(n) == p and final[n["id"]]["status"] != "covered"]
        if not sel:
            continue
        opens += [rf"\paragraph{{{tex(title)}.}}", r"\begin{itemize}"]
        for n in sel:
            r = recs.get(n["id"], {})
            st = final[n["id"]]["status"]
            proved = (r" \emph{Proved:} " + tex(r.get("lean_summary"))) if st == "partial" else ""
            opens.append(rf"\item \texttt{{{tex_plain(n['id'], code=True)}}} ({st}). "
                         rf"\emph{{Gap:}} {tex(r.get('gap', 'no record'))}{proved}")
        opens.append(r"\end{itemize}")
    write("open.tex", "\n".join(opens) if opens else "None.")

    status_rows = []
    for n in nodes:
        r = recs.get(n["id"], {})
        st = final[n["id"]]["status"]
        decl = ", ".join(r.get("decls") or []) or "---"
        status_rows.append((part_of(n), rf"\texttt{{{tex_plain(n['id'], code=True)}}} & "
                            rf"{tex(n['kind'])} & {st} & {r.get('delta', '') if st != 'open' else ''} & "
                            rf"\texttt{{{tex_plain(decl, code=True)}}} \\"))
    chunks, cur, cur_part = [], [], None
    for part, row in status_rows:
        if cur and (len(cur) >= 42 or part != cur_part):
            chunks.append((cur_part, cur))
            cur = []
        cur_part = part
        cur.append(row)
    if cur:
        chunks.append((cur_part, cur))
    out = []
    for part, rows in chunks:
        out += [r"\begin{center}\small", r"\begin{tabular}{llllp{0.45\textwidth}}", r"\toprule",
                rf"\multicolumn{{5}}{{l}}{{\textbf{{{tex(PARTS[part])}}}}} \\",
                r"Node & Kind & Status & Delta & Lean declaration(s) \\", r"\midrule"]
        out += rows + [r"\bottomrule", r"\end{tabular}", r"\end{center}"]
    write("status.tex", "\n".join(out))

    b = load_build()
    if b is not None:
        write("build.tex", "\n".join([
            rf"\newcommand{{\NBuildExit}}{{{b['exit_code']}}}",
            rf"\newcommand{{\NBuildCommit}}{{\texttt{{{tex_plain(b['commit'][:12], code=True)}}}}}",
            rf"\newcommand{{\NBuildJobs}}{{{b.get('jobs', '?')}}}",
            rf"\newcommand{{\NBuildDate}}{{{tex_plain(b.get('date', '?'))}}}",
            rf"\newcommand{{\NBuildModules}}{{{b.get('compiled_marcus_modules', '?')}}}",
            rf"\newcommand{{\NBuildForbidden}}{{{len(b.get('forbidden_token_hits', []))}}}"]))
    else:
        write("build.tex", "\n".join([r"\newcommand{\NBuildExit}{(pending)}",
                                      r"\newcommand{\NBuildCommit}{(pending)}",
                                      r"\newcommand{\NBuildJobs}{(pending)}",
                                      r"\newcommand{\NBuildDate}{(pending)}",
                                      r"\newcommand{\NBuildModules}{(pending)}",
                                      r"\newcommand{\NBuildForbidden}{(pending)}"]))
    return m


def build_pdf():
    tect = os.environ.get("TECTONIC") or (str(TECTONIC_DEFAULT) if TECTONIC_DEFAULT.exists()
                                          else shutil.which("tectonic"))
    if not tect:
        sys.exit("tectonic not found (set TECTONIC); nothing is installed by this script")
    res = subprocess.run([tect, "--only-cached", "--keep-logs", "paper.tex"],
                         cwd=ROOT / "preprint", capture_output=True, text=True)
    sys.stdout.write(res.stdout[-3000:])
    sys.stderr.write(res.stderr[-3000:])
    return res.returncode


def main():
    nodes, recs, audit = load()
    final, problems = classify(nodes, recs, audit)
    try:
        m = gen(nodes, recs, final, audit)
        write("fingerprint.txt", fingerprint(recs, final, audit, load_build()))
    except UnmappedChar as e:
        sys.exit(f"unmapped character {e.args[0]!r} (U+{ord(e.args[0]):04X}); add it to MATH/TEXT")
    print(f"generated preprint/generated/*.tex: covered {m['Covered']} / {m['Total']}")
    if not build_is_current(load_build()):
        print("warning: audit/build.json is not a clean-slate build of the current Lean sources; "
              "run tools/clean_build.py on the final commit before the PDF is final", file=sys.stderr)
    if "--pdf" in sys.argv[1:]:
        return build_pdf()
    return 0


if __name__ == "__main__":
    sys.exit(main())
