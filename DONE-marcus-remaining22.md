# DONE — marcus-remaining22

Lane: `marcus-remaining22` (formalize-everything FE #154), book: Daniel A. Marcus,
*Number Fields* (2nd ed., Springer Universitext, 2018). Toolchain: pinned
`leanprover/lean4:v4.36.0-rc2`; TauCeti `23caf7311c77a86c3a20d58a0b596b6da705bd94`,
Mathlib lock `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`. The pins were not changed.

## Verdict

**Not all 253 nodes are proved. Coverage is 246 / 253** (main text 190 / 191; flagged
exercises 56 / 62), with five partial and two open nodes. The seven remaining nodes are
`X6`, `X50`, `X55`, `X59`, `X60`, `X61`, and `D.D1`. No statement was weakened to obtain
a coverage label.

The lane began at 244/253 and closed two canonical nodes:

* `T47`: authorized printed-preview evidence shows that printed Theorem 47 is quadratic
  only; the dossier's extra general abelian product is a transcription error. The real
  and imaginary quadratic class-number formulas cover the printed theorem.
* `C8.F1`: `Marcus.C8.F1.capitulation` proves that every ideal of `𝓞 K` becomes
  principal in `H(K)`. The relative-ray-class-field backport lives in the Marcus
  namespace and does not change the dependency pins.

Additional progress inside partial `X6`: `Marcus.Aux.ch1.eleven_pid` backports the
current Mathlib `p = 11` argument, and `Marcus.Aux.ch1.thirteen_pid` proves the `p = 13`
case from the Minkowski floor 306 and explicit principal generators above
`3, 13, 53, 79, 131, 157`. `X6.b` now covers `p = 2, 3, 5, 7, 11, 13`; `X6` remains
partial because the `17` and `19` cases are not proved.

## Verification

Verified Lean source commit: **`98a6cc2a69bc0098ce7622683eafa71c119756be`**.
Generated reports, this handoff, and the PDF blocker record are committed on top of that
source commit.

* Clean-slate build: **exit 0**, commit `98a6cc2`; **21,933 jobs**, **77 Marcus source
  modules**, zero build errors and zero forbidden-token hits. The command was
  `python3 -I tools/clean_build.py --workdir /tmp/marcus-clean --logs
  /tmp/marcus-cleanlogs --seed-from . --batch 4`. Per-step results are in
  `books/marcus-number-fields/audit/build.json`; logs are in `/tmp/marcus-cleanlogs`.
* Ordinary `scripts/lake.sh build Marcus`: exit 0.
* Audit: **76 modules, 491 node declarations, 0 problems, 0 forbidden-token hits**.
  Every declaration's collected axioms are contained in
  `{propext, Classical.choice, Quot.sound}`. Explicit checks of
  `Marcus.Aux.ch1.thirteen_pid` and `Marcus.X6.b` each print exactly those three axioms.
* Fidelity check: 253 records, zero errors. Reports: 246 covered, five partial, two open.
* PR #159 was merged by the owner at `0a23582` before the latest work. Continuation PR:
  **#161**, draft, at https://github.com/derekblair/formalize-everything/pull/161. It was
  not merged by this lane.

## PDF status: blocked, not regenerated

`python3 -I tools/paper.py --pdf` updated `preprint/generated/*.tex` and then failed with
`tectonic not found (set TECTONIC); nothing is installed by this script`. No Tectonic or
other TeX engine was found on this machine, and machine policy requires explicit owner
permission before installing one. Thus no new PDF is claimed.

The existing, **stale** `preprint/paper.pdf` has 37 pages and SHA-256
`86061a5d44b779d8dd5b5cf09a24fc0a2e26bd4e9d71e1b68030d8fc13ed67f3`.
It does not reflect the current records. This is not a new build hash.

## Printed-source audit

The authorized Springer/Google Books facsimile states that pages are displayed by
permission of Springer. The unofficial university-hosted PDF was not used. Five of the
eleven dossier transcription flags were resolved: `T25`, `T26.C`, `T29`, `T33`, `T36`.
The printed evidence also established the `T47` correction above.

Six flags remain unresolved and retain their counterexamples and formalized readings:
`X32`, `X38`, `C6.L3`, `X43`, `T45`, `X47`. The full pages needed to settle them were not
available in the authorized preview. Appendix D's direct page-image request returned
Google Books' `Image not available` placeholder. Details are in
`books/marcus-number-fields/audit/source-check.json`.

## Remaining nodes

* **`X6` (partial).** Non-UFD at 23 and PID/UFD proofs through 13 are present. The `17`
  and `19` cases are absent at the pin and current Mathlib; their much larger Minkowski
  bounds require substantially more split-prime certificates or a different argument.
* **`X50` (partial).** The unit index `Q = 1` and regulator ratio are proved. Missing:
  `h⁺ | h`, the relative class-number formula, and the cyclotomic-unit index
  `[U(K⁺) : C_p] = h⁺`, including the relevant norm surjectivity, generalized Bernoulli
  product assembly, and cyclotomic-unit regulator determinant/full-rank argument.
* **`X55` (partial).** Artin-map surjectivity and the kernel index are proved. Missing:
  the ideal norm-index equality, equivalently the kernel description with ray principal
  ideals and relative ideal norms. The pin has the idelic kernel theorem, but not the
  required relative fractional-ideal norm/modulus/valuation bridge.
* **`X59` (open).** Missing the explicit cubic/ring-class-field constructions behind the
  criteria for `p = x² + 27y²` and `p = x² + 31y²`, and their connection to `X58`.
* **`X60` (partial).** Genus theory proves the statement for powers of two. General `n`
  requires an ideal class of exact order `n` (Nagell/Ankeny–Chowla), control of the
  squarefree part of the explicit family, and infinitely many distinct fields; those
  ingredients are not available at the pin.
* **`X61` (partial).** Cyclotomic ray class fields and conductors over `ℚ` are proved.
  The explicit non-Galois/dihedral examples and conductor calculations represented by
  the dossier remain unformalized; the general class-field API does not supply those
  worked examples.
* **`D.D1` (open).** The dossier supplies only the title of the printed prime table, not
  its entries. The authorized preview did not expose them, so no faithful Lean table can
  be stated; no entries were invented.

The authoritative node-by-node gaps are also recorded in `fidelity/*.json`, `QUEUE.md`,
`FIDELITY.md`, and `PROGRESS.md`.
