# Atiyah–Macdonald Chapter 7 verification

[FE #194](https://github.com/derekblair/formalize-everything/issues/194) · [Draft PR #195](https://github.com/derekblair/formalize-everything/pull/195) · dominic · `am-ch7-codex`

Verified head before the report-only commit is
`a341d638b6eeaa2429e9a0d0fe759c7eaa65054b`. Source S1, pp. 80–88
(PDF 89–97), matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Total | Stated in Lean or refuted | Proved as printed | Refuted and corrected | Queued |
|---|---:|---:|---:|---:|---:|
| Propositions | 7 | 7 | 7 | 0 | 0 |
| Corollaries | 6 | 6 | 6 | 0 | 0 |
| Theorems | 2 | 2 | 2 | 0 | 0 |
| Lemmas | 2 | 2 | 1 | 1 | 0 |
| All numbered results | 17 | 17 | 16 | 1 | 0 |
| End exercises | 27 | 18 | 17 | 1 | 9 |

Lemma 7.12 and Exercise 3 fail for the unit ideal of ℤ under the
printed intersection criterion. Both counterexamples and both results
for proper ideals are proved. PROGRESS.md records the numbered results.
QUEUE.md gives reasons for deferring Exercises 4, 10, 15, 19–22, 26 and 27.
Artin–Rees and Krull intersection are outside the source chapter.

## Verification

In `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` exited 0 (5540 jobs, Lean 4.36.0-rc2, existing pinned cache).
A source scan found no placeholders, admissions or axiom declarations.
The package-wide audit below matched individual `#print axioms` results
for 483 declarations including 118 private names. Chapters 1–7 contributed
88, 98, 72, 53, 84, 37 and 51 respectively. The dependency union was
exactly `propext`, `Classical.choice` and `Quot.sound`.

```sh
cat > .lake/Audit.lean <<'LEAN'
import AtiyahMacdonald
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    if let some i := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[i.toNat]!
      if (`AtiyahMacdonald).isPrefixOf mod then
        IO.println s!"CHECK {mod} {name}"
        let id := mkIdentFrom (← getRef) name (canonical := true)
        elabCommand (← `(#print axioms $id:ident))
LEAN
lake env lean -j1 .lake/Audit.lean > .lake/audit.log
python3 - <<'PY'
import collections,re
from pathlib import Path
s=Path('.lake/audit.log').read_text()
names={n:m for m,n in re.findall(r'^CHECK (\S+) (\S+)$',s,re.M)}
rows=re.findall(r"^'([^\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.M)
assert names and len(names)==len(rows)==s.count('CHECK ') and names.keys()==dict(rows).keys()
assert not re.search('error:|sorryAx',s)
deps={a.strip() for _,xs in rows for a in xs.split(',') if a.strip()}
print(len(rows), sorted(deps))
assert deps <= {'Classical.choice','propext','Quot.sound'}
print(collections.Counter(m.split('.')[1][:9] for m in names.values()))
print('private',sum(n.startswith('_private.') for n in names))
PY
```

DONE
