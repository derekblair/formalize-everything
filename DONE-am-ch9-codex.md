# Atiyah–Macdonald Chapter 9 verification

[FE #198](https://github.com/derekblair/formalize-everything/issues/198) · [Draft PR #199](https://github.com/derekblair/formalize-everything/pull/199) · dominic · `am-ch9-codex`

Verified head before this report-only commit is
`12854c3d18b6fab5fef884d4c8442c764f95f8c9`.
S1, printed pp. 93–99 (PDF 102–108), matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Total | Stated in Lean including corrections | Proved under source conventions | Correction and obstruction proved | Queued |
|---|---:|---:|---:|---:|---:|
| Propositions | 4 | 4 | 3 | 1 | 0 |
| Theorems | 3 | 3 | 3 | 0 | 0 |
| Corollaries | 2 | 2 | 2 | 0 | 0 |
| Lemmas | 0 | 0 | 0 | 0 | 0 |
| Numbered results | 9 | 9 | 8 | 1 | 0 |
| Exercises | 9 | 8 | 7 | 1 | 1 |

Proposition 9.7 fails for fields. The nonfield equivalence and field
counterexample are proved. Theorem 9.8 uses the prime criterion on
p. 93. Requiring numerical dimension one would also exclude fields,
so both readings are treated in PROGRESS.md. Exercise 1 needs zero
excluded from the denominator set. QUEUE.md records this obstruction
and the work remaining for Exercise 6, the finite torsion module
classification including uniqueness.

## Verification

In `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` succeeded (5666 jobs, Lean 4.36.0-rc2 with the pinned
cache). The Lean source scan found no placeholders, admissions or
axiom declarations. Individual `#print axioms` results matched all
574 package declarations, including 159 private names. Counts for
Chapters 1–9 were 88, 98, 72, 53, 84, 37, 51, 23 and 68. Dependencies
were exactly `propext`, `Classical.choice` and `Quot.sound`.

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
