# Atiyah–Macdonald Chapter 8 verification

[FE #196](https://github.com/derekblair/formalize-everything/issues/196) · [Draft PR #197](https://github.com/derekblair/formalize-everything/pull/197) · dominic · `am-ch8-codex`

Verified head before this report-only commit is
`b2dc998e0ad0ce4aa85a3c15afcdc30bb3591bfc`.
S1, printed pp. 89–92 (PDF 98–101), matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Total | Stated | Proved | Queued |
|---|---:|---:|---:|---:|
| Propositions | 5 | 5 | 5 | 0 |
| Corollaries | 1 | 1 | 1 | 0 |
| Theorems | 2 | 2 | 2 | 0 |
| Lemmas | 0 | 0 | 0 | 0 |
| Numbered results | 8 | 8 | 8 | 0 |
| Exercises | 6 | 4 | 4 | 2 |

PROGRESS.md explains Theorem 8.5. Numerical equality holds under
p. 90's nonzero convention. The prime formulation holds for every
ring. A separate proof shows why the zero ring obstructs unrestricted
numerical equality in Mathlib. Theorem 8.7 includes factor uniqueness.
QUEUE.md records Exercises 5 and 6 and their remaining steps.

## Verification

In `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` succeeded (5572 jobs, Lean 4.36.0-rc2 with the pinned
cache). The source scan found no placeholder proofs, admissions or
axiom declarations. The following audit matched individual
`#print axioms` results for 506 declarations, including 121 private
names. Counts for Chapters 1–8 were 88, 98, 72, 53, 84, 37, 51 and 23.
Dependencies were exactly `propext`, `Classical.choice` and `Quot.sound`.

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
