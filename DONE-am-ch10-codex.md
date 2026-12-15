# Atiyah–Macdonald · Dimension Theory · FE #200

[Issue #200](https://github.com/derekblair/formalize-everything/issues/200) ·
[Draft PR #201](https://github.com/derekblair/formalize-everything/pull/201) ·
dominic · `am-ch10-codex`

Verified head before this report-only commit is
`1f64aa64e8abc028a092087c638d817a0d480ad5`.

The brief calls Dimension Theory Chapter 10. The supplied S1 places
Dimension Theory in Chapter 11, printed pp. 116–126, PDF 125–135.
This PR follows the named subject, retaining the requested Chapter10
module path and the printed 11.x identifiers. Printed Chapter 10
(Completions) remains separate. S1 matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Total | Stated including corrections | Proved under source conventions | Correction and obstruction proved | Queued |
|---|---:|---:|---:|---:|---:|
| Theorems | 4 | 4 | 4 | 0 | 0 |
| Propositions | 9 | 9 | 7 | 2 | 0 |
| Corollaries | 12 | 12 | 12 | 0 | 0 |
| Lemmas | 2 | 2 | 2 | 0 | 0 |
| Numbered results | 27 | 27 | 25 | 2 | 0 |
| Exercises | 7 | 3 | 3 | 0 | 4 |

The zero additive invariant obstructs 11.3. The zero module obstructs
11.8. PROGRESS.md explains the corrected statements and the componentwise
representations of graded objects. QUEUE.md records the open exercises
11.1, 11.2, 11.4 and 11.5. Crossed review remains with the coordinator.

## Verification

From `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` passed (6,388 jobs, Lean 4.36.0-rc2, pinned dependencies
from the existing cache). The package Lean source scan found no
admissions, placeholders or axiom declarations.

Individual `#print axioms` outputs matched **809 of 809 declarations**
including 220 private names. Chapter01 through Chapter10 counts were
88, 98, 72, 53, 84, 37, 51, 23, 68 and 235. The complete set of
dependencies was `propext`, `Classical.choice` and `Quot.sound`.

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
