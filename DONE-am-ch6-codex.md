# Atiyah–Macdonald Chapter 6 verification

[FE #192](https://github.com/derekblair/formalize-everything/issues/192) · [Draft PR #193](https://github.com/derekblair/formalize-everything/pull/193) · dominic · `am-ch6-codex`

Verified head before this report-only commit is
`08f45d54815500e3efc5c0d8eb4f2b9a78f541a8`. Source S1, pp. 74–79
(PDF 83–88), matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Stated | Proved | Queued |
|---|---:|---:|---:|
| Propositions | 9 | 9 | 0 |
| Corollaries | 2 | 2 | 0 |
| Theorems | 0 | 0 | 0 |
| All numbered results | 11 | 11 | 0 |
| End exercises | 12 | 12 | 0 |

PROGRESS.md records every node. QUEUE.md includes the counterexamples
answering the follow-up questions in Exercises 4, 8 and 12.

## Verification

In `books/atiyah-macdonald-introduction-to-commutative-algebra` the command
`lake build` exited 0 (5314 jobs, Lean 4.36.0-rc2, existing pinned cache).
The package Lean sources contain no placeholders, admissions or axiom declarations.

The following audit matched a separate `#print axioms` report to each of
432 declarations, including 112 private names. Counts for Chapters 1–6
were 88, 98, 72, 53, 84 and 37. The dependency union was exactly
`propext`, `Classical.choice` and `Quot.sound`.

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
