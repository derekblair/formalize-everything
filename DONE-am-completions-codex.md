# Atiyah–Macdonald · Completions · FE #202

[Issue #202](https://github.com/derekblair/formalize-everything/issues/202) ·
[Draft PR #203](https://github.com/derekblair/formalize-everything/pull/203) ·
dominic · `am-completions-codex`

Verified head before this report-only commit is
`593d0ec95aea4c056a4061bbf5f7efdfc056038c`.

Printed Chapter 10, S1 pp. 100–115 (PDF 109–124), matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.
The new namespace is `AtiyahMacdonald.Completions`. Printed Chapter 11
remains in `Chapter10`. PROGRESS.md records each node and the homogeneous
representative conventions for graded modules. The source headings and
types matched the 27 ledger entries in order. All listed Lean names
were found in the audit.

| Group | Total | Stated | Proved | Queued |
|---|---:|---:|---:|---:|
| Propositions | 11 | 11 | 11 | 0 |
| Corollaries | 9 | 9 | 9 | 0 |
| Lemmas | 4 | 4 | 4 | 0 |
| Theorems | 3 | 3 | 3 | 0 |
| Numbered results | 27 | 27 | 27 | 0 |
| Exercises | 12 | 5 | 5 | 7 |

Exercises 10.3, 10.4, 10.6, 10.7 and 10.12 are proved. QUEUE.md records
the remaining work for 10.1, 10.2, 10.5 and 10.8–10.11. No numbered
result required a correction. Crossed review remains with the coordinator.

## Verification

From `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` passed all 6,406 jobs using Lean 4.36.0-rc2 and the existing
pinned dependency cache. The Lean source scan found no admissions or
axiom declarations.

Individual `#print axioms` outputs matched **949 of 949 declarations**,
including 253 private names. Chapter01 through Chapter10 contributed
88, 98, 72, 53, 84, 37, 51, 23, 68 and 235 respectively. Completions
contributed 140. The full dependency set was `propext`,
`Classical.choice` and `Quot.sound`.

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
