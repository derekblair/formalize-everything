# Atiyah–Macdonald Chapter 5 verification

[FE #190](https://github.com/derekblair/formalize-everything/issues/190) · [Draft PR #191](https://github.com/derekblair/formalize-everything/pull/191) · dominic · `am-ch5-codex`

Verified head before this report-only commit is `593e4d130023cfe592033dcb8361e14eb9c01153`.
Source S1, printed pp. 59–73, matched SHA-256
`eb93f14a0c77bc549db18f448b6e9ab856022532f16270e1b88a7bd0d2f1c943`.

| Group | Stated | Proved | Refuted | Queued |
|---|---:|---:|---:|---:|
| Propositions | 9 | 9 | 0 | 0 |
| Corollaries | 8 | 8 | 0 | 0 |
| Theorems | 4 | 4 | 0 | 0 |
| Lemmas | 3 | 3 | 0 | 0 |
| All numbered results | 24 | 24 | 0 | 0 |
| End exercises | 26 | 25 | 1 | 9 |

PROGRESS.md maps every numbered result to its proof. QUEUE.md covers
all 35 exercises. The sum inequality in 30 uses a nonzero sum, the
domain of the printed value map. Exercise 31 excludes zero from the
proposed ring. Lean verifies the obstruction and a separate corrected
theorem including zero. The correction adds no extra exercise count.

## Verification

In `books/atiyah-macdonald-introduction-to-commutative-algebra`,
`lake build` exited 0 with 5246 jobs under Lean 4.36.0-rc2 using the
existing pinned dependency cache. The Lean source scan found no
placeholders, admissions or additional axioms.

The audit used the defining module to include private generated helpers.
All 395 names matched individual reports, including 101 private names.
Counts by chapter were 88, 98, 72, 53 and 84. The dependency union
was exactly `propext`, `Classical.choice` and `Quot.sound`.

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
