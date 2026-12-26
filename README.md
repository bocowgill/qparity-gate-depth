# A joint gate-count and depth threshold for QParity refutations

**Bo Cowgill**

QParity has one universal bit whose winning response is the parity of
the input. This project asks how much early computation is needed to
make an ordinary Q-resolution refutation short. The proof starts with
a checked refutation, extracts one first-match rule per universal
reduction, and uses the sensitivity of parity to count the necessary
rules.

For $n\ge2$, let $k$ be the early gate budget and $h$ the maximum
fan-in-two depth. Put $m=\max(1,n-k,\lceil n/2^h\rceil)$.
Lean verifies three results.

| Declaration | Statement |
|---|---|
| [encoded_lower](QParity/Encoding.lean) | Every checked refutation has $R^3\ge2^m$, where $R$ counts universal reductions. Early gates may be arbitrary binary Boolean gates. |
| [encoded_charged_lower](QParity/Charging.lean) | The charged line count $L$ satisfies $L\ge4n-2$ and $L^3\ge2^m$. The entire matrix is charged even if some clauses are unused. |
| [balanced_upper](QParity/ThresholdUpper.lean) | A balanced early XOR forest uses $n-m$ gates and no extra late definitions. Its checked refutation uses at most $2^m$ reductions and at most $36n+5\cdot2^m$ charged lines. |

The bounds determine when polynomial charged proof size is achievable.
The gate shortfall $n-k$ must be $O(\log n)$, and $2^h$ must be
$\Omega(n/\log n)$. In particular, bounded fan-in-two depth forces
exponentially many reductions even if the number of early gates is
unrestricted. The quantifiers, charge, and proof of this consequence
are in the [research note](research-note.md).

Bo Cowgill reviewed the result and is its responsible author and maintainer.
Codex was used to formalize the result in Lean.

## Verification

```sh
lake --wfail build
bash scripts/check-fixtures.sh
lake env lean scripts/Audit.lean
lake comparator --config comparator.json
```

The [Challenge](Challenge.lean) contains the definitions and statements
needed to compile it independently. The [Solution](Solution.lean) imports the development proving
them. The proof files are independent of the generated finite fixtures.
See the [verification report](verification/REPORT.md) for the local
comparison method and the [source audit](novelty-audit.md) for prior work
on QParity hardness and extension placement.
