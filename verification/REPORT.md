# Local verification

The three compared statements and their definitions are in
[Challenge.lean](../Challenge.lean). The Challenge can be compiled with only
the pinned external libraries. [Problem.lean](../QParity/Problem.lean)
supplies the corresponding definitions to the development, and
[Solution.lean](../Solution.lean) imports the formal proofs. The Challenge has one deliberate placeholder per
compared declaration. The solution has no unresolved proofs.

## Results

- The warning-free default Lake build uses Lean 4.35.0 and mathlib commit
  `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Build output](build.txt)
- The two-input fixture checks the CNF on every assignment and the
  extracted answer on every input. Ten additional generated certificates
  pass the same Lean checker, covering no early gates, one block, and
  intermediate budgets where depth or gate count binds. [Fixture output](fixtures.txt)
- The negative controls reject a late retained literal in universal
  reduction, a forward proof reference and an incomplete trace. The
  answers to overlapping tests verify first-match order. A constructor
  check equates the explicit two-input fixture with the generic encoding.
  [Control source](../scripts/NegativeControls.lean)
- The axiom audit covers extraction, the counting and gate restrictions,
  the encoding, interval and guard compilers, and all three compared
  statements. All compared proofs use only `propext`, `Classical.choice`
  and `Quot.sound`. [Axiom output](axioms.txt)
- The trusted-local export comparison checked exact statement
  agreement and replayed the solution with Lean, con-ron and nanoda.
  [Comparator output](comparator.txt)
- The metadata passed the upstream v0.4 JSON schema, Palomar's published
  arXiv taxonomy, the original-result source rules, and the check
  against the declarations and their recorded axioms.
  [Metadata output](metadata-schema.txt)

## Local and hosted scope

The sandboxed Comparator path requires Linux namespaces. The local
macOS check used trusted locally built exports and ran the comparison
in documented local-export mode. [Sandbox output](sandbox-attempt.txt)

Bo Cowgill confirmed his review of this standalone result. This report
records the local checks. The [hosted preflight for `75fa3ed`](https://github.com/bocowgill/qparity-gate-depth/actions/runs/51968753682)
failed during canonical Challenge compilation because it imported a
module from the development. This candidate includes the corresponding
definitions in the Challenge itself. Its hosted preflight is pending.
The separate binary-encoding
estimate from the W005 paper is outside this comparison.

## Handoff

The formal upper proof uses bounded-depth ordered trees, exact
ordinary-resolution interval bridges, and shared guard references.
The first obstruction in a uniform bridge was the alias at \(t_1=x_1\):
resolving on that shared name would also remove the intended left
guard. [BridgeUpper.lean](../QParity/BridgeUpper.lean) handles this by
using the right child clause directly. This is included in the
uniform proof and exercised by the finite witnesses.

For extensions keep the reduction count, charged lines, bytes, and
verification time distinct. The current results support prospective
PR10/PR11 without a direct root-theorem dependency. The historical
paper review and the standalone package's local assessment are
separate records. See [SUBMIT.md](../SUBMIT.md) for the publication
handoff.
