# Pricing early computation in QParity

## Model and main result

Fix \(n\ge2\). The base PCNF has prefix
\(\exists x\,\forall z\,\exists t\). Its late variables satisfy
\(t_2=x_1\oplus x_2\) and \(t_i=t_{i-1}\oplus x_i\) for \(3\le i\le n\).
Two final clauses require \(t_n\ne z\). Each base XOR contributes four
truth-table clauses, so the original matrix has \(4n-2\) clauses.

We put the outputs of an acyclic Boolean circuit beside the original
inputs, before \(z\). Every gate has a fresh output and at most two
operands. Constants and signed references are allowed. A truth-table
clause for each assignment to the distinct variable operands forces
the output. All intermediate outputs are available. Acyclic late
gates may use \(z\) and the preceding variables. The lower theorem
admits arbitrary deterministic binary late gates, including the XOR
helpers allowed in the W005 paper model.

An ordinary Q-resolution trace cites matrix clauses, resolves on
existential pivots, and removes the sole universal literal only when
the retained variables are earlier. The checker requires canonical
non-tautological clauses, backward references, and an empty last line.
Let \(R\) count universal reductions and let
\(L=|\mathrm{matrix}|+\#\{\text{inferences}\}\). The latter charges every
clause of every definition. Repeated references to the same axiom add
no inference. The witness starts with the entire matrix.

For gate budget \(k\) and depth budget \(h\), set
\[
m=\max(1,n-k,\lceil n/2^h\rceil).
\]
The Lean statements prove that each admissible checked refutation has
\(R^3\ge2^m\) and \(L\ge4n-2\), and exhibit one feasible early circuit
and checked refutation with
\[
R\le2^m,\qquad L\le36n+5\cdot2^m.
\]
The witness uses \(n-m\) early XOR gates and no extra late helpers.
The constants in the exponent can differ. The upper bound and lower
bound identify the same polynomial-size regime.

## Lower bound

### Exact first-match extraction

Fix an original input \(x\) and evaluate all early gates. Choosing the
wrong universal response, \(z\ne\mathrm{parity}(x)\), admits a complete
satisfying assignment. Evaluate the late prefix chain and then every
available late helper in order. This claim is proved for the actual
truth-table encoding and for every input.

Read a reduction of \(A\lor\ell(z)\) to \(A\) as a test that fires when
\(A\) is false and answers with the bit that falsifies \(\ell(z)\).
Each retained variable is early. The list contains exactly \(R\)
tests in trace order. At a satisfying completion for the wrong bit,
all lines preceding the first true test must be true. Axioms and
propositional resolutions preserve truth, and every earlier reduction
has a true retained clause. If the first test returned the wrong
bit, its parent would be false, a contradiction. If no test fired,
the same argument would make the final empty clause true. Thus the
list covers every input and returns exactly parity.

### Local failures and coding

Suppose each test failure can be certified by fixing at most \(w\)
original variables. For a directed edge \(x\to x^i\) on which the
first matching test index increases, the old test fails at \(x^i\).
Any failure witness must contain \(i\). Otherwise it would also certify
failure at \(x\).

Choose an order of coordinates. At \(x\), call \(i\) forced when the
test fires at \(x\), fails at \(x^i\), and \(i\) is last among the
coordinates of the chosen failure witness. A code string for \(x\)
may take arbitrary values at its forced coordinates and must agree
with \(x\) elsewhere. Two inputs with the same first matching test
have disjoint sets of code strings. At their first differing coordinate
neither input can be forced, since the other input would supply the
failure witness for that test. This contradicts sharing a code string.

For each order, the total number of pairs consisting of a first-match
index and code string is at most \(R2^n\). A coordinate in a witness of
size \(s\) is last in exactly a \(1/s\) fraction of orders, by swapping
coordinate names. Every parity edge contributes one increasing
direction. Averaging the forced coordinates gives at least \(n/(2w)\),
and Jensen's inequality applied to code-set cardinalities gives
\(2^n\le R^{2w}\). The formal theorem only needs that the first matching
index changes along each edge, as guaranteed by a target that flips.

### Apply the bound twice

A depth-\(h\) gate depends on at most \(2^h\) inputs. The support of a
gate is contained in the union of the two operand supports. The failure
of a conjunctive test has a witness given by the support of a true
literal in its retained clause. This gives \(2^n\le R^{2\cdot2^h}\).

Alternatively, process the gates in order and maintain a face of
the input cube on which all processed wires depend on at most one live
coordinate. A new gate can depend on at most two live coordinates
through its operands. If both are needed, fix one coordinate. The
previous invariant persists under restriction, and at least \(n-k\)
coordinates survive. Restricted parity still flips on every live edge.
The locality bound with \(w=1\) gives \(2^{n-k}\le R^2\).

Parity is nonconstant, so \(R\ge2\). If \(D=2^h\), then
\(D\lceil n/D\rceil\le n+D\), whence
\(2^{D\lceil n/D\rceil}\le R^{3D}\). Taking these inequalities together
gives \(2^m\le R^3\) using only natural-number arithmetic. The base
clauses and the fact \(L\ge R\) give the charged lower bound.

## Upper bound

Make \(m\) nonempty consecutive blocks of size at most \(2^h\). At each
split reserve enough input leaves for the remaining blocks. Build an
ordered binary XOR tree for each block with depth at most \(h\). The
forest uses exactly \(n-m\) gates. The Lean compiler gives every
internal node a fresh early variable and tracks depth after each append.

For a subtree on the interval from \(a+1\) to \(b\), with root \(U\), derive
the clauses of \(t_b=t_a\oplus U\). Interpret \(t_0\) as zero and \(t_1\)
as an input reference. For an internal node with children \(L,R\) and
split point \(c\), fix an input endpoint bit \(A\) and desired root bit
\(U_0\). For each bit \(L_0\), take \(R_0=L_0\oplus U_0\).
Resolve the child equations on \(t_c\) at value \(A\oplus L_0\).
The early gate equation \(U=L\oplus R\) supplies the clause with the
complementary \(R\)-literal. Resolving on \(R\) replaces the \(R\)-guard
with a \(U\)-guard. Resolving the two \(L_0\) cases on \(L\) gives the
target. At the first singleton the left root and \(t_1\) coincide.
Its identity needs no proof line, and the right-child clause already
has the desired left guard. Formal distinctness lemmas rule out
accidental identifications elsewhere. Four target cases and five
resolutions per case give at most 20 lines per internal node.

Given the block endpoint equations, branch on block-root bits.
Each node of the prefix tree stores a single clause expressing the
current late endpoint bit under its prefix guard. Each extended guard
requires one ordinary resolution on the previous endpoint. At a full
assignment, resolve with the corresponding final QParity clause,
then reduce \(z\). Resolve the resulting guards back up the binary
tree. This gives one universal reduction per full root assignment.
The formal cost recurrence for \(j\) remaining roots is
\(T(0)=2\), \(T(j+1)=2T(j)+3\). The first block equality or the first
two-root XOR supplies the initial guards. All parent references are
to existing lines.

All matrix clauses fit within \(4(n-m)+4n\) lines. The interval and
guard phases add at most \(20(n-m)+5\cdot2^m\) lines. Taking a prefix
ending at a derived empty clause never increases a proof count.
The stated constant 36 also accommodates the conservative final
accounting that bounds the inference count by the length of the
whole serialized trace.

## Consequence and boundaries

For separate minima over all allowed gates and proofs, the bounds give
\(\log_2 L_*=\Theta(\log n+m)\). The finite inequalities in Lean imply
the usual family statement by taking binary logarithms. Polynomial
charged-line size is equivalent to \(m=O(\log n)\). This is an optimum
over allowed circuits. A poorly chosen circuit can still give large
proofs within generous budgets.

The terms of comparison are the specified ordinary calculus and
charged matrix, even though parity itself has a small strategy circuit.
A compact binary representation needs separate accounting. The local
kernel's unary serializer is unrelated to the charged-line bound.
There is no direct dependency on the chess root theorem.
