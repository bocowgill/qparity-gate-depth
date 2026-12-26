# Novelty and provenance

## Claim to assess

The contribution is the joint optimum for **charged static early gates**
in ordinary Q-resolution on the original QParity matrix. For $n\ge2$,
early gate count at most $k$, and fan-in-two depth at most $h$, put
$m=\max(1,n-k,\lceil n/2^h\rceil)$. Every checked refutation has
$R^3\ge 2^m$ universal reductions, even with additional acyclic late
definitions. Balanced ordered XOR trees meet the same exponent scale
and use no extra late definitions. “Matching” refers to the order of
the exponent and to the polynomial-size threshold. The bounds allow
a factor of three in the exponent.

## Closest primary sources

| Source | What it establishes | Relation to this package |
|---|---|---|
| [Beyersdorff, Chew and Janota, STACS 2015, §2 Figure 2 and §4](https://doi.org/10.4230/LIPIcs.STACS.2015.76) | Ordinary Q-resolution rules, the late XOR-chain QParity formulas, and QParity hardness via strategy extraction and parity circuit lower bounds. | Source for the rules and unextended base matrix. |
| [Beyersdorff, Chew and Janota, ECCC TR16-005, §§5–6](https://eccc.weizmann.ac.il/report/2016/005/download/) | Theorem 3 gives linear extended Q-resolution proofs with early prefix XORs. Theorem 6 gives decision-list extraction for weak extended Q-resolution. Theorem 8 gives exponential QParity hardness with weak extensions. | The two endpoint regimes and the extraction method are prior work. Their proof-dependent extension rules differ from the charged, fixed static gate declarations here. The two endpoint theorems do not give the resource interpolation in $k,h$. |
| [Beyersdorff, Chew and Janota, 2019 journal paper](https://doi.org/10.1145/3352155) and [CslibFrontier XORBounds](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/QBF/QResolution/XORBounds.html) | The journal paper treats QBF resolution calculi and strategy extraction. The Cslib module documents a Lean proof of exponential hardness for unextended QParity in QU-Resolution via clause decision lists, and a separate result for QDotProduct. | Prior formalization of QParity hardness already exists. Cslib's documented statements have no early Boolean circuit budget. This package concerns joint depth and gate-count constraints and a helper-free upper bound. |
| [Paturi, Pudlák and Zane, FOCS 1997](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/PaturiPudlakZane_1997_focs.pdf) | Satisfiability coding from isolated variables and random variable orders. | Source for the coding mechanism. The local argument uses disjoint code sets within a first-match cell and witnesses for critical flips. |
| [Amano, 2011, Theorem 2](https://theoryofcomputing.org/articles/v007a004/v007a004.pdf) | Width controls average sensitivity of a single DNF or CNF. | Nearby sensitivity bound. The locality lemma here deals with an ordered covering list of tests with small failure witnesses. |
| [Lovett, Wu and Zhang](https://arxiv.org/abs/1909.10658) and [Rossman](https://doi.org/10.4230/LIPIcs.ITCS.2021.70) | Decision-list compression and shrinkage through random restrictions. | Nearby first-match list techniques. The gate-budget proof uses an adversarial restriction that leaves each processed gate dependent on at most one live input. |
| [Beyersdorff, Bonacina and Chew, 2016](https://jakobnordstrom.se/docs/publications/BBC16LowerBounds.pdf) | Strategy extraction and formula-specific lower bounds for QBF proof systems with stronger proof lines. | Candidate comparison for stronger calculi. The proof here counts actual ordinary universal reductions and uses the shape of their retained clauses. |

## Internal precedence

W005's interval-summary note already identified the same scale for
disjoint interval XOR summaries. The serial-prefix construction already
used shared guarded branches. The aim here is to prove the lower bound
for **arbitrary** early Boolean gates of the specified fan-in, including
nonlinear gates, overlapping supports and all intermediate outputs.
The upper formalization uses a direct bounded-width interval derivation
without auxiliary late variables or a weakening rule. The exact historical
documents and reused kernel files are pinned in `source-provenance.json`.

The lower result is separate from the earlier affine-dictionary results.
A representation distance over affine labels is absent from this theorem,
and the lower bound applies to nonlinear gates through locality and the
one-fixing-per-gate restriction.

## Search and scope

The literature search on 2026-12-26 combined QParity, extended Q-resolution,
decision-list extraction, early extension count, fan-in-two depth,
balanced XOR, local witnesses, average sensitivity, and satisfiability
coding. It examined primary theorem statements, the author-hosted ECCC
version and the Cslib module documentation. The reviewed sources do not
state this exact joint bound in the charged static circuit model. This is
a scoped assessment of the sources checked, with no priority assertion.

The technical boundary is ordinary Q-resolution with a single universal
variable and an explicit propositional matrix. The result measures
reductions and charged lines. The compact binary encoding, checker
running time, stronger calculi, and consequences for chess are outside
the comparator claim.
