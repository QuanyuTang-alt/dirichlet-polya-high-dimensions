# The Dirichlet Pólya inequality in sufficiently high dimension

**Authors** — Quanyu Tang and Zuoqin Wang

Codex formalized the authors’ original mathematical proof in Lean 4, continuing
an earlier Lean development by Doubao. The repository contains the statements,
proofs and verification tools. The authors’ manuscript is not distributed here.

[Theorems](Solution.lean) · [Definitions](HighDimPolya/Statement.lean) ·
[Proof guide](docs/Proof.md) · [Verification](#verification) ·
[Automated checks](https://github.com/QuanyuTang-alt/dirichlet-polya-high-dimensions/actions) ·
[Project metadata](formalization.yaml)

## Results

Let Ω be an open subset of ℝ<sup>d</sup> with volume 0 &lt; V = |Ω| &lt; ∞.
Write ω<sub>d</sub> for the volume of the Euclidean unit ball and H<sub>D</sub>
for the Dirichlet Laplacian on Ω. List its eigenvalues in nondecreasing order,
starting at j = 1 and repeating each according to its multiplicity.

The question is whether the Weyl term bounds the eigenvalue count at **every
positive energy**, including low energies. In sufficiently high dimension
we prove a quantitative gap controlled by the loss of free heat from Ω.
The result allows unbounded and disconnected sets with arbitrary boundary.

### Counting bound

For every 0 &lt; c &lt; 1 there is an integer d<sub>0</sub>(c) such that for every
d ≥ d<sub>0</sub>(c), every such Ω and every E &gt; 0,

<p align="center"><strong><i>N</i>(<i>E</i>) ≤ (1 − <i>c</i>α<sub><i>E</i></sub>) <i>W</i>(<i>E</i>).</strong></p>

The dimension threshold depends only on c. The [Lean proof of the counting
bound](Solution.lean#L22-L30) is `DirichletPolya.counting_bound`.

The **count** includes the full eigenspace at E. The **Weyl term** uses the volume of the unit ball.

<p align="center"><i>N</i>(<i>E</i>) = #{<i>j</i> ≥ 1 ∣ λ<sub><i>j</i></sub>(<i>H</i><sub>D</sub>) ≤ <i>E</i>}</p>

<p align="center"><i>W</i>(<i>E</i>) = <i>V</i> ω<sub><i>d</i></sub> E<sup><i>d</i>/2</sup> / (2π)<sup><i>d</i></sup></p>

For the **free heat loss**, set t = d/(8E). Let T<sub>t</sub> denote the heat
semigroup on the whole of ℝ<sup>d</sup>, and let 1<sub>Ω</sub> be the
indicator of Ω. The normalized heat loss is

<p align="center">α<sub><i>E</i></sub> = 1 − ⟨1<sub>Ω</sub>, <i>T</i><sub><i>t</i></sub> 1<sub>Ω</sub>⟩ / <i>V</i>.</p>

Equivalently, using the free Gaussian kernel,

<p align="center"><i>G</i><sub><i>t</i></sub>(<i>z</i>) = (4π<i>t</i>)<sup>−<i>d</i>/2</sup> exp(−‖<i>z</i>‖² / (4<i>t</i>)),</p>

<p align="center">α<sub><i>E</i></sub> = 1 − (1/<i>V</i>) ∫<sub>Ω</sub> ∫<sub>Ω</sub> <i>G</i><sub><i>t</i></sub>(<i>x</i> − <i>y</i>) d<i>y</i> d<i>x</i>.</p>

### Strict Pólya inequality

There is an integer d<sub>∗</sub> such that for every d ≥ d<sub>∗</sub>,
every such Ω and every integer j ≥ 1,

<p align="center"><strong>λ<sub><i>j</i></sub>(<i>H</i><sub>D</sub>) &gt; 4π² (<i>j</i> / (ω<sub><i>d</i></sub> <i>V</i>))<sup>2/<i>d</i></sup>.</strong></p>

Take c = 1/2 and let E<sub>j</sub> denote the right-hand side. Then
W(E<sub>j</sub>) = j. The heat loss at this energy is strictly positive,
so the counting bound gives N(E<sub>j</sub>) &lt; j. Since the count includes
equality, the j-th eigenvalue must be strictly greater than E<sub>j</sub>.

The [Lean proof of the corollary](Solution.lean#L34-L43) is
`DirichletPolya.strict_polya`. Both dimension thresholds are existential.
The proof does not supply numerical values.

## What the Lean statements mean

The [statement file](Challenge.lean) imports only Mathlib. It realizes
H¹₀(Ω) by taking the closure of the zero-extended smooth compactly supported
functions together with their first derivatives in a product of real L²
spaces. The eigenvalues are the min–max levels of the Dirichlet form.

- **Spectrum.** The proof constructs the [self-adjoint Dirichlet operator](HighDimPolya/Forms/Dirichlet.lean)
  with compact resolvent and [identifies](HighDimPolya/StatementBridge.lean)
  the levels and counts with its spectrum. Each [eigenvalue occurs as many times](HighDimPolya/Forms/Spectrum.lean#L454-L463)
  as the dimension of its eigenspace.
  [Complexification](HighDimPolya/Complexification.lean) gives the same levels
  and counted indices for complex-valued functions and complex dimensions.
- **Heat.** The [free heat semigroup](HighDimPolya/FreeHeat.lean) is a strongly
  continuous contraction semigroup whose right derivative at zero on Schwartz
  functions is the Euclidean Laplacian. The proof identifies the Gaussian
  integral with the [whole-space pairing](HighDimPolya/FreeHeat.lean#L296-L307) at t = d/(8E).
- **Attainment and finiteness.** In every positive dimension,
  [`DirichletPolya.spectral_data`](Solution.lean#L48-L60) proves that each
  min–max level for j ≥ 1 is attained and positive, the set of counted
  indices is finite for every real E, and 0 &lt; α<sub>E</sub> &lt; 1 for E &gt; 0.

## Verification

Install [elan](https://github.com/leanprover/elan) and run the following from
the repository root. [Lean](lean-toolchain) and [Mathlib](lake-manifest.json)
are pinned. The first command fetches compiled Mathlib dependencies.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

[Solution.lean](Solution.lean) and all of its proof dependencies have complete
proofs. [Challenge.lean](Challenge.lean) contains three intentional `sorry`
placeholders for [Comparator](comparator.json), one per compared statement.
It is built separately and is absent from the solution’s imports. The
[axiom audit](verification/Audit.lean) checks the transitive dependencies of
all project declarations imported from the proof library and solution.
It permits only `propext`, `Classical.choice` and `Quot.sound`.

For the sandboxed comparison, run `./scripts/verify-comparator.sh` on Linux with
bubblewrap available. The [Lean workflow](.github/workflows/lean.yml) builds the
proof, audits the axioms and runs the comparison. The
[preflight workflow](.github/workflows/palomar.yml) checks the metadata, license,
source layout, dependency pins and correspondence of the statements.

See the [verification guide](docs/Verification.md) for details and the files
used by [Palomar](https://submit.palomar-registry.org/). The private manuscript is identified in [formalization.yaml](formalization.yaml).
The source attribution cannot be checked from this repository alone. The review
status is self-assessed. No independent human review or claim of novelty is implied.

The code is licensed under [Apache 2.0](LICENSE). Citation details are in
[CITATION.cff](CITATION.cff).
