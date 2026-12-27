# The Dirichlet Pólya inequality in sufficiently high dimensions

**Paper authors — Xiang He, Quanyu Tang and Zuoqin Wang**

Codex formalized [Theorem 1.1](Solution.lean#L71-L82) of the authors’ manuscript
in Lean 4. The proof uses the explicit exponent $`\gamma=1/1024`$ obtained
from the authors’ earlier informal argument. The manuscript remains private.

[Theorems](Solution.lean) · [Definitions](HighDimPolya/Statement.lean) ·
[Uniform rate](docs/Quantitative.md) · [Proof guide](docs/Proof.md) · [Verification](#verification) ·
[Automated checks](https://github.com/QuanyuTang-alt/dirichlet-polya-high-dimensions/actions) ·
[Project metadata](formalization.yaml)

## Results

Let $`\Omega\subset\mathbb{R}^d`$ be an open set of volume $`0\lt V=|\Omega|\lt\infty`$.
Write $`\omega_d=|B(0,1)|`$ for the volume of the unit ball. The set may be
unbounded or disconnected, and its boundary may be irregular.

Let $`H_D`$ be the Dirichlet Laplacian associated with the quadratic form
$`\int_\Omega |\nabla u|^2`$ on $`H^1_0(\Omega)`$. We list its eigenvalues
**with multiplicity**, starting at index one.

```math
0 \lt \lambda_1(H_D) \le \lambda_2(H_D) \le \cdots
```

### Counting function and heat loss

At energy $`E\gt 0`$, the count **includes** all eigenvalues equal to $`E`$.

```math
N(E)=\#\{j\ge 1 : \lambda_j(H_D)\le E\}.
```

The Weyl term is

```math
W(E)=\frac{V\omega_d}{(2\pi)^d}\,E^{d/2}.
```

Let $`\chi=\mathbf{1}_\Omega`$ and $`t=d/(8E)`$. The fraction of heat lost
from the set under the **whole-space** heat flow is

```math
\alpha_E=1-\frac{\langle\chi,e^{t\Delta}\chi\rangle_{L^2(\mathbb{R}^d)}}{V}.
```

### Theorem 1.1 · Main counting inequality

There exist absolute constants $`C,\gamma\gt 0`$ and an integer $`d_0`$
such that for every $`d\ge d_0`$, every open set as above and every
$`E\gt 0`$,

```math
N(E)\le W(E)-\left(1-Cd^{-\gamma}\right)\alpha_E W(E).
```

The constants and threshold are independent of the dimension, set and
energy. The [Lean statement](Solution.lean#L73-L77) quantifies over both
positive constants, as in equation (1.1) of the manuscript.

### Explicit exponent

The [quantitative proof](docs/Quantitative.md) gives the stronger estimate

```math
W(E)-N(E)\ge \left(1-Cd^{-1/1024}\right)\alpha_E W(E).
```

Taking $`\gamma=1/1024`$ and rearranging yields Theorem 1.1.
The proof of this explicit rate and the two results below remain available
under their earlier names.

### Earlier fixed-coefficient theorem

For every $`0\lt c\lt 1`$ there is an integer $`d_0(c)`$ such that for every
$`d\ge d_0(c)`$, every such open set and every $`E\gt 0`$,

```math
N(E)\le (1-c\alpha_E)\,W(E).
```

The threshold depends only on $`c`$. The bound holds at every positive
energy, including the first eigenvalue. The heat loss satisfies
$`0\lt\alpha_E\lt 1`$, so the count is strictly below the Weyl term.

### Strict Dirichlet Pólya inequality

There is an integer $`d_{\ast}`$ such that for every $`d\ge d_{\ast}`$,
every such open set and every integer $`j\ge 1`$,

```math
\lambda_j(H_D) \gt 4\pi^2 \left(\frac{j}{\omega_d V}\right)^{2/d}.
```

The Lean proof uses the earlier fixed-coefficient theorem.
Take $`c=1/2`$ in the counting bound and let $`E_j`$ be the right-hand side above.
Then $`W(E_j)=j`$ and $`\alpha_{E_j}\gt 0`$, so $`N(E_j)\lt j`$. Since the count
includes equality, $`\lambda_j(H_D)\gt E_j`$ even at a repeated eigenvalue.
One threshold works for every set and every index.

## What is checked

| Result | Declaration in `Solution.lean` | Proof |
| --- | --- | --- |
| Theorem 1.1, equation (1.1) | [`DirichletPolya.main_theorem`](Solution.lean#L71-L82) | [Choice of exponent and rearrangement](Solution.lean#L78-L82) |
| Explicit rate | [`DirichletPolya.quantitative_counting_bound`](Solution.lean#L64-L69) | [Uniform rate](HighDimPolya/Quantitative/Deficit.lean) |
| Fixed coefficient | [`DirichletPolya.counting_bound`](Solution.lean#L22-L30) | [Fixed coefficient and scaling](HighDimPolya/HighDimension.lean) |
| Strict eigenvalue bound | [`DirichletPolya.strict_polya`](Solution.lean#L34-L43) | [Strict inequality at the Weyl energy](HighDimPolya/HighDimension.lean) |
| Spectral and heat conventions | [`DirichletPolya.spectral_data`](Solution.lean#L48-L60) | [Attainment and finite counts](HighDimPolya/StatementBridge.lean) |

The [Challenge](Challenge.lean) imports only Mathlib. It realizes
$`H^1_0(\Omega)`$ as the closure of zero-extended smooth compactly supported
functions together with their first derivatives in a product of real
$`L^2`$ spaces. The [operator construction](HighDimPolya/Forms/Dirichlet.lean)
gives a self-adjoint Dirichlet Laplacian with compact resolvent. The
[min–max levels](HighDimPolya/StatementBridge.lean) are attained and positive.
Each eigenvalue occurs as many times as the
[dimension of its eigenspace](HighDimPolya/Forms/Spectrum.lean#L454-L463).
[Complexification](HighDimPolya/Complexification.lean) gives the same levels
and counted indices using complex-valued functions and complex dimensions.

The Challenge computes the heat loss with the free Gaussian kernel

```math
G_t(z)=\frac{1}{(4\pi t)^{d/2}}\exp\!\left(-\frac{|z|^2}{4t}\right).
```

The [heat pairing identity](HighDimPolya/FreeHeat.lean#L296-L307) shows
that the loss in the counting bound has the equivalent integral formula

```math
\alpha_E=1-\frac{1}{V}\int_\Omega\int_\Omega G_t(x-y)\,dy\,dx.
```

In every positive dimension, `spectral_data` proves finiteness of the
count for every real $`E`$ and both strict bounds on the heat loss for
$`E\gt 0`$. The exponents $`d/2`$ and $`2/d`$ use real division, including in
odd dimensions.

## Mathematical context

The [classical Pólya problem](https://doi.org/10.1112/plms/s3-11.1.419)
asks whether the leading term of Weyl’s law bounds the spectrum at every
index. For example, the Dirichlet inequality is known for
[Euclidean balls](https://doi.org/10.1007/s00222-023-01198-1).
Here the dimension must be sufficiently large, but the shape is arbitrary.
The dimension threshold is existential.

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
proofs. [Challenge.lean](Challenge.lean) contains five intentional `sorry`
placeholders for [Comparator](comparator.json), one per compared statement.
It is built separately and is absent from the solution’s imports. The
[axiom audit](verification/Audit.lean) checks the transitive dependencies of
all project declarations imported from the proof library and solution.
It permits only `propext`, `Classical.choice` and `Quot.sound`.
A [second statement of Theorem 1.1](verification/Audit.lean#L53-L75) checks
the same inequality with the volumes, count and free heat pairing expanded.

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
