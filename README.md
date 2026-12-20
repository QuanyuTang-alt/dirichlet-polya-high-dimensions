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

Let $\Omega \subset \mathbb R^d$ be open, with $0 < V = |\Omega| < \infty$.
Write $\omega_d$ for the volume of the Euclidean unit ball and $H_D$ for the
Dirichlet Laplacian on $\Omega$. List the eigenvalues in nondecreasing order,
starting at $j=1$ and repeating each according to its multiplicity. Put

$$
N(E)=\#\{j\ge 1 : \lambda_j(H_D)\le E\},\qquad
W(E)=\frac{V\omega_d E^{d/2}}{(2\pi)^d}.
$$

At time $t=d/(8E)$, the normalized loss of **free** heat content is

$$
\alpha_E=1-\frac{1}{V}\int_\Omega\int_\Omega
  (4\pi t)^{-d/2}\exp\!\left(-\frac{\lVert x-y\rVert^2}{4t}\right)\,dy\,dx.
$$

### Main theorem · `DirichletPolya.counting_bound`

For every $0<c<1$ there exists an integer $d_0(c)$ such that for every
$d\ge d_0(c)$, every such $\Omega$ and every $E>0$,

$$
N(E)\le (1-c\alpha_E)W(E).
$$

The count includes the entire eigenspace at $E$. The same dimension threshold
works for all domains and all positive energies.

### Strict Pólya inequality · `DirichletPolya.strict_polya`

There exists an integer $d_{\ast}$ such that for all $d\ge d_{\ast}$, every such
$\Omega$ and every $j\ge 1$,

$$
\lambda_j(H_D)>4\pi^2\left(\frac{j}{\omega_d V}\right)^{2/d}.
$$

Indeed, take $c=1/2$ and let $E_j$ denote the right-hand side. Then
$W(E_j)=j$ and $\alpha_{E_j}>0$, so the main theorem gives $N(E_j)<j$.
The inclusive count is what makes the resulting inequality strict.

Neither result assumes boundedness, connectedness or regularity of the
boundary. The proof establishes existence of the thresholds and gives no
numerical value for them.

## What the Lean statements mean

The short [statement file](Challenge.lean) uses only Mathlib. It defines
$H^1_0(\Omega)$ by closing the graph of smooth compactly supported functions
and their first derivatives in a product of real $L^2$ spaces. The eigenvalues
are the min–max levels of this form. The proof constructs the
[self-adjoint Dirichlet operator](HighDimPolya/Forms/Dirichlet.lean) with
compact resolvent, then [identifies](HighDimPolya/StatementBridge.lean) these
levels and counts with the operator spectrum, including multiplicities.
The [complexification proof](HighDimPolya/Complexification.lean) also shows
that complex-valued trial functions and complex dimensions give exactly the
same levels and counted indices.

The [heat semigroup proof](HighDimPolya/FreeHeat.lean) identifies the
Gaussian integral with $\langle 1_\Omega,e^{t\Delta_{\mathbb R^d}}1_\Omega\rangle$
at exactly $t=d/(8E)$. It constructs a strongly continuous contraction
semigroup on the whole space and shows that its right derivative at zero
on Schwartz functions is the Euclidean Laplacian.

The supporting theorem `DirichletPolya.spectral_data` proves in **every positive
dimension** that the prescribed min–max levels are attained and positive, that
each count is finite, and that $0<\alpha_E<1$ for $E>0$.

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
used by [Palomar](https://submit.palomar-registry.org/). The review status in
[formalization.yaml](formalization.yaml) is self-assessed.

The code is licensed under [Apache 2.0](LICENSE). Citation details are in
[CITATION.cff](CITATION.cff).
