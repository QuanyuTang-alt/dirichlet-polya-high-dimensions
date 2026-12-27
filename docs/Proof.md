# Reading the proof

The [public statements](../Solution.lean) use the definitions in
[Statement.lean](../HighDimPolya/Statement.lean). For Theorem 1.1, see the [proof of the uniform rate](Quantitative.md). This page
explains the common spectral foundations, the earlier fixed-coefficient
bound and the proof of the strict eigenvalue inequality in
[HighDimension.lean](../HighDimPolya/HighDimension.lean).

## 1. The operator and the statement

Take a positive integer $d$ and an open set $\Omega$ of finite positive
Lebesgue measure. A smooth real function with compact support in $\Omega$
gives a vector in the product of $d+1$ whole-space $L^2$ spaces. Slot zero
holds the function and the other slots hold the first partial derivatives.
Closure in this product imposes the Dirichlet condition, even when the boundary
does not have a trace theory. The squared norm is mass plus Dirichlet energy.

The following are proved in the library. In particular, they are not extra
hypotheses in the public statements.

| Question | Where to check |
| --- | --- |
| Which operator is used? | [Forms/Dirichlet](../HighDimPolya/Forms/Dirichlet.lean) proves `realDirichletOperator_graph_iff` and `realDirichletOperator_isSelfAdjoint` for the closed form. |
| Why does finite volume suffice? | In the same file, `formFourier_low_compact` uses the Fourier cutoff to a bounded ball. The gradient controls the high frequencies. This proves `domainEmbedding_isCompactOperator` and `dirichletResolvent_isCompactOperator`. |
| How are multiplicities handled? | [Forms/Spectrum](../HighDimPolya/Forms/Spectrum.lean) constructs an eigenbasis and the full low spectral space. [Forms/Order](../HighDimPolya/Forms/Order.lean) orders the modes, proves divergence of their energies and establishes `realDirichletCount_ge_iff`. |
| Is each min–max level achieved? | [StatementBridge](../HighDimPolya/StatementBridge.lean) proves `formDomain_eq`, `mem_trialLevels_iff` and `trialLevels_eq_Ici`. The admissible energies for the index $n+1$ form the closed ray starting at the energy of mode $n$. |
| Can the finite cardinality or infimum conventions make the result vacuous? | `counted_indices` identifies the counted indices with an initial segment of the natural numbers. [Solution](../Solution.lean) exposes finiteness, positivity and attainment together in `spectral_data`. |

For the two directions of the min–max identification, use the full space
of modes up to and including $E$ as a trial space, and project an arbitrary
admissible trial space onto it. This projection is injective because a
nonzero vector orthogonal to all these modes has energy strictly greater
than $E$ times its squared mass. See
[`finrank_le_realDirichletCount`](../HighDimPolya/Forms/Similarity.lean).

The field of scalars does not affect the result.
[Complexification](../HighDimPolya/Complexification.lean) starts from the graph
closure for complex-valued smooth functions. Taking real and imaginary parts
identifies that closure with pairs of real form vectors. The mass and the
energy are each the sum of the two real contributions. A real trial space of
dimension $j$ therefore gives a complex trial space of complex dimension $j$.
Conversely, project both parts of a complex trial vector onto the real low
modes. If both projections vanish, each nonzero part would have energy
strictly above $E$ times its mass. The trial inequality forces both parts
to vanish. This injection bounds twice the complex dimension by twice the
inclusive count. The result is `complexTrialLevels_eq`, equality of the entire
sets of admissible energies for every index.

The heat evolution is on the whole ambient space. To check the time and
Fourier conventions, see [FreeHeat](../HighDimPolya/FreeHeat.lean).
With angular frequencies, the transform $U$ is unitary for the frequency
measure $(2\pi)^{-d}d\xi$. The operators

$$
T_t=U^{-1} M_{\exp(-t|\xi|^2)} U,\qquad t\ge 0,
$$

are contractions, $T_0=I$ and $T_sT_t=T_{s+t}$. Dominated convergence proves
strong continuity. On a Schwartz function $f$, the Fourier transform of
$\Delta f$ is $-|\xi|^2 Uf$. The pointwise error in the difference quotient
is bounded by $|\xi|^2 |Uf|$, which is square integrable. Thus
`FreeHeat.generator` proves that the right derivative of $T_t f$ at zero
is Mathlib's Laplacian of $f$ in $L^2$. The Gaussian Fourier integral in
[Operators/Heat](../HighDimPolya/Operators/Heat.lean) and Plancherel give
`alpha_eq_heat_pairing` at the time in the statement.

## 2. Normalization and a scalar lower estimate

Dilation reduces the energy to $p=d/2$. Write $W=W(p)$ and
$Q=W\alpha_p$. The proof of [the heat loss bounds](../HighDimPolya/Moments/Radial.lean)
gives $Q>0$. At this energy the heat time is $1/4$. In angular frequencies the
measure is $d\bar\xi=(2\pi)^{-d}d\xi$.

Use the increasing profile $g(s)=\log(1+e^{4s})/4$ and the multiplier
$m_p(\xi)=g(p-|\xi|^2)$. Write $A$ for its compression to the domain and
$u_+=\max(u,0)$. The function `radialDp` is the normalized loss

$$
D_p(y)=\frac{V\int(m_p(\xi)-y)_+\,d\bar\xi
                   -\operatorname{Tr}(A-yI)_+}{Q},\qquad y>0.
$$

[Moments/Layers](../HighDimPolya/Moments/Layers.lean) proves nonnegativity and
relates the integral in $y$ to the second trace loss. A translated radial
correlation estimate controls that loss from below. Write

$$
J=\int_{\mathbb R} e^s g(-s)^2\,ds
  =\int_0^\infty 2y\,e^{-g^{-1}(y)}\,dy>0.
$$

The second identity is a layer integral in
[Basics/Geometry](../HighDimPolya/Basics/Geometry.lean). For each $\eta>0$,
`radialDp_layer_lower_epsilon` gives $\int_0^\infty D_p\ge J/2-\eta$ in
all sufficiently large dimensions, uniformly in $\Omega$.

## 3. From trial spaces to a bound on smooth tests

Suppose the normalized counting estimate fails, so $N(p)-W>-cQ$.
The [gradient lift](../HighDimPolya/Lift/Trial.lean) uses first derivatives on
the trial space. Its [counting principle](../HighDimPolya/Lift/Count.lean), applied in
[Frame/Mask](../HighDimPolya/Frame/Mask.lean) as `full_trial`,
compares the inclusive Dirichlet count to a lifted spectral count. Two
estimates are needed to turn the failure at one threshold into an integral
inequality.

1. **Smooth tests.** The [lift comparison](../HighDimPolya/Lift/Comparison.lean)
   and [scalar trace evolution](../HighDimPolya/Scalar/Evolution.lean)
   relate the integrated, shifted count to the radial trace loss.
   [Endpoint/TestTrace](../HighDimPolya/Endpoint/TestTrace.lean) proves the
   primitive identity and controls its error after averaging.
2. **Variation with the threshold.** The
   [localization](../HighDimPolya/Localization/), [refinement](../HighDimPolya/Refinement/),
   [pairing](../HighDimPolya/Pairing/) and [matrix estimates](../HighDimPolya/Matrix/)
   control the changes in the count. The localized errors are summed before
   taking the dimension large. [Windows/Oscillation](../HighDimPolya/Windows/Oscillation.lean)
   proves `exists_uniform_oscillation`. On a compact interval of positive
   levels, the difference of the relative counts at $l$ and $a$ is bounded by
   $(C|l-a|+\varepsilon)Q$. For fixed accuracy, $C$ is chosen before the
   number of retained coordinates. The dimension bound can depend on that
   number. A permutation of coordinates can depend on the domain.

For fixed $c<b<1$, [Endpoint/Local](../HighDimPolya/Endpoint/Local.lean) obtains
the estimate near each positive level. A finite cover and smooth cutoffs give
[`global_testEstimate`](../HighDimPolya/Endpoint/Cover.lean) for any fixed
nonnegative smooth $h$ compactly supported in $(0,\infty)$. For any fixed
$\eta>0$ and sufficiently large $d$, failure would imply

$$
\int_0^\infty D_p(y)h'(y)\,dy
  \le b\int_0^\infty h(y)e^{-g^{-1}(y)}\,dy+\eta .
$$

## 4. Closing the argument

Take $b=(1+c)/2$ and $\eta=(1-b)J/5$. The proof uses a smooth test
`momentTest r R` that equals $2y$ between the two cutoff regions. The
[fractional and cubic moment bounds](../HighDimPolya/Moments/Tails.lean)
allow the scales to be fixed so that the total cutoff error is at most
$\eta$. The weighted integral of the test is at most $J$. Combining the
lower and upper estimates would now give

$$
J-2\eta\le 2\int_0^\infty D_p(y)\,dy
   \le \int_0^\infty D_p(y)h'(y)\,dy+\eta
   \le bJ+2\eta ,
$$

contradicting $(1-b)J=5\eta$. All choices governing the dimension bound
are independent of the domain. In [HighDimension](../HighDimPolya/HighDimension.lean),
`eventually_no_counting_failure` proves the contradiction,
`dirichlet_counting_bound` restores arbitrary $E>0$ by scaling, and
`strict_dirichlet_polya` applies the bound with $c=1/2$ at the energy
where the Weyl term is $j$. Finally, [Solution](../Solution.lean) switches
from the internal zero-based indexing to the one-based statement.
