# Theorem 1 and the explicit exponent

In draft v19, Theorem 1 asks for positive constants $`C,\gamma`$ and an
integer $`d_0`$ with $`Cd_0^{-\gamma}\lt 1`$ such that

```math
1-\frac{N(E)}{W(E)}\ge\left(1-Cd^{-\gamma}\right)\alpha_E.
```

[`DirichletPolya.main_theorem_v19`](../Solution.lean#L84-L110) takes
$`\gamma=1/1024`$. The proof increases the threshold using
[`rate_tendsto`](../HighDimPolya/Quantitative/Scales.lean) and divides the
following estimate by the strictly positive Weyl term,

```math
W(E)-N(E)\ge\left(1-Cd^{-1/1024}\right)\alpha_E W(E).
```

Both statements use the same inclusive count, Weyl term and heat time.
The proof below follows the earlier quantitative argument and supplies
a specific exponent for the current statement. Its public declaration
[`quantitative_counting_bound`](../Solution.lean#L64-L69) is proved by
[`deficit16`](../HighDimPolya/Quantitative/Deficit.lean).
The [fixed-coefficient argument](Proof.md) also proves the strict
eigenvalue inequality independently of this rate.

## What the quantitative proof establishes

Throughout the [quantitative modules](../HighDimPolya/Quantitative),
$`p=d/2`$ is the normalized energy. Here $`H=\alpha_p W(p)`$ and
$`\Lambda=d^{1/512}`$. The code uses real powers throughout.

* [Profile](../HighDimPolya/Quantitative/Profile.lean) proves the shape
  and decay properties of the new exponential profile. [Multiplier](../HighDimPolya/Quantitative/Multiplier.lean)
  identifies its free superlevel volumes. [TraceLayers](../HighDimPolya/Quantitative/TraceLayers.lean)
  proves the trace formula for test functions supported away from zero,
  using the inclusive count of the compact compression.
* [GaussianOverlap](../HighDimPolya/Quantitative/GaussianOverlap.lean)
  proves $`R(a)\le J e^{-a}`$ for $`p\ge 2`$ and $`a\ge0`$.
  [SquareTrace](../HighDimPolya/Quantitative/SquareTrace.lean) turns this
  into a lower bound of $`JH`$ for the difference of the square traces.
  [SquareMoment](../HighDimPolya/Quantitative/SquareMoment.lean) proves
  $`J\ge 1/578`$.
* [ConvexRadial](../HighDimPolya/Quantitative/ConvexRadial.lean) bounds
  the loss from replacing the square by the smoothed triangular test.
  The error is at most a universal constant times $`\Lambda^{-1/2}H`$.
* [TrialSymbol](../HighDimPolya/Quantitative/TrialSymbol.lean) and
  [TrialAverage](../HighDimPolya/Quantitative/TrialAverage.lean) prove
  both variational comparisons for the shifted trial symbol.
  [ErrorIntegral](../HighDimPolya/Quantitative/ErrorIntegral.lean) proves
  integrability of the actual count error under the random translations.
* [CoordinateLimit](../HighDimPolya/Quantitative/CoordinateLimit.lean)
  proves the polynomial trace estimate and the dilation estimate
  (`polynomial_dilation16` and `dilation16`). The proof uses the
  [coordinate commutator estimates](../HighDimPolya/Quantitative/CoordinateHS.lean),
  [differentiation in the Hilbert–Schmidt norm](../HighDimPolya/Quantitative/L2Differentiation.lean),
  [cyclicity](../HighDimPolya/Quantitative/CyclicDilation.lean) and
  [polynomial approximation](../HighDimPolya/Quantitative/DilationBridge.lean).

## Variation of the trial counts

[`deficit_of_variation`](../HighDimPolya/Quantitative/VariationReduction.lean)
combines the dilation estimate with the bound
[`VariationEstimate A k`](../HighDimPolya/Quantitative/Variation.lean).
The conclusion includes rescaling from normalized energy to arbitrary
positive energy. The proof of the variation bound uses the following
choice of scales.

In this bound $`\rho=1/\lceil d^{1/16}\rceil`$ and
$`L=\lceil (\log d)^2\rceil`$. For a frame satisfying the Fourier heat
loss inequality from [Frame](../HighDimPolya/Quantitative/Frame.lean), the
expected difference of the two trial count errors at levels at distance
at most $`\rho`$ satisfies

```math
\left|\mathbb{E}\left[\operatorname{Err}(Q,f(t))-\operatorname{Err}(Q,y)\right]\right|
\le A(1+\log d)^k\Lambda^{25}\rho H.
```

The following steps control this expectation.

* [EnvelopeMass](../HighDimPolya/Quantitative/EnvelopeMass.lean) and
  [EnvelopeOverlap](../HighDimPolya/Quantitative/EnvelopeOverlap.lean)
  control directional moments, exceptional sets and translated overlaps.
* [RotationFrame](../HighDimPolya/Quantitative/RotationFrame.lean)
  constructs the finite rotation system and proves cancellation of the
  free counts. [RotationSplit](../HighDimPolya/Quantitative/RotationSplit.lean)
  proves the corresponding identity for the actual compressed count errors.
* [Subdivision](../HighDimPolya/Quantitative/Subdivision.lean) proves
  the distributional identity for the independent residual variables.
  [RoundedPlane](../HighDimPolya/Quantitative/RoundedPlane.lean)
  proves the weighted probability bound at scale $`n`$ with decay
  $`2^{-16n}`$ and almost sure success for nonzero projected differences.
  The test uses the sum of the two planar $`\ell^1`$ norms, which
  strengthens the area requirement. [Conditioning](../HighDimPolya/Quantitative/Conditioning.lean)
  proves that the chosen plane is determined by the coarse data.
  [GridSquares](../HighDimPolya/Quantitative/GridSquares.lean) verifies the
  directions on both enlarged supports, for all four pairs of signs.
* [Slices](../HighDimPolya/Quantitative/Slices.lean) splits the retained
  matrix kernel into disjoint pieces. [ScaleBudget](../HighDimPolya/Quantitative/ScaleBudget.lean)
  proves the summed energy estimate with the full weight $`h^{-12}\rho^{-2}`$
  and bounds the number of cutoffs.
* [HeatLoss](../HighDimPolya/Quantitative/HeatLoss.lean) bounds the
  spatial cost of Gaussian smoothing in terms of the Fourier heat loss.
  [SegmentTrace](../HighDimPolya/Quantitative/SegmentTrace.lean) and
  [FourthTrace](../HighDimPolya/Quantitative/FourthTrace.lean) give trace
  norm bounds for commutators with a single mask.
* [IndexEstimate](../HighDimPolya/Quantitative/IndexEstimate.lean)
  proves the variational count inequality in graph coordinates. The proof
  uses [inclusive spectral windows](../HighDimPolya/Quantitative/CrossingSpace.lean)
  and [a Hilbert–Schmidt estimate for countable block expansions](../HighDimPolya/Quantitative/BlockEnergy.lean).
  [LocalInverse](../HighDimPolya/Quantitative/LocalInverse.lean) relates the
  graph factors to the imaginary part of the local resolvent.
* [ResolventAverage](../HighDimPolya/Quantitative/ResolventAverage.lean)
  reduces single-multiplier variation to bounds for a continued trace.
  The regularized counts converge at the threshold with the correct
  inclusive convention.
* [SliceTrace](../HighDimPolya/Quantitative/SliceTrace.lean)
  controls the average squared Hilbert–Schmidt norm of the localized
  operators. [PartitionAE](../HighDimPolya/Quantitative/PartitionAE.lean)
  proves almost sure coverage of the active kernel.
* [TurnSplit](../HighDimPolya/Quantitative/TurnSplit.lean) splits the
  compressed perturbation into a small term and a remainder.
  [TurnParameters](../HighDimPolya/Quantitative/TurnParameters.lean)
  bounds the trace cost of the small term.

## From row averages to the counting bound

[RotationVariation](../HighDimPolya/Quantitative/RotationVariation.lean)
reduces the variation estimate to two bounds on actual averages.
[IndividualBound](../HighDimPolya/Quantitative/IndividualBound.lean)
proves the first, `individualEstimate16`, with logarithmic power 10.
It controls the variation of the count error in one row.

The second bound, `CostEstimate16`, controls the expected absolute
change of the spectral index under rotation.
[`deficit_of_rotation_cost`](../HighDimPolya/Quantitative/IndexReduction.lean)
deduces the explicit rate from this bound.

* [GridExpansion](../HighDimPolya/Quantitative/GridExpansion.lean)
  proves that the double sum over pairs of cutoffs converges on all
  matrix elements almost surely. This is the convergence used by the
  variational estimate.
* [GridTrace](../HighDimPolya/Quantitative/GridTrace.lean) constructs
  a common positive majorant and bounds its weighted trace.
  [PencilBound](../HighDimPolya/Quantitative/PencilBound.lean)
  proves the localized index estimate with multiplication weights.
* [LineAverage](../HighDimPolya/Quantitative/LineAverage.lean) proves
  the bound for the two-coordinate integral from complex continuation
  along a chosen direction. [SignedLocal](../HighDimPolya/Quantitative/SignedLocal.lean)
  identifies the difference of signed resolvents with the local graph factor.
* [GridWindowAverage](../HighDimPolya/Quantitative/GridWindowAverage.lean)
  controls the spectral windows by averaging over the rows.
* [GridPairResolvent](../HighDimPolya/Quantitative/GridPairResolvent.lean)
  and [GridLines](../HighDimPolya/Quantitative/GridLines.lean) give the
  directional estimates for each pair of signs.
  [GridGram](../HighDimPolya/Quantitative/GridGram.lean) identifies their
  combination with a nonnegative energy. [GridAverage](../HighDimPolya/Quantitative/GridAverage.lean)
  applies the four estimates after conditioning and proves `gridPieceEstimate16`.
* [GridSeries](../HighDimPolya/Quantitative/GridSeries.lean) sums this
  bound over the pieces. [GridIntegral](../HighDimPolya/Quantitative/GridIntegral.lean)
  integrates the index inequality and removes the regularization.
  [GridReduction](../HighDimPolya/Quantitative/GridReduction.lean)
  combines the window and energy estimates to obtain `CostEstimate16 B 104`
  for a universal constant.

## Where the exponent comes from

[`variationEstimate16`](../HighDimPolya/Quantitative/RotationVariation.lean)
combines the logarithmic powers of the two estimates to give
$`k=10+104+2=116`$. For this fixed power,
[`scale_estimates`](../HighDimPolya/Quantitative/Scales.lean) proves that
in all sufficiently large dimensions the variation and dilation errors
obey the same bound,

```math
\max\!\left\{
 (1+\log d)^{116}\Lambda^{25}\rho,\,
 \Lambda^{32}d^{-1/2}\rho^{-3}
\right\}
\le \Lambda^{-1/2}=d^{-1/1024}.
```

[Closing](../HighDimPolya/Quantitative/Closing.lean) applies these estimates
to the normalized count. The [final theorem](../HighDimPolya/Quantitative/Deficit.lean)
supplies `gridPieceEstimate16` to `deficit_of_gridPiece16`, so the conclusion
at arbitrary positive energy requires no auxiliary estimates as hypotheses.
