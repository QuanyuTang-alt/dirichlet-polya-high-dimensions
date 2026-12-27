# Counting estimate in draft v16

The original counting theorem holds for every fixed coefficient strictly
between zero and one. Its threshold can depend on that coefficient.
Theorem 1 in draft v16 requires a single pair of constants that works for
every dimension above the threshold. The required inequality is

```math
W(E)-N(E)\ge\left(1-Cd^{-1/1024}\right)\alpha_E W(E).
```

This stronger theorem is **open in the formalization**. The original
[proof](Proof.md) and its [public declarations](../Solution.lean) remain
available. Corollary 3 of the draft has the same statement as the original
strict inequality.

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
* [Frame](../HighDimPolya/Quantitative/Frame.lean) selects coordinates by
  cyclic averaging of the Fourier heat loss. [TrialCount](../HighDimPolya/Quantitative/TrialCount.lean)
  proves the variational comparisons under the tangent and superlevel
  bounds on a trial symbol.

## Remaining estimates

The proof of [`deficit_of_localization_and_dilation`](../HighDimPolya/Quantitative/Reduction.lean)
reduces the desired result to two estimates for the actual compressions.
It includes the change from normalized energy to arbitrary positive energy.
Both estimates are explicit hypotheses of this reduction.

1. **Localization.** The trial count must be controlled uniformly at
   neighboring levels. The required error is a constant times
   $`(1+\log d)^k\Lambda^{25}\rho H`$ for some fixed natural number
   $`k`$, where $`\rho=1/\lceil d^{1/16}\rceil`$.
2. **Dilation.** The difference between the rescaled and unscaled trace
   deficits must be bounded by a constant times
   $`\Lambda^{30}d^{-1/2}\rho^{-3}H`$.
   [SpectralTrapezoid](../HighDimPolya/Quantitative/SpectralTrapezoid.lean)
   and [TraceDilation](../HighDimPolya/Quantitative/TraceDilation.lean)
   give intermediate trace estimates and approximation arguments.

The repository's proof audit checks these implications with their stated
hypotheses. Its success alone does not establish the two estimates.
