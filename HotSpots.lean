import HotSpots.Assembly.AnalyticMainAssembly

/-!
# Convex domains and the asymptotic hot spots ratio

The library proves the statements of `Showcase.lean`. Their proofs in
`Showcase_WithProofs.lean` use the following results.

* `source_ratio_basics` in `HotSpots/Ratio/RatioBasics.lean` gives Lemma 1.1.
* `analytic_lower_conclusion` in `HotSpots/Assembly/AnalyticMainAssembly.lean` is Theorem 1.2.
* `GaussianUpper.eventually_upper` and `GaussianUpper.limit_of_lower_conclusion` in
  `HotSpots/UpperBound/GaussianUpperLimit.lean` give Theorem 1.3 and Corollary 1.4.

Every module of the library is imported, directly or indirectly, by
`HotSpots.Assembly.AnalyticMainAssembly`.
-/
