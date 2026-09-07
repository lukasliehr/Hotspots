# Existing definitions and proof results to reuse

Reuse the exact definitions in Showcase.lean: HotSpots.Space, IsBoundedConvexDomain, HasH1Gradient, IsNeumannEigenfunction, IsFirstNeumannEigenfunction, IsSimpleFirstNeumannEigenfunction, maxOn, HS, convexHotSpotsRatios and C_cvx (all in namespace HotSpots). The declaration HotSpots.main exists but its proof is unfinished; never use it as an input to its own formalization.

## Prior supporting lemmas

The following declarations in verification/StatementAudit.lean were compiled under the pinned environment in the earlier audit. The saved axiom output in verification/statement-audit.log shows none depends on the unfinished main theorem. This blueprint does not re-run those Lean proofs; recheck before reuse or migration.

- HotSpots.StatementAudit.domain_connected
- HotSpots.StatementAudit.closure_compact
- HotSpots.StatementAudit.frontier_compact
- HotSpots.StatementAudit.frontier_nonempty
- HotSpots.StatementAudit.maxOn_attained
- HotSpots.StatementAudit.maxOn_isLUB
- HotSpots.StatementAudit.closure_max_attained
- HotSpots.StatementAudit.frontier_max_attained
- HotSpots.StatementAudit.continuous_representatives_agree
- HotSpots.StatementAudit.HS_independent_of_representative
- HotSpots.StatementAudit.H1_product_integrable
- HotSpots.StatementAudit.eigenfunction_energy_identity
- HotSpots.StatementAudit.zero_is_not_eigenfunction
- HotSpots.StatementAudit.unbounded_ratios_default

The file currently imports Showcase. For future proof integration, migrate these supporting results to modules importing the separated definitions instead; do not create a circular import through Showcase.

## Scope

These lemmas cover connectedness/compactness, attained maxima, equality of continuous representatives, basic integrability and the weak energy identity. They do not construct a Neumann operator, prove boundary positivity, supply the upper bound, or establish either main conjunct. The example about an unbounded ratio set documents why real-supremum boundedness must be proved.
