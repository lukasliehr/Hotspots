import Mathlib

/-!
Positive API checks for the proof-feasibility audit, at the project's pinned
Mathlib revision. These checks establish that declarations exist and expose
their actual hypotheses. They do not establish that the paper's uses of
Neumann PDEs or reflected stochastic calculus are available.
-/

#check TemperedDistribution.MemSobolev
#check TemperedDistribution.MemSobolev.lineDerivOp
#check TemperedDistribution.MemSobolev.laplacian
#check MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
#check InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis

#check ContinuousLinearMap.rayleighQuotient
#check IsSelfAdjoint.hasEigenvector_of_isMinOn
#check LinearMap.IsSymmetric.eigenvectorBasis
#check ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
#check ContinuousLinearMap.finite_dimensional_eigenspace

#check ProbabilityTheory.gaussianReal
#check ProbabilityTheory.IsBrownianReal
#check ProbabilityTheory.IsPreBrownianReal.indepFun_shift
#check ProbabilityTheory.measure_ge_le_exp_mul_mgf
#check ProbabilityTheory.iIndepFun.mgf_sum
#check ProbabilityTheory.HasSubgaussianMGF.measure_ge_le
#check ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun
#check ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
#check MeasureTheory.maximal_ineq
#check MeasureTheory.Submartingale.expected_stoppedValue_mono

#check IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt
#check ODE_solution_unique
#check norm_le_gronwallBound_of_norm_deriv_right_le
#check MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
#check UniformContinuous.exists_contDiff_dist_le
#check convexOn_of_deriv2_nonneg
#check IsCompact.exists_isMaxOn
#check Convex.isConnected
