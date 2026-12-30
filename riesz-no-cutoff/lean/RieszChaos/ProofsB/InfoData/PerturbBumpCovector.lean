module
public import RieszChaos.ProofsB.InfoData.PerturbPartitionAll

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- The phase-dependent affine parameter covector is smooth and its
r-th phase derivative has no dimension factor, by the given summed
bump bound. In particular for r≤6 it costs at most C_r m^9. -/
theorem w1_param_covector_phase_jets {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h) :
    ContDiff ℝ ((M+10:ℕ):ℕ∞) (w1ParamLinear h) ∧
      ∀ r≤M+10,∀ z,‖iteratedFDeriv ℝ r (w1ParamLinear h) z‖≤C r*(m:ℝ)^(3+r) := by
  unfold w1ParamLinear
  have hproj (i : Fin ell) : ‖EuclideanSpace.proj (𝕜:=ℝ) i‖≤1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
    change |v i|≤1*‖v‖
    simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v i
  have hc (i : Fin ell) : ContDiff ℝ ((M+10:ℕ):ℕ∞)
      (fun z=>h i z • EuclideanSpace.proj (𝕜:=ℝ) i) :=
    (H.bump_reg i).smul contDiff_const
  refine ⟨ContDiff.sum fun i _=>hc i,?_⟩
  intro r hr z
  have hc' (i : Fin ell) : ContDiffAt ℝ r (fun z=>h i z • EuclideanSpace.proj (𝕜:=ℝ) i) z :=
    ((hc i).of_le (by exact_mod_cast hr)).contDiffAt
  have hh (i : Fin ell) : ContDiffAt ℝ r (h i) z :=
    ((H.bump_reg i).of_le (by exact_mod_cast hr)).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>hc' i)]
  calc
    _ ≤ ∑ i,‖iteratedFDeriv ℝ r (fun z=>h i z • EuclideanSpace.proj (𝕜:=ℝ) i) z‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖iteratedFDeriv ℝ r (h i) z‖ := sum_le_sum fun i _=>by
      rw [iteratedFDeriv_smul_const_apply (hh i)]
      exact ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
          exact hproj i)))
    _ ≤ _ := H.bumps_bound r hr z

end RieszChaos.ProofsB
