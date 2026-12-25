module

public import RieszChaos.ProofsB.Dense.ProfileDensityCaps

/-! # The true normalized densities have a global cap after transport -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- Density caps are uniform over the entire admissible log-profile
ball, not just the fixed compact used for the lower bound. Transport
preserves this bound exactly. -/
theorem dense_uniform_transport_density_cap (A : ℝ) (hA : 0 ≤ A) :
    ∃ F : ℝ,0 < F ∧ ∀ u∈profileOA A,∀ (f : ℝ→Phase→ℝ) (t : ℝ),
      (∃ ψ : Phase→Phase,∀ z,f t z=normalizedExpDensity u (ψ z)) →
      ∀ z,f t z ≤ F := by
  let F := Real.exp (2*A)*(expPartition (0:CbSmoothProfile))⁻¹
  have hZ : 0 < expPartition (0:CbSmoothProfile) := expPartition_pos _
  refine ⟨F,by dsimp [F]; positivity,?_⟩
  intro u hu f t hTrans z
  obtain ⟨ψ,hψ⟩ := hTrans
  rw [hψ]
  let p := ψ z
  have hn : cbSmoothSeminorm 0 u ≤ cbNorm16 u :=
    Finset.single_le_sum (fun j _=>cbSmoothSeminorm_nonneg j u)
      (show (0:ℕ)∈Finset.range (16+1) from Finset.mem_range.mpr (by omega))
  have H := dense_initial_log_modulus u 0 p
  rw [sub_zero] at H
  have hg := abs_le.mp (H.trans (mul_le_mul_of_nonneg_left
    (hn.trans (show cbNorm16 u < A from hu).le) (by norm_num)))
  have hhead : normalizedExpDensity u p ≤ Real.exp (2*A)*normalizedExpDensity 0 p := by
    rw [← Real.exp_log (normalizedExpDensity_pos 0 p),←Real.exp_add,
      ←Real.exp_log (normalizedExpDensity_pos u p)]
    exact Real.exp_le_exp.mpr (by linarith [hg.2])
  refine hhead.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hP : 0 ≤ japaneseBracket p := (japaneseBracket_pos p).le
  change (expPartition (0:CbSmoothProfile))⁻¹*Real.exp (-japaneseBracket p+0) ≤ _
  rw [add_zero]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hZ.le) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hP))

end RieszChaos.ProofsB
