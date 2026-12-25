module
public import ChaosF.Section7.Proofs.SignedIncrKernelJet
public import ChaosF.Section7.Proofs.SignedIncrShiftRows

@[expose] public section
namespace ChaosF.S7
open S6
open scoped ContDiff

/-- In units of the mesh radius, all three derivative jets of the
truncated force entering the increment are bounded by one coarse
inverse-cube weight. -/
theorem signed_incr_normalized_kernel_jet {Bs : ℕ → ℝ} {KR : Pos → Pos}
    (R B : ℝ) (h : IsTrunc Bs R KR) (hR : 0<R) (hB : 0≤B)
    (X x : Pos) (hx : ‖R • x-X‖≤B*R) :
    let H := fun z : Pos => fderiv ℝ KR (R • z)
    let A := max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3)
    ContDiff ℝ 2 H ∧ ∀ j ≤ (2:ℕ),
      ‖iteratedFDeriv ℝ j H x‖ ≤ A*(1+B)^3*((R+‖X‖)^3)⁻¹ := by
  let L : Pos →L[ℝ] Pos := R • ContinuousLinearMap.id ℝ Pos
  let z := L x
  let A := max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3)
  let H := fderiv ℝ KR ∘ L
  have hF : ContDiff ℝ 2 (fderiv ℝ KR) :=
    h.smooth.fderiv_right (by norm_num)
  change ContDiff ℝ 2 H ∧ ∀ j ≤ 2, ‖iteratedFDeriv ℝ j H x‖ ≤ _
  refine ⟨hF.comp L.contDiff,?_⟩
  intro j hj
  have hcast : (j : ℕ∞ω)≤2 := by exact_mod_cast hj
  have hL : ‖L‖≤R := by unfold L; rw [norm_smul,Real.norm_of_nonneg hR.le]; exact mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le
  have hD : ‖iteratedFDeriv ℝ j H x‖ ≤ ‖iteratedFDeriv ℝ (j+1) KR z‖*R^j := by
    unfold H
    rw [L.iteratedFDeriv_comp_right hF x hcast]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg L) hL j) (norm_nonneg _)
  have hA : 0≤A := by unfold A; positivity
  have hBs : Bs (j+1) ≤ A := by
    have h₁ := le_max_right 0 (Bs 1)
    have h₂ := le_max_right 0 (Bs 2)
    have h₃ := le_max_right 0 (Bs 3)
    have h₀₁ := le_max_left 0 (Bs 1)
    have h₀₂ := le_max_left 0 (Bs 2)
    have h₀₃ := le_max_left 0 (Bs 3)
    unfold A
    interval_cases j <;> norm_num <;> linarith
  have hpos : 0 < R+‖z‖ := by positivity
  have hsize : R+‖X‖ ≤ (1+B)*(R+‖z‖) := by
    have hn := norm_add_le z (X-z)
    rw [show z+(X-z)=X by abel,norm_sub_rev] at hn
    have hx' : ‖z-X‖ ≤ B*R := hx
    nlinarith [mul_nonneg hB (norm_nonneg z)]
  have hK : ‖iteratedFDeriv ℝ (j+1) KR z‖ ≤ A*(((R+‖z‖)^(j+3))⁻¹) := by
    have hh := h.bounds (j+1) z
    have he : ((R+‖z‖)^(2+((j+1:ℕ):ℝ))) = (R+‖z‖)^(j+3) := by
      rw [←Real.rpow_natCast]
      congr 1
      push_cast
      ring
    rw [Real.rpow_neg hpos.le,he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hBs (by positivity))
  have hratio : A*(((R+‖z‖)^(j+3))⁻¹)*R^j ≤ A*((R+‖z‖)^3)⁻¹ := by
    have hp := pow_le_pow_left₀ hR.le (le_add_of_nonneg_right (norm_nonneg z)) j
    calc
      _ ≤ A*((R+‖z‖)^(j+3))⁻¹*(R+‖z‖)^j := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [pow_add]; field_simp [hpos.ne']
  refine (hD.trans ((mul_le_mul_of_nonneg_right hK (by positivity)).trans hratio)).trans ?_
  calc
    _ = A*(1+B)^3*((((1+B)*(R+‖z‖))^3)⁻¹) := by
      field_simp [hpos.ne',show 1+B≠0 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos (by positivity : 0<R+‖X‖) 3)
        (pow_le_pow_left₀ (by positivity) hsize 3)) (by positivity)

end ChaosF.S7
