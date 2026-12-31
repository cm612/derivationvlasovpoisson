module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.Velocity.MicJVelFlowPsi
public import RieszChaos.ProofsB.TwoLaw.S9VelocityMicJVelFlowBasic

/-! Version for two laws of
`RieszChaos.ProofsB.S9.Velocity.MicJVelFlowPsi`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma micJVel_psi_bounds_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧
      ∀ {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1),
        Lc * u ^ 2 ≤ 1 / 10 →
          Function.Injective (micJVelPsi Φ s u) ∧
          (∀ z : Phase, HasFDerivAt (micJVelPsi Φ s u)
            (fderiv ℝ (micJVelPsi Φ s u) z) z) ∧
          (∀ z : Phase,
            (1 / 2 : ℝ) ≤
                |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ∧
              |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ≤ 8) := by
  obtain ⟨Lv, hLv0, hvel⟩ := micJVel_vel_diff_bound_gen hbase hframe hα
  refine ⟨Lv, hLv0, fun {s u} hs hu0 hu1 hLu => ?_⟩
  have hLu1 : Lv * u ^ 2 ≤ 1 := by linarith
  
  have hindcd : ContDiff ℝ 1 (fun z : Phase => independentPath Φ s u z) :=
    micJVel_indPath_contDiff_gen hframe hs hu0 hu1
  have hvelcd : ContDiff ℝ 1 (fun z : Phase => velocity (independentPath Φ s u z)) := by
    have hcomp := (ContinuousLinearMap.snd ℝ Pos Pos).contDiff.comp hindcd
    simpa [velocity, Function.comp_def] using hcomp
  have hPsicd : ContDiff ℝ 1 (micJVelPsi Φ s u) := by
    have hfst : ContDiff ℝ 1 (fun z : Phase => position z) := by
      have h : ContDiff ℝ 1 (fun p : Phase => p.1) :=
        (ContinuousLinearMap.fst ℝ Pos Pos).contDiff
      simpa [position] using h
    unfold micJVelPsi
    exact hfst.prodMk hvelcd
  have hPsidiff : ∀ z : Phase, HasFDerivAt (micJVelPsi Φ s u)
      (fderiv ℝ (micJVelPsi Φ s u) z) z := fun z =>
    ((hPsicd.differentiable (by simp)) z).hasFDerivAt
  have hinj : Function.Injective (micJVelPsi Φ s u) := by
    intro z₁ z₂ hΨ
    have hΨ' : (position z₁, velocity (independentPath Φ s u z₁)) =
        (position z₂, velocity (independentPath Φ s u z₂)) := by
      simpa [micJVelPsi] using hΨ
    rcases (Prod.mk.injEq (position z₁) (velocity (independentPath Φ s u z₁))
        (position z₂) (velocity (independentPath Φ s u z₂))).mp hΨ' with ⟨hpos, hveq⟩
    have hv := hvel hs hu0 hu1 hLu1 z₁ z₂ hpos
    rw [hveq, sub_self, zero_sub, norm_neg] at hv
    have hzero : ‖velocity z₁ - velocity z₂‖ = 0 := by
      nlinarith [norm_nonneg (velocity z₁ - velocity z₂), hLu]
    have hvelEq : velocity z₁ = velocity z₂ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    exact Prod.ext hpos hvelEq
  
  have hderiv : ∀ z : Phase,
      (1 / 2 : ℝ) ≤
          |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ∧
        |LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) z : Phase →ₗ[ℝ] Phase)| ≤ 8 := by
    intro z
    rcases z with ⟨x, v⟩
    let W : Phase → Pos := fun z => velocity (independentPath Φ s u z)
    have hWcd : ContDiff ℝ 1 W := hvelcd
    have hWdiff : HasFDerivAt W (fderiv ℝ W (x, v)) (x, v) :=
      ((hWcd.differentiable (by simp)) (x, v)).hasFDerivAt
    have hfst_has : HasFDerivAt (fun z : Phase => position z)
        (ContinuousLinearMap.fst ℝ Pos Pos) (x, v) := by
      have h := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt (x := (x, v))
      simpa [position] using h
    have hPsi_has : HasFDerivAt (micJVelPsi Φ s u)
        ((ContinuousLinearMap.fst ℝ Pos Pos).prod (fderiv ℝ W (x, v))) (x, v) := by
      have h := hfst_has.prodMk hWdiff
      unfold micJVelPsi
      simpa [W, Function.comp_def] using h
    have hPsi_fderiv : fderiv ℝ (micJVelPsi Φ s u) (x, v) =
        (ContinuousLinearMap.fst ℝ Pos Pos).prod (fderiv ℝ W (x, v)) :=
      hPsi_has.fderiv
    let Dvel : Phase →L[ℝ] Pos := fderiv ℝ W (x, v)
    let A : Pos →L[ℝ] Pos :=
      Dvel.comp (ContinuousLinearMap.inl ℝ Pos Pos)
    let B : Pos →L[ℝ] Pos :=
      Dvel.comp (ContinuousLinearMap.inr ℝ Pos Pos)
    have hdecomp : Dvel = (A.comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
        (B.comp (ContinuousLinearMap.snd ℝ Pos Pos)) := by
      apply ContinuousLinearMap.ext
      intro p
      rcases p with ⟨px, pv⟩
      have hp : ((px, pv) : Phase) =
          (ContinuousLinearMap.inl ℝ Pos Pos px) +
            (ContinuousLinearMap.inr ℝ Pos Pos pv) := by
        simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      rw [hp, map_add]
      simp [A, B, ContinuousLinearMap.comp_apply]
    have hdet_eq : LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) (x, v) : Phase →ₗ[ℝ] Phase) =
        LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
      calc LinearMap.det (fderiv ℝ (micJVelPsi Φ s u) (x, v) : Phase →ₗ[ℝ] Phase)
          = LinearMap.det
              (((ContinuousLinearMap.fst ℝ Pos Pos).prod Dvel : Phase →L[ℝ] Phase) :
                Phase →ₗ[ℝ] Phase) := by rw [hPsi_fderiv]
        _ = LinearMap.det
              (((ContinuousLinearMap.fst ℝ Pos Pos).prod
                ((A.comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
                 (B.comp (ContinuousLinearMap.snd ℝ Pos Pos))) : Phase →L[ℝ] Phase) :
                Phase →ₗ[ℝ] Phase) := by rw [hdecomp]
        _ = LinearMap.det (B : Pos →ₗ[ℝ] Pos) := det_fst_prod_lin A B
    
    let Gv : Pos → Pos := fun w => W (x, w) - w
    let Cnn : NNReal := ⟨Lv * u ^ 2, mul_nonneg hLv0 (sq_nonneg u)⟩
    have hCnn_coe : (Cnn : ℝ) = Lv * u ^ 2 := rfl
    have hGv_lip : LipschitzWith Cnn Gv := by
      refine LipschitzWith.of_dist_le_mul (fun w₁ w₂ => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      have h := hvel hs hu0 hu1 hLu1 (x, w₁) (x, w₂) rfl
      have hEq : Gv w₁ - Gv w₂ =
          velocity (independentPath Φ s u (x, w₁)) -
            velocity (independentPath Φ s u (x, w₂)) - (w₁ - w₂) := by
        simp only [Gv, W]
        abel
      rw [hEq, hCnn_coe]
      simpa [velocity] using h
    have hCnorm : ‖fderiv ℝ Gv v‖ ≤ Lv * u ^ 2 := by
      have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (f := Gv) (x₀ := v) hGv_lip
      have h' : ‖fderiv ℝ Gv v‖ ≤ (Cnn : ℝ) := h
      simpa [hCnn_coe] using h'
    
    have hslice : HasFDerivAt (fun w : Pos => W (x, w)) B v := by
      have h := hWdiff.comp v (hasFDerivAt_prodMk_right x v)
      simpa [B, Dvel, Function.comp_def] using h
    have hGv_has : HasFDerivAt Gv (B - 1) v := by
      have h := hslice.sub (hasFDerivAt_id (𝕜 := ℝ) v)
      have hfun : (fun w : Pos => W (x, w) - w) = ((fun w : Pos => W (x, w)) - id) := by
        funext w; simp
      rw [show Gv = fun w : Pos => W (x, w) - w from rfl, hfun]
      exact h
    have hGv_fderiv : fderiv ℝ Gv v = B - 1 := hGv_has.fderiv
    have hB_eq : B = 1 + fderiv ℝ Gv v := by
      rw [hGv_fderiv]; abel
    have hC_le : ‖fderiv ℝ Gv v‖ ≤ 1 / 10 := by linarith
    have hdet_lower : (1 / 2 : ℝ) ≤ LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
      have h := det_one_add_lower (fderiv ℝ Gv v) hC_le
      have h' : LinearMap.det ((1 + fderiv ℝ Gv v : Pos →L[ℝ] Pos) : Pos →ₗ[ℝ] Pos) =
          LinearMap.det (B : Pos →ₗ[ℝ] Pos) := by
        rw [← hB_eq]
      exact h' ▸ h
    have hdet_abs_lower : (1 / 2 : ℝ) ≤ |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| := by
      rw [abs_of_nonneg (by linarith)]
      exact hdet_lower
    have hB_norm : ‖B‖ ≤ 11 / 10 := by
      have hBsum : B = 1 + fderiv ℝ Gv v := hB_eq
      calc ‖B‖ = ‖(1 : Pos →L[ℝ] Pos) + fderiv ℝ Gv v‖ := by rw [hBsum]
        _ ≤ ‖(1 : Pos →L[ℝ] Pos)‖ + ‖fderiv ℝ Gv v‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 10 := by
              have h1 : ‖(1 : Pos →L[ℝ] Pos)‖ = 1 := by simp
              rw [h1]; linarith
        _ = 11 / 10 := by norm_num
    have hdet_upper : |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| ≤ 8 := by
      have h := abs_det_le_of_opNorm_le B
      have hpow : ‖B‖ ^ 3 ≤ (11 / 10) ^ 3 := by gcongr
      have hpos : 0 ≤ ‖B‖ := norm_nonneg B
      calc |LinearMap.det (B : Pos →ₗ[ℝ] Pos)| ≤ 6 * ‖B‖ ^ 3 := h
        _ ≤ 6 * (11 / 10) ^ 3 := by gcongr
        _ ≤ 8 := by norm_num
    constructor
    · simpa [hdet_eq] using hdet_abs_lower
    · simpa [hdet_eq] using hdet_upper
  exact ⟨hinj, hPsidiff, hderiv⟩

end RieszChaos
