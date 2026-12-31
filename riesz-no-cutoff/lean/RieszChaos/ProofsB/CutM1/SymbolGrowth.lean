module

public import RieszChaos.ProofsB.CutM1.MixFacts
public import RieszChaos.ProofsB.Zero.ZlgScore

/-!
# Symbol growth for every `CutTrial`

In the base strong regime the symbol is the velocity score of a `StrongProfile`
(bounded with bounded derivative).  In the base polynomial regime it satisfies
`UniformPolynomialSymbolBounds`.  In the mixture regime the velocity score of
`F N` is bounded by a constant of order `N^2` with derivative of order `N^4`:
flatness of `g_t`, domination `g_t ≤ C G_t²` and the log-derivative bound of
`G_t` give `‖D F_N‖ ≤ C η^{-1} F_N` and `‖D² F_N‖ ≤ C η^{-1} F_N`; dividing by
`F_N` and using `F_N ≥ η G_t` yields the two bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology Real InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB

/-- The velocity score as a function of a positive `C²` density. -/
lemma vs_eq_of_contDiff2 {F : Phase → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) (z : Phase) :
    velocityScore (fun _ : ℝ => F) 0 z =
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun u : Phase => Real.log (F u)) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) :=
  zlg_vs_eq (fun _ : ℝ => F) 0 hF hpos z

lemma vs_differentiable_of_contDiff2 {F : Phase → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) :
    Differentiable ℝ (velocityScore (fun _ : ℝ => F) 0) := by
  have hfun : velocityScore (fun _ : ℝ => F) 0 = fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun u : Phase => Real.log (F u)) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext (vs_eq_of_contDiff2 hF hpos)
  rw [hfun]
  have hFlog : ContDiff ℝ 2 (fun u : Phase => Real.log (F u)) :=
    hF.log (fun u => (hpos u).ne')
  have hT : Differentiable ℝ (fun z : Phase =>
      fderiv ℝ (fun u : Phase => Real.log (F u)) z) :=
    (zlg_abs_reg hFlog).2
  have h1 : Differentiable ℝ (fun z : Phase =>
      (fderiv ℝ (fun u : Phase => Real.log (F u)) z).comp
        (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    hT.clm_comp (differentiable_const _)
  exact (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearMap.differentiable.comp h1

/-- Value bound for the velocity score from a first-derivative bound
`‖DF‖ ≤ A F`. -/
lemma vs_norm_le_of_fderiv_le {F : Phase → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) {A : ℝ} (hA : ∀ z, ‖fderiv ℝ F z‖ ≤ A * F z)
    (z : Phase) :
    ‖velocityScore (fun _ : ℝ => F) 0 z‖ ≤ A := by
  rw [vs_eq_of_contDiff2 hF hpos z]
  refine (zlg_vs_norm _).trans ?_
  rw [zlg_abs_logD hF hpos z, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (hpos z).le)]
  calc (F z)⁻¹ * ‖fderiv ℝ F z‖ ≤ (F z)⁻¹ * (A * F z) :=
        mul_le_mul_of_nonneg_left (hA z) (inv_nonneg.2 (hpos z).le)
    _ = A := by field_simp [(hpos z).ne']

/-- Derivative bound for the velocity score from first- and second-derivative
bounds `‖DF‖ ≤ A F` and `‖D²F‖ ≤ B F`. -/
lemma vs_fderiv_le_of_bounds {F : Phase → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) {A B : ℝ} (hA : ∀ z, ‖fderiv ℝ F z‖ ≤ A * F z)
    (hB : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ B * F z) :
    Differentiable ℝ (velocityScore (fun _ : ℝ => F) 0) ∧
      ∀ z, ‖fderiv ℝ (velocityScore (fun _ : ℝ => F) 0) z‖ ≤ B + A ^ 2 := by
  have hA0 : 0 ≤ A := by
    by_contra hneg
    have hlt : A < 0 := lt_of_not_ge hneg
    have hm := mul_neg_of_neg_of_pos hlt (hpos 0)
    have h0 := hA 0
    have hn := norm_nonneg (fderiv ℝ F 0)
    linarith
  have hB0 : 0 ≤ B := by
    by_contra hneg
    have hlt : B < 0 := lt_of_not_ge hneg
    have hm := mul_neg_of_neg_of_pos hlt (hpos 0)
    have h0 := hB 0
    have hn := norm_nonneg (iteratedFDeriv ℝ 2 F 0)
    linarith
  have hFlog : ContDiff ℝ 2 (fun u : Phase => Real.log (F u)) :=
    hF.log (fun u => (hpos u).ne')
  let T : Phase → (Phase →L[ℝ] ℝ) := fun z =>
    fderiv ℝ (fun u : Phase => Real.log (F u)) z
  have hTeq : ∀ z, T z = (F z)⁻¹ • fderiv ℝ F z := fun z => zlg_abs_logD hF hpos z
  have hTdiff : ∀ z, DifferentiableAt ℝ T z := by
    intro z
    have h := zlg_abs_Lf_hasFDerivAt hF hpos z
    have hfun : (fun w => (F w)⁻¹ • fderiv ℝ F w) = T := by
      funext w; exact (hTeq w).symm
    rw [hfun] at h
    exact h.differentiableAt
  have hTfderiv : ∀ z, HasFDerivAt T
      ((F z)⁻¹ • fderiv ℝ (fderiv ℝ F) z +
        ((-(F z ^ 2)⁻¹) • fderiv ℝ F z).smulRight (fderiv ℝ F z)) z := by
    intro z
    have h := zlg_abs_Lf_hasFDerivAt hF hpos z
    have hfun : (fun w => (F w)⁻¹ • fderiv ℝ F w) = T := by
      funext w; exact (hTeq w).symm
    rwa [hfun] at h
  have hTF : ∀ z, ‖fderiv ℝ T z‖ ≤ B + A ^ 2 := by
    intro z
    rw [(hTfderiv z).fderiv]
    have hFz := hpos z
    have hd2 : ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ B * F z := by
      have e : ‖fderiv ℝ (fderiv ℝ F) z‖ = ‖iteratedFDeriv ℝ 2 F z‖ := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      rw [e]; exact hB z
    have t1 : ‖(F z)⁻¹ • fderiv ℝ (fderiv ℝ F) z‖ ≤ B := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg (inv_nonneg.2 hFz.le)]
      calc (F z)⁻¹ * ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ (F z)⁻¹ * (B * F z) :=
            mul_le_mul_of_nonneg_left hd2 (inv_nonneg.2 hFz.le)
        _ = B := by field_simp [hFz.ne']
    have t2 : ‖((-(F z ^ 2)⁻¹) • fderiv ℝ F z).smulRight (fderiv ℝ F z)‖ ≤ A ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg,
        Real.norm_of_nonneg (by positivity)]
      calc (F z ^ 2)⁻¹ * ‖fderiv ℝ F z‖ * ‖fderiv ℝ F z‖
          ≤ (F z ^ 2)⁻¹ * (A * F z) * (A * F z) := by
            have h1 := hA z
            have h2 : 0 ≤ (F z ^ 2)⁻¹ := by positivity
            have h3 : 0 ≤ ‖fderiv ℝ F z‖ := norm_nonneg _
            have h4 : 0 ≤ A * F z := le_trans h3 h1
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) h1 h3 (by positivity)
        _ = A ^ 2 := by
            field_simp [hFz.ne']
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (by linarith)
  have hTlip : LipschitzWith (Real.toNNReal (B + A ^ 2)) T := by
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    rw [Real.coe_toNNReal _ (add_nonneg hB0 (sq_nonneg A)), dist_eq_norm, dist_eq_norm]
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := T) (s := (univ : Set Phase)) (C := B + A ^ 2)
      (fun x _ => hTdiff x) (fun x _ => hTF x) convex_univ
      (mem_univ z') (mem_univ z)
    simpa using this
  have hvs_eq : velocityScore (fun _ : ℝ => F) 0 = fun z =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((T z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext (vs_eq_of_contDiff2 hF hpos)
  have hvsdiff : Differentiable ℝ (velocityScore (fun _ : ℝ => F) 0) :=
    vs_differentiable_of_contDiff2 hF hpos
  have hvs_lip : LipschitzWith (Real.toNNReal (B + A ^ 2))
      (velocityScore (fun _ : ℝ => F) 0) := by
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    rw [hvs_eq]
    refine (zlg_vs_diff (T z) (T z')).trans ?_
    have := hTlip.dist_le_mul z z'
    rw [dist_eq_norm, dist_eq_norm] at this
    simpa [Real.coe_toNNReal _ (add_nonneg hB0 (sq_nonneg A))] using this
  refine ⟨hvsdiff, fun z => ?_⟩
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hvs_lip
  simpa [Real.coe_toNNReal _ (add_nonneg hB0 (sq_nonneg A))] using h


/-- First- and second-derivative bounds for `zlgF` in terms of `zlgF` itself,
with the factor `η^{-1}`. -/
lemma zlgF_deriv_bounds {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : FlatProfile α T f)
    {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ η ∈ Set.Ioc (0 : ℝ) (1/2), ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖fderiv ℝ (zlgF hα h g0 η t) z‖ ≤
            A * η⁻¹ * zlgF hα h g0 η t z ∧
        ‖iteratedFDeriv ℝ 2 (zlgF hα h g0 η t) z‖ ≤
            B * η⁻¹ * zlgF hα h g0 η t z := by
  obtain ⟨Cg1, hCg10, hCg1⟩ :=
    flat_propagation hα h 1 one_pos (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨Cg2, hCg20, hCg2⟩ :=
    flat_propagation hα h 2 two_pos (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨CG1, hCG10, hCG1⟩ := zlgG_iter hα h hE 1
  obtain ⟨CG2, hCG20, hCG2⟩ := zlgG_iter hα h hE 2
  obtain ⟨Cd, hCd0, hCd⟩ := zlgG_dom hα h hE
  have hsqrtCd0 : 0 ≤ Real.sqrt Cd := Real.sqrt_nonneg Cd
  let A : ℝ := Cg1 * Real.sqrt Cd + CG1
  let B : ℝ := Cg2 * Real.sqrt Cd + CG2
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨A, B, hA0, hB0, fun η hη t ht z => ?_⟩
  have hη0 : 0 < η := hη.1
  have hη1 : η ≤ 1/2 := hη.2
  have hηle1 : η ≤ 1 := hη1.trans (by norm_num)
  have h1η0 : 0 ≤ 1 - η := by linarith
  let Gt : Phase → ℝ := zlgG hα h g0 t
  let Ft : Phase → ℝ := zlgF hα h g0 η t
  have hFform : Ft = fun w => (1 - η) * f t w + η * Gt w := rfl
  have hGpos : ∀ w, 0 < Gt w := fun w => zlgG_pos hα h hE t w
  have hFpos : ∀ w, 0 < Ft w := by
    intro w
    rw [hFform]
    have hg := h.nonnegative t ht w
    have := mul_nonneg h1η0 hg
    have := mul_pos hη0 (hGpos w)
    linarith
  have hcont_g1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (f t) :=
    (h.schwartz.contDiff t ht).of_le (by simp)
  have hcont_G1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) Gt :=
    (zlgG_contDiff hα h hE ht).of_le (by simp)
  have hcont_g2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (f t) :=
    (h.schwartz.contDiff t ht).of_le (by simp)
  have hcont_G2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) Gt :=
    (zlgG_contDiff hα h hE ht).of_le (by simp)
  have h1half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hgb1 : ∀ w, ‖iteratedFDeriv ℝ 1 (f t) w‖ ≤ Cg1 * f t w ^ (1 / 2 : ℝ) := by
    intro w
    have h := hCg1 t ht w
    rwa [h1half] at h
  have hGb1 : ∀ w, ‖iteratedFDeriv ℝ 1 Gt w‖ ≤ CG1 * Gt w := fun w => hCG1 t ht w
  have hgb2 : ∀ w, ‖iteratedFDeriv ℝ 2 (f t) w‖ ≤ Cg2 * f t w ^ (1 / 2 : ℝ) := by
    intro w
    have h := hCg2 t ht w
    rwa [h1half] at h
  have hGb2 : ∀ w, ‖iteratedFDeriv ℝ 2 Gt w‖ ≤ CG2 * Gt w := fun w => hCG2 t ht w
  have hdom : ∀ w, f t w ≤ Cd * Gt w ^ 2 := fun w => hCd t ht w
  have hsqrt : ∀ w, Real.sqrt (f t w) ≤ Real.sqrt Cd * Gt w := by
    intro w
    have hg0 : 0 ≤ f t w := h.nonnegative t ht w
    have hG0 : 0 ≤ Gt w := (hGpos w).le
    have h := hdom w
    calc Real.sqrt (f t w) ≤ Real.sqrt (Cd * Gt w ^ 2) := Real.sqrt_le_sqrt h
      _ = Real.sqrt Cd * Real.sqrt (Gt w ^ 2) := Real.sqrt_mul hCd0 _
      _ = Real.sqrt Cd * Gt w := by rw [Real.sqrt_sq hG0]
  have hgpow : ∀ w, f t w ^ (1 / 2 : ℝ) = Real.sqrt (f t w) := by
    intro w
    rw [← Real.sqrt_eq_rpow]
  have hGF : ∀ w, Gt w ≤ η⁻¹ * Ft w := by
    intro w
    have hFge : η * Gt w ≤ Ft w := by
      rw [hFform]
      have hg := h.nonnegative t ht w
      have := mul_nonneg h1η0 hg
      linarith
    have := mul_le_mul_of_nonneg_left hFge (inv_nonneg.mpr hη0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hη0.ne', one_mul] at this
  have hsum_bound1 : ∀ w,
      ‖iteratedFDeriv ℝ 1 Ft w‖ ≤
        (1 - η) * (Cg1 * f t w ^ (1 / 2 : ℝ)) + η * (CG1 * Gt w) := by
    intro w
    have hc := zlg_comb_norm (u := f t) (v := Gt) (n := 1)
      hcont_g1 hcont_G1 (1 - η) η w
    have heq : (fun x => (1 - η) * f t x + η * Gt x) = Ft := hFform.symm
    have hnorm1 : |1 - η| = 1 - η := abs_of_nonneg h1η0
    have hnorm2 : |η| = η := abs_of_nonneg hη0.le
    calc ‖iteratedFDeriv ℝ 1 Ft w‖
        = ‖iteratedFDeriv ℝ 1 (fun x => (1 - η) * f t x + η * Gt x) w‖ := by
          rw [heq]
      _ ≤ |1 - η| * ‖iteratedFDeriv ℝ 1 (f t) w‖ +
            |η| * ‖iteratedFDeriv ℝ 1 Gt w‖ := hc
      _ ≤ |1 - η| * (Cg1 * f t w ^ (1 / 2 : ℝ)) + |η| * (CG1 * Gt w) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hgb1 w) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hGb1 w) (abs_nonneg _))
      _ = (1 - η) * (Cg1 * f t w ^ (1 / 2 : ℝ)) + η * (CG1 * Gt w) := by
          rw [hnorm1, hnorm2]
  have hsum_bound2 : ∀ w,
      ‖iteratedFDeriv ℝ 2 Ft w‖ ≤
        (1 - η) * (Cg2 * f t w ^ (1 / 2 : ℝ)) + η * (CG2 * Gt w) := by
    intro w
    have hc := zlg_comb_norm (u := f t) (v := Gt) (n := 2)
      hcont_g2 hcont_G2 (1 - η) η w
    have heq : (fun x => (1 - η) * f t x + η * Gt x) = Ft := hFform.symm
    have hnorm1 : |1 - η| = 1 - η := abs_of_nonneg h1η0
    have hnorm2 : |η| = η := abs_of_nonneg hη0.le
    calc ‖iteratedFDeriv ℝ 2 Ft w‖
        = ‖iteratedFDeriv ℝ 2 (fun x => (1 - η) * f t x + η * Gt x) w‖ := by
          rw [heq]
      _ ≤ |1 - η| * ‖iteratedFDeriv ℝ 2 (f t) w‖ +
            |η| * ‖iteratedFDeriv ℝ 2 Gt w‖ := hc
      _ ≤ |1 - η| * (Cg2 * f t w ^ (1 / 2 : ℝ)) + |η| * (CG2 * Gt w) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hgb2 w) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hGb2 w) (abs_nonneg _))
      _ = (1 - η) * (Cg2 * f t w ^ (1 / 2 : ℝ)) + η * (CG2 * Gt w) := by
          rw [hnorm1, hnorm2]
  constructor
  · have hb : ‖fderiv ℝ Ft z‖ ≤
        (1 - η) * (Cg1 * f t z ^ (1 / 2 : ℝ)) + η * (CG1 * Gt z) := by
      have h1 := hsum_bound1 z
      rwa [norm_iteratedFDeriv_one] at h1
    have hstep : (1 - η) * (Cg1 * f t z ^ (1 / 2 : ℝ)) + η * (CG1 * Gt z) ≤
        A * Gt z := by
      rw [hgpow z]
      have hb1' : Real.sqrt (f t z) ≤ Real.sqrt Cd * Gt z := hsqrt z
      have hG0 : 0 ≤ Gt z := (hGpos z).le
      have hmul : Cg1 * Real.sqrt (f t z) ≤ Cg1 * Real.sqrt Cd * Gt z := by
        have := mul_le_mul_of_nonneg_left hb1' hCg10
        linarith
      have h1 : (1 - η) * (Cg1 * Real.sqrt (f t z)) ≤
          (Cg1 * Real.sqrt Cd) * Gt z := by
        have hx0 : 0 ≤ Cg1 * Real.sqrt (f t z) := by positivity
        have hle : (1 - η) * (Cg1 * Real.sqrt (f t z)) ≤
            1 * (Cg1 * Real.sqrt (f t z)) :=
          mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1) hx0
        rw [one_mul] at hle
        exact hle.trans hmul
      have h2 : η * (CG1 * Gt z) ≤ CG1 * Gt z := by
        have := mul_le_mul_of_nonneg_right hηle1 (mul_nonneg hCG10 hG0)
        linarith
      have hsum := add_le_add h1 h2
      calc _ ≤ (Cg1 * Real.sqrt Cd) * Gt z + CG1 * Gt z := hsum
        _ = A * Gt z := by dsimp [A]; ring
    calc ‖fderiv ℝ Ft z‖ ≤ A * Gt z := hb.trans hstep
      _ ≤ A * (η⁻¹ * Ft z) := mul_le_mul_of_nonneg_left (hGF z) hA0
      _ = A * η⁻¹ * Ft z := by ring
  · have hb := hsum_bound2 z
    have hstep : (1 - η) * (Cg2 * f t z ^ (1 / 2 : ℝ)) + η * (CG2 * Gt z) ≤
        B * Gt z := by
      rw [hgpow z]
      have hb1' : Real.sqrt (f t z) ≤ Real.sqrt Cd * Gt z := hsqrt z
      have hG0 : 0 ≤ Gt z := (hGpos z).le
      have hmul : Cg2 * Real.sqrt (f t z) ≤ Cg2 * Real.sqrt Cd * Gt z := by
        have := mul_le_mul_of_nonneg_left hb1' hCg20
        linarith
      have h1 : (1 - η) * (Cg2 * Real.sqrt (f t z)) ≤
          (Cg2 * Real.sqrt Cd) * Gt z := by
        have hx0 : 0 ≤ Cg2 * Real.sqrt (f t z) := by positivity
        have hle : (1 - η) * (Cg2 * Real.sqrt (f t z)) ≤
            1 * (Cg2 * Real.sqrt (f t z)) :=
          mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1) hx0
        rw [one_mul] at hle
        exact hle.trans hmul
      have h2 : η * (CG2 * Gt z) ≤ CG2 * Gt z := by
        have := mul_le_mul_of_nonneg_right hηle1 (mul_nonneg hCG20 hG0)
        linarith
      have hsum := add_le_add h1 h2
      calc _ ≤ (Cg2 * Real.sqrt Cd) * Gt z + CG2 * Gt z := hsum
        _ = B * Gt z := by dsimp [B]; ring
    calc ‖iteratedFDeriv ℝ 2 Ft z‖ ≤ B * Gt z := hb.trans hstep
      _ ≤ B * (η⁻¹ * Ft z) := mul_le_mul_of_nonneg_left (hGF z) hB0
      _ = B * η⁻¹ * Ft z := by ring


lemma mixEta_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ)) := by
  refine lt_min (by norm_num) ?_
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

lemma mixEta_le_half (N : ℕ) :
    min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ)) ≤ 1 / 2 := min_le_left _ _

lemma inv_mixEta_le (N : ℕ) (hN : 1 ≤ N) :
    (min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ)))⁻¹ ≤ 2 * (N : ℝ) ^ 2 := by
  let η : ℝ := min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNneg2pos : 0 < (N : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_pos_of_pos hNpos _
  have hNneg2le1 : (N : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num : (-2 : ℝ) ≤ 0)
  have hle : (1 / 2 : ℝ) * (N : ℝ) ^ (-2 : ℝ) ≤ η := by
    refine le_min ?_ ?_
    · nlinarith
    · nlinarith
  have hpos : 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (-2 : ℝ) := by positivity
  have hinv := inv_anti₀ hpos hle
  have hEq : ((1 / 2 : ℝ) * (N : ℝ) ^ (-2 : ℝ))⁻¹ = 2 * (N : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hNpos.le, Real.rpow_natCast]
    field_simp [hNpos.ne']
  simpa [η, hEq, mul_comm] using hinv

/-- Symbol growth in the mixture regime from the equality
`a N = velocityScore (F N)`. -/
theorem symbolGrowth_mixture_of_eq (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (haN : ∀ N : ℕ, D.a N = velocityScore (D.F N)) :
    CutSymbolGrowth D.T D.a := by
  let hFlat := flatProfile_of_mixture D.hT hm
  let G := mixEnvelope hm
  have hEnv := (mixEnvelope_spec hm).1
  obtain ⟨A, B, hA0, hB0, hAB⟩ := zlgF_deriv_bounds D.hα hFlat hEnv
  let C : ℝ := max 1 (max (2 * A) (4 * (B + A ^ 2)))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact le_trans zero_le_one (le_max_left _ _)
  have hC2A : 2 * A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4 : 4 * (B + A ^ 2) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨0, C, 4, hC0, ?_, ?_⟩
  · intro N hN t ht
    let η : ℝ := min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
    have hη0 : 0 < η := mixEta_pos N hN
    have hη1 : η ≤ 1 / 2 := mixEta_le_half N
    have hηle1 : η ≤ 1 := hη1.trans (by norm_num)
    have hFfun : D.F N t = zlgF D.hα hFlat G η t := by
      funext z
      exact zlgF_eq_F D hm ht z
    have hFcont : ContDiff ℝ 2 (zlgF D.hα hFlat G η t) := by
      have hft : ContDiff ℝ 2 (D.g t) :=
        (hFlat.schwartz.contDiff t ht).of_le (by norm_num)
      have hGt : ContDiff ℝ 2 (zlgG D.hα hFlat G t) :=
        (zlgG_contDiff D.hα hFlat hEnv ht).of_le (by norm_num)
      exact (contDiff_const.mul hft).add (contDiff_const.mul hGt)
    have hFpos : ∀ w, 0 < zlgF D.hα hFlat G η t w := by
      intro w
      rw [show zlgF D.hα hFlat G η t w =
          (1 - η) * D.g t w + η * zlgG D.hα hFlat G t w from rfl]
      have hg := hFlat.nonnegative t ht w
      have := mul_nonneg (by linarith : 0 ≤ 1 - η) hg
      have := mul_pos hη0 (zlgG_pos D.hα hFlat hEnv t w)
      linarith
    have haeq : D.a N t =
        velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0 := by
      rw [haN N]
      have hvc : velocityScore (D.F N) t =
          velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0 := by
        unfold velocityScore
        rw [hFfun]
      exact hvc
    rw [haeq]
    exact vs_differentiable_of_contDiff2 hFcont hFpos
  · refine (eventually_ge_atTop 1).mono ?_
    intro N hN t ht z
    let η : ℝ := min (1/2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
    have hη0 : 0 < η := mixEta_pos N hN
    have hη1 : η ≤ 1 / 2 := mixEta_le_half N
    have hηle1 : η ≤ 1 := hη1.trans (by norm_num)
    have hFfun : D.F N t = zlgF D.hα hFlat G η t := by
      funext w
      exact zlgF_eq_F D hm ht w
    have hFcont : ContDiff ℝ 2 (zlgF D.hα hFlat G η t) := by
      have hft : ContDiff ℝ 2 (D.g t) :=
        (hFlat.schwartz.contDiff t ht).of_le (by norm_num)
      have hGt : ContDiff ℝ 2 (zlgG D.hα hFlat G t) :=
        (zlgG_contDiff D.hα hFlat hEnv ht).of_le (by norm_num)
      exact (contDiff_const.mul hft).add (contDiff_const.mul hGt)
    have hFpos : ∀ w, 0 < zlgF D.hα hFlat G η t w := by
      intro w
      rw [show zlgF D.hα hFlat G η t w =
          (1 - η) * D.g t w + η * zlgG D.hα hFlat G t w from rfl]
      have hg := hFlat.nonnegative t ht w
      have := mul_nonneg (by linarith : 0 ≤ 1 - η) hg
      have := mul_pos hη0 (zlgG_pos D.hα hFlat hEnv t w)
      linarith
    have hABt := hAB η ⟨hη0, hη1⟩ t ht
    have hA' : ∀ w, ‖fderiv ℝ (zlgF D.hα hFlat G η t) w‖ ≤
        (A * η⁻¹) * zlgF D.hα hFlat G η t w := by
      intro w
      have h := (hABt w).1
      calc ‖fderiv ℝ (zlgF D.hα hFlat G η t) w‖
          ≤ A * η⁻¹ * zlgF D.hα hFlat G η t w := h
        _ = (A * η⁻¹) * zlgF D.hα hFlat G η t w := by ring
    have hB' : ∀ w, ‖iteratedFDeriv ℝ 2 (zlgF D.hα hFlat G η t) w‖ ≤
        (B * η⁻¹) * zlgF D.hα hFlat G η t w := by
      intro w
      have h := (hABt w).2
      calc ‖iteratedFDeriv ℝ 2 (zlgF D.hα hFlat G η t) w‖
          ≤ B * η⁻¹ * zlgF D.hα hFlat G η t w := h
        _ = (B * η⁻¹) * zlgF D.hα hFlat G η t w := by ring
    have hvs1 := vs_norm_le_of_fderiv_le hFcont hFpos hA' z
    have hvs2 := (vs_fderiv_le_of_bounds hFcont hFpos hA' hB').2 z
    have haeq : D.a N t =
        velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0 := by
      rw [haN N]
      have hvc : velocityScore (D.F N) t =
          velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0 := by
        unfold velocityScore
        rw [hFfun]
      exact hvc
    rw [haeq]
    have hinv := inv_mixEta_le N hN
    have hN2nonneg : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN4ge2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := by
      have hN2ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have h2 : (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
      rw [h2]
      simpa using mul_le_mul_of_nonneg_right hN2ge1 hN2nonneg
    have hinv_nonneg : 0 ≤ η⁻¹ := inv_nonneg.mpr hη0.le
    have hinv_ge1 : 1 ≤ η⁻¹ := by
      rw [show (1 : ℝ) = η * η⁻¹ by field_simp [hη0.ne']]
      exact mul_le_mul_of_nonneg_right hηle1 hinv_nonneg |>.trans_eq (by ring)
    have hinv_sq_le : (η⁻¹) ^ 2 ≤ 4 * (N : ℝ) ^ 4 := by
      calc (η⁻¹) ^ 2 ≤ (2 * (N : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ hinv_nonneg hinv 2
        _ = 4 * (N : ℝ) ^ 4 := by ring
    have hinv_le_sq : η⁻¹ ≤ (η⁻¹) ^ 2 := by
      nlinarith [hinv_nonneg, hinv_ge1]
    constructor
    · have hval : ‖velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0 z‖ ≤
          C * (N : ℝ) ^ 4 * japaneseBracket z ^ 0 := by
        rw [pow_zero, mul_one]
        calc ‖velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0 z‖
            ≤ A * η⁻¹ := hvs1
          _ ≤ A * (2 * (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hinv hA0
          _ = (2 * A) * (N : ℝ) ^ 2 := by ring
          _ ≤ C * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC2A hN2nonneg
          _ ≤ C * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hN4ge2 hC0
      simpa [Real.rpow_natCast] using hval
    · have hder : ‖fderiv ℝ
            (velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0) z‖ ≤
          C * (N : ℝ) ^ 4 * japaneseBracket z ^ 0 := by
        rw [pow_zero, mul_one]
        have h1 : B * η⁻¹ ≤ 4 * B * (N : ℝ) ^ 4 := by
          calc B * η⁻¹ ≤ B * (η⁻¹) ^ 2 :=
                mul_le_mul_of_nonneg_left hinv_le_sq hB0
            _ ≤ B * (4 * (N : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hinv_sq_le hB0
            _ = 4 * B * (N : ℝ) ^ 4 := by ring
        have h2 : (A * η⁻¹) ^ 2 ≤ 4 * A ^ 2 * (N : ℝ) ^ 4 := by
          calc (A * η⁻¹) ^ 2 = A ^ 2 * (η⁻¹) ^ 2 := by ring
            _ ≤ A ^ 2 * (4 * (N : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hinv_sq_le (sq_nonneg A)
            _ = 4 * A ^ 2 * (N : ℝ) ^ 4 := by ring
        have h3 : B * η⁻¹ + (A * η⁻¹) ^ 2 ≤
            4 * (B + A ^ 2) * (N : ℝ) ^ 4 := by
          have := add_le_add h1 h2
          linarith
        calc ‖fderiv ℝ
              (velocityScore (fun _ : ℝ => zlgF D.hα hFlat G η t) 0) z‖
            ≤ (B * η⁻¹) + (A * η⁻¹) ^ 2 := by
              simpa [hB'] using hvs2
          _ ≤ 4 * (B + A ^ 2) * (N : ℝ) ^ 4 := h3
          _ ≤ C * (N : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hC4 (by positivity)
      simpa [Real.rpow_natCast] using hder


/-- Value and derivative bounds for the velocity score of a positive `C²`
density from weighted bounds on the first two derivatives of its logarithm. -/
lemma vs_bounds_of_log_deriv {F : Phase → ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ z, 0 < F z) {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2)
    (h1 : ∀ z, ‖fderiv ℝ (fun u : Phase => Real.log (F u)) z‖ ≤ C1)
    (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 (fun u : Phase => Real.log (F u)) z‖ ≤ C2) :
    Differentiable ℝ (velocityScore (fun _ : ℝ => F) 0) ∧
      ∀ z, ‖velocityScore (fun _ : ℝ => F) 0 z‖ ≤ C1 ∧
        ‖fderiv ℝ (velocityScore (fun _ : ℝ => F) 0) z‖ ≤ C2 := by
  have hFlog : ContDiff ℝ 2 (fun u : Phase => Real.log (F u)) :=
    hF.log (fun u => (hpos u).ne')
  let T : Phase → (Phase →L[ℝ] ℝ) := fun z =>
    fderiv ℝ (fun u : Phase => Real.log (F u)) z
  have hTfd : ∀ z, HasFDerivAt T (fderiv ℝ T z) z := by
    intro z
    have hdiff : Differentiable ℝ T := (zlg_abs_reg hFlog).2
    exact (hdiff z).hasFDerivAt
  have hTlip : LipschitzWith (Real.toNNReal C2) T := by
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    rw [Real.coe_toNNReal _ hC20, dist_eq_norm, dist_eq_norm]
    have hdf : ∀ x, ‖fderiv ℝ T x‖ ≤ C2 := by
      intro x
      have e : ‖fderiv ℝ T x‖ = ‖iteratedFDeriv ℝ 2 (fun u : Phase => Real.log (F u)) x‖ := by
        have h1 := norm_iteratedFDeriv_one (𝕜 := ℝ)
          (f := fderiv ℝ (fun u : Phase => Real.log (F u))) (x := x)
        have h2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
          (f := fun u : Phase => Real.log (F u)) (x := x) (n := 1)
        rw [← h1]
        simpa using h2
      rw [e]
      exact h2 x
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := T) (s := (univ : Set Phase)) (C := C2)
      (fun x _ => ((zlg_abs_reg hFlog).2 x)) (fun x _ => hdf x) convex_univ
      (mem_univ z') (mem_univ z)
    simpa using this
  have hvs_eq : velocityScore (fun _ : ℝ => F) 0 = fun z =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((T z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext (vs_eq_of_contDiff2 hF hpos)
  have hvsdiff : Differentiable ℝ (velocityScore (fun _ : ℝ => F) 0) :=
    vs_differentiable_of_contDiff2 hF hpos
  have hvs_lip : LipschitzWith (Real.toNNReal C2) (velocityScore (fun _ : ℝ => F) 0) := by
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    rw [dist_eq_norm, dist_eq_norm, hvs_eq]
    refine (zlg_vs_diff (T z) (T z')).trans ?_
    have := hTlip.dist_le_mul z z'
    rw [dist_eq_norm, dist_eq_norm] at this
    simpa [Real.coe_toNNReal _ hC20] using this
  refine ⟨hvsdiff, fun z => ⟨?_, ?_⟩⟩
  · rw [hvs_eq]
    refine (zlg_vs_norm _).trans ?_
    simpa [T] using h1 z
  · have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hvs_lip
    simpa [Real.coe_toNNReal _ hC20] using h

/-- Symbol growth in the strong base regime. -/
theorem symbolGrowth_baseStrong (D : CutTrial) (hs : StrongProfile D.α D.T D.g)
    (haN : ∀ N : ℕ, D.a N = velocityScore D.g) :
    CutSymbolGrowth D.T D.a := by
  have hbase : BaseProfile D.α D.T D.g := hs.toBaseProfile
  obtain ⟨C1, hC10, hC1⟩ := hs.strong_log_derivatives.bound 1 (by norm_num)
  obtain ⟨C2, hC20, hC2⟩ := hs.strong_log_derivatives.bound 2 (by norm_num)
  refine ⟨0, max C1 C2, 0, le_trans hC10 (le_max_left _ _), ?_, ?_⟩
  · intro N hN t ht
    rw [haN N]
    have hFc2 : ContDiff ℝ 2 (D.g t) :=
      (hbase.schwartz.contDiff t ht).of_le (by norm_num)
    have hpos : ∀ z, 0 < D.g t z := fun z => hbase.positive t ht z
    have h1b : ∀ z, ‖fderiv ℝ (fun u : Phase => Real.log (D.g t u)) z‖ ≤
        max C1 C2 := by
      intro z
      have h := hC1 t ht z
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_left _ _)
    have h2b : ∀ z, ‖iteratedFDeriv ℝ 2 (fun u : Phase => Real.log (D.g t u)) z‖ ≤
        max C1 C2 := by
      intro z
      exact (hC2 t ht z).trans (le_max_right _ _)
    have hb := (vs_bounds_of_log_deriv hFc2 hpos
      (le_trans hC10 (le_max_left _ _)) (le_trans hC20 (le_max_right _ _))
      h1b h2b).1
    exact hb
  · refine (eventually_ge_atTop 1).mono ?_
    intro N hN t ht z
    rw [haN N]
    have hFc2 : ContDiff ℝ 2 (D.g t) :=
      (hbase.schwartz.contDiff t ht).of_le (by norm_num)
    have hpos : ∀ w, 0 < D.g t w := fun w => hbase.positive t ht w
    have h1b : ∀ z, ‖fderiv ℝ (fun u : Phase => Real.log (D.g t u)) z‖ ≤
        max C1 C2 := by
      intro z
      have h := hC1 t ht z
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans (le_max_left _ _)
    have h2b : ∀ z, ‖iteratedFDeriv ℝ 2 (fun u : Phase => Real.log (D.g t u)) z‖ ≤
        max C1 C2 := by
      intro z
      exact (hC2 t ht z).trans (le_max_right _ _)
    have hB := vs_bounds_of_log_deriv hFc2 hpos
      (le_trans hC10 (le_max_left _ _)) (le_trans hC20 (le_max_right _ _))
      h1b h2b
    have hval := (hB.2 z).1
    have hder := (hB.2 z).2
    have hv_eq : velocityScore (fun _ : ℝ => D.g t) 0 = velocityScore D.g t := rfl
    rw [hv_eq] at hval hder
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow1 : (N : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
    have hjb : japaneseBracket z ^ 0 = 1 := pow_zero _
    constructor
    · simp only [hpow1, hjb, mul_one]
      exact hval
    · simp only [hpow1, hjb, mul_one]
      exact hder

/-- Symbol growth in the polynomial base regime. -/
theorem symbolGrowth_basePoly (D : CutTrial) (hpoly : UniformPolynomialLogDerivativeBounds D.T D.g)
    {A : ℝ → Phase → Pos} (hA : UniformPolynomialSymbolBounds D.T A)
    (haN : ∀ N : ℕ, D.a N = A) :
    CutSymbolGrowth D.T D.a := by
  obtain ⟨k0, C0, hC00, h0⟩ := hA.bound 0
  obtain ⟨k1, C1, hC10, h1⟩ := hA.bound 1
  let exp : ℕ := max k0 k1
  let C : ℝ := C0 + C1
  have hC0 : 0 ≤ C := add_nonneg hC00 hC10
  refine ⟨exp, C, 0, hC0, ?_, ?_⟩
  · intro N hN t ht
    rw [haN N]
    exact (hA.smooth t ht).differentiable (by simp)
  · refine (eventually_ge_atTop 1).mono ?_
    intro N hN t ht z
    rw [haN N]
    have hjb1 : 1 ≤ japaneseBracket z := RieszChaos.Proofs.pr_jb_one_le z
    have hjb0 : 0 ≤ japaneseBracket z := le_trans zero_le_one hjb1
    have hpow0 : japaneseBracket z ^ k0 ≤ japaneseBracket z ^ exp :=
      pow_le_pow_right₀ hjb1 (le_max_left _ _)
    have hpow1 : japaneseBracket z ^ k1 ≤ japaneseBracket z ^ exp :=
      pow_le_pow_right₀ hjb1 (le_max_right _ _)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpowN : (N : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero _
    constructor
    · have hv := h0 t ht z
      rw [norm_iteratedFDeriv_zero] at hv
      calc ‖A t z‖ ≤ C0 * japaneseBracket z ^ k0 := hv
        _ ≤ C * japaneseBracket z ^ exp := by
            have := mul_le_mul_of_nonneg_left hpow0 hC00
            have hC0le : C0 ≤ C := by dsimp [C]; linarith
            have := mul_le_mul_of_nonneg_right hC0le (pow_nonneg hjb0 exp)
            linarith
        _ = C * (N : ℝ) ^ (0 : ℝ) * japaneseBracket z ^ exp := by
            rw [hpowN]; ring
    · have hd := h1 t ht z
      rw [norm_iteratedFDeriv_one] at hd
      calc ‖fderiv ℝ (A t) z‖ ≤ C1 * japaneseBracket z ^ k1 := hd
        _ ≤ C * japaneseBracket z ^ exp := by
            have := mul_le_mul_of_nonneg_left hpow1 hC10
            have hC1le : C1 ≤ C := by dsimp [C]; linarith
            have := mul_le_mul_of_nonneg_right hC1le (pow_nonneg hjb0 exp)
            linarith
        _ = C * (N : ℝ) ^ (0 : ℝ) * japaneseBracket z ^ exp := by
            rw [hpowN]; ring

/-- Symbol growth for a family of symbols with the bounds of a mixture score. -/
theorem symbolGrowth_small {T : ℝ} {a : ℕ → ℝ → Phase → Pos} (ha : CutSmallSymbol T a) :
    CutSymbolGrowth T a := by
  obtain ⟨C, hC, H⟩ := ha.jets 1 one_pos
  refine ⟨0, C, 1, hC, fun N hN t ht => (H N hN t ht).1.differentiable (by simp), ?_⟩
  refine (eventually_ge_atTop 1).mono fun N hN t ht z => ?_
  rw [pow_zero, mul_one]
  constructor
  · simpa only [norm_iteratedFDeriv_zero] using (H N hN t ht).2 0 (by omega) z
  · simpa only [norm_iteratedFDeriv_one] using (H N hN t ht).2 1 le_rfl z

/-- Symbol growth for every trial `D`. -/
theorem symbolGrowth_trial (D : CutTrial) : CutSymbolGrowth D.T D.a := by
  rcases D.regime with ⟨_, hb, hsl | hsp⟩ | ⟨hm, ha | ⟨_, ha⟩⟩
  · exact symbolGrowth_baseStrong D hsl.1 hsl.2
  · obtain ⟨_, hpoly, A, hA, he⟩ := hsp
    exact symbolGrowth_basePoly D hpoly hA he
  · exact symbolGrowth_mixture_of_eq D hm ha
  · exact symbolGrowth_small ha

end RieszChaos.ProofsB.CutM1
