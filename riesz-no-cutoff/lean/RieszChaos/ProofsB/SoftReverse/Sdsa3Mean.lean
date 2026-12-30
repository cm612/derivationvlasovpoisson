module

public import RieszChaos.ProofsB.SoftReverse.Sdsa2Bd
public import RieszChaos.Setting.ProfileDefs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Item (3), mean zero: `sdsa_mean_single` (prefix `sdsa_`)

For a fixed position `x`, the velocity integral of `∇_v g_s(x,·)` against a constant vector vanishes (integration by
parts with the constant function `1`).  With `g_s · ψ_s = ∇_v g_s` (`sdsa_score_mul`) and Fubini this gives
`∫ ⟨ψ_s(z), E_s(x)⟩ dν_s(z) = 0` for the one-particle law `ν_s = vlasovMeasure g s`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- `∂_v` of a function of `(x, v)` in direction `e`, as the derivative of the slice. -/
theorem sdsa_slice_fderiv (G : Phase → ℝ) (hG : Differentiable ℝ G) (x v e : Pos) :
    fderiv ℝ (fun w : Pos => G (x, w)) v e = fderiv ℝ G (x, v) (0, e) := by
  have h1 : HasFDerivAt (fun w : Pos => ((x, w) : Phase))
      ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have h2 : HasFDerivAt (fun w : Pos => G (x, w))
      ((fderiv ℝ G (x, v)).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hG (x, v)).hasFDerivAt.comp v h1
  rw [h2.fderiv]
  simp

/-- The velocity score times the density is the velocity derivative of the density. -/
theorem sdsa_score_mul {g : ℝ → Phase → ℝ} {t : ℝ} {z : Phase} (hz : 0 < g t z)
    (hd : Differentiable ℝ (fun w : Pos => g t (z.1, w))) (e : Pos) :
    ⟪velocityScore g t z, e⟫_ℝ * g t z = fderiv ℝ (fun w : Pos => g t (z.1, w)) z.2 e := by
  unfold velocityScore
  rw [if_neg hz.ne']
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]
  have hne : g t (z.1, z.2) ≠ 0 := by
    show g t z ≠ 0
    exact hz.ne'
  have hl : HasFDerivAt (fun w : Pos => Real.log (g t (z.1, w)))
      ((g t (z.1, z.2))⁻¹ • fderiv ℝ (fun w : Pos => g t (z.1, w)) z.2) z.2 :=
    (hd z.2).hasFDerivAt.log hne
  have hz' : g t (z.1, z.2) = g t z := rfl
  rw [hl.fderiv, hz']
  have hne' : g t z ≠ 0 := hz.ne'
  simp [hne']
  field_simp

/-- Mean zero of the single-particle score against the position field, for `s ∈ [0,T]`. -/
theorem sdsa_mean_single {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    ∫ z, ⟪velocityScore g s z, regularisedRieszField 2 χ d g s (position z)⟫_ℝ
      ∂(vlasovMeasure g s) = 0 := by
  set E := regularisedRieszField 2 χ d g s with hEdef
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hD.C_one
  have hgpos : ∀ z : Phase, 0 < g s z := fun z => hD.pos s hs z
  have hgC : ContDiff ℝ (⊤ : ℕ∞) (g s) := hD.regularity.slice_contDiff s hs
  have hgd : Differentiable ℝ (g s) := hgC.differentiable (by simp)
  have hgfd : Continuous (fderiv ℝ (g s)) := hgC.continuous_fderiv (by simp)
  have hsl : ∀ x : Pos, Differentiable ℝ (fun w : Pos => g s (x, w)) :=
    fun x => hgd.comp ((differentiable_const x).prodMk differentiable_id)
  have hEL : LipschitzWith C.toNNReal E := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0]
    exact hD.field_lip s hs x y
  have hEc : Continuous E := hEL.continuous
  have hEb : ∀ x : Pos, ‖E x‖ ≤ C := fun x => hD.field s hs x
  -- decay bounds
  have hfdb : ∀ z : Phase, ‖fderiv ℝ (g s) z‖ ≤ C * (japaneseBracket z ^ 14)⁻¹ := by
    intro z
    have h := hD.decay 1 (by norm_num) s hs z
    rw [norm_iteratedFDeriv_one] at h
    have hpos : 0 < japaneseBracket z ^ 14 := by
      have := sdsa_one_le_jb z
      positivity
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_comm] at this
  have hgb : ∀ z : Phase, ‖g s z‖ ≤ C * (japaneseBracket z ^ 14)⁻¹ := by
    intro z
    have h := hD.decay 0 (by norm_num) s hs z
    rw [norm_iteratedFDeriv_zero] at h
    have hpos : 0 < japaneseBracket z ^ 14 := by
      have := sdsa_one_le_jb z
      positivity
    have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_comm] at this
  -- the integrand as a function on phase space
  set H : Phase → ℝ := fun z => fderiv ℝ (g s) z (0, E z.1) with hHdef
  have hHc : Continuous H :=
    hgfd.clm_apply ((continuous_const).prodMk (hEc.comp continuous_fst))
  have hHint : Integrable H (volume : Measure Phase) := by
    have hb : ∀ z : Phase, ‖H z‖ ≤ (C * C) * (japaneseBracket z ^ 8)⁻¹ := by
      intro z
      have h2 : ‖((0 : Pos), E z.1)‖ ≤ C := by
        rw [Prod.norm_def]
        simp only [norm_zero, hEb z.1]
        exact max_le hC0 (hEb z.1)
      calc ‖H z‖ = ‖fderiv ℝ (g s) z (0, E z.1)‖ := rfl
        _ ≤ ‖fderiv ℝ (g s) z‖ * ‖((0 : Pos), E z.1)‖ := (fderiv ℝ (g s) z).le_opNorm _
        _ ≤ (C * (japaneseBracket z ^ 14)⁻¹) * C :=
            mul_le_mul (hfdb z) h2 (norm_nonneg _) (by positivity)
        _ = (C * C) * (japaneseBracket z ^ 14)⁻¹ := by ring
        _ ≤ (C * C) * (japaneseBracket z ^ 8)⁻¹ :=
            mul_le_mul_of_nonneg_left (sdsa_inv_jb14_le_8 z) (by positivity)
    exact Integrable.mono' (varSup_bracket_integrable.const_mul (C * C)) hHc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hb z)
  -- the velocity integral vanishes for each position
  have hx : ∀ x : Pos, ∫ v : Pos, H (x, v) ∂(volume : Measure Pos) = 0 := by
    intro x
    have hslc : ∀ v : Pos, H (x, v) = fderiv ℝ (fun w : Pos => g s (x, w)) v (E x) := by
      intro v
      rw [sdsa_slice_fderiv (g s) hgd x v (E x)]
    simp only [hslc]
    have hcont : Continuous (fun v : Pos => fderiv ℝ (fun w : Pos => g s (x, w)) v (E x)) := by
      simp only [sdsa_slice_fderiv (g s) hgd x _ (E x)]
      exact (hgfd.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hfg' : Integrable (fun v : Pos => (fun _ : Pos => (1 : ℝ)) v
        * fderiv ℝ (fun w : Pos => g s (x, w)) v (E x)) (volume : Measure Pos) := by
      simp only [one_mul]
      refine Integrable.mono' (sdsa_integrable_vel.const_mul (C * C)) hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [sdsa_slice_fderiv (g s) hgd x v (E x)]
      have h2 : ‖((0 : Pos), E x)‖ ≤ C := by
        rw [Prod.norm_def]
        simp only [norm_zero, hEb x]
        exact max_le hC0 (hEb x)
      calc ‖fderiv ℝ (g s) (x, v) (0, E x)‖
          ≤ ‖fderiv ℝ (g s) (x, v)‖ * ‖((0 : Pos), E x)‖ := (fderiv ℝ (g s) (x, v)).le_opNorm _
        _ ≤ (C * (japaneseBracket ((x, v) : Phase) ^ 14)⁻¹) * C :=
            mul_le_mul (hfdb (x, v)) h2 (norm_nonneg _) (by positivity)
        _ = (C * C) * (japaneseBracket ((x, v) : Phase) ^ 14)⁻¹ := by ring
        _ ≤ (C * C) * ((1 + ‖v‖ ^ 2) ^ 7)⁻¹ :=
            mul_le_mul_of_nonneg_left (sdsa_inv_jb14_le_vel x v) (by positivity)
    have hfg : Integrable (fun v : Pos => (fun _ : Pos => (1 : ℝ)) v * g s (x, v))
        (volume : Measure Pos) := by
      simp only [one_mul]
      have hcg : Continuous (fun v : Pos => g s (x, v)) :=
        hgC.continuous.comp (continuous_const.prodMk continuous_id)
      refine Integrable.mono' (sdsa_integrable_vel.const_mul C) hcg.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      refine (hgb (x, v)).trans ?_
      exact mul_le_mul_of_nonneg_left (sdsa_inv_jb14_le_vel x v) hC0
    have hf'g : Integrable (fun v : Pos => fderiv ℝ (fun _ : Pos => (1 : ℝ)) v (E x)
        * g s (x, v)) (volume : Measure Pos) := by
      have h0f : (fun v : Pos => fderiv ℝ (fun _ : Pos => (1 : ℝ)) v (E x) * g s (x, v))
          = fun _ => (0 : ℝ) := by
        funext v
        simp
      rw [h0f]
      exact integrable_zero _ _ _
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Pos))
      (f := fun _ : Pos => (1 : ℝ)) (g := fun w : Pos => g s (x, w)) (v := E x)
      hf'g hfg' hfg (fun _ _ => differentiableAt_const _)
      (fun y _ => (hsl x).differentiableAt)
    have h0 : ∫ w : Pos, fderiv ℝ (fun _ : Pos => (1 : ℝ)) w (E x) * g s (x, w) = 0 := by
      simp
    simp only [one_mul] at hibp
    rw [h0, neg_zero] at hibp
    exact hibp
  -- Fubini
  have hmain : ∫ z, H z ∂(volume : Measure Phase) = 0 := by
    rw [Measure.volume_eq_prod] at hHint ⊢
    rw [integral_prod H hHint]
    simp only [hx]
    simp
  -- the density form of the expectation
  have hkey : ∀ z : Phase, (ENNReal.ofReal (g s z)).toReal • ⟪velocityScore g s z, E (position z)⟫_ℝ
      = H z := by
    intro z
    show (ENNReal.ofReal (g s z)).toReal • ⟪velocityScore g s z, E z.1⟫_ℝ = H z
    rw [ENNReal.toReal_ofReal (hgpos z).le, smul_eq_mul, mul_comm]
    have hd : Differentiable ℝ (fun w : Pos => g s (z.1, w)) := hsl z.1
    rw [sdsa_score_mul (hgpos z) hd (E z.1)]
    exact sdsa_slice_fderiv (g s) hgd z.1 z.2 (E z.1)
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (Measurable.ennreal_ofReal hgC.continuous.measurable)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) _]
  simp only [hkey]
  exact hmain

end RieszChaos.ProofsB
