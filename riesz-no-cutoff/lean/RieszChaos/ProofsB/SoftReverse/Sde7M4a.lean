module

public import RieszChaos.ProofsB.SoftReverse.Sde7M3


/-! # M4a: helpers, symmetry and centring of the pair kernel `sdeTQ` (prefix `sde7_`)

`sdeTQ μ W s Q z z' = ∫ (W(w,z) Q(w,z') + Q(z,w) W(w,z')) dμ(w)` with `μ = vlasovMeasure g 0`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB


/-- Cauchy–Schwarz for a probability measure with bounded measurable factors. -/
lemma sde7_cs {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) {Mf Mg : ℝ}
    (hfb : ∀ x, |f x| ≤ Mf) (hgb : ∀ x, |g x| ≤ Mg) :
    (∫ x, f x * g x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, g x ^ 2 ∂ν := by
  have hA : Integrable (fun x => f x ^ 2) ν :=
    sde5_integrable_of_bdd (hf.pow_const 2) (M := Mf ^ 2) (fun x => by
      have h := pow_le_pow_left₀ (abs_nonneg (f x)) (hfb x) 2
      rw [sq_abs] at h
      rw [abs_of_nonneg (sq_nonneg _)]
      exact h)
  have hB : Integrable (fun x => f x * g x) ν :=
    sde5_integrable_of_bdd (hf.mul hg) (M := Mf * Mg) (fun x => by
      rw [abs_mul]
      exact mul_le_mul (hfb x) (hgb x) (abs_nonneg _) ((abs_nonneg _).trans (hfb x)))
  have hG : Integrable (fun x => g x ^ 2) ν :=
    sde5_integrable_of_bdd (hg.pow_const 2) (M := Mg ^ 2) (fun x => by
      have h := pow_le_pow_left₀ (abs_nonneg (g x)) (hgb x) 2
      rw [sq_abs] at h
      rw [abs_of_nonneg (sq_nonneg _)]
      exact h)
  have key : ∀ x : ℝ, 0 ≤ (∫ y, f y ^ 2 ∂ν) - 2 * x * (∫ y, f y * g y ∂ν)
      + x ^ 2 * ∫ y, g y ^ 2 ∂ν := by
    intro x
    have e : ∫ y, (f y - x * g y) ^ 2 ∂ν = (∫ y, f y ^ 2 ∂ν) - 2 * x * (∫ y, f y * g y ∂ν)
        + x ^ 2 * ∫ y, g y ^ 2 ∂ν := by
      have h1 : ∀ y, (f y - x * g y) ^ 2 = (f y ^ 2 - 2 * x * (f y * g y)) + x ^ 2 * g y ^ 2 :=
        fun y => by ring
      simp_rw [h1]
      have hI1 : Integrable (fun y => f y ^ 2 - 2 * x * (f y * g y)) ν :=
        hA.sub (hB.const_mul (2 * x))
      have hI2 : Integrable (fun y => x ^ 2 * g y ^ 2) ν := hG.const_mul (x ^ 2)
      rw [integral_add hI1 hI2, integral_sub hA (hB.const_mul (2 * x)),
        integral_const_mul, integral_const_mul]
    rw [← e]
    exact integral_nonneg fun y => sq_nonneg _
  have hd := discrim_le_zero (a := ∫ y, g y ^ 2 ∂ν)
    (b := -2 * ∫ y, f y * g y ∂ν) (c := ∫ y, f y ^ 2 ∂ν) (fun x => by
      have := key x
      linarith [show (∫ y, g y ^ 2 ∂ν) * (x * x) + -2 * (∫ y, f y * g y ∂ν) * x
        + ∫ y, f y ^ 2 ∂ν = (∫ y, f y ^ 2 ∂ν) - 2 * x * (∫ y, f y * g y ∂ν)
        + x ^ 2 * ∫ y, g y ^ 2 ∂ν by ring])
  unfold discrim at hd
  nlinarith [hd]

/-- Measurability of a parametric integral over `μ` in the first variable. -/
lemma sde7_meas_int {μ : Measure Phase} [SFinite μ] {f : Phase → Phase → ℝ}
    (hf : Measurable (fun p : Phase × Phase => f p.1 p.2)) :
    Measurable (fun x : Phase => ∫ y, f x y ∂μ) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Monotonicity of double integrals of bounded measurable kernels over a probability measure. -/
lemma sde7_dbl_mono {μ : Measure Phase} [IsProbabilityMeasure μ] {X Y : Phase → Phase → ℝ}
    (hXm : Measurable (fun p : Phase × Phase => X p.1 p.2))
    (hYm : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {MX MY : ℝ}
    (hXb : ∀ z z', |X z z'| ≤ MX) (hYb : ∀ z z', |Y z z'| ≤ MY)
    (h : ∀ z z', X z z' ≤ Y z z') :
    ∫ z, ∫ z', X z z' ∂μ ∂μ ≤ ∫ z, ∫ z', Y z z' ∂μ ∂μ := by
  have hiX : ∀ z, Integrable (fun z' => X z z') μ := fun z =>
    sde5_integrable_of_bdd (hXm.comp (measurable_const.prodMk measurable_id)) (hXb z)
  have hiY : ∀ z, Integrable (fun z' => Y z z') μ := fun z =>
    sde5_integrable_of_bdd (hYm.comp (measurable_const.prodMk measurable_id)) (hYb z)
  have hbX : ∀ z, |∫ z', X z z' ∂μ| ≤ MX := fun z =>
    abs_integral_le_integral_abs.trans ((integral_mono (hiX z).abs (integrable_const MX)
      (fun z' => hXb z z')).trans (by simp))
  have hbY : ∀ z, |∫ z', Y z z' ∂μ| ≤ MY := fun z =>
    abs_integral_le_integral_abs.trans ((integral_mono (hiY z).abs (integrable_const MY)
      (fun z' => hYb z z')).trans (by simp))
  have hIX : Integrable (fun z => ∫ z', X z z' ∂μ) μ :=
    Integrable.mono' (integrable_const MX)
      (sde7_meas_int hXm).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hbX z)
  have hIY : Integrable (fun z => ∫ z', Y z z' ∂μ) μ :=
    Integrable.mono' (integrable_const MY)
      (sde7_meas_int hYm).aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hbY z)
  exact integral_mono hIX hIY (fun z => integral_mono (hiX z) (hiY z) (h z))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Measurability of the transported linearised kernel `sdyW` on phase pairs. -/
lemma sde7_W_meas {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Measurable (fun p : Phase × Phase => sdyW χ d g Φ s p.1 p.2) := by
  have hF' : Measurable (fun z : Phase => Φ s 0 z) :=
    (sdk_flow_contDiff hD hs).continuous.measurable
  have h2 : Measurable (fun p : Phase × Phase => ((Φ s 0 p.1, Φ s 0 p.2) : Phase × Phase)) :=
    (hF'.comp measurable_fst).prodMk (hF'.comp measurable_snd)
  have h3 := (sde5_regLin_measurable hD hs).comp h2
  unfold sdyW regularisedPulledBackKernel
  exact h3

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Pointwise second moment of `sdyW` from the envelope bound. -/
lemma sde7_W_sq_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} {CW : ℝ}
    (hW : ∀ z z' : Phase, |sdyW χ d g Φ s z z'| ≤ CW * (sdyE 2 d (sdyX Φ s z z') + 1))
    (z z' : Phase) :
    (sdyW χ d g Φ s z z') ^ 2 ≤ 2 * CW ^ 2 * (sdyE 4 d (sdyX Φ s z z') + 1) := by
  have hd := hD.d_pos
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hW z z') 2
  rw [sq_abs, mul_pow] at h1
  have hsq := sde7_sdyE_sq hd (sdyX Φ s z z')
  rw [← hsq]
  nlinarith [mul_nonneg (sq_nonneg CW) (sq_nonneg (sdyE 2 d (sdyX Φ s z z') - 1))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The transported `sdyW` is centred in its second mark (from `∫ L dν = 0`). -/
lemma sde7_W_cent {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z : Phase) :
    ∫ z', sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0) = 0 := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hpt : ∀ z' : Phase, sdyW χ d g Φ s z z'
      = ⟪velocityScore g s (Φ s 0 z), regularisedForceKernel 2 χ d g s (Φ s 0 z) (Φ s 0 z')⟫_ℝ := by
    intro z'
    simp only [sdyW, regularisedPulledBackKernel, regularisedLinearisedKernel]
  have hpair : Measurable (fun y : Phase => ((Φ s 0 z, y) : Phase × Phase)) :=
    measurable_const.prodMk measurable_id
  have hF : Measurable (fun y : Phase => regularisedForceKernel 2 χ d g s (Φ s 0 z) y) := by
    apply (sde5_L_measurable hD hs).comp hpair
  have hR : Measurable (fun y : Phase =>
      ⟪velocityScore g s (Φ s 0 z), regularisedForceKernel 2 χ d g s (Φ s 0 z) y⟫_ℝ) :=
    measurable_const.inner hF
  have hIntν : Integrable (fun y : Phase => regularisedForceKernel 2 χ d g s (Φ s 0 z) y)
      (vlasovMeasure g s) :=
    Integrable.mono' (integrable_const (C * (1 / d ^ 2) + C)) hF.aestronglyMeasurable
      (ae_of_all _ fun y => sde5_L_bound hD hs _ _)
  have hpush : ∫ z', ⟪velocityScore g s (Φ s 0 z),
      regularisedForceKernel 2 χ d g s (Φ s 0 z) (Φ s 0 z')⟫_ℝ ∂(vlasovMeasure g 0)
      = ∫ y, ⟪velocityScore g s (Φ s 0 z), regularisedForceKernel 2 χ d g s (Φ s 0 z) y⟫_ℝ
        ∂(vlasovMeasure g s) :=
    (sde5_push_integral hD hs _ hR).symm
  simp only [hpt]
  rw [hpush, integral_inner hIntν, sde7_M2_L hD hs (Φ s 0 z), inner_zero_right]

end RieszChaos.ProofsB
