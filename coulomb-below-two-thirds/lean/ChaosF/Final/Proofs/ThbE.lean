module

public import ChaosF.Final.Proofs.ThbD
public import CoulombCutoff.Short.S4Average.Pairs

/-! # Thermal part, B3 (1/3): the centred core kernel as a GLZ kernel.

For a probability measure `mu` on `Phase` and a continuous bounded symmetric kernel `U`, the double centring
`centreKernel mu U` is symmetric, measurable, centred (`int centreKernel(z,z') dmu(z') = 0`) and has the
row `L^1` bound `int |H(z,z')| dmu(z') <= K + 1` when `int H(z,z')^2 dmu(z') <= K`.  Applied to
`thb_cen zeta eps f t` these give the hypotheses of the GLZ moment and tail bounds of Part A
(`CoulombCutoff.glz_norms_of_bounds`, `CoulombCutoff.glz_tail`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos Filter

lemma thb_abs_le_sq_add_one (h : ℝ) : |h| ≤ h ^ 2 + 1 := by
  nlinarith [sq_abs h, sq_nonneg (|h| - 1), abs_nonneg h]

lemma thb_pair_continuous {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : Phase × Phase => thb_pair ζ ε p.1 p.2) := by
  have hVc : Continuous (thb_V ζ ε) := (thb_V_contDiff hζ hε).continuous
  unfold thb_pair
  exact hVc.comp (by fun_prop)

lemma thb_integral_pair_comm (ζ : ℝ → ℝ) (ε : ℝ) (μ : Measure Phase) (z : Phase) :
    ∫ a, thb_pair ζ ε z a ∂μ = ∫ a, thb_pair ζ ε a z ∂μ := by
  congr 1
  funext a
  exact thb_pair_comm ζ ε z a

/-- The double centring is symmetric when the kernel is. -/
lemma thb_cen_symm {ζ : ℝ → ℝ} (ε : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) :
    thb_cen ζ ε f t z z' = thb_cen ζ ε f t z' z := by
  unfold thb_cen centreKernel
  rw [thb_integral_pair_comm ζ ε _ z', thb_integral_pair_comm ζ ε _ z]
  linarith [thb_pair_comm ζ ε z z']

lemma cen_integrable_row {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hUm : Measurable (fun p : Phase × Phase => U p.1 p.2)) {M : ℝ} (hUb : ∀ a b, |U a b| ≤ M) (z : Phase) :
    Integrable (fun z' => U z z') μ :=
  Integrable.of_bound (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun z' => by rw [Real.norm_eq_abs]; exact hUb z z')

/-- The double centring of a bounded measurable kernel has mean zero in the second variable. -/
lemma cen_mean_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hUm : Measurable (fun p : Phase × Phase => U p.1 p.2)) {M : ℝ} (hUb : ∀ a b, |U a b| ≤ M) (z : Phase) :
    ∫ z', centreKernel μ U z z' ∂μ = 0 := by
  have hUmS : Measurable (fun p : Phase × Phase => U p.2 p.1) := hUm.comp measurable_swap
  have hB : Measurable (fun w : Phase => ∫ a, U a w ∂μ) :=
    (hUmS.stronglyMeasurable.integral_prod_right').measurable
  have hint : Integrable (Function.uncurry fun x y => U y x) (μ.prod μ) :=
    Integrable.of_bound hUmS.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hUb p.2 p.1)
  have hD : ∫ w : Phase, ∫ a, U a w ∂μ ∂μ = ∫ a, ∫ b, U a b ∂μ ∂μ :=
    integral_integral_swap hint
  have hI1 := cen_integrable_row (μ := μ) hUm hUb z
  have hIB : Integrable (fun w : Phase => ∫ a, U a w ∂μ) μ := by
    refine Integrable.of_bound hB.aestronglyMeasurable M (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := M)
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hUb a w)
    simpa using this
  have hfun : (fun z' => centreKernel μ U z z') =
      fun z' => ((U z z' - ∫ a, U z a ∂μ) - ∫ a, U a z' ∂μ) + ∫ a, ∫ b, U a b ∂μ ∂μ := rfl
  have h2 : Integrable (fun z' => U z z' - ∫ a, U z a ∂μ) μ := hI1.sub (integrable_const _)
  have h3 : Integrable (fun z' => (U z z' - ∫ a, U z a ∂μ) - ∫ a, U a z' ∂μ) μ := h2.sub hIB
  rw [hfun, integral_add h3 (integrable_const _), integral_sub h2 hIB,
    integral_sub hI1 (integrable_const _), hD]
  simp

/-- Measurability of the double centring of a measurable kernel. -/
lemma cen_measurable {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hUm : Measurable (fun p : Phase × Phase => U p.1 p.2)) :
    Measurable (fun p : Phase × Phase => centreKernel μ U p.1 p.2) := by
  have hUmS : Measurable (fun p : Phase × Phase => U p.2 p.1) := hUm.comp measurable_swap
  have hA : Measurable (fun w : Phase => ∫ a, U w a ∂μ) :=
    (hUm.stronglyMeasurable.integral_prod_right').measurable
  have hB : Measurable (fun w : Phase => ∫ a, U a w ∂μ) :=
    (hUmS.stronglyMeasurable.integral_prod_right').measurable
  unfold centreKernel
  exact ((hUm.sub (hA.comp measurable_fst)).sub (hB.comp measurable_snd)).add measurable_const

/-- From a row `L^2` bound to a row `L^1` bound on a probability space (bounded measurable `g`). -/
lemma thb_l1_of_l2 {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ} (hg : Measurable g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) {K : ℝ} (hK : ∫ x, g x ^ 2 ∂μ ≤ K) : ∫ x, |g x| ∂μ ≤ K + 1 := by
  have hgi : Integrable g μ :=
    Integrable.of_bound hg.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have hsq : Integrable (fun x => g x ^ 2) μ :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2)
  calc ∫ x, |g x| ∂μ ≤ ∫ x, (g x ^ 2 + 1) ∂μ :=
        integral_mono hgi.abs (hsq.add (integrable_const 1)) (fun x => thb_abs_le_sq_add_one _)
    _ = ∫ x, g x ^ 2 ∂μ + 1 := by
        rw [integral_add hsq (integrable_const 1)]
        simp
    _ ≤ K + 1 := by linarith

/-- The GLZ hypotheses for the double centred core kernel: measurability, symmetry, centring and the four norms,
with constants uniform in the density (the row `L^2` constant `K` is an input). -/
theorem thb_cen_glz {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {t : ℝ} (ht : t ∈ paddedWindow T pad) {ε : ℝ} (hε : 0 < ε) {K : ℝ}
    (hK : ∀ z : Phase, ∫ z', (thb_cen ζ ε f t z z') ^ 2 ∂(markLaw f t) ≤ K) :
    Measurable (Function.uncurry (thb_cen ζ ε f t)) ∧ (∀ z z', thb_cen ζ ε f t z z' = thb_cen ζ ε f t z' z) ∧
      (∀ z, ∫ z', thb_cen ζ ε f t z z' ∂(markLaw f t) = 0) ∧
      CoulombCutoff.HNorm2 (markLaw f t) (thb_cen ζ ε f t) ≤ ENNReal.ofReal (Real.sqrt K) ∧
      CoulombCutoff.opNormL2 (markLaw f t) (thb_cen ζ ε f t) ≤ ENNReal.ofReal (|K| + 1) ∧
      CoulombCutoff.rowNorm (markLaw f t) (thb_cen ζ ε f t) ≤ ENNReal.ofReal (Real.sqrt K) ∧
      CoulombCutoff.supNorm (thb_cen ζ ε f t) ≤
        ENNReal.ofReal (4 * ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε)) := by
  have := thb_markLaw_prob hf ht
  set S : ℝ := 4 * ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε) with hS
  have hS' : ∀ z z', |thb_cen ζ ε f t z z'| ≤ S := fun z z' => thb_cen_abs_le hf hζ ht hε z z'
  have hUm : Measurable (fun p : Phase × Phase => thb_pair ζ ε p.1 p.2) := (thb_pair_continuous hζ hε).measurable
  have hmeas : Measurable (Function.uncurry (thb_cen ζ ε f t)) := cen_measurable (μ := markLaw f t) hUm
  have hcen : ∀ z, ∫ z', thb_cen ζ ε f t z z' ∂(markLaw f t) = 0 := fun z =>
    cen_mean_zero (μ := markLaw f t) hUm (M := (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε)
      (fun a b => thb_pair_abs_le hζ hε a b) z
  have hL1 : ∀ z, ∫ z', |thb_cen ζ ε f t z z'| ∂(markLaw f t) ≤ K + 1 := fun z =>
    thb_l1_of_l2 (μ := markLaw f t) (hmeas.comp (measurable_const.prodMk measurable_id)) (M := S)
      (fun z' => hS' z z') (hK z)
  have hL1' : ∀ z', ∫ z, |thb_cen ζ ε f t z z'| ∂(markLaw f t) ≤ K + 1 := fun z' => by
    calc ∫ z, |thb_cen ζ ε f t z z'| ∂(markLaw f t) = ∫ z, |thb_cen ζ ε f t z' z| ∂(markLaw f t) := by
          congr 1
          funext z
          rw [thb_cen_symm]
      _ ≤ K + 1 := hL1 z'
  obtain ⟨h1, h2, h3, h4⟩ := CoulombCutoff.glz_norms_of_bounds (markLaw f t) (thb_cen ζ ε f t) hmeas
    (A := |K| + 1) (by positivity)
    (fun z => (hL1 z).trans (by linarith [le_abs_self K])) (fun z => (hL1' z).trans (by linarith [le_abs_self K]))
    hK hS'
  exact ⟨hmeas, thb_cen_symm ε f t, hcen, h1, h2, h3, h4⟩

end ChaosF
