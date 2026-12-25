module

public import ChaosF.Final.Proofs.ThbL

/-! # Thermal part, B4 (c): GLZ hypotheses for the centred remainder and its exponential tail.

* `cen_sq_gen`: for a bounded symmetric kernel `U` with row `L^1` bound `A` and row `L^2` bound `R`, the centred
  kernel has row `L^2` bound `2R + 18 A^2`;
* `gcen_glz`: the GLZ hypotheses (`glz_norms_of_bounds`) for the centred kernel;
* `thb_G_tail`: the exponential-moment tail `glz_tail` for the centred remainder `G°`, with the norms
  `a = b = c = sqrt(20 sqrt r K)` and `d = 4 (K0/eps + 1/r)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos Filter

lemma sq_cen_aux {U a b d A : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (hd : |d| ≤ A) :
    (U - a - b + d) ^ 2 ≤ 2 * U ^ 2 + 18 * A ^ 2 := by
  have ha2 : a ^ 2 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rwa [sq_abs] at this
  have hb2 : b ^ 2 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg b) hb 2
    rwa [sq_abs] at this
  have hd2 : d ^ 2 ≤ A ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 2
    rwa [sq_abs] at this
  nlinarith [sq_nonneg (U + (a + b - d)), sq_nonneg (a - b), sq_nonneg (a + d), sq_nonneg (b + d)]

lemma cen_abs_le_of_L1 {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ} {A : ℝ}
    (hA : ∀ z, ∫ z', |U z z'| ∂μ ≤ A) (z : Phase) : |∫ z', U z z' ∂μ| ≤ A := by
  have h := norm_integral_le_integral_norm (μ := μ) (fun z' => U z z')
  simp only [Real.norm_eq_abs] at h
  exact h.trans (hA z)

lemma cen_abs_le_outer {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ} {A : ℝ}
    (hI : ∀ w, |∫ z', U w z' ∂μ| ≤ A) : |∫ a, ∫ b, U a b ∂μ ∂μ| ≤ A := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := A) (f := fun a => ∫ b, U a b ∂μ)
    (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hI a)
  simpa [Real.norm_eq_abs] using h

/-- Row `L^2` bound of the centred kernel of a bounded symmetric kernel. -/
theorem cen_sq_gen {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hUm : Measurable (fun p : Phase × Phase => U p.1 p.2)) {S : ℝ} (hUb : ∀ a b, |U a b| ≤ S)
    (hsym : ∀ a b, U a b = U b a) {A R : ℝ} (hA : ∀ z, ∫ z', |U z z'| ∂μ ≤ A)
    (hR : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ R) (z : Phase) :
    ∫ z', centreKernel μ U z z' ^ 2 ∂μ ≤ 2 * R + 18 * A ^ 2 := by
  have hI : ∀ w, |∫ z', U w z' ∂μ| ≤ A := fun w => cen_abs_le_of_L1 hA w
  have hIb : ∀ w, |∫ a, U a w ∂μ| ≤ A := fun w => by
    have e : ∫ a, U a w ∂μ = ∫ a, U w a ∂μ := integral_congr_ae (ae_of_all _ fun a => hsym a w)
    rw [e]
    exact hI w
  have hD := cen_abs_le_outer (A := A) hI
  have hrow : Measurable (fun z' => U z z') := hUm.comp (measurable_const.prodMk measurable_id)
  have hI2 : Integrable (fun z' => U z z' ^ 2) μ :=
    Integrable.of_bound (hrow.pow_const 2).aestronglyMeasurable (S ^ 2)
      (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hUb z z') 2)
  have hgi : Integrable (fun z' => 2 * U z z' ^ 2 + 18 * A ^ 2) μ := (hI2.const_mul 2).add (integrable_const _)
  have hpt : ∀ z', centreKernel μ U z z' ^ 2 ≤ 2 * U z z' ^ 2 + 18 * A ^ 2 := fun z' => by
    have e : centreKernel μ U z z' = U z z' - (∫ a, U z a ∂μ) - (∫ a, U a z' ∂μ) +
        ∫ a, ∫ b, U a b ∂μ ∂μ := rfl
    rw [e]
    exact sq_cen_aux (hI z) (hIb z') hD
  have hint : ∫ z', (2 * U z z' ^ 2 + 18 * A ^ 2) ∂μ = 2 * ∫ z', U z z' ^ 2 ∂μ + 18 * A ^ 2 := by
    rw [integral_add (hI2.const_mul 2) (integrable_const _), integral_const_mul]
    simp
  calc ∫ z', centreKernel μ U z z' ^ 2 ∂μ ≤ ∫ z', (2 * U z z' ^ 2 + 18 * A ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => sq_nonneg _) hgi
          (Filter.Eventually.of_forall hpt)
    _ = 2 * ∫ z', U z z' ^ 2 ∂μ + 18 * A ^ 2 := hint
    _ ≤ 2 * R + 18 * A ^ 2 := by linarith [hR z]

/-- Sup bound of the centred kernel: `|U°| <= 4 S` when `|U| <= S`. -/
theorem cen_sup_le {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ} {S : ℝ}
    (hUb : ∀ a b, |U a b| ≤ S) (z z' : Phase) : |centreKernel μ U z z'| ≤ 4 * S := by
  have hIcol : ∀ w, |∫ a, U a w ∂μ| ≤ S := fun w => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := S) (f := fun a => U a w)
      (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hUb a w)
    simpa [Real.norm_eq_abs] using h
  have hIrow : ∀ w, |∫ a, U w a ∂μ| ≤ S := fun w => by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (C := S) (f := fun a => U w a)
      (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hUb w a)
    simpa [Real.norm_eq_abs] using h
  have hD := cen_abs_le_outer (A := S) hIrow
  unfold centreKernel
  have h1 := abs_le.1 (hIrow z)
  have h2 := abs_le.1 (hIcol z')
  have h3 := abs_le.1 hD
  have h4 := abs_le.1 (hUb z z')
  rw [abs_le]
  constructor <;> linarith

/-- The GLZ hypotheses for the centred kernel of a bounded symmetric kernel with row bounds `A`, `R`. -/
theorem gcen_glz {μ : Measure Phase} [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hUm : Measurable (fun p : Phase × Phase => U p.1 p.2)) {S : ℝ} (hUb : ∀ a b, |U a b| ≤ S)
    (hsym : ∀ a b, U a b = U b a) {A R : ℝ} (hA : ∀ z, ∫ z', |U z z'| ∂μ ≤ A)
    (hR : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ R) (hA0 : 0 ≤ A) :
    Measurable (fun p : Phase × Phase => centreKernel μ U p.1 p.2) ∧
    (∀ z z', centreKernel μ U z z' = centreKernel μ U z' z) ∧
    (∀ z, ∫ z', centreKernel μ U z z' ∂μ = 0) ∧
    CoulombCutoff.HNorm2 μ (centreKernel μ U) ≤ ENNReal.ofReal (Real.sqrt (2 * R + 18 * A ^ 2)) ∧
    CoulombCutoff.opNormL2 μ (centreKernel μ U) ≤ ENNReal.ofReal (Real.sqrt (2 * R + 18 * A ^ 2)) ∧
    CoulombCutoff.rowNorm μ (centreKernel μ U) ≤ ENNReal.ofReal (Real.sqrt (2 * R + 18 * A ^ 2)) ∧
    CoulombCutoff.supNorm (centreKernel μ U) ≤ ENNReal.ofReal (4 * S) := by
  have hmeas : Measurable (fun p : Phase × Phase => centreKernel μ U p.1 p.2) := cen_measurable hUm
  have hR0 : 0 ≤ R := le_trans (integral_nonneg fun z' => sq_nonneg _) (hR 0)
  have hRc : 0 ≤ 2 * R + 18 * A ^ 2 := by nlinarith [sq_nonneg A]
  have hrowm : ∀ z, Measurable (fun z' => centreKernel μ U z z') := fun z =>
    hmeas.comp (measurable_const.prodMk measurable_id)
  have hL1 : ∀ z, ∫ z', |centreKernel μ U z z'| ∂μ ≤ Real.sqrt (2 * R + 18 * A ^ 2) := fun z =>
    thb_l1_le_sqrt (μ := μ) (hrowm z) (fun z' => cen_sup_le hUb z z')
      (cen_sq_gen hUm hUb hsym hA hR z)
  have hL1' : ∀ z', ∫ z, |centreKernel μ U z z'| ∂μ ≤ Real.sqrt (2 * R + 18 * A ^ 2) := fun z' => by
    have e : ∫ z, |centreKernel μ U z z'| ∂μ = ∫ z, |centreKernel μ U z' z| ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => by
        show |centreKernel μ U z z'| = |centreKernel μ U z' z|
        rw [thb_centre_symm U hsym μ z z'])
    rw [e]
    exact hL1 z'
  have hRbd : ∀ z, ∫ z', centreKernel μ U z z' ^ 2 ∂μ ≤ 2 * R + 18 * A ^ 2 :=
    cen_sq_gen hUm hUb hsym hA hR
  have hS : ∀ z z', |centreKernel μ U z z'| ≤ 4 * S := fun z z' => cen_sup_le hUb z z'
  obtain ⟨n1, n2, n3, n4⟩ := CoulombCutoff.glz_norms_of_bounds μ (centreKernel μ U) hmeas (A := Real.sqrt (2 * R + 18 * A ^ 2))
    (R := 2 * R + 18 * A ^ 2) (S := 4 * S) (Real.sqrt_nonneg _) hL1 hL1' hRbd hS
  refine ⟨hmeas, fun z z' => thb_centre_symm U hsym μ z z', fun z => cen_mean_zero hUm hUb z, n1, n2, n3, n4⟩

/-- Exponential tail for the centred remainder `G°`: `glz_tail` with the norms of `gcen_glz`. -/
theorem thb_G_tail {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ t ∈ paddedWindow T pad, ∀ ε r : ℝ, 0 < ε → ε ≤ r → 0 < r → ∀ N : ℕ, 1 ≤ N →
      ∀ q : ℝ, 2 ≤ q → ∀ u : ℝ, 0 < u →
      productLaw f t N {Z : Config N | u ≤ |charge N * pairSum Finset.univ
          (centreKernel (markLaw f t) (thb_G ζ ε r)) Z|} ≤
        ENNReal.ofReal ((Cg * (Real.sqrt q * Real.sqrt (20 * (Real.sqrt r * K)) +
          q * Real.sqrt (20 * (Real.sqrt r * K)) +
          q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (20 * (Real.sqrt r * K)) +
          q ^ 2 / N * (4 * ((∫ s in Ioi (0 : ℝ), coreProfile ζ s) / ε + 1 / r))) / u) ^ q) := by
  obtain ⟨Cg, hCg, hG⟩ := CoulombCutoff.glz_tail
  obtain ⟨K, hK0, hrow⟩ := thb_G_row (T := T) (pad := pad) (C := C) (c := c) hζ
  refine ⟨Cg, hCg, K, hK0, fun f hf t ht ε r hε hεr hr N hN q hq u hu => ?_⟩
  have hprob : IsProbabilityMeasure (markLaw f t) := thb_markLaw_prob hf ht
  have hR0 : 0 ≤ Real.sqrt r * K := mul_nonneg (Real.sqrt_nonneg _) hK0
  have hbd : ∀ a b : Phase, |thb_G ζ ε r a b| ≤ (∫ s in Ioi (0 : ℝ), coreProfile ζ s) / ε + 1 / r :=
    fun a b => thb_G_bound hζ hε hr a b
  have hS0 : 0 ≤ (∫ s in Ioi (0 : ℝ), coreProfile ζ s) / ε + 1 / r :=
    (abs_nonneg _).trans (hbd 0 0)
  have hL1 : ∀ z : Phase, ∫ a, |thb_G ζ ε r z a| ∂(markLaw f t) ≤ Real.sqrt (Real.sqrt r * K) :=
    fun z => thb_l1_le_sqrt (μ := markLaw f t) (thb_G_meas_left hζ hε r z)
      (fun a => hbd z a) (hrow f hf ε r hε hεr hr t ht z)
  have hsq : ∀ z : Phase, ∫ a, thb_G ζ ε r z a ^ 2 ∂(markLaw f t) ≤ Real.sqrt r * K :=
    hrow f hf ε r hε hεr hr t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := gcen_glz (μ := markLaw f t) (thb_G_meas hζ hε r) hbd
    (fun a b => thb_G_symm ζ ε r a b) (A := Real.sqrt (Real.sqrt r * K)) (R := Real.sqrt r * K) hL1 hsq
    (Real.sqrt_nonneg _)
  have hRc : 2 * (Real.sqrt r * K) + 18 * Real.sqrt (Real.sqrt r * K) ^ 2 = 20 * (Real.sqrt r * K) := by
    rw [Real.sq_sqrt hR0]
    ring
  rw [hRc] at h4 h5 h6
  have hs0 : 0 ≤ Real.sqrt (20 * (Real.sqrt r * K)) := Real.sqrt_nonneg _
  have key := hG (markLaw f t) (centreKernel (markLaw f t) (thb_G ζ ε r)) h1 h2 h3 hs0 hs0 hs0
    (mul_nonneg (by norm_num) hS0) h4 h5 h6 h7 N hN q hq u hu
  have hprod : productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t) := rfl
  have hset : {Z : Config N | u ≤ |charge N * pairSum Finset.univ
      (centreKernel (markLaw f t) (thb_G ζ ε r)) Z|} =
      {Z : Config N | u ≤ |(N : ℝ)⁻¹ *
        ∑ i, ∑ j ∈ Finset.Ioi i, centreKernel (markLaw f t) (thb_G ζ ε r) (Z i) (Z j)|} := by
    ext Z
    simp only [Set.mem_setOf_eq, thb_pairSum_eq]
  rw [hprod, hset]
  exact key

end ChaosF
