module

public import RieszChaos.ProofsB.SoftReverse.Sde3Gen
public import RieszChaos.ProofsB.SoftReverse.Sde3Pdiff
public import RieszChaos.ProofsB.SoftReverse.SdoDefs

/-! # Linearity of the error functional `sdeErr` in its kernel (prefix `sds1_`, step F1)

For `C¹` kernels `Q₁, Q₂` with bounded values, `sdeErr s (Q₁ - Q₂) ξ = sdeErr s Q₁ ξ - sdeErr s Q₂ ξ`,
and `sdeErr s 0 ξ = 0`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- A bounded continuous function on a finite measure space is integrable. -/
lemma sds1_integrable_of_bdd {μ : Measure Phase} [IsFiniteMeasure μ] {f : Phase → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM x)

/-- Product bound for absolute values. -/
lemma sds1_abs_mul_le {a b A B' : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B') : |a| * |b| ≤ A * B' :=
  mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- The spatial derivative is linear in the kernel. -/
lemma sds1_sdeD1_sub {Q1 Q2 : Phase → Phase → ℝ}
    (hQ1 : ContDiff ℝ 1 (fun p : Phase × Phase => Q1 p.1 p.2))
    (hQ2 : ContDiff ℝ 1 (fun p : Phase × Phase => Q2 p.1 p.2)) (z w : Phase) :
    sdeD1 (fun a b => Q1 a b - Q2 a b) z w = sdeD1 Q1 z w - sdeD1 Q2 z w := by
  have hdf1 : DifferentiableAt ℝ (fun p : Phase × Phase => Q1 p.1 p.2) (z, w) :=
    hQ1.differentiable one_ne_zero (z, w)
  have hdf2 : DifferentiableAt ℝ (fun p : Phase × Phase => Q2 p.1 p.2) (z, w) :=
    hQ2.differentiable one_ne_zero (z, w)
  have hfw : DifferentiableAt ℝ (fun a : Phase => ((a, w) : Phase × Phase)) z := by fun_prop
  have hd1 : DifferentiableAt ℝ (fun a : Phase => Q1 a w) z :=
    DifferentiableAt.comp (g := fun p : Phase × Phase => Q1 p.1 p.2)
      (f := fun a : Phase => ((a, w) : Phase × Phase)) z hdf1 hfw
  have hd2 : DifferentiableAt ℝ (fun a : Phase => Q2 a w) z :=
    DifferentiableAt.comp (g := fun p : Phase × Phase => Q2 p.1 p.2)
      (f := fun a : Phase => ((a, w) : Phase × Phase)) z hdf2 hfw
  unfold sdeD1
  exact fderiv_sub hd1 hd2

/-- Integrability of the integrand of `sdeTQ`. -/
lemma sds1_integrable_TQ {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ}
    {s B : ℝ} (hWc : Continuous (fun p : Phase × Phase => W s p.1 p.2))
    (hWB : ∀ a b, |W s a b| ≤ B) {Q : Phase → Phase → ℝ}
    (hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2)) {M : ℝ} (hQB : ∀ a b, |Q a b| ≤ M)
    (z z' : Phase) :
    Integrable (fun w => W s w z * Q w z' + Q z w * W s w z') μ := by
  have h1 : Continuous (fun w : Phase => W s w z) := hWc.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous (fun w : Phase => Q w z') := hQc.comp (continuous_id.prodMk continuous_const)
  have h3 : Continuous (fun w : Phase => Q z w) := hQc.comp (continuous_const.prodMk continuous_id)
  have h4 : Continuous (fun w : Phase => W s w z') := hWc.comp (continuous_id.prodMk continuous_const)
  refine sds1_integrable_of_bdd ((h1.mul h2).add (h3.mul h4)) (M := B * M + M * B) fun w => ?_
  calc |W s w z * Q w z' + Q z w * W s w z'|
      ≤ |W s w z * Q w z'| + |Q z w * W s w z'| := abs_add_le _ _
    _ = |W s w z| * |Q w z'| + |Q z w| * |W s w z'| := by rw [abs_mul, abs_mul]
    _ ≤ B * M + M * B :=
        add_le_add (sds1_abs_mul_le (hWB w z) (hQB w z')) (sds1_abs_mul_le (hQB z w) (hWB w z'))

/-- The symmetrised kernel `sdeTQ` is linear in the kernel. -/
lemma sds1_TQ_sub {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ}
    {s B : ℝ} (hWc : Continuous (fun p : Phase × Phase => W s p.1 p.2))
    (hWB : ∀ a b, |W s a b| ≤ B) {Q1 Q2 : Phase → Phase → ℝ}
    (hQ1c : Continuous (fun p : Phase × Phase => Q1 p.1 p.2)) {M1 : ℝ} (hQ1B : ∀ a b, |Q1 a b| ≤ M1)
    (hQ2c : Continuous (fun p : Phase × Phase => Q2 p.1 p.2)) {M2 : ℝ} (hQ2B : ∀ a b, |Q2 a b| ≤ M2)
    (z z' : Phase) :
    sdeTQ μ W s (fun a b => Q1 a b - Q2 a b) z z' = sdeTQ μ W s Q1 z z' - sdeTQ μ W s Q2 z z' := by
  unfold sdeTQ
  rw [← integral_sub (sds1_integrable_TQ hWc hWB hQ1c (M := M1) hQ1B z z')
    (sds1_integrable_TQ hWc hWB hQ2c (M := M2) hQ2B z z')]
  congr 1
  funext w
  dsimp only
  ring

/-- Inner integrals of the last term of `sdeErr` are bounded and strongly measurable. -/
lemma sds1_dbl_sub {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ}
    {s B : ℝ} (hWc : Continuous (fun p : Phase × Phase => W s p.1 p.2))
    (hWB : ∀ a b, |W s a b| ≤ B) {Q1 Q2 : Phase → Phase → ℝ}
    (hQ1c : Continuous (fun p : Phase × Phase => Q1 p.1 p.2)) {M1 : ℝ} (hQ1B : ∀ a b, |Q1 a b| ≤ M1)
    (hQ2c : Continuous (fun p : Phase × Phase => Q2 p.1 p.2)) {M2 : ℝ} (hQ2B : ∀ a b, |Q2 a b| ≤ M2) :
    ∫ z, (∫ z', (Q1 z z' - Q2 z z') * W s z z' ∂μ) ∂μ
      = (∫ z, (∫ z', Q1 z z' * W s z z' ∂μ) ∂μ) - ∫ z, (∫ z', Q2 z z' * W s z z' ∂μ) ∂μ := by
  have hF : ∀ {Q : Phase → Phase → ℝ}, Continuous (fun p : Phase × Phase => Q p.1 p.2) →
      Continuous (fun p : Phase × Phase => Q p.1 p.2 * W s p.1 p.2) := fun hQ => hQ.mul hWc
  have hint : ∀ {Q : Phase → Phase → ℝ}, Continuous (fun p : Phase × Phase => Q p.1 p.2) →
      ∀ {M : ℝ}, (∀ a b, |Q a b| ≤ M) → ∀ z : Phase,
      Integrable (fun z' => Q z z' * W s z z') μ := by
    intro Q hQ M hQB z
    refine sds1_integrable_of_bdd (M := M * B) ?_ ?_
    · exact (hQ.comp (continuous_const.prodMk continuous_id)).mul
        (hWc.comp (continuous_const.prodMk continuous_id))
    · intro z'
      rw [abs_mul]
      exact sds1_abs_mul_le (hQB z z') (hWB z z')
  have hmeas : ∀ {Q : Phase → Phase → ℝ}, Continuous (fun p : Phase × Phase => Q p.1 p.2) →
      ∀ {M : ℝ}, (∀ a b, |Q a b| ≤ M) →
      Integrable (fun z => ∫ z', Q z z' * W s z z' ∂μ) μ := by
    intro Q hQ M hQB
    have hsm : StronglyMeasurable (fun z : Phase => ∫ z', Q z z' * W s z z' ∂μ) :=
      StronglyMeasurable.integral_prod_right (f := fun z z' => Q z z' * W s z z')
        (hF hQ).stronglyMeasurable
    refine Integrable.of_bound hsm.aestronglyMeasurable (M * B) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    refine sde3_abs_integral_le μ (fun z' => ?_)
    rw [abs_mul]
    exact sds1_abs_mul_le (hQB z z') (hWB z z')
  have hin : ∀ z : Phase, ∫ z', (Q1 z z' - Q2 z z') * W s z z' ∂μ
      = (∫ z', Q1 z z' * W s z z' ∂μ) - ∫ z', Q2 z z' * W s z z' ∂μ := by
    intro z
    simp_rw [sub_mul]
    exact integral_sub (hint hQ1c hQ1B z) (hint hQ2c hQ2B z)
  simp_rw [hin]
  exact integral_sub (hmeas hQ1c hQ1B) (hmeas hQ2c hQ2B)

/-- `sdeErr` is linear in the kernel. -/
theorem sds1_sdeErr_sub {N : ℕ} {χ : ℝ → ℝ} {d : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} {s B : ℝ} (hWc : Continuous (fun p : Phase × Phase => W s p.1 p.2))
    (hWB : ∀ a b, |W s a b| ≤ B) {Q1 Q2 : Phase → Phase → ℝ}
    (hQ1 : ContDiff ℝ 1 (fun p : Phase × Phase => Q1 p.1 p.2)) {M1 : ℝ}
    (hQ1B : ∀ a b, |Q1 a b| ≤ M1)
    (hQ2 : ContDiff ℝ 1 (fun p : Phase × Phase => Q2 p.1 p.2)) {M2 : ℝ}
    (hQ2B : ∀ a b, |Q2 a b| ≤ M2) (ξ : Config N) :
    sdeErr χ d g Φ μ W s (fun a b => Q1 a b - Q2 a b) ξ
      = sdeErr χ d g Φ μ W s Q1 ξ - sdeErr χ d g Φ μ W s Q2 ξ := by
  unfold sdeErr
  simp only [sds1_sdeD1_sub hQ1 hQ2, sub_apply, Finset.sum_sub_distrib]
  have hTQ : sdeTQ μ W s (fun a b => Q1 a b - Q2 a b)
      = fun a b => sdeTQ μ W s Q1 a b - sdeTQ μ W s Q2 a b :=
    funext fun a => funext fun b =>
      sds1_TQ_sub hWc hWB hQ1.continuous hQ1B hQ2.continuous hQ2B a b
  rw [hTQ, sde3_pKA_sub, sds1_dbl_sub hWc hWB hQ1.continuous hQ1B hQ2.continuous hQ2B]
  ring

/-- `sdeErr` vanishes for the zero kernel. -/
lemma sds1_sdeErr_zero {N : ℕ} {χ : ℝ → ℝ} {d : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ} {s : ℝ}
    (ξ : Config N) :
    sdeErr χ d g Φ μ W s (fun _ _ => 0) ξ = 0 := by
  simp [sdeErr, sdeD1, sdeTQ, pairKernelAverage]

end RieszChaos.ProofsB
