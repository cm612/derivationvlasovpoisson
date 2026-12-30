module

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.IndAPi
public import RieszChaos.ProofsB.S10.R1.R1FubiniCore

@[expose] public section
/-!
# Product-law Fubini engine for the S10 `r = 1` row

* `lintegral_productLaw_marginal`: change of variables for an injective
  family of labels under `productLaw = Measure.pi`.
* `lintegral_pi3_eq_iterated`, `lintegral_pi4_eq_iterated`: expansion of a
  finite product-measure lintegral into nested one-particle integrals.
* abstract star and chain bounds used on the distinct-index sectors.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB
lemma measurable_uncurry_comp {X : Type*} [MeasurableSpace X]
    {f : Phase → Phase → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    {u v : X → Phase} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => f (u x) (v x)) := by
  have h := hf.comp (hu.prodMk hv)
  simpa [Function.uncurry, Function.comp_def] using h

lemma measurable_uncurry3_comp {X : Type*} [MeasurableSpace X]
    {F : Phase → Phase → Phase → ℝ≥0∞}
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2))
    {u v w : X → Phase} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => F (u x) (v x) (w x)) := by
  have h := hF.comp (hu.prodMk (hv.prodMk hw))
  simpa [Function.uncurry, Function.comp_def] using h

lemma star1_iterated_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (w : Phase → ℝ≥0∞) (f : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w) (hf : Measurable (Function.uncurry f))
    {A C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂μ ≤ C)
    (hfA : ∀ c : Phase, ∫⁻ z : Phase, f z c ∂μ ≤ A) :
    ∫⁻ c : Phase, ∫⁻ z : Phase, w c * f z c ∂μ ∂μ ≤ C * A := by
  have hfmeas : ∀ c, Measurable (fun z => f z c) := fun c =>
    hf.comp (measurable_id.prodMk measurable_const)
  calc ∫⁻ c, ∫⁻ z, w c * f z c ∂μ ∂μ
      ≤ ∫⁻ c, w c * A ∂μ := by
        refine lintegral_mono fun c => ?_
        rw [lintegral_const_mul _ (hfmeas c)]
        exact mul_le_mul_of_nonneg_left (hfA c) zero_le
    _ ≤ C * A := by
        rw [lintegral_mul_const _ hw]
        exact mul_le_mul_of_nonneg_right hwint zero_le

lemma triangle3_iterated_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (G : Phase → Phase → ℝ≥0∞) (F : Phase → Phase → Phase → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G))
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2))
    {A B : ℝ≥0∞}
    (hGint : ∀ x0 : Phase, ∫⁻ x1 : Phase, G x1 x0 ∂μ ≤ B)
    (hFint : ∀ x0 x1 : Phase, ∫⁻ x2 : Phase, F x2 x1 x0 ∂μ ≤ A) :
    ∫⁻ x0 : Phase, ∫⁻ x1 : Phase, ∫⁻ x2 : Phase,
      G x1 x0 * F x2 x1 x0 ∂μ ∂μ ∂μ ≤ A * B := by
  have hGmeas : ∀ x0, Measurable (fun z => G z x0) := fun x0 =>
    hG.comp (measurable_id.prodMk measurable_const)
  have hFmeas : ∀ x0 x1, Measurable (fun z => F z x1 x0) := fun x0 x1 =>
    hF.comp ((measurable_id).prodMk ((measurable_const).prodMk measurable_const))
  calc ∫⁻ x0, ∫⁻ x1, ∫⁻ x2, G x1 x0 * F x2 x1 x0 ∂μ ∂μ ∂μ
      ≤ ∫⁻ x0, ∫⁻ x1, G x1 x0 * A ∂μ ∂μ := by
        refine lintegral_mono fun x0 => lintegral_mono fun x1 => ?_
        rw [lintegral_const_mul _ (hFmeas x0 x1)]
        exact mul_le_mul_of_nonneg_left (hFint x0 x1) zero_le
    _ ≤ ∫⁻ x0, A * B ∂μ := by
        refine lintegral_mono fun x0 => ?_
        have h2 : (fun x1 => G x1 x0 * A) = fun x1 => A * G x1 x0 := by
          funext x1; ac_rfl
        rw [h2, lintegral_const_mul _ (hGmeas x0)]
        calc A * ∫⁻ x1, G x1 x0 ∂μ ≤ A * B :=
              mul_le_mul_of_nonneg_left (hGint x0) zero_le
          _ = A * B := rfl
    _ = A * B := by
        rw [lintegral_const, measure_univ]
        simp

/-! ## Multiplicativity over independent coordinates in `Measure.pi` -/

lemma lintegral_pi3_star2_le (μ : Measure Phase) [IsProbabilityMeasure μ]
    (w : Phase → ℝ≥0∞) (f h : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w) (hf : Measurable (Function.uncurry f))
    (hh : Measurable (Function.uncurry h))
    {A B C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂μ ≤ C)
    (hfA : ∀ c : Phase, ∫⁻ z : Phase, f z c ∂μ ≤ A)
    (hhB : ∀ c : Phase, ∫⁻ z : Phase, h z c ∂μ ≤ B) :
    ∫⁻ x : Fin 3 → Phase,
      w (x 0) * f (x 1) (x 0) * h (x 2) (x 0) ∂(Measure.pi fun _ : Fin 3 => μ) ≤
      C * A * B := by
  have hmeas : Measurable (fun x : Fin 3 → Phase =>
      w (x 0) * f (x 1) (x 0) * h (x 2) (x 0)) := by
    have h1 : Measurable (fun x : Fin 3 → Phase => w (x 0)) :=
      hw.comp (measurable_pi_apply 0)
    have h2 : Measurable (fun x : Fin 3 → Phase => f (x 1) (x 0)) :=
      measurable_uncurry_comp hf (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h3 : Measurable (fun x : Fin 3 → Phase => h (x 2) (x 0)) :=
      measurable_uncurry_comp hh (measurable_pi_apply 2) (measurable_pi_apply 0)
    exact (h1.mul h2).mul h3
  rw [lintegral_pi3_iterated μ _ hmeas]
  have heq : (fun c z1 z2 => w c * f z1 c * h z2 c) =
      fun c z1 z2 => w c * f z1 c * h z2 c := rfl
  exact star2_iterated_le w f h hw hf hh hwint hfA hhB

lemma lintegral_pi4_star3_le (μ : Measure Phase) [IsProbabilityMeasure μ]
    (w : Phase → ℝ≥0∞) (f h k : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w) (hf : Measurable (Function.uncurry f))
    (hh : Measurable (Function.uncurry h))
    (hk : Measurable (Function.uncurry k))
    {A B D C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂μ ≤ C)
    (hfA : ∀ c : Phase, ∫⁻ z : Phase, f z c ∂μ ≤ A)
    (hhB : ∀ c : Phase, ∫⁻ z : Phase, h z c ∂μ ≤ B)
    (hkD : ∀ c : Phase, ∫⁻ z : Phase, k z c ∂μ ≤ D) :
    ∫⁻ x : Fin 4 → Phase,
      w (x 0) * f (x 1) (x 0) * h (x 2) (x 0) * k (x 3) (x 0)
        ∂(Measure.pi fun _ : Fin 4 => μ) ≤ C * A * B * D := by
  have hmeas : Measurable (fun x : Fin 4 → Phase =>
      w (x 0) * f (x 1) (x 0) * h (x 2) (x 0) * k (x 3) (x 0)) := by
    have h1 : Measurable (fun x : Fin 4 → Phase => w (x 0)) :=
      hw.comp (measurable_pi_apply 0)
    have h2 : Measurable (fun x : Fin 4 → Phase => f (x 1) (x 0)) :=
      measurable_uncurry_comp hf (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h3 : Measurable (fun x : Fin 4 → Phase => h (x 2) (x 0)) :=
      measurable_uncurry_comp hh (measurable_pi_apply 2) (measurable_pi_apply 0)
    have h4 : Measurable (fun x : Fin 4 → Phase => k (x 3) (x 0)) :=
      measurable_uncurry_comp hk (measurable_pi_apply 3) (measurable_pi_apply 0)
    exact ((h1.mul h2).mul h3).mul h4
  rw [lintegral_pi4_iterated μ _ hmeas]
  exact star3_iterated_le w f h k hw hf hh hk hwint hfA hhB hkD

lemma lintegral_pi4_chain_le (μ : Measure Phase) [IsProbabilityMeasure μ]
    (f g k : Phase → Phase → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (hk : Measurable (Function.uncurry k))
    {A B C : ℝ≥0∞}
    (hfA : ∀ x0 : Phase, ∫⁻ x1 : Phase, f x0 x1 ∂μ ≤ A)
    (hgB : ∀ x1 : Phase, ∫⁻ x2 : Phase, g x1 x2 ∂μ ≤ B)
    (hkC : ∀ x2 : Phase, ∫⁻ x3 : Phase, k x2 x3 ∂μ ≤ C) :
    ∫⁻ x : Fin 4 → Phase,
      f (x 0) (x 1) * g (x 1) (x 2) * k (x 2) (x 3)
        ∂(Measure.pi fun _ : Fin 4 => μ) ≤ A * B * C := by
  have hmeas : Measurable (fun x : Fin 4 → Phase =>
      f (x 0) (x 1) * g (x 1) (x 2) * k (x 2) (x 3)) := by
    have h1 : Measurable (fun x : Fin 4 → Phase => f (x 0) (x 1)) :=
      measurable_uncurry_comp hf (measurable_pi_apply 0) (measurable_pi_apply 1)
    have h2 : Measurable (fun x : Fin 4 → Phase => g (x 1) (x 2)) :=
      measurable_uncurry_comp hg (measurable_pi_apply 1) (measurable_pi_apply 2)
    have h3 : Measurable (fun x : Fin 4 → Phase => k (x 2) (x 3)) :=
      measurable_uncurry_comp hk (measurable_pi_apply 2) (measurable_pi_apply 3)
    exact (h1.mul h2).mul h3
  rw [lintegral_pi4_iterated μ _ hmeas]
  exact chain4_iterated_le f g k hf hg hk hfA hgB hkC

lemma lintegral_pi3_triangle_le (μ : Measure Phase) [IsProbabilityMeasure μ]
    (G : Phase → Phase → ℝ≥0∞) (F : Phase → Phase → Phase → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G))
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2))
    {A B : ℝ≥0∞}
    (hGint : ∀ x0 : Phase, ∫⁻ x1 : Phase, G x1 x0 ∂μ ≤ B)
    (hFint : ∀ x0 x1 : Phase, ∫⁻ x2 : Phase, F x2 x1 x0 ∂μ ≤ A) :
    ∫⁻ x : Fin 3 → Phase,
      G (x 1) (x 0) * F (x 2) (x 1) (x 0) ∂(Measure.pi fun _ : Fin 3 => μ) ≤ A * B := by
  have hmeas : Measurable (fun x : Fin 3 → Phase =>
      G (x 1) (x 0) * F (x 2) (x 1) (x 0)) := by
    have h1 : Measurable (fun x : Fin 3 → Phase => G (x 1) (x 0)) :=
      measurable_uncurry_comp hG (measurable_pi_apply 1) (measurable_pi_apply 0)
    have h2 : Measurable (fun x : Fin 3 → Phase => F (x 2) (x 1) (x 0)) :=
      measurable_uncurry3_comp hF (measurable_pi_apply 2) (measurable_pi_apply 1)
        (measurable_pi_apply 0)
    exact h1.mul h2
  rw [lintegral_pi3_iterated μ _ hmeas]
  exact triangle3_iterated_le G F hG hF hGint hFint

lemma lintegral_pi2_left_le (μ : Measure Phase) [IsProbabilityMeasure μ]
    (f : Phase → Phase → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    {A : ℝ≥0∞} (hfA : ∀ c : Phase, ∫⁻ z : Phase, f z c ∂μ ≤ A) :
    ∫⁻ x : Fin 2 → Phase, f (x 1) (x 0) ∂(Measure.pi fun _ : Fin 2 => μ) ≤ A := by
  have hmeas : Measurable (fun x : Fin 2 → Phase => f (x 1) (x 0)) :=
    measurable_uncurry_comp hf (measurable_pi_apply 1) (measurable_pi_apply 0)
  rw [lintegral_pi2_iterated μ _ hmeas]
  calc ∫⁻ c, ∫⁻ z, f z c ∂μ ∂μ ≤ ∫⁻ c, A ∂μ := by
        refine lintegral_mono fun c => hfA c
    _ = A := by rw [lintegral_const, measure_univ, mul_one]

end RieszChaos.ProofsB.S10.R1
