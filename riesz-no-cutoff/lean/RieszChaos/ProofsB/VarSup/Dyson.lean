module

public import RieszChaos.ProofsB.VarSup.Powers
public import RieszChaos.ProofsB.VarSup.RealSquare

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- The nonnegative time-ordered kernels, indexed by predecessor. -/
noncomputable def varSupDyson {X : Type} [MeasurableSpace X] (μ : Measure X)
    (K : ℝ → X → X → ℝ≥0∞) : ℕ → ℝ → X → X → ℝ≥0∞
  | 0 => varSupP K
  | n+1 => fun t x z => ∫⁻ s in Icc 0 t, ∫⁻ y, K s x y * varSupDyson μ K n s y z ∂μ

private theorem varSupDyson_time_meas {X : Type} [MeasurableSpace X]
    (F : ℝ → X → X → ℝ≥0∞)
    (hf : Measurable (fun p : ℝ × X × X => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × X × X => ∫⁻ s in Icc 0 p.1, F s p.2.1 p.2.2) := by
  let E : Set ((ℝ × X × X) × ℝ) := {p | p.2 ∈ Icc 0 p.1.1}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)
  let G (p : (ℝ × X × X) × ℝ) := F p.2 p.1.2.1 p.1.2.2
  have hG : Measurable G := hf.comp (measurable_snd.prodMk measurable_fst.snd)
  have hm : Measurable (fun p : ℝ × X × X => ∫⁻ s : ℝ, E.indicator G (p,s)) :=
    (hG.indicator hE).lintegral_prod_right'
  convert hm using 1
  funext p
  rw [← lintegral_indicator measurableSet_Icc]
  exact lintegral_congr fun s => by
    by_cases hs : s ∈ Icc 0 p.1
    · rw [indicator_of_mem hs, indicator_of_mem (show (p,s) ∈ E from hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (show (p,s) ∉ E from hs)]

theorem varSupDyson_meas {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (n : ℕ) :
    Measurable (fun p : ℝ × X × X => varSupDyson μ K n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact varSupDyson_time_meas K h.meas
  | succ n ih =>
    let F (s : ℝ) (x z : X) := ∫⁻ y, K s x y * varSupDyson μ K n s y z ∂μ
    have hf : Measurable (fun p : (ℝ × X × X) × X =>
        K p.1.1 p.1.2.1 p.2 * varSupDyson μ K n p.1.1 p.2 p.1.2.2) :=
      (h.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
        (ih.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
    exact varSupDyson_time_meas F hf.lintegral_prod_right'

theorem varSupDyson_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x z : X) :
    varSupDyson μ K n t x z ≤ varSupPower μ (varSupP K T) n x z := by
  induction n generalizing t x z with
  | zero =>
    exact lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl
  | succ n ih =>
    let P := varSupP K T
    let Q := varSupPower μ P n
    let ν := (volume : Measure ℝ).restrict (Icc 0 T)
    have hP : Measurable (Function.uncurry P) := varSupKernel_integral_meas ν K h.meas
    have hQ : Measurable (Function.uncurry Q) := varSupPower_meas μ P hP n
    have hKx : Measurable (fun p : ℝ × X => K p.1 x p.2) :=
      h.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hQz : Measurable (fun y => Q y z) := hQ.comp (measurable_id.prodMk measurable_const)
    have hf : Measurable (fun p : ℝ × X => K p.1 x p.2 * Q p.2 z) :=
      hKx.mul (hQz.comp measurable_snd)
    change (∫⁻ s in Icc 0 t, ∫⁻ y, K s x y * varSupDyson μ K n s y z ∂μ) ≤
      ∫⁻ y, P x y * Q y z ∂μ
    calc
      _ ≤ ∫⁻ s in Icc 0 t, ∫⁻ y, K s x y * Q y z ∂μ :=
        setLIntegral_mono' measurableSet_Icc fun s hs =>
          lintegral_mono fun y => mul_le_mul_right (ih (Icc_subset_Icc le_rfl ht.2 hs) y z) _
      _ ≤ ∫⁻ s, ∫⁻ y, K s x y * Q y z ∂μ ∂ν :=
        lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl
      _ = ∫⁻ y, ∫⁻ s, K s x y * Q y z ∂ν ∂μ := lintegral_lintegral_swap hf.aemeasurable
      _ = _ := lintegral_congr fun y =>
        lintegral_mul_const _ (hKx.comp (measurable_id.prodMk measurable_const))

end RieszChaos.ProofsB
