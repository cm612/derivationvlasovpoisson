module

public import RieszChaos.ProofsB.VarSup.Dyson

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- The signed time-ordered kernels, indexed by predecessor. -/
noncomputable def varSupSignedDyson {X : Type} [MeasurableSpace X] (μ : Measure X)
    (A : ℝ → X → X → ℝ) : ℕ → ℝ → X → X → ℝ
  | 0 => fun t x z => ∫ s in Icc 0 t, A s x z
  | n+1 => fun t x z => ∫ s in Icc 0 t, ∫ y, A s x y * varSupSignedDyson μ A n s y z ∂μ

private theorem varSupSignedDyson_time_meas {X : Type} [MeasurableSpace X]
    (F : ℝ → X → X → ℝ) (hf : Measurable (fun p : ℝ × X × X => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × X × X => ∫ s in Icc 0 p.1, F s p.2.1 p.2.2) := by
  let E : Set ((ℝ × X × X) × ℝ) := {p | p.2 ∈ Icc 0 p.1.1}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  let G (p : (ℝ × X × X) × ℝ) := F p.2 p.1.2.1 p.1.2.2
  have hG : Measurable G := hf.comp (measurable_snd.prodMk measurable_fst.snd)
  have hm : Measurable (fun p : ℝ × X × X => ∫ s : ℝ, E.indicator G (p,s)) :=
    (hG.indicator hE).stronglyMeasurable.integral_prod_right'.measurable
  convert hm using 1
  funext p
  rw [← integral_indicator measurableSet_Icc]
  congr 1

theorem varSupSignedDyson_meas {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (A : ℝ → X → X → ℝ)
    (hA : Measurable (fun p : ℝ × X × X => A p.1 p.2.1 p.2.2)) (n : ℕ) :
    Measurable (fun p : ℝ × X × X => varSupSignedDyson μ A n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact varSupSignedDyson_time_meas A hA
  | succ n ih =>
    let F (s : ℝ) (x z : X) := ∫ y, A s x y * varSupSignedDyson μ A n s y z ∂μ
    have hf : Measurable (fun p : (ℝ × X × X) × X =>
        A p.1.1 p.1.2.1 p.2 * varSupSignedDyson μ A n p.1.1 p.2 p.1.2.2) :=
      (hA.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
        (ih.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
    exact varSupSignedDyson_time_meas F hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem varSup_integral_abs {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    ENNReal.ofReal |∫ x, f x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |f x| ∂μ := by
  simpa only [Real.eNorm_eq_ofReal_abs] using
    (eNorm_integral_le_lintegral_eNorm (μ := μ) f)

theorem varSupSignedDyson_le {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (A : ℝ → X → X → ℝ) (D : ℝ≥0∞) (hD : D < ⊤)
    (hA : ∀ s ∈ Icc 0 T, ∀ x y, ENNReal.ofReal |A s x y| ≤ D * K s x y)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) (x z : X) :
    ENNReal.ofReal |varSupSignedDyson μ A n t x z| ≤
      D^(n+1) * varSupPower μ (varSupP K T) n x z := by
  have hv (m : ℕ) {u : ℝ} (hu : u ∈ Icc 0 T) (x z : X) :
      ENNReal.ofReal |varSupSignedDyson μ A m u x z| ≤ D^(m+1) * varSupDyson μ K m u x z := by
    induction m generalizing u x z with
    | zero =>
      change ENNReal.ofReal |∫ s in Icc 0 u, A s x z| ≤ D^1 * varSupP K u x z
      rw [pow_one]
      refine (varSup_integral_abs _ _).trans ?_
      unfold varSupP
      rw [← lintegral_const_mul' D _ hD.ne]
      exact setLIntegral_mono' measurableSet_Icc fun s hs =>
        hA s (Icc_subset_Icc le_rfl hu.2 hs) x z
    | succ m ih =>
      let c := D^(m+1+1)
      have hc : c ≠ ⊤ := (ENNReal.pow_lt_top hD).ne
      let F (s : ℝ) (y : X) := K s x y * varSupDyson μ K m s y z
      let G (s : ℝ) (y : X) := A s x y * varSupSignedDyson μ A m s y z
      change ENNReal.ofReal |∫ s in Icc 0 u, ∫ y, G s y ∂μ| ≤ c * ∫⁻ s in Icc 0 u, ∫⁻ y, F s y ∂μ
      refine (varSup_integral_abs _ _).trans ?_
      rw [← lintegral_const_mul' c _ hc]
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      have hs' := Icc_subset_Icc le_rfl hu.2 hs
      refine (varSup_integral_abs _ _).trans ?_
      rw [← lintegral_const_mul' c _ hc]
      apply lintegral_mono
      intro y
      change ENNReal.ofReal |A s x y * varSupSignedDyson μ A m s y z| ≤
        c * (K s x y * varSupDyson μ K m s y z)
      rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      refine (mul_le_mul' (hA s hs' x y) (ih hs' y z)).trans_eq ?_
      unfold c
      rw [pow_succ' D (m+1)]
      ac_rfl
  exact (hv n ht x z).trans (mul_le_mul_right (varSupDyson_le h n ht x z) _)

end RieszChaos.ProofsB
