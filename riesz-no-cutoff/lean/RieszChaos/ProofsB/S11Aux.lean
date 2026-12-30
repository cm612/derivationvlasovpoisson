module

public import RieszChaos.ProofsB.S11Det
public import RieszChaos.ProofsB.S11Scale
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Elementary integral comparison -/

lemma integral_le_of_pointwise_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hfg
  · rw [integral_undef hf]
    exact integral_nonneg (fun x => hg0 x)

lemma intervalIntegral_le_of_pointwise_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ u ∈ Set.Icc a b, f u ≤ g u) (hg0 : ∀ u ∈ Set.Icc a b, 0 ≤ g u)
    (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on hab hf hg hfg
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hab hg0

/-! ## The good-event indicator -/

lemma goodInd_mem_Icc {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (Z : Config N) :
    0 ≤ goodInd α T f χ flow s N Z ∧ goodInd α T f χ flow s N Z ≤ 1 := by
  unfold goodInd
  split_ifs <;> norm_num

lemma goodInd_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z}) :
    Measurable (goodInd α T f χ flow s N) := by
  classical
  unfold goodInd
  exact Measurable.ite hmeas measurable_const measurable_const

lemma goodInd_mul_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    {F : Config N → ℝ} (hF : Integrable F (productLaw f s N)) :
    Integrable (fun Z => goodInd α T f χ flow s N Z * F Z) (productLaw f s N) := by
  have hgm : AEStronglyMeasurable (goodInd α T f χ flow s N) (productLaw f s N) :=
    (goodInd_measurable hmeas).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂(productLaw f s N), ‖goodInd α T f χ flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (goodInd_mem_Icc Z).1]
    exact (goodInd_mem_Icc Z).2
  have := hF.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

lemma one_sub_goodInd_mul_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    {F : Config N → ℝ} (hF : Integrable F (productLaw f s N)) :
    Integrable (fun Z => (1 - goodInd α T f χ flow s N Z) * F Z) (productLaw f s N) := by
  have hgm : AEStronglyMeasurable (fun Z : Config N => 1 - goodInd α T f χ flow s N Z)
      (productLaw f s N) :=
    (measurable_const.sub (goodInd_measurable hmeas)).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂(productLaw f s N), ‖1 - goodInd α T f χ flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    have h := goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (flow := flow) (s := s) (N := N) Z
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have := hF.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

/-! ## The offset integral of `(a+u)^{-1+d}` -/

/-- In the Coulomb row (`d = 0`), for every `η > 0` the offset integral of
`(a+u)^{-1}` is `O_*(1)` (the logarithm is absorbed by `N^η`). -/
lemma eventually_integral_rpow_zero_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd0 : (row.d : ℝ) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∫ u in (0 : ℝ)..(signH row N),
        (signA row N + u) ^ (-1 + (row.d : ℝ)) ≤
      C * (N : ℝ) ^ η * (signH row N) ^ (row.d : ℝ) := by
  refine ⟨2 * (2 : ℝ) ^ (η / 2) / η, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hh : 0 < signH row N := signH_pos'' row hN
  have hah : signA row N ≤ signH row N := by
    have h1 := signA_le_signRstar' row hrow hN
    have h2 := signRstar_le_signH row hrow hN
    exact le_trans h1 h2
  have hval := intervalIntegral_rpow_zero (a := signA row N) (h := signH row N) ha hh
  have hd0' : (-1 + (row.d : ℝ)) = (-1 : ℝ) := by rw [hd0]; ring
  rw [hd0', hval]
  have hha : 0 < signH row N / signA row N := div_pos hh ha
  have hlog : Real.log (signA row N + signH row N) - Real.log (signA row N) =
      Real.log ((signA row N + signH row N) / signA row N) := by
    rw [Real.log_div (by positivity) ha.ne']
  rw [hlog]
  have hratio_le : (signA row N + signH row N) / signA row N ≤
      2 * (signH row N / signA row N) := by
    rw [div_le_iff₀ ha]
    have h2 : 2 * (signH row N / signA row N) * signA row N = 2 * signH row N := by
      field_simp [ha.ne']
    rw [h2]
    linarith
  have hpos : 0 < (signA row N + signH row N) / signA row N := by positivity
  have hpos2 : 0 < 2 * (signH row N / signA row N) := by positivity
  have hlog1 : Real.log ((signA row N + signH row N) / signA row N) ≤
      Real.log (2 * (signH row N / signA row N)) :=
    Real.log_le_log hpos hratio_le
  have hlog2 : Real.log (2 * (signH row N / signA row N)) ≤
      (2 * (signH row N / signA row N)) ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div hpos2.le (by positivity)
  have hpow_eq : (2 * (signH row N / signA row N)) ^ (η / 2) =
      (2 : ℝ) ^ (η / 2) * (signH row N / signA row N) ^ (η / 2) :=
    Real.mul_rpow (by norm_num) hha.le
  have hratio_pow : (signH row N / signA row N) ^ (η / 2) ≤ (N : ℝ) ^ η := by
    unfold signH signA lengthScale
    rw [← Real.rpow_sub hNpos, ← Real.rpow_mul hNpos.le]
    have hexp_le : (-(row.h : ℝ) - -(row.a : ℝ)) * (η / 2) ≤ η := by
      have ha_diff : ((row.a : ℝ) - (row.h : ℝ)) ≤ 2 := by
        rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
      have hmul : (-(row.h : ℝ) - -(row.a : ℝ)) * (η / 2) =
          ((row.a : ℝ) - (row.h : ℝ)) * (η / 2) := by ring
      rw [hmul]
      nlinarith [hη]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp_le
  calc Real.log ((signA row N + signH row N) / signA row N)
      ≤ Real.log (2 * (signH row N / signA row N)) := hlog1
    _ ≤ (2 * (signH row N / signA row N)) ^ (η / 2) / (η / 2) := hlog2
    _ = (2 : ℝ) ^ (η / 2) * (signH row N / signA row N) ^ (η / 2) / (η / 2) := by
          rw [hpow_eq]
    _ ≤ (2 : ℝ) ^ (η / 2) * (N : ℝ) ^ η / (η / 2) := by
          have : 0 ≤ (2 : ℝ) ^ (η / 2) := Real.rpow_nonneg (by norm_num) _
          gcongr
    _ = (2 * (2 : ℝ) ^ (η / 2) / η) * (N : ℝ) ^ η := by
          field_simp [hη.ne']
    _ = (2 * (2 : ℝ) ^ (η / 2) / η) * (N : ℝ) ^ η * (signH row N) ^ (row.d : ℝ) := by
          rw [hd0, Real.rpow_zero, mul_one]

/-- In the subcritical row (`0 < d`), the offset integral of `(a+u)^{-1+d}`
is bounded by `(2^d / d) h^d`. -/
lemma intervalIntegral_rpow_le_row (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : 0 < (row.d : ℝ)) {N : ℕ} (hN : 1 ≤ N) :
    ∫ u in (0 : ℝ)..(signH row N),
      (signA row N + u) ^ (-1 + (row.d : ℝ)) ≤
    (2 : ℝ) ^ (row.d : ℝ) * (signH row N) ^ (row.d : ℝ) / (row.d : ℝ) := by
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hh : 0 < signH row N := signH_pos'' row hN
  have hah : signA row N ≤ signH row N := by
    have h1 := signA_le_signRstar' row hrow hN
    have h2 := signRstar_le_signH row hrow hN
    exact le_trans h1 h2
  exact intervalIntegral_rpow_le ha hh hd hah

/-- Unified eventual offset-integral bound `∫_0^h (a+u)^{-1+d} du ≲_* h^d`. -/
lemma eventually_integral_rpow_le_row (row : ScalesRow) (hrow : IsSignScaleRow row)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∫ u in (0 : ℝ)..(signH row N),
        (signA row N + u) ^ (-1 + (row.d : ℝ)) ≤
      C * (N : ℝ) ^ η * (signH row N) ^ (row.d : ℝ) := by
  rcases hrow with rfl | rfl
  · -- subcritical row: `d = 73/1000 > 0`
    have hd : 0 < (scalesRowSubcritical.d : ℝ) := by
      norm_num [scalesRowSubcritical]
    refine ⟨max (2 ^ (scalesRowSubcritical.d : ℝ) / (scalesRowSubcritical.d : ℝ)) 0,
      le_max_right _ _, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hbound := intervalIntegral_rpow_le_row scalesRowSubcritical (Or.inl rfl) hd hN
    have hNd : (N : ℝ) ^ η ≥ 1 := Real.one_le_rpow hN1 (by linarith [hη])
    have hRpos : 0 ≤ (signH scalesRowSubcritical N) ^ (scalesRowSubcritical.d : ℝ) :=
      Real.rpow_nonneg (signH_pos'' _ hN).le _
    have hC : (2 : ℝ) ^ (scalesRowSubcritical.d : ℝ) / (scalesRowSubcritical.d : ℝ) ≤
        max (2 ^ (scalesRowSubcritical.d : ℝ) / (scalesRowSubcritical.d : ℝ)) 0 :=
      le_max_left _ _
    set h := signH scalesRowSubcritical N
    set d := (scalesRowSubcritical.d : ℝ)
    have hrew : (2 : ℝ) ^ d * h ^ d / d = ((2 : ℝ) ^ d / d) * h ^ d := by ring
    have hmax0 : 0 ≤ max ((2 : ℝ) ^ d / d) 0 := le_max_right _ _
    have hhd : h ^ d ≤ (N : ℝ) ^ η * h ^ d := by
      have : 0 ≤ h ^ d := hRpos
      nlinarith [hNd]
    calc ∫ u in (0 : ℝ)..h, (signA scalesRowSubcritical N + u) ^ (-1 + d)
        ≤ (2 : ℝ) ^ d * h ^ d / d := hbound
      _ = ((2 : ℝ) ^ d / d) * h ^ d := hrew
      _ ≤ max ((2 : ℝ) ^ d / d) 0 * h ^ d :=
          mul_le_mul_of_nonneg_right hC hRpos
      _ ≤ max ((2 : ℝ) ^ d / d) 0 * ((N : ℝ) ^ η * h ^ d) :=
          mul_le_mul_of_nonneg_left hhd hmax0
      _ = max ((2 : ℝ) ^ d / d) 0 * (N : ℝ) ^ η * h ^ d := by ring
  · -- Coulomb row: `d = 0`
    have hd0 : (scalesRowCoulomb.d : ℝ) = 0 := by norm_num [scalesRowCoulomb]
    exact eventually_integral_rpow_zero_le scalesRowCoulomb (Or.inr rfl) hd0 hη


/-- Bounded a.e. measurable functions are interval integrable. -/
lemma intervalIntegrable_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hC : 0 ≤ C) (hbound : ∀ᵐ u ∂volume.restrict (Set.Ioc a b), ‖f u‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_Ioc_lt_top.ne
  exact Integrable.of_bound hf C hbound

/-- `u ↦ (u+R) 1_{u ≤ c}` is interval integrable on any bounded interval. -/
lemma intervalIntegrable_u_add_indicator {a b R c : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) :
    IntervalIntegrable (fun u : ℝ => (u + R) * (if u ≤ c then (1 : ℝ) else 0))
      volume a b := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (u + R) * (if u ≤ c then (1 : ℝ) else 0))
      (volume.restrict (Set.Ioc a b)) := by
    exact ((measurable_id.add measurable_const).mul
      (measurable_const.ite (measurableSet_le measurable_id measurable_const)
        measurable_const)).aestronglyMeasurable
  refine intervalIntegrable_of_bound (C := max |a| |b| + R) hab hmeas (by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huM : |u| ≤ max |a| |b| := by
    rw [abs_le]
    constructor
    · have : a < u := hu.1
      have hle : -max |a| |b| ≤ a := by
        have := neg_abs_le a
        have h2 : |a| ≤ max |a| |b| := le_max_left _ _
        linarith
      linarith
    · have : u ≤ b := hu.2
      have hle : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right _ _)
      linarith
  rw [Real.norm_eq_abs, abs_mul]
  have hind : |(if u ≤ c then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have h1 : |u + R| ≤ |u| + R := by
    calc |u + R| ≤ |u| + |R| := abs_add_le u R
      _ = |u| + R := by rw [abs_of_nonneg hR]
  calc |u + R| * |(if u ≤ c then (1 : ℝ) else 0)|
      ≤ |u + R| * 1 := by
        exact mul_le_mul_of_nonneg_left hind (abs_nonneg _)
    _ = |u + R| := mul_one _
    _ ≤ |u| + R := h1
    _ ≤ max |a| |b| + R := by linarith

end RieszChaos.ProofsB.S11
