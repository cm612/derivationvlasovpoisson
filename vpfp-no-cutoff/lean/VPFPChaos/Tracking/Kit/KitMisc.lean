module

public import VPFPChaos.Tracking.Statements
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tracking kit: small lattice and indicator estimates

Remaining block-independent `trkKit_` facts: `lpNorm` under `max` and sums,
indicator domination, the `N = 1` average norm, and monotonicity of `trackSup`
under a pointwise majorant of the deviations.

Main declarations: `trkKit_lpNorm_add_le`, `trkKit_lpNorm_max_le`,
`trkKit_lpNorm_indicator_le`, `trkKit_trackSup_le_of_dev_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- For `r ≥ 0`, `(max x y)^r ≤ x^r + y^r` in `ℝ≥0∞`. -/
lemma trkKit_rpow_max_le_add (x y : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (max x y) ^ r ≤ x ^ r + y ^ r := by
  rw [ENNReal.max_rpow hr]
  exact max_le (le_add_right le_rfl) (le_add_left le_rfl)

/-- Integrable form of `trkKit_rpow_max_le_add`. -/
lemma trkKit_lintegral_rpow_max_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hf : AEMeasurable f P) (_hg : AEMeasurable g P) :
    ∫⁻ ω, (max (f ω) (g ω)) ^ r ∂P
      ≤ ∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P := by
  calc ∫⁻ ω, (max (f ω) (g ω)) ^ r ∂P
      ≤ ∫⁻ ω, (f ω ^ r + g ω ^ r) ∂P :=
        lintegral_mono fun ω => trkKit_rpow_max_le_add (f ω) (g ω) hr
    _ = ∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P :=
        lintegral_add_left' (hf.pow_const r) (fun ω => g ω ^ r)

/-- `lpNorm` comparison for a pointwise maximum. -/
lemma trkKit_lpNorm_max_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    (hf : AEMeasurable f P) (_hg : AEMeasurable g P) :
    lpNorm P r (fun ω => max (f ω) (g ω)) ≤ lpNorm P r f + lpNorm P r g := by
  have hr0 : 0 ≤ r := by linarith
  have hint := trkKit_lintegral_rpow_max_le P hr0 hf _hg
  have hsub := ENNReal.rpow_add_le_add_rpow
    (∫⁻ ω, f ω ^ r ∂P) (∫⁻ ω, g ω ^ r ∂P)
    (by positivity : (0 : ℝ) ≤ 1 / r)
    (by
      rw [one_div]
      exact inv_le_one_of_one_le₀ hr)
  calc lpNorm P r (fun ω => max (f ω) (g ω))
      = (∫⁻ ω, (max (f ω) (g ω)) ^ r ∂P) ^ (1 / r) := rfl
    _ ≤ (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ ≤ (∫⁻ ω, f ω ^ r ∂P) ^ (1 / r) + (∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) := hsub
    _ = lpNorm P r f + lpNorm P r g := rfl

/-- `lpNorm` comparison for a pointwise sum (constant `2`). -/
lemma trkKit_lpNorm_add_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f g : Ω → ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    (hf : AEMeasurable f P) (_hg : AEMeasurable g P) :
    lpNorm P r (fun ω => f ω + g ω)
      ≤ 2 * (lpNorm P r f + lpNorm P r g) := by
  have hr0 : 0 ≤ r := by linarith
  have h2top : (2 : ℝ≥0∞) ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hr0 (by norm_num)
  have hpt : ∀ ω, (f ω + g ω) ^ r
      ≤ (2 : ℝ≥0∞) ^ r * (f ω ^ r + g ω ^ r) :=
    fun ω => ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (f ω) (g ω) hr0
  have hint : ∫⁻ ω, (f ω + g ω) ^ r ∂P
      ≤ (2 : ℝ≥0∞) ^ r * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) := by
    calc ∫⁻ ω, (f ω + g ω) ^ r ∂P
        ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ r * (f ω ^ r + g ω ^ r) ∂P := lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ r * ∫⁻ ω, (f ω ^ r + g ω ^ r) ∂P :=
          lintegral_const_mul' _ _ h2top
      _ = (2 : ℝ≥0∞) ^ r * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) := by
          rw [lintegral_add_left' (hf.pow_const r) (fun ω => g ω ^ r)]
  have h2inv : ((2 : ℝ≥0∞) ^ r) ^ (1 / r) = 2 := by
    rw [← ENNReal.rpow_mul]
    have hmul : r * (1 / r) = 1 := by field_simp
    rw [hmul, ENNReal.rpow_one]
  calc lpNorm P r (fun ω => f ω + g ω)
      = (∫⁻ ω, (f ω + g ω) ^ r ∂P) ^ (1 / r) := rfl
    _ ≤ ((2 : ℝ≥0∞) ^ r * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ((2 : ℝ≥0∞) ^ r) ^ (1 / r)
          * (∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) ^ (1 / r) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = 2 * ((∫⁻ ω, f ω ^ r ∂P + ∫⁻ ω, g ω ^ r ∂P) ^ (1 / r)) := by rw [h2inv]
    _ ≤ 2 * ((∫⁻ ω, f ω ^ r ∂P) ^ (1 / r) + (∫⁻ ω, g ω ^ r ∂P) ^ (1 / r)) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
          (by rw [one_div]; exact inv_le_one_of_one_le₀ hr)
    _ = 2 * (lpNorm P r f + lpNorm P r g) := rfl

/-- `lpNorm` is monotone in the measure. -/
lemma trkKit_lpNorm_mono_measure {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} (hPQ : P ≤ Q)
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ≥0∞} : lpNorm P p f ≤ lpNorm Q p f := by
  unfold lpNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono' hPQ le_rfl) (by positivity)

/-- An indicator is dominated by the function itself in `lintegral`. -/
lemma trkKit_lintegral_indicator_le_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (f : Ω → ℝ≥0∞) :
    ∫⁻ ω, s.indicator f ω ∂P ≤ ∫⁻ ω, f ω ∂P := by
  apply lintegral_mono
  intro ω
  by_cases h : ω ∈ s
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- `lpNorm` of an indicator is bounded by the `lpNorm` of the function. -/
lemma trkKit_lpNorm_indicator_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℝ} (hp : 0 < p) {s : Set Ω} (f : Ω → ℝ≥0∞) :
    lpNorm P p (fun ω => s.indicator f ω) ≤ lpNorm P p f := by
  unfold lpNorm
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  apply lintegral_mono
  intro ω
  refine ENNReal.rpow_le_rpow ?_ hp.le
  by_cases h : ω ∈ s
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- For `N = 1`, `avgNorm p` is the value itself. -/
lemma trkKit_avgNorm_fin_one {p : ℝ} (hp : 0 < p) (a : ℝ≥0∞) :
    avgNorm p (fun _ : Fin 1 => a) = a := by
  unfold avgNorm
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_one,
    nsmul_eq_mul, one_mul, inv_one]
  rw [← ENNReal.rpow_mul]
  have hmul : p * (1 / p) = 1 := by field_simp
  rw [hmul, ENNReal.rpow_one]

/-- `trackSup` is monotone under a pointwise majorant of the deviations. -/
lemma trkKit_trackSup_le_of_dev_le {N : ℕ} {r T : ℝ} (hr : 0 < r)
    {Z : Config N × Noise N → ℝ → Config N}
    {Z' : Config N × Noise N → ℝ → Config N}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {γ' : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {ω : Config N × Noise N}
    (h : ∀ i t, dev Z γ ω i t ≤ dev Z' γ' ω i t) :
    trackSup r T Z γ ω ≤ trackSup r T Z' γ' ω := by
  unfold trackSup
  refine iSup₂_le fun t ht => ?_
  have h1 : avgNorm r (fun i => dev Z γ ω i t) ≤ avgNorm r (fun i => dev Z' γ' ω i t) := by
    unfold avgNorm
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (h i t) hr.le) (by positivity)
  exact le_trans (ENNReal.div_le_div_right h1 _) (le_iSup₂_of_le t ht le_rfl)

/-- `initialMeasure fIn` is a probability measure when `fIn` is a probability density. -/
lemma trkKit_initialMeasure_isProbability {fIn : Phase → ℝ}
    (_hm : Measurable fIn) (_hnn : ∀ z, 0 ≤ fIn z)
    (hmass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) := by
  constructor
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hmass

/-- `oneLaw fIn W` is a probability measure. -/
lemma trkKit_oneLaw_isProbability {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hmass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1) (hW : IsProbabilityMeasure W) :
    IsProbabilityMeasure (oneLaw fIn W) := by
  unfold oneLaw
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    trkKit_initialMeasure_isProbability hm hnn hmass
  have : IsProbabilityMeasure W := hW
  infer_instance

/-- `sampleLaw N fIn W` is a probability measure. -/
lemma trkKit_sampleLaw_isProbability {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z)
    (hmass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1) (hW : IsProbabilityMeasure W) :
    IsProbabilityMeasure (sampleLaw N fIn W) := by
  unfold sampleLaw
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    trkKit_initialMeasure_isProbability hm hnn hmass
  have : IsProbabilityMeasure W := hW
  infer_instance

/-- `oneLaw fIn W` is a probability measure under `IsData`. -/
lemma trkKit_oneLaw_isProbability_of_isData {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : IsData T C0 m κ ν fIn W E γ) : IsProbabilityMeasure (oneLaw fIn W) :=
  trkKit_oneLaw_isProbability h.measurable h.nonneg h.mass h.wiener.isProbabilityMeasure

/-- `sampleLaw N fIn W` is a probability measure under `IsData`. -/
lemma trkKit_sampleLaw_isProbability_of_isData {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (h : IsData T C0 m κ ν fIn W E γ) (N : ℕ) :
    IsProbabilityMeasure (sampleLaw N fIn W) :=
  trkKit_sampleLaw_isProbability h.measurable h.nonneg h.mass h.wiener.isProbabilityMeasure

/-! ## Measurability of a continuous supremum over an interval -/

/-- Rational points of a nondegenerate interval `[a,b]` are dense in it. -/
lemma trkKit_dense_rat_inter_Icc {a b : ℝ} (hab : a < b) :
    Icc a b ⊆ closure {q : ℝ | q ∈ Icc a b ∧ ∃ r : ℚ, (r : ℝ) = q} := by
  intro t ht
  rw [mem_closure_iff]
  intro U hU htU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds htU)
  have hε0 : 0 < ε := hε
  -- find an open interval inside `U ∩ Icc a b` containing `t`
  have hlow : max a (t - ε) < min b (t + ε) := by
    apply max_lt_iff.mpr
    constructor
    · apply lt_min_iff.mpr
      exact ⟨hab, lt_of_le_of_lt ht.1 (lt_add_of_pos_right t hε0)⟩
    · apply lt_min_iff.mpr
      exact ⟨lt_of_lt_of_le (sub_lt_self t hε0) ht.2, by linarith⟩
  obtain ⟨r, hrlo, hrhi⟩ := exists_rat_btwn hlow
  have hrIcc : (r : ℝ) ∈ Icc a b := by
    constructor
    · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hrlo)
    · exact le_of_lt (lt_of_lt_of_le hrhi (min_le_left _ _))
  have hrU : (r : ℝ) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right a (t - ε), min_le_right b (t + ε),
      lt_of_le_of_lt (le_max_right a (t - ε)) hrlo,
      lt_of_lt_of_le hrhi (min_le_right b (t + ε))]
  exact ⟨(r : ℝ), hrU, hrIcc, r, rfl⟩

/-- **Measurability of a continuous supremum over an interval**: if `ω ↦ f ω t` is
measurable for every `t ∈ [a,b]` and each path `t ↦ f ω t` is continuous on `[a,b]`
with `a < b`, then `ω ↦ ⨆ t ∈ [a,b], f ω t` is measurable. -/
lemma trkKit_measurable_iSup_Icc_of_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} (hab : a < b) {f : Ω → ℝ → ℝ≥0∞}
    (hcont : ∀ ω, ContinuousOn (f ω) (Icc a b))
    (hmeas : ∀ t ∈ Icc a b, Measurable fun ω => f ω t) :
    Measurable fun ω => ⨆ t ∈ Icc a b, f ω t := by
  classical
  -- rational sample points in `[a,b]`
  let Q : Type := {r : ℚ // (r : ℝ) ∈ Icc a b}
  have hQc : Countable Q := inferInstance
  let M : Ω → ℝ≥0∞ := fun ω => ⨆ r : Q, f ω (r : ℝ)
  have hM : Measurable M := by
    apply Measurable.iSup
    intro r
    exact hmeas (r : ℝ) r.2
  have hsup_eq : ∀ ω, (⨆ t ∈ Icc a b, f ω t) = M ω := by
    intro ω
    apply le_antisymm
    · refine iSup₂_le fun t ht => ?_
      -- `f ω t` is a limit of values at rational points
      have hmem : f ω t ∈ closure ((f ω) '' {q : ℝ | q ∈ Icc a b ∧ ∃ r : ℚ, (r : ℝ) = q}) := by
        have hcw : ContinuousWithinAt (f ω) (Icc a b) t := (hcont ω) t ht
        have hclosed : t ∈ closure {q : ℝ | q ∈ Icc a b ∧ ∃ r : ℚ, (r : ℝ) = q} :=
          trkKit_dense_rat_inter_Icc hab ht
        have hCont' : ContinuousWithinAt (f ω) {q : ℝ | q ∈ Icc a b ∧ ∃ r : ℚ, (r : ℝ) = q} t := by
          apply hcw.mono
          intro x hx
          exact hx.1
        exact hCont'.mem_closure_image hclosed
      have himage : (f ω) '' {q : ℝ | q ∈ Icc a b ∧ ∃ r : ℚ, (r : ℝ) = q} ⊆ Iic (M ω) := by
        rintro y ⟨q, ⟨hqIcc, r, rfl⟩, rfl⟩
        have hq : (⟨r, hqIcc⟩ : Q) = ⟨r, by simpa using hqIcc⟩ := rfl
        exact le_iSup (fun r : Q => f ω (r : ℝ)) ⟨r, hqIcc⟩
      have hclosed_Iic : IsClosed (Iic (M ω)) := isClosed_Iic
      exact closure_minimal himage hclosed_Iic hmem
    · refine iSup_le fun r : Q => ?_
      exact le_iSup₂_of_le (r : ℝ) r.2 le_rfl
  have : (fun ω => ⨆ t ∈ Icc a b, f ω t) = M := funext hsup_eq
  rw [this]
  exact hM


end VPFPChaos.Tracking
