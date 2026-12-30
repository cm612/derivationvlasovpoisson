module

public import RieszChaos.ProofsB.Lead.GauSlut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Slutsky lemma with varying laws (`sof_slutsky`)

A random perturbation that is small in probability does not change the limit in law,
even though the laws `P n` vary with `n`.  The proof compares characteristic functions:
`|e^{ia} - e^{ib}| ≤ |a - b|`, and the bad set is controlled through its measurable hull. -/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ComplexConjugate

namespace RieszChaos.ProofsB

/-- `|e^{ix} - e^{iy}| ≤ |x - y|` for real `x, y`. -/
lemma sof_exp_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ ‖x - y‖ := by
  have h : (x : ℂ) * Complex.I = (y : ℂ) * Complex.I + Complex.I * ((x - y : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.exp_add]
  have h2 : Complex.exp ((y : ℂ) * Complex.I) * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ))
      - Complex.exp ((y : ℂ) * Complex.I)
      = Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    ring
  rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Characteristic-function bound: if the difference of the two vectors is at most `c` in
the inner product with `t` outside a set `B`, then the characteristic functions differ by at
most `c + 2 P(B)`. -/
lemma sof_cf_sub_bound {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {V V' : Ω → EuclideanSpace ℝ ι} (hV : AEMeasurable V P) (hV' : AEMeasurable V' P)
    (t : EuclideanSpace ℝ ι) (B : Set Ω) {c : ℝ} (hc : 0 ≤ c)
    (hgood : ∀ ω, ω ∉ B → ‖inner ℝ (V' ω - V ω) t‖ ≤ c) :
    ‖charFun (P.map V') t - charFun (P.map V) t‖ ≤ c + 2 * (P B).toReal := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι =>
      Complex.exp ((inner ℝ x t : ℝ) * Complex.I)) := by fun_prop
  have hint : ∀ W : Ω → EuclideanSpace ℝ ι, AEMeasurable W P →
      Integrable (fun ω => Complex.exp ((inner ℝ (W ω) t : ℝ) * Complex.I)) P := by
    intro W hW
    exact Integrable.of_bound (hcont.measurable.comp_aemeasurable hW).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simp)
  rw [charFun_apply, charFun_apply, integral_map hV' hcont.aestronglyMeasurable,
    integral_map hV hcont.aestronglyMeasurable, ← integral_sub (hint V' hV') (hint V hV)]
  set g : Ω → ℝ := fun ω => c + 2 * (toMeasurable P B).indicator (fun _ => (1 : ℝ)) ω with hg
  have hgi : Integrable g P := by
    refine (integrable_const c).add ?_
    exact ((integrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable P B)).const_mul 2
  have hpt : ∀ᵐ ω ∂P, ‖Complex.exp ((inner ℝ (V' ω) t : ℝ) * Complex.I)
      - Complex.exp ((inner ℝ (V ω) t : ℝ) * Complex.I)‖ ≤ g ω := by
    refine ae_of_all _ fun ω => ?_
    have hind0 : 0 ≤ (toMeasurable P B).indicator (fun _ => (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    by_cases hω : ω ∈ B
    · have hmem : ω ∈ toMeasurable P B := subset_toMeasurable P B hω
      have hind1 : (toMeasurable P B).indicator (fun _ => (1 : ℝ)) ω = 1 :=
        Set.indicator_of_mem hmem _
      have h2 := sof_exp_sub_le (inner ℝ (V' ω) t) (inner ℝ (V ω) t)
      have hn : ‖Complex.exp ((inner ℝ (V' ω) t : ℝ) * Complex.I)
          - Complex.exp ((inner ℝ (V ω) t : ℝ) * Complex.I)‖ ≤ 2 := by
        have a1 := Complex.norm_exp_ofReal_mul_I (inner ℝ (V' ω) t : ℝ)
        have a2 := Complex.norm_exp_ofReal_mul_I (inner ℝ (V ω) t : ℝ)
        calc _ ≤ ‖Complex.exp ((inner ℝ (V' ω) t : ℝ) * Complex.I)‖
              + ‖Complex.exp ((inner ℝ (V ω) t : ℝ) * Complex.I)‖ := norm_sub_le _ _
          _ = 2 := by rw [a1, a2]; norm_num
      rw [hg]
      simp only
      rw [hind1]
      linarith
    · have hn := hgood ω hω
      have hxy : inner ℝ (V' ω) t - inner ℝ (V ω) t = inner ℝ (V' ω - V ω) t := by
        rw [inner_sub_left]
      have h2 := sof_exp_sub_le (inner ℝ (V' ω) t) (inner ℝ (V ω) t)
      rw [hxy] at h2
      rw [Real.norm_eq_abs] at hn
      have h3 : ‖inner ℝ (V' ω - V ω) t‖ ≤ c := hn
      rw [hg]
      simp only
      have hz : (toMeasurable P B).indicator (fun _ => (1 : ℝ)) ω ≥ 0 := hind0
      have : ‖Complex.exp ((inner ℝ (V' ω) t : ℝ) * Complex.I)
          - Complex.exp ((inner ℝ (V ω) t : ℝ) * Complex.I)‖ ≤ c := by
        refine h2.trans ?_
        rw [← inner_sub_left, ← hxy] at *
        exact h3
      linarith
  have hnorm := norm_integral_le_of_norm_le hgi hpt
  have hint_g : ∫ ω, g ω ∂P = c + 2 * (P (toMeasurable P B)).toReal := by
    rw [hg, integral_add (integrable_const c)
      (((integrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable P B)).const_mul 2)]
    rw [integral_const, integral_const_mul, integral_indicator_const _
      (measurableSet_toMeasurable P B)]
    simp [measureReal_def]
  rw [hint_g, measure_toMeasurable] at hnorm
  exact hnorm

/-- **Slutsky with varying laws.**  If `X n → Y` in law and `X' n - X n → 0` in probability
(in the form of the sup-coordinate bad event), then `X' n → Y` in law. -/
theorem sof_slutsky {ι : Type} [Fintype ι] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X X' : ∀ n, Ω n → (ι → ℝ)} {Y : Ω' → (ι → ℝ)}
    (hX : TendstoInDistribution X atTop Y P P')
    (hm : ∀ n, AEMeasurable (X' n) (P n))
    (hd : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ∃ i, ε < |X' n ω i - X n ω i|}) atTop (𝓝 0)) :
    TendstoInDistribution X' atTop Y P P' := by
  set eι : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm with heι
  have hcomp : ∀ x : ι → ℝ, (EuclideanSpace.equiv ι ℝ) (eι x) = x := fun x => by
    rw [heι]
    exact (EuclideanSpace.equiv ι ℝ).apply_symm_apply x
  have hXm : ∀ n, AEMeasurable (fun ω => eι (X n ω)) (P n) := fun n =>
    eι.continuous.measurable.comp_aemeasurable (hX.forall_aemeasurable n)
  have hXm' : ∀ n, AEMeasurable (fun ω => eι (X' n ω)) (P n) := fun n =>
    eι.continuous.measurable.comp_aemeasurable (hm n)
  have hYm : AEMeasurable (fun ω => eι (Y ω)) P' :=
    eι.continuous.measurable.comp_aemeasurable hX.aemeasurable_limit
  have hX2 : TendstoInDistribution (fun n ω => eι (X n ω)) atTop (fun ω => eι (Y ω)) P P' :=
    hX.continuous_comp eι.continuous
  have hconv : ∀ t : EuclideanSpace ℝ ι, Tendsto
      (fun n => charFun ((P n).map (fun ω => eι (X n ω))) t) atTop
      (𝓝 (charFun (P'.map (fun ω => eι (Y ω))) t)) :=
    fun t => hX2.tendsto_charFun t
  -- the difference of characteristic functions tends to zero
  have hdiff : ∀ t : EuclideanSpace ℝ ι, Tendsto
      (fun n => charFun ((P n).map (fun ω => eι (X' n ω))) t
        - charFun ((P n).map (fun ω => eι (X n ω))) t) atTop (𝓝 0) := by
    intro t
    set K : ℝ := ∑ i, |t i| with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [Metric.tendsto_nhds]
    intro η hη
    set ε : ℝ := η / (2 * (K + 1)) with hε
    have hεpos : 0 < ε := by positivity
    have hεK : ε * K ≤ η / 2 := by
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hB : Tendsto (fun n => (P n {ω | ∃ i, ε < |X' n ω i - X n ω i|}).toReal) atTop
        (𝓝 0) := by
      have h0 := ENNReal.tendsto_toReal (a := (0 : ENNReal)) ENNReal.zero_ne_top
      rw [ENNReal.toReal_zero] at h0
      exact h0.comp (hd ε hεpos)
    filter_upwards [hB.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))]
      with n hn
    rw [dist_zero_right]
    have hbound := sof_cf_sub_bound (P n) (hXm n) (hXm' n) t
      {ω | ∃ i, ε < |X' n ω i - X n ω i|} (c := ε * K)
      (by positivity) (by
        intro ω hω
        simp only [Set.mem_setOf_eq, not_exists, not_lt] at hω
        have hinner : inner ℝ (eι (X' n ω) - eι (X n ω)) t
            = ∑ i, (X' n ω i - X n ω i) * t i := by
          rw [← map_sub]
          simp [PiLp.inner_apply, heι, mul_comm]
        rw [hinner, Real.norm_eq_abs]
        calc |∑ i, (X' n ω i - X n ω i) * t i|
            ≤ ∑ i, |(X' n ω i - X n ω i) * t i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |X' n ω i - X n ω i| * |t i| := by simp [abs_mul]
          _ ≤ ∑ i, ε * |t i| := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hω i) (abs_nonneg _)
          _ = ε * K := by rw [hK, Finset.mul_sum])
    linarith [hbound, hεK, hn]
  have htarget : ∀ t : EuclideanSpace ℝ ι, Tendsto
      (fun n => charFun ((P n).map (fun ω => eι (X' n ω))) t) atTop
      (𝓝 (charFun (P'.map (fun ω => eι (Y ω))) t)) := by
    intro t
    have h := (hdiff t).add (hconv t)
    simpa using h
  have hfin : TendstoInDistribution (fun n ω => eι (X' n ω)) atTop
      (fun ω => eι (Y ω)) P P' :=
    TendstoInDistribution.of_tendsto_charFun hXm' hYm htarget
  exact TendstoInDistribution.congr (fun n => ae_of_all _ fun ω => hcomp (X' n ω))
    (ae_of_all _ fun ω => hcomp (Y ω))
    (hfin.continuous_comp (EuclideanSpace.equiv ι ℝ).continuous)

end RieszChaos.ProofsB
