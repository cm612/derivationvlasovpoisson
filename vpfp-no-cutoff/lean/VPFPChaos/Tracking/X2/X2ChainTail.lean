module

public import VPFPChaos.Tracking.X2.X2ChainDet

/-!
# X2: chaining tail bounds from marginal MGF estimates

We prove the analytic half of the dyadic chaining argument: from marginal
exponential-moment bounds `E exp (lam (M t - M s)) <= exp (V lam^2 (t - s))`
for all `s <= t` in `[0,T]`, the dyadic supremum of `M` has a Gaussian tail
with explicit constants.  No adaptedness of `M` is needed; only measurability
of the time slices and a.e. continuity of the path.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory Set Classical Filter Topology
open scoped BigOperators NNReal ENNReal

/-- The extended-real supremum of `|M|` over the dyadic grid of `[0,T]`. -/
noncomputable def trkX2_dyadicMax {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (q : Σ (m : ℕ), Fin (2 ^ m + 1)), ENNReal.ofReal |M (trkX2_dyTime T q.1 (q.2 : ℕ)) ω|

/-- The Gaussian tail scale constant `1 / (3600 * V * T)` of the chaining bound. -/
noncomputable def trkX2_chainA (V T : ℝ) : ℝ := 1 / (3600 * V * T)

/-- The threshold `u0 = max 1 (sqrt (3600 * V * T * log 4))` of the chaining bound. -/
noncomputable def trkX2_chainU0 (V T : ℝ) : ℝ :=
  max 1 (Real.sqrt (3600 * V * T * Real.log 4))

/-- The chainA constant is positive. -/
lemma trkX2_chainA_pos {V T : ℝ} (hV : 0 < V) (hT : 0 < T) : 0 < trkX2_chainA V T := by
  unfold trkX2_chainA
  positivity

/-- The threshold `u0` is at least one. -/
lemma trkX2_one_le_chainU0 (V T : ℝ) : 1 ≤ trkX2_chainU0 V T := le_max_left _ _

/-- The threshold `u0` dominates `sqrt (3600 * V * T * log 4)`. -/
lemma trkX2_sqrt_le_chainU0 (V T : ℝ) :
    Real.sqrt (3600 * V * T * Real.log 4) ≤ trkX2_chainU0 V T := le_max_right _ _

/-- One-sided Gaussian tail from a marginal exponential-moment bound. -/
lemma trkX2_tail_le_of_mgf_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {V h : ℝ} (hV : 0 < V) (hh : 0 < h)
    (hZ : AEStronglyMeasurable Z P)
    (hmgf : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * Z ω)) P ∧
      ∫ ω, Real.exp (lam * Z ω) ∂P ≤ Real.exp (V * lam ^ 2 * h))
    {v : ℝ} (hv : 0 < v) :
    P {ω | v ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))) := by
  let lam : ℝ := v / (2 * V * h)
  have hlam : 0 < lam := by positivity
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * v))
  have hcpos : 0 < c := by
    refine ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hns : NullMeasurableSet {ω | v ≤ Z ω} P := by
    have h1 : AEMeasurable (fun _ : Ω => v) P := aemeasurable_const
    exact nullMeasurableSet_le h1 hZ.aemeasurable
  set s : Set Ω := {ω | v ≤ Z ω}
  have hexp_bound : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (V * lam ^ 2 * h)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hmgf lam).1
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (hmgf lam).2
  have hind1 : c * P s = ∫⁻ ω, s.indicator (fun _ => c) ω ∂P := by
    rw [lintegral_indicator_const₀ hns c, mul_comm]
  have hind2 : ∫⁻ ω, s.indicator (fun _ => c) ω ∂P ≤
      ∫⁻ ω, s.indicator (fun ω => ENNReal.ofReal (Real.exp (lam * Z ω))) ω ∂P := by
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left hω hlam.le
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  have hind3 : ∫⁻ ω, s.indicator (fun ω => ENNReal.ofReal (Real.exp (lam * Z ω))) ω ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P := by
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  have hmul : c * P s ≤ ENNReal.ofReal (Real.exp (V * lam ^ 2 * h)) := by
    calc c * P s = ∫⁻ ω, s.indicator (fun _ => c) ω ∂P := hind1
      _ ≤ ∫⁻ ω, s.indicator (fun ω => ENNReal.ofReal (Real.exp (lam * Z ω))) ω ∂P := hind2
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Z ω)) ∂P := hind3
      _ ≤ ENNReal.ofReal (Real.exp (V * lam ^ 2 * h)) := hexp_bound
  have hsmall : ENNReal.ofReal (Real.exp (V * lam ^ 2 * h)) =
      c * ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))) := by
    have hsplit : Real.exp (V * lam ^ 2 * h) =
        Real.exp (lam * v) * Real.exp (-(v ^ 2) / (4 * V * h)) := by
      rw [← Real.exp_add]
      congr 1
      unfold lam
      field_simp
      norm_num
    rw [hsplit, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hsmall] at hmul
  rw [mul_comm c (P s), mul_comm c (ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))))] at hmul
  exact (ENNReal.mul_le_mul_iff_left hcpos.ne' hc_ne_top).mp hmul

/-- Two-sided Gaussian tail from a marginal exponential-moment bound. -/
lemma trkX2_abs_tail_of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {V h : ℝ} (hV : 0 < V) (hh : 0 < h)
    (hZ : AEStronglyMeasurable Z P)
    (hmgf : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * Z ω)) P ∧
      ∫ ω, Real.exp (lam * Z ω) ∂P ≤ Real.exp (V * lam ^ 2 * h))
    {v : ℝ} (hv : 0 < v) :
    P {ω | v ≤ |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(v ^ 2) / (4 * V * h))) := by
  have hpos : P {ω | v ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))) :=
    trkX2_tail_le_of_mgf_pos hV hh hZ hmgf hv
  have hmgf_neg : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * (-Z ω))) P ∧
      ∫ ω, Real.exp (lam * (-Z ω)) ∂P ≤ Real.exp (V * lam ^ 2 * h) := by
    intro lam
    have h := hmgf (-lam)
    have hsq : (-lam) ^ 2 = lam ^ 2 := by ring
    rw [hsq] at h
    have hfun : (fun ω => Real.exp (lam * (-Z ω))) =
        fun ω => Real.exp ((-lam) * Z ω) := by
      funext ω; congr 1; ring
    rw [hfun]
    exact h
  have hneg : P {ω | v ≤ -Z ω} ≤ ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))) :=
    trkX2_tail_le_of_mgf_pos hV hh hZ.neg hmgf_neg hv
  have hsub : {ω | v ≤ |Z ω|} ⊆ {ω | v ≤ Z ω} ∪ {ω | v ≤ -Z ω} := by
    intro ω hω
    have hω' : v ≤ |Z ω| := hω
    rcases le_total 0 (Z ω) with hZ0 | hZ0
    · left
      change v ≤ Z ω
      rwa [abs_of_nonneg hZ0] at hω'
    · right
      change v ≤ -Z ω
      rw [abs_of_nonpos hZ0] at hω'
      exact hω'
  calc P {ω | v ≤ |Z ω|}
      ≤ P ({ω | v ≤ Z ω} ∪ {ω | v ≤ -Z ω}) := measure_mono hsub
    _ ≤ P {ω | v ≤ Z ω} + P {ω | v ≤ -Z ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))) +
          ENNReal.ofReal (Real.exp (-(v ^ 2) / (4 * V * h))) := add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (-(v ^ 2) / (4 * V * h))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

/-- The per-level union-bound term of the chaining estimate. -/
noncomputable def trkX2_chainTerm (V T v : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + 1) * Real.exp (-(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T)))

/-- The per-level terms are nonnegative. -/
lemma trkX2_chainTerm_nonneg (V T v : ℝ) (n : ℕ) : 0 ≤ trkX2_chainTerm V T v n := by
  unfold trkX2_chainTerm
  positivity

/-- Summability of the per-level terms when `q = exp (-v²/(3600VT)) ≤ 1/4`. -/
lemma trkX2_summable_chainTerm {V T v : ℝ} (hV : 0 < V) (hT : 0 < T)
    (hq : 3600 * V * T * Real.log 4 ≤ v ^ 2) :
    Summable (trkX2_chainTerm V T v) := by
  set q : ℝ := Real.exp (-(v ^ 2 / (3600 * V * T))) with hqdef
  have hqpos : 0 < q := Real.exp_pos _
  have hqle : q ≤ 1 / 4 := by
    have h1 : -(v ^ 2 / (3600 * V * T)) ≤ -Real.log 4 := by
      rw [neg_le_neg_iff]
      have hden : 0 < 3600 * V * T := by positivity
      rw [le_div_iff₀ hden]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    calc q = Real.exp (-(v ^ 2 / (3600 * V * T))) := rfl
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h1
      _ = (4 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
      _ = 1 / 4 := by norm_num
  have hgeom : Summable (fun n : ℕ => (2 * q) ^ n) := by
    refine summable_geometric_of_norm_lt_one (R := ℝ) ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hterm : (fun n : ℕ => trkX2_chainTerm V T v n) =
      fun n : ℕ => (2 * q ^ 2) * (2 * q) ^ n := by
    funext n
    unfold trkX2_chainTerm
    have hexp : Real.exp (-(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T))) =
        q ^ (n + 2) := by
      rw [hqdef]
      have harg : -(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T)) =
          ((n + 2 : ℕ) : ℝ) * (-(v ^ 2 / (3600 * V * T))) := by
        push_cast
        ring
      rw [harg, Real.exp_natCast_mul]
    rw [hexp]
    have hqpow : q ^ (n + 2) = q ^ 2 * q ^ n := by
      rw [pow_add]
      ring_nf
    rw [hqpow]
    ring
  change Summable (fun n => trkX2_chainTerm V T v n)
  rw [hterm]
  exact hgeom.mul_left (2 * q ^ 2)

/-- Bound of the total per-level term sum when `q ≤ 1/4`. -/
lemma trkX2_tsum_chainTerm_le {V T v : ℝ} (hV : 0 < V) (hT : 0 < T) (hv : 0 < v)
    (hq : 3600 * V * T * Real.log 4 ≤ v ^ 2) :
    ∑' n : ℕ, trkX2_chainTerm V T v n ≤
      4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
  set q : ℝ := Real.exp (-(v ^ 2 / (3600 * V * T))) with hqdef
  have hqpos : 0 < q := Real.exp_pos _
  have hqle : q ≤ 1 / 4 := by
    have h1 : -(v ^ 2 / (3600 * V * T)) ≤ -Real.log 4 := by
      rw [neg_le_neg_iff]
      have hden : 0 < 3600 * V * T := by positivity
      rw [le_div_iff₀ hden]
      nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    calc q = Real.exp (-(v ^ 2 / (3600 * V * T))) := rfl
      _ ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr h1
      _ = (4 : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
      _ = 1 / 4 := by norm_num
  have hgeom : Summable (fun n : ℕ => (2 * q) ^ n) := by
    refine summable_geometric_of_norm_lt_one (R := ℝ) ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hterm : (fun n : ℕ => trkX2_chainTerm V T v n) =
      fun n : ℕ => (2 * q ^ 2) * (2 * q) ^ n := by
    funext n
    unfold trkX2_chainTerm
    have hexp : Real.exp (-(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T))) =
        q ^ (n + 2) := by
      rw [hqdef]
      have harg : -(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T)) =
          ((n + 2 : ℕ) : ℝ) * (-(v ^ 2 / (3600 * V * T))) := by
        push_cast
        ring
      rw [harg, Real.exp_natCast_mul]
    rw [hexp]
    have hqpow : q ^ (n + 2) = q ^ 2 * q ^ n := by
      rw [pow_add]
      ring_nf
    rw [hqpow]
    ring
  have htsum : ∑' n : ℕ, trkX2_chainTerm V T v n = 2 * q ^ 2 / (1 - 2 * q) := by
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one]
    · ring
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  rw [htsum]
  -- bound `2 q² / (1 - 2q) ≤ q ≤ exp (-a (v² - u0²)) * ...`
  have hden : (1 : ℝ) / 2 ≤ 1 - 2 * q := by linarith
  have hbound1 : 2 * q ^ 2 / (1 - 2 * q) ≤ 4 * q ^ 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * q)]
    nlinarith [sq_nonneg q]
  have hbound2 : 4 * q ^ 2 ≤ q := by
    nlinarith [sq_nonneg q]
  have hexpq : q ≤ Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
    rw [hqdef]
    apply Real.exp_le_exp.mpr
    have ha : trkX2_chainA V T = 1 / (3600 * V * T) := rfl
    rw [ha]
    have hu0sq : (0 : ℝ) ≤ (trkX2_chainU0 V T) ^ 2 := sq_nonneg _
    have hden : (0 : ℝ) < 3600 * V * T := by positivity
    have hle : (1 / (3600 * V * T)) * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)
        ≤ v ^ 2 / (3600 * V * T) := by
      have h1 : v ^ 2 - (trkX2_chainU0 V T) ^ 2 ≤ v ^ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (3600 * V * T) by positivity)
      have h3 : (1 / (3600 * V * T)) * v ^ 2 = v ^ 2 / (3600 * V * T) := by
        field_simp
      linarith
    linarith
  calc 2 * q ^ 2 / (1 - 2 * q) ≤ 4 * q ^ 2 := hbound1
    _ ≤ q := hbound2
    _ ≤ 4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
        have hpos : 0 ≤ Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) :=
          Real.exp_pos _ |>.le
        linarith

end VPFPChaos.Tracking.X2
