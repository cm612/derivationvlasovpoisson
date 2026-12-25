module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Order.Interval.Set.LinearOrder

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace RepulsiveChaos
open MeasureTheory Set
open Classical

theorem contOn_finset_sum_gen {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ)
    (h : ∀ j, ContinuousOn (f j) S) : ContinuousOn (fun t => ∑ j ∈ s, f j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

/-- shifting a tent by `|t' - t|` and clamping at zero stays below the original tent -/
theorem tentK_shift (t t' h u : ℝ) :
    max 0 (max (h - |t' - t|) 0 - |u - t'|) ≤ max 0 (h - |u - t|) := by
  rcases le_total (h - |t' - t|) 0 with h1 | h1
  · rw [max_eq_right h1]
    have h2 : max 0 (0 - |u - t'|) = 0 := max_eq_left (by linarith [abs_nonneg (u - t')])
    rw [h2]
    exact le_max_left _ _
  · rw [max_eq_left h1]
    apply max_le_max le_rfl
    have := abs_sub_abs_le_abs_sub (u - t) (u - t')
    rw [show (u - t) - (u - t') = t' - t by ring] at this
    linarith

theorem tentK_dom (F : ℝ → ℝ) (M : ℝ) (hM : ∀ u, |F u| ≤ M) (t h m : ℝ) (hm : 0 ≤ m)
    (hhm : h ≤ m) (u : ℝ) :
    ‖max 0 (h - |u - t|) * F u‖ ≤ (Icc (t - m) (t + m)).indicator (fun _ => m * M) u := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hu : u ∈ Icc (t - m) (t + m)
  · rw [indicator_of_mem hu]
    have h1 : 0 ≤ max 0 (h - |u - t|) := le_max_left _ _
    have h2 : max 0 (h - |u - t|) ≤ m := max_le hm (by linarith [abs_nonneg (u - t)])
    rw [abs_of_nonneg h1]
    exact mul_le_mul h2 (hM u) (abs_nonneg _) hm
  · rw [indicator_of_notMem hu]
    have hlt : m < |u - t| := by
      by_contra hc
      rw [not_lt] at hc
      exact hu ⟨by linarith [neg_abs_le (u - t)], by linarith [le_abs_self (u - t)]⟩
    have hfar : max 0 (h - |u - t|) = 0 := max_eq_left (by linarith)
    rw [hfar, abs_zero, zero_mul]

theorem tentK_int (F : ℝ → ℝ) (M : ℝ) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ u, |F u| ≤ M) (t h m : ℝ) (hm : 0 ≤ m) (hhm : h ≤ m) :
    Integrable (fun u => max 0 (h - |u - t|) * F u) := by
  have hbd : Integrable ((Icc (t - m) (t + m)).indicator (fun _ => m * M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hbd.mono' ?_ (ae_of_all _ fun u => tentK_dom F M hM t h m hm hhm u)
  exact (by fun_prop : Continuous fun u : ℝ => max 0 (h - |u - t|)).aestronglyMeasurable.mul hFm

theorem tentK_mono (F : ℝ → ℝ) (M : ℝ) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ u, |F u| ≤ M) (hF0 : ∀ u, 0 ≤ F u) (t t' h : ℝ) :
    ∫ u, max 0 (max (h - |t' - t|) 0 - |u - t'|) * F u ≤ ∫ u, max 0 (h - |u - t|) * F u := by
  have hm : 0 ≤ max 0 h := le_max_left _ _
  have hle : max (h - |t' - t|) 0 ≤ max 0 h :=
    max_le (by linarith [abs_nonneg (t' - t), le_max_right 0 h]) (le_max_left _ _)
  apply integral_mono
    (tentK_int F M hFm hM t' (max (h - |t' - t|) 0) (max 0 h) hm hle)
    (tentK_int F M hFm hM t h (max 0 h) hm (le_max_right 0 h))
  exact fun u => mul_le_mul_of_nonneg_right (tentK_shift t t' h u) (hF0 u)

theorem tentK_cont (F : ℝ → ℝ) (M : ℝ) (hFm : AEStronglyMeasurable F volume)
    (hM : ∀ u, |F u| ≤ M) (t : ℝ) :
    Continuous (fun h : ℝ => ∫ u, max 0 (h - |u - t|) * F u) := by
  rw [continuous_iff_continuousAt]
  intro h0
  have hm0 : (0:ℝ) ≤ |h0| + 1 := by positivity
  apply continuousAt_of_dominated (bound := (Icc (t - (|h0| + 1)) (t + (|h0| + 1))).indicator
    (fun _ => (|h0| + 1) * M))
  · exact Filter.Eventually.of_forall fun h =>
      (by fun_prop : Continuous fun u : ℝ => max 0 (h - |u - t|)).aestronglyMeasurable.mul hFm
  · filter_upwards [Metric.ball_mem_nhds h0 one_pos] with h hh
    have hd : |h - h0| < 1 := by simpa [Real.dist_eq] using hh
    have hhm : h ≤ |h0| + 1 := by linarith [le_abs_self h0, (abs_sub_lt_iff.1 hd).1]
    exact ae_of_all _ fun u => tentK_dom F M hM t h (|h0| + 1) hm0 hhm u
  · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  · exact ae_of_all _ fun u =>
      (Continuous.mul (Continuous.max continuous_const (continuous_id.sub continuous_const))
        continuous_const).continuousAt

theorem tentK_area (t h : ℝ) (hh : 0 ≤ h) : ∫ u, max 0 (h - |u - t|) = h ^ 2 := by
  have hshift : ∫ u, max 0 (h - |u - t|) = ∫ u, max 0 (h - |u|) :=
    integral_sub_right_eq_self (μ := volume) (fun v => max 0 (h - |v|)) t
  have habs : ∫ u, max 0 (h - |u|) = 2 * ∫ x in Ioi (0:ℝ), max 0 (h - x) :=
    integral_comp_abs (f := fun w => max 0 (h - w))
  have hcont : Continuous fun x : ℝ => max 0 (h - x) :=
    continuous_const.max (continuous_const.sub continuous_id)
  have hsplit : ∫ x in Ioi (0:ℝ), max 0 (h - x)
      = (∫ x in Ioc 0 h, max 0 (h - x)) + (∫ x in Ioi h, max 0 (h - x)) := by
    have hdisj : Disjoint (Ioc (0:ℝ) h) (Ioi h) :=
      Set.disjoint_left.2 fun x hx1 hx2 => absurd (mem_Ioi.1 hx2) (not_lt.2 (mem_Ioc.1 hx1).2)
    have hint2 : IntegrableOn (fun x => max 0 (h - x)) (Ioi h) :=
      (integrableOn_zero).congr_fun (fun x hx => by
        rw [max_eq_left (by linarith [mem_Ioi.1 hx])]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hh, setIntegral_union hdisj measurableSet_Ioi
      (hcont.integrableOn_Ioc) hint2]
  have hzero : ∫ x in Ioi h, max 0 (h - x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => max_eq_left (by linarith [mem_Ioi.1 hx])
  have hpos : ∫ x in Ioc (0:ℝ) h, max 0 (h - x) = h ^ 2 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (fun x hx => max_eq_right (by linarith [hx.2] : (0:ℝ) ≤ h - x))]
    rw [← intervalIntegral.integral_of_le hh]
    have hc : ∫ x in (0:ℝ)..h, (h - x) = ∫ x in (0:ℝ)..h, x := by
      have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (a := 0) (b := h) h
      simpa using this
    rw [hc, integral_id]
    ring
  rw [hshift, habs, hsplit, hzero, hpos]
  ring

/-- admissible tent heights: nonnegative, energy bound, and integral bound -/
def tentSet (F : ℝ → ℝ) (L E t : ℝ) : Set ℝ :=
  {h | 0 ≤ h ∧ L * h ^ 2 ≤ E ∧ L * ∫ u, max 0 (h - |u - t|) * F u ≤ E}

theorem tentSet_bdd (F : ℝ → ℝ) (L E t : ℝ) (hL : 0 < L) : BddAbove (tentSet F L E t) := by
  refine ⟨max 1 (E / L), fun h hh => ?_⟩
  obtain ⟨h0, h1, -⟩ := hh
  rcases le_total h 1 with h2 | h2
  · exact le_max_of_le_left h2
  · apply le_max_of_le_right
    have h3 : h ≤ h ^ 2 := by nlinarith
    rw [le_div_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left h3 hL.le]

theorem tentSet_zero_mem (F : ℝ → ℝ) (L E t : ℝ) (hE : 0 < E) :
    (0:ℝ) ∈ tentSet F L E t := by
  have hz : ∀ u, max 0 ((0:ℝ) - |u - t|) * F u = 0 := fun u => by
    rw [max_eq_left (by linarith [abs_nonneg (u - t)]), zero_mul]
  refine ⟨le_rfl, ?_, ?_⟩
  · rw [show (0:ℝ) ^ 2 = 0 by norm_num, mul_zero]
    exact hE.le
  · simp only [hz, integral_zero, mul_zero]
    exact hE.le

theorem tentSet_closed (F : ℝ → ℝ) (L E t : ℝ)
    (hcont : Continuous fun h : ℝ => ∫ u, max 0 (h - |u - t|) * F u) :
    IsClosed (tentSet F L E t) := by
  have e : tentSet F L E t = {h : ℝ | 0 ≤ h} ∩
      ({h : ℝ | L * h ^ 2 ≤ E} ∩ {h : ℝ | L * ∫ u, max 0 (h - |u - t|) * F u ≤ E}) := by
    ext h
    simp only [tentSet, Set.mem_setOf_eq, Set.mem_inter_iff, and_assoc]
  rw [e]
  exact (isClosed_le continuous_const continuous_id).inter
    ((isClosed_le (continuous_const.mul (continuous_id.pow 2)) continuous_const).inter
      (isClosed_le (continuous_const.mul hcont) continuous_const))

theorem tentSup_facts (F : ℝ → ℝ) (M : ℝ) (hFm : AEStronglyMeasurable F volume)
    (hF0 : ∀ u, 0 ≤ F u) (hFM : ∀ u, |F u| ≤ M) (L E K : ℝ) (hL : 0 < L) (hE : 0 < E)
    (hK : 0 < K) (hK1 : 1 ≤ K) (hMK : M ≤ K) :
    (∀ t t' : ℝ, |sSup (tentSet F L E t) - sSup (tentSet F L E t')| ≤ |t - t'|) ∧
    ∀ t : ℝ, Real.sqrt (E / (K * L)) ≤ sSup (tentSet F L E t) ∧
      L * (sSup (tentSet F L E t)) ^ 2 ≤ E ∧
      L * (∫ u, max 0 (sSup (tentSet F L E t) - |u - t|) * F u) ≤ E ∧
      (L * (sSup (tentSet F L E t)) ^ 2 = E ∨
        L * (∫ u, max 0 (sSup (tentSet F L E t) - |u - t|) * F u) = E) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hFM 0)
  have hcont : ∀ t, Continuous (fun h : ℝ => ∫ u, max 0 (h - |u - t|) * F u) :=
    fun t => tentK_cont F M hFm hFM t
  have hsupmem : ∀ t, sSup (tentSet F L E t) ∈ tentSet F L E t := fun t =>
    (tentSet_closed F L E t (hcont t)).csSup_mem ⟨0, tentSet_zero_mem F L E t hE⟩
      (tentSet_bdd F L E t hL)
  have hle : ∀ t h, h ∈ tentSet F L E t → h ≤ sSup (tentSet F L E t) := fun t h hh =>
    le_csSup (tentSet_bdd F L E t hL) hh
  have hshift : ∀ t t' h, h ∈ tentSet F L E t → max (h - |t' - t|) 0 ∈ tentSet F L E t' := by
    intro t t' h hh
    obtain ⟨h0, h1, h2⟩ := hh
    have hx0 : 0 ≤ max (h - |t' - t|) 0 := le_max_right _ _
    have hxh : max (h - |t' - t|) 0 ≤ h := max_le (by linarith [abs_nonneg (t' - t)]) h0
    refine ⟨hx0, ?_, ?_⟩
    · have hsq : (max (h - |t' - t|) 0) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hx0 hxh 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hL.le]
    · calc L * ∫ u, max 0 (max (h - |t' - t|) 0 - |u - t'|) * F u
          ≤ L * ∫ u, max 0 (h - |u - t|) * F u :=
            mul_le_mul_of_nonneg_left (tentK_mono F M hFm hFM hF0 t t' h) hL.le
        _ ≤ E := h2
  have hstep : ∀ t t', sSup (tentSet F L E t) - |t' - t| ≤ sSup (tentSet F L E t') := by
    intro t t'
    have h1 := hle t' _ (hshift t t' _ (hsupmem t))
    have h2 := le_max_left (sSup (tentSet F L E t) - |t' - t|) 0
    linarith
  have hlip : ∀ t t', |sSup (tentSet F L E t) - sSup (tentSet F L E t')| ≤ |t - t'| := by
    intro t t'
    have h1 := hstep t t'
    have h2 := hstep t' t
    rw [abs_sub_le_iff]
    constructor <;> linarith [abs_sub_comm t' t]
  have hlow_mem : ∀ t, Real.sqrt (E / (K * L)) ∈ tentSet F L E t := by
    intro t
    have hh0nn : 0 ≤ Real.sqrt (E / (K * L)) := Real.sqrt_nonneg _
    have hh0sq : (Real.sqrt (E / (K * L))) ^ 2 = E / (K * L) :=
      Real.sq_sqrt (by positivity)
    refine ⟨hh0nn, ?_, ?_⟩
    · rw [hh0sq]
      have e : L * (E / (K * L)) = E / K := by field_simp
      rw [e, div_le_iff₀ hK]
      nlinarith [mul_le_mul_of_nonneg_left hK1 hE.le]
    · have hI : ∫ u, max 0 (Real.sqrt (E / (K * L)) - |u - t|) * F u
          ≤ M * (Real.sqrt (E / (K * L))) ^ 2 := by
        calc ∫ u, max 0 (Real.sqrt (E / (K * L)) - |u - t|) * F u
            ≤ ∫ u, max 0 (Real.sqrt (E / (K * L)) - |u - t|) * M := by
              apply integral_mono
                (tentK_int F M hFm hFM t _ (max 0 _) (le_max_left _ _) (le_max_right _ _))
                (tentK_int (fun _ => M) M aestronglyMeasurable_const
                  (fun u => by rw [abs_of_nonneg hM0]) t _ (max 0 _) (le_max_left _ _)
                  (le_max_right _ _))
              intro u
              exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hFM u)) (le_max_left _ _)
          _ = M * (Real.sqrt (E / (K * L))) ^ 2 := by
              rw [integral_mul_const, tentK_area t _ hh0nn]
              ring
      have hbound : L * (M * (Real.sqrt (E / (K * L))) ^ 2) ≤ E := by
        rw [hh0sq]
        have e : L * (M * (E / (K * L))) = M * E / K := by field_simp
        rw [e, div_le_iff₀ hK]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hI hL.le]
  refine ⟨hlip, fun t => ⟨le_csSup (tentSet_bdd F L E t hL) (hlow_mem t),
    (hsupmem t).2.1, (hsupmem t).2.2, ?_⟩⟩
  have hmem := hsupmem t
  by_cases e1 : L * (sSup (tentSet F L E t)) ^ 2 = E
  · exact Or.inl e1
  by_cases e2 : L * (∫ u, max 0 (sSup (tentSet F L E t) - |u - t|) * F u) = E
  · exact Or.inr e2
  exfalso
  have l1 : L * (sSup (tentSet F L E t)) ^ 2 < E := lt_of_le_of_ne hmem.2.1 e1
  have l2 : L * (∫ u, max 0 (sSup (tentSet F L E t) - |u - t|) * F u) < E :=
    lt_of_le_of_ne hmem.2.2 e2
  have hU : IsOpen {h : ℝ | L * h ^ 2 < E ∧
      L * (∫ u, max 0 (h - |u - t|) * F u) < E} := by
    simp only [Set.setOf_and]
    exact (isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const).inter
      (isOpen_lt (continuous_const.mul (hcont t)) continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (sSup (tentSet F L E t)) ⟨l1, l2⟩
  have hd : sSup (tentSet F L E t) + ε / 2 ∈ Metric.ball (sSup (tentSet F L E t)) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  obtain ⟨u1, u2⟩ := hball hd
  have hmem2 : sSup (tentSet F L E t) + ε / 2 ∈ tentSet F L E t :=
    ⟨by linarith [hmem.1], u1.le, u2.le⟩
  have := hle t _ hmem2
  linarith

end RepulsiveChaos
