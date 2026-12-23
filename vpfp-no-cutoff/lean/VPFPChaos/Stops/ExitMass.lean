module

public import VPFPChaos.Stops.Reductions

/-! # Common reduction for the exit estimates (`exit_V`, `exit_M`, `exit_Q`)

* `surv_antitone`: the survival weight is nonincreasing in time.
* `exitMass_mesh`: an exit mass is bounded by the exit at time zero, the exceptional set, and a
  finite sum over mesh times of the `E`-operator applied to the indicators of the events
  `F j` (the union over the index set `J` is taken inside the sum). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction} (D : ExitData I)

/-- `Aint` is monotone in the time (its integrand is nonnegative and bounded). -/
theorem Aint_mono_time [NeZero D.N] {s t : ℝ≥0} (hst : s ≤ t) (p : Samp (UH D.N) D.N) :
    Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr s p ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p := by
  have hZc := D.hZ.cont
  have hint : ∀ a b : ℝ, IntervalIntegrable (clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p) volume a b :=
    fun a b => intervalIntegrable_of_bdd (clockG_measurable D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr hZc p)
      (C := D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) (fun u => by
        rw [Real.norm_of_nonneg (clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)]
        exact clockG_le D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u) a b
  rw [Aint_eq_primitive, Aint_eq_primitive, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s t)]
  have hnn : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ), clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.2 hst)
      (fun u _ => clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)
  linarith

/-- **L1.** The survival weight is nonincreasing in time, and at most one. -/
theorem surv_antitone [NeZero D.N] {s t : ℝ≥0} (hst : s ≤ t) (p : Samp (UH D.N) D.N) :
    D.surv t p ≤ D.surv s p := by
  unfold ExitData.surv
  exact Real.exp_le_exp.2 (neg_le_neg (Aint_mono_time D hst p))

theorem surv_le_one [NeZero D.N] (t : ℝ≥0) (p : Samp (UH D.N) D.N) : D.surv t p ≤ 1 := by
  unfold ExitData.surv
  apply Real.exp_le_one_iff.2
  have := Aint_nonneg' D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr t p
  linarith

/-- Measurability of the integrand of `E` for a measurable event `F` of the configuration. -/
theorem measurable_Eint (t : ℝ≥0) {F : Config D.N → Prop} (hF : MeasurableSet {z | F z}) :
    Measurable (fun p : Samp (UH D.N) D.N => if (t : ℝ≥0∞) < D.z1 p then
      ENNReal.ofReal (D.surv t p) * (if F (D.Zr t p) then 1 else 0) else 0) := by
  have hZt : Measurable (D.Zr t) := (D.hZ.adapted t).mono (filt_le t) le_rfl
  have hset : MeasurableSet {p : Samp (UH D.N) D.N | F (D.Zr t p)} := hF.preimage hZt
  exact Measurable.ite (measurableSet_lt measurable_const D.measurable_z1)
    ((ENNReal.measurable_ofReal.comp (D.measurable_surv t)).mul
      (Measurable.ite hset measurable_const measurable_const))
    measurable_const

/-- The integral of the `E`-integrand over the sample is the `E`-operator. -/
theorem E_eq_integral (t : ℝ≥0) (h : Config D.N → ℝ≥0∞) :
    D.E t h = ∫⁻ p, (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) * h (D.Zr t p) else 0)
      ∂D.P := rfl

/-- The time-zero exit event `{ζ_1 = 0, Ex(Z_0)}` is measurable. -/
theorem zero_exit_measurable [NeZero D.N] (Ex : UH D.N → Config D.N → Prop)
    (hEx0 : MeasurableSet {u : UH D.N | Ex u u.1}) :
    MeasurableSet {p : Samp (UH D.N) D.N | D.z1 p = 0 ∧ Ex p.1 (D.Zr 0 p)} := by
  have hset : {p : Samp (UH D.N) D.N | Ex p.1 (D.Zr 0 p)} = {u : UH D.N | Ex u u.1} ×ˢ
      (Set.univ : Set (Fin D.N → C(ℝ≥0, Pos))) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [D.hZ.start p]
  have h1 : MeasurableSet {p : Samp (UH D.N) D.N | Ex p.1 (D.Zr 0 p)} := by
    rw [hset]; exact hEx0.prod MeasurableSet.univ
  exact (D.measurable_z1 (measurableSet_singleton 0)).inter h1

/-- **L2 (exit at time zero).** The mass of the exits at time `0` is at most the initial measure
of the bad set `{u | Ex u u.1}`. -/
theorem exitMass_zero_le [NeZero D.N] (Ex : UH D.N → Config D.N → Prop)
    (hEx0 : MeasurableSet {u : UH D.N | Ex u u.1}) :
    ∫⁻ p, Set.indicator {p : Samp (UH D.N) D.N | D.z1 p = 0 ∧ Ex p.1 (D.Zr 0 p)} 1 p ∂D.P
      ≤ D.ν {u | Ex u u.1} := by
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  have hset : {p : Samp (UH D.N) D.N | D.z1 p = 0 ∧ Ex p.1 (D.Zr 0 p)} =
      {p : Samp (UH D.N) D.N | D.z1 p = 0} ∩ ({u : UH D.N | Ex u u.1} ×ˢ
        (Set.univ : Set (Fin D.N → C(ℝ≥0, Pos)))) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
    rw [D.hZ.start p]
  rw [lintegral_indicator_one (zero_exit_measurable D Ex hEx0), hset]
  refine le_trans (measure_mono Set.inter_subset_right) ?_
  unfold ExitData.P Pr
  rw [Measure.prod_prod, measure_univ, mul_one]

/-- **L3 (exit mass by mesh).** Let `Ex` be the exit event. Outside an exceptional set `Nn`, an exit
at a positive time `ζ_1 ≤ T` is witnessed at a mesh time `mδ < ζ_1` (`m ≤ K`) by one of the events
`F j`. Then the exit mass is at most the exit at time zero, plus `P(Nn)`, plus the sum over the mesh
times and events of the `E`-operator. -/
theorem exitMass_mesh [NeZero D.N] {J : Type} [Fintype J]
    (Ex : UH D.N → Config D.N → Prop) (hEx0 : MeasurableSet {u : UH D.N | Ex u u.1})
    (F : J → Config D.N → Prop) (hF : ∀ j, MeasurableSet {z | F j z})
    (Nn : Set (Samp (UH D.N) D.N)) (hNn : MeasurableSet Nn) (δ : ℝ) (K : ℕ)
    (hmesh : ∀ᵐ p ∂D.P, p ∉ Nn → 0 < D.z1 p → D.z1 p ≤ (D.T : ℝ≥0∞) →
      Ex p.1 (D.Zr (D.z1 p).toNNReal p) →
        ∃ m : ℕ, m ≤ K ∧ ((((m : ℝ) * δ).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
          ∃ j, F j (D.Zr ((m : ℝ) * δ).toNNReal p)) :
    D.exitMass Ex ≤ D.ν {u | Ex u u.1} + D.P Nn +
      ∑ m ∈ Finset.range (K + 1), ∑ j : J,
        D.E ((m : ℝ) * δ).toNNReal (fun z => if F j z then 1 else 0) := by
  set S : Set (Samp (UH D.N) D.N) := {p | D.z1 p = 0 ∧ Ex p.1 (D.Zr 0 p)} with hS
  set C : ℕ → J → Samp (UH D.N) D.N → ℝ≥0∞ := fun m j p =>
    if (((((m : ℝ) * δ).toNNReal : ℝ≥0) : ℝ≥0∞)) < D.z1 p then
      ENNReal.ofReal (D.surv ((m : ℝ) * δ).toNNReal p) *
        (if F j (D.Zr ((m : ℝ) * δ).toNNReal p) then 1 else 0) else 0 with hC
  have hAm : Measurable (Set.indicator S (1 : Samp (UH D.N) D.N → ℝ≥0∞)) :=
    measurable_const.indicator (zero_exit_measurable D Ex hEx0)
  have hBm : Measurable (Set.indicator Nn (1 : Samp (UH D.N) D.N → ℝ≥0∞)) :=
    measurable_const.indicator hNn
  have hCm : ∀ m j, Measurable (C m j) := fun m j => measurable_Eint D _ (hF j)
  have hpt : ∀ᵐ p ∂D.P, (if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
      Ex p.1 (D.Zr (D.z1 p).toNNReal p) then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0)
      ≤ Set.indicator S 1 p + Set.indicator Nn 1 p + ∑ m ∈ Finset.range (K + 1), ∑ j : J, C m j p := by
    filter_upwards [hmesh] with p hp
    by_cases hc : D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
        Ex p.1 (D.Zr (D.z1 p).toNNReal p)
    · rw [if_pos hc]
      obtain ⟨hz, _, hEx'⟩ := hc
      rcases eq_or_ne (D.z1 p) 0 with h0 | h0
      · have hEx2 : Ex p.1 (D.Zr 0 p) := by
          rw [h0, ENNReal.toNNReal_zero] at hEx'; exact hEx'
        have hpS : p ∈ S := ⟨h0, hEx2⟩
        have hA : Set.indicator S (1 : Samp (UH D.N) D.N → ℝ≥0∞) p = 1 := Set.indicator_of_mem hpS 1
        refine le_trans (ENNReal.ofReal_le_one.2 (surv_le_one D _ p)) ?_
        rw [← hA]
        exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl zero_le) zero_le
      · have hpos : 0 < D.z1 p := pos_iff_ne_zero.2 h0
        by_cases hpN : p ∈ Nn
        · have hB : Set.indicator Nn (1 : Samp (UH D.N) D.N → ℝ≥0∞) p = 1 :=
            Set.indicator_of_mem hpN 1
          refine le_trans (ENNReal.ofReal_le_one.2 (surv_le_one D _ p)) ?_
          rw [← hB]
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le) zero_le
        · obtain ⟨m, hm, hlt, j, hj⟩ := hp hpN hpos hz hEx'
          have hz' : ((D.z1 p).toNNReal : ℝ≥0∞) = D.z1 p :=
            ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hz)
          have htle : ((m : ℝ) * δ).toNNReal ≤ (D.z1 p).toNNReal := by
            have h' := hlt
            rw [← hz'] at h'
            exact (ENNReal.coe_lt_coe.1 h').le
          have hterm : C m j p = ENNReal.ofReal (D.surv ((m : ℝ) * δ).toNNReal p) := by
            simp only [hC, if_pos hlt, if_pos hj, mul_one]
          have hsurv := surv_antitone D htle p
          calc ENNReal.ofReal (D.surv (D.z1 p).toNNReal p)
              ≤ C m j p := by rw [hterm]; exact ENNReal.ofReal_le_ofReal hsurv
            _ ≤ ∑ j' : J, C m j' p :=
                Finset.single_le_sum (f := fun j' => C m j' p) (fun _ _ => zero_le) (Finset.mem_univ j)
            _ ≤ ∑ m' ∈ Finset.range (K + 1), ∑ j' : J, C m' j' p :=
                Finset.single_le_sum (f := fun m' => ∑ j' : J, C m' j' p) (fun _ _ => zero_le)
                  (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
            _ ≤ Set.indicator S 1 p + Set.indicator Nn 1 p + ∑ m ∈ Finset.range (K + 1), ∑ j : J, C m j p :=
                le_add_of_nonneg_left (zero_le)
    · rw [if_neg hc]; exact zero_le
  calc D.exitMass Ex
      = ∫⁻ p, (if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
          Ex p.1 (D.Zr (D.z1 p).toNNReal p) then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0)
          ∂D.P := rfl
    _ ≤ ∫⁻ p, (Set.indicator S 1 p + Set.indicator Nn 1 p + ∑ m ∈ Finset.range (K + 1), ∑ j : J, C m j p)
          ∂D.P := lintegral_mono_ae hpt
    _ = (∫⁻ p, Set.indicator S 1 p ∂D.P) + (∫⁻ p, Set.indicator Nn 1 p ∂D.P) +
          ∑ m ∈ Finset.range (K + 1), ∑ j : J, ∫⁻ p, C m j p ∂D.P := by
          rw [lintegral_add_left (f := fun p => Set.indicator S 1 p + Set.indicator Nn 1 p) (hAm.add hBm),
            lintegral_add_left (f := Set.indicator S 1) hAm,
            lintegral_finsetSum _ (fun m _ => Finset.measurable_sum _ fun j _ => hCm m j)]
          congr 1
          exact Finset.sum_congr rfl fun m _ => lintegral_finsetSum _ fun j _ => hCm m j
    _ ≤ D.ν {u | Ex u u.1} + D.P Nn + ∑ m ∈ Finset.range (K + 1), ∑ j : J,
          D.E ((m : ℝ) * δ).toNNReal (fun z => if F j z then 1 else 0) := by
          refine add_le_add (add_le_add (exitMass_zero_le D Ex hEx0) ?_) le_rfl
          rw [lintegral_indicator_one hNn]

end VPFPChaos.Stops

end
