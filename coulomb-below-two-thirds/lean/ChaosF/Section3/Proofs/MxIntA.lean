module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.MxG1B

/-! # Part F, Section 3: measurability and continuity helpers for the integrability `mxd_int` (FILE MxIntA, prefix `mxi_`)

An integrand of the form `if e ≤ u then G u * (if Q u then 1 else 0) else 0` is interval integrable on `[a,b]`
when `G` is continuous on `[a,b]` and `{Q}` is measurable on `[a,b]` (the indicator of a set which is
relatively closed or open): it is bounded (compactness) and measurable on `[a,b]`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

lemma mxi_le {a b : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    MeasurableSet ({u | f u ≤ g u} ∩ Icc a b) := by
  have h := (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic : IsClosed (Iic (0 : ℝ)))
  have h2 : ({u | f u ≤ g u} ∩ Icc a b) = Icc a b ∩ (fun u => f u - g u) ⁻¹' Iic 0 := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic, sub_nonpos]
    tauto
  rw [h2]
  exact h.measurableSet

lemma mxi_and {a b : ℝ} {A B : ℝ → Prop} (hA : MeasurableSet ({u | A u} ∩ Icc a b))
    (hB : MeasurableSet ({u | B u} ∩ Icc a b)) : MeasurableSet ({u | A u ∧ B u} ∩ Icc a b) := by
  have h : ({u | A u ∧ B u} ∩ Icc a b) = ({u | A u} ∩ Icc a b) ∩ ({u | B u} ∩ Icc a b) := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq]
    tauto
  rw [h]
  exact hA.inter hB

/-- The indicator of a set `K` of which `K ∩ [a,b]` is measurable, applied to a function continuous on `[a,b]`. -/
lemma mxi_ind {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ} (hG : ContinuousOn G (Icc a b))
    {K : Set ℝ} (hK : MeasurableSet (K ∩ Icc a b)) :
    IntervalIntegrable (K.indicator G) volume a b := by
  have hm : AEStronglyMeasurable ((K ∩ Icc a b).indicator G) (volume.restrict (Icc a b)) :=
    (hG.aestronglyMeasurable measurableSet_Icc).indicator hK
  have hm2 : AEStronglyMeasurable (K.indicator G) (volume.restrict (Icc a b)) := by
    refine hm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    by_cases h : u ∈ K
    · simp [Set.indicator_apply, h, hu]
    · simp [Set.indicator_apply, h]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  rw [intervalIntegrable_iff, uIoc_of_le hab]
  refine Integrable.mono' (integrable_const C)
    (hm2.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu' : u ∈ Icc a b := Ioc_subset_Icc_self hu
  by_cases h : u ∈ K
  · rw [Set.indicator_of_mem h]
    exact hC u hu'
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact (norm_nonneg _).trans (hC a ⟨le_rfl, hab⟩)

/-- The summand `if e ≤ u then G u * (if Q u then 1 else 0) else 0`. -/
lemma mxi_t1 {a b e : ℝ} (hab : a ≤ b) {G : ℝ → ℝ} {Q : ℝ → Prop} [DecidablePred Q] (hG : ContinuousOn G (Icc a b))
    (hQ : MeasurableSet ({u | Q u} ∩ Icc a b)) :
    IntervalIntegrable (fun u => if e ≤ u then G u * (if Q u then 1 else 0) else 0) volume a b := by
  have hK : MeasurableSet ({u | e ≤ u ∧ Q u} ∩ Icc a b) := by
    have h : ({u | e ≤ u ∧ Q u} ∩ Icc a b) = Ici e ∩ ({u | Q u} ∩ Icc a b) := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_Ici]
      tauto
    rw [h]
    exact measurableSet_Ici.inter hQ
  convert mxi_ind hab hG hK using 1
  funext u
  by_cases h1 : e ≤ u <;> by_cases h2 : Q u <;> simp [Set.indicator_apply, h1, h2]

/-- The summand `if e ≤ u then (if u < τ then G u * (if Q u then 1 else 0) else 0) else 0`. -/
lemma mxi_t2 {a b e τ : ℝ} (hab : a ≤ b) {G : ℝ → ℝ} {Q : ℝ → Prop} [DecidablePred Q] (hG : ContinuousOn G (Icc a b))
    (hQ : MeasurableSet ({u | Q u} ∩ Icc a b)) :
    IntervalIntegrable (fun u => if e ≤ u then (if u < τ then G u * (if Q u then 1 else 0) else 0) else 0)
      volume a b := by
  have hK : MeasurableSet ({u | e ≤ u ∧ u < τ ∧ Q u} ∩ Icc a b) := by
    have h : ({u | e ≤ u ∧ u < τ ∧ Q u} ∩ Icc a b)
        = Ici e ∩ (Iio τ ∩ ({u | Q u} ∩ Icc a b)) := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_Ici, mem_Iio]
      tauto
    rw [h]
    exact measurableSet_Ici.inter (measurableSet_Iio.inter hQ)
  convert mxi_ind hab hG hK using 1
  funext u
  by_cases h1 : e ≤ u <;> by_cases h2 : u < τ <;> by_cases h3 : Q u <;>
    simp [Set.indicator_apply, h1, h2, h3]

lemma mxi_gam_cont (vs W : ℝ) (M : ℕ) : Continuous (fun v : Pos => mx_Gam vs W M v) := by
  unfold mx_Gam
  exact Continuous.inv₀ (by fun_prop) (fun v => pow_ne_zero _ (by positivity))

lemma mxi_c_cont {a : ℝ} (ha : 0 < a) : Continuous (fun v : Pos => mx_c a v) := by
  unfold mx_c
  exact Continuous.inv₀ (by fun_prop) (fun v => by positivity)

lemma mxi_h_cont : Continuous mx_h := by
  unfold mx_h
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma mxi_pw_cont {hh A0 bb W : ℝ} (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W) :
    Continuous (fun v : Pos => mx_pw hh A0 bb W v) := by
  unfold mx_pw
  have hbase : Continuous fun v : Pos => (1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun v => by positivity)
  have hr : Continuous fun v : Pos => ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) :=
    hbase.rpow_const (fun v => Or.inr (by norm_num))
  have hinv : Continuous fun v : Pos => (A0 + bb * ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4))⁻¹ :=
    Continuous.inv₀ (continuous_const.add (continuous_const.mul hr)) (fun v => by positivity)
  exact continuous_const.mul
    (Continuous.rpow_const (continuous_const.add (hinv.pow 2)) (fun v => Or.inl (by positivity)))

lemma mxi_hh_facts (N : ℕ) (hNp : (0 : ℝ) < N) (κ : Cls) :
    0 < mx_hh N κ ∧ 0 ≤ mx_A0 N κ ∧ 0 < mx_bcl N κ := by
  refine ⟨?_, ?_, ?_⟩ <;> cases κ
  all_goals first
    | exact mx_sc_pos _ N hNp
    | exact le_rfl
    | exact mx_sc_nonneg _ N

end ChaosF.Proofs
