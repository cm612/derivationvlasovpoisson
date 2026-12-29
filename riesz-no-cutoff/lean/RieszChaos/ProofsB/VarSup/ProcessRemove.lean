module

public import RieszChaos.ProofsB.VarSup.ProcessLocalize
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! # Removal of the upper likelihood barrier (TeX 605–647) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {T : ℝ} {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : Type} [MeasurableSpace Ω]
  {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {l : E → ℝ}
  {X : (n : ℕ) → Config n → C(Icc (0 : ℝ) T, E)} {Y : Ω → C(Icc (0 : ℝ) T, E)}

variable [CompleteSpace E]

/-- Open-set lower bound including the event that the barrier is never reached. -/
theorem varSup_process_lower (hT : 0 < T) (hl : LipschitzWith 1 l)
    (hm : VarSupStoppedModulus l μ X) (hg : VarSupStoppedGrid l μ ν X Y)
    (hy : AEMeasurable Y ν) {U : Set C(Icc (0 : ℝ) T, E)} (hU : IsOpen U)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      ν (Y ⁻¹' U) ≤ μ n {z | X n z ∈ U ∧ ∀ t, l (X n z t) < M} + δ := by
  have hd := ENNReal.half_pos hδ.ne'
  obtain ⟨K,hKU,hK,hsmall⟩ := hU.measurableSet.exists_isCompact_lt_add
    (measure_ne_top (ν.map Y) _) hd.ne'
  rw [Measure.map_apply_of_aemeasurable hy hU.measurableSet,
    Measure.map_apply_of_aemeasurable hy hK.measurableSet] at hsmall
  obtain ⟨M,hM,he⟩ := varSup_process_localize hT hl hm hg hK hU hKU hd
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with n hn
  exact hsmall.le.trans ((add_le_add hn le_rfl).trans (by rw [add_assoc, ENNReal.add_halves]))

/-- Joint convergence and small probability of reaching a high barrier. -/
theorem varSup_process_remove (hT : 0 < T) (hl : LipschitzWith 1 l)
    (hm : VarSupStoppedModulus l μ X) (hg : VarSupStoppedGrid l μ ν X Y)
    (hx : ∀ n, AEMeasurable (X n) (μ n)) (hy : AEMeasurable Y ν) :
    TendstoInDistribution X atTop Y μ ν ∧
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      μ n {z | ∃ t, M ≤ l (X n z t)} ≤ δ := by
  constructor
  · apply varSup_process_portmanteau hx hy
    intro U hU δ hδ
    obtain ⟨_,_,h⟩ := varSup_process_lower hT hl hm hg hy hU hδ
    filter_upwards [h] with n hn
    exact hn.trans (add_le_add (measure_mono fun z hz => hz.1) le_rfl)
  intro δ hδ
  obtain ⟨M,hM,h⟩ := varSup_process_lower hT hl hm hg hy isOpen_univ hδ
  refine ⟨M,hM,?_⟩
  let B := {x : C(Icc (0 : ℝ) T, E) | ∀ t, l (x t) < M}
  have hB : IsOpen B := by
    simpa only [MapsTo, mem_univ, forall_const, mem_ofPred_eq, B] using
      (ContinuousMap.isOpen_setOfPred_mapsTo
        (isCompact_univ : IsCompact (univ : Set (Icc (0 : ℝ) T)))
        (isOpen_lt hl.continuous (continuous_const (y := M))))
  filter_upwards [h] with n hn
  simp only [preimage_univ,measure_univ,mem_univ,true_and] at hn
  have heq : {z | ∃ t, M ≤ l (X n z t)} = (X n ⁻¹' B)ᶜ := by
    ext z
    change (∃ t, M ≤ l (X n z t)) ↔ ¬ ∀ t, l (X n z t) < M
    rw [not_forall]
    simp only [not_lt]
  rw [heq,prob_compl_eq_one_sub₀ ((hx n).nullMeasurable hB.measurableSet)]
  exact tsub_le_iff_left.mpr hn

end RieszChaos.ProofsB
