module

public import ChaosF.Section7.Proofs.SignedTubeMass

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A measurable, occupation-based majorant of the projected tube hit.
Use it for the finite catalogue instead of a projection of a hit
predicate. -/
noncomputable def signedTubeTest (φ : ℝ → ℝ → Phase → Phase) (s a b y u : ℝ)
    (z : Phase) : Set Phase :=
  {w | ENNReal.ofReal (y/u) ≤ volume {t ∈ Icc a b |
    ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y ∧ ‖(φ t s z).2-(φ t s w).2‖ ≤ 2*u}}

theorem signed_tube_test_meas {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {s a b y u : ℝ}
    (hs : s∈paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad) (hle : a ≤ b)
    (z : Phase) : MeasurableSet (signedTubeTest φ s a b y u z) := by
  let c := fun t : ℝ => max a (min t b)
  have hc (t) : c t∈Icc a b := ⟨le_max_left _ _,max_le hle (min_le_right _ _)⟩
  have he (t) (ht : t∈Icc a b) : c t=t := by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hflow := visit_flow_continuous_on_clock hφ hs c hcc (fun t => hab (hc t))
  have hfix : Continuous (fun p : Phase × ℝ => φ (c p.2) s z) :=
    hflow.comp (continuous_const.prodMk continuous_snd)
  let A : Set (Phase × ℝ) := {p | p.2∈Icc a b ∧
    ‖(φ (c p.2) s z).1-(φ (c p.2) s p.1).1‖ ≤ 3*y ∧ ‖(φ (c p.2) s z).2-(φ (c p.2) s p.1).2‖ ≤ 2*u}
  have hA : MeasurableSet A := (measurable_snd measurableSet_Icc).inter
    ((measurableSet_le (hfix.fst.sub hflow.fst).norm.measurable measurable_const).inter
      (measurableSet_le (hfix.snd.sub hflow.snd).norm.measurable measurable_const))
  have hAe (w : Phase) : (fun t => (w,t)) ⁻¹' A =
      {t∈Icc a b | ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y ∧ ‖(φ t s z).2-(φ t s w).2‖ ≤ 2*u} := by
    ext t
    simp only [preimage,mem_setOf_eq,A]
    by_cases ht : t∈Icc a b
    · simp only [ht,true_and,he t ht]
    · simp only [ht,false_and]
  unfold signedTubeTest
  simp_rw [←hAe]
  exact measurableSet_le measurable_const (measurable_measure_prodMk_left hA)

theorem signed_tube_hit_subset_test {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveChaos.RepulsiveData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {s a b y u : ℝ}
    (hs : s∈paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad) (hle : a ≤ b)
    (hy : 0 < y) (hu : 0 < u) (hyu : y ≤ (b-a)*u) (hsmall : Cf*(b-a)^2 ≤ 1/4)
    (z : Phase) :
    {w | ∃ t∈Icc a b, ‖(φ t s z).1-(φ t s w).1‖ ≤ y ∧ ‖(φ t s z).2-(φ t s w).2‖ ≤ u} ⊆
      signedTubeTest φ s a b y u z := by
  intro w hw
  obtain ⟨t,ht,htx,htv⟩ := hw
  have hver := visit_flow_occupation hf hφ hs hab le_rfl (sub_nonneg.mpr hle) hu hyu hsmall z w ht htx htv
  have hm := visit_window_volume a b t (y/u) ht (div_nonneg hy.le hu.le) ((div_le_iff₀ hu).mpr hyu)
  exact hm.trans (measure_mono (fun q ⟨hq,hnear⟩ => by
    refine ⟨hq,hver.2 q hq ?_,hver.1 q hq⟩
    exact abs_le.mpr ⟨by linarith [hnear.1],by linarith [hnear.2]⟩))

theorem signed_tube_test_subset_larger_hit {φ : ℝ → ℝ → Phase → Phase} {s a b y u : ℝ}
    (hy : 0 < y) (hu : 0 < u) (z : Phase) :
    signedTubeTest φ s a b y u z ⊆
      {w | ∃ t∈Icc a b, ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y ∧ ‖(φ t s z).2-(φ t s w).2‖ ≤ 3*u} := by
  intro w hw
  let A := {t∈Icc a b | ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y ∧ ‖(φ t s z).2-(φ t s w).2‖ ≤ 2*u}
  have hA : 0 < volume A := (ENNReal.ofReal_pos.mpr (div_pos hy hu)).trans_le hw
  have hne : A.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hA
    exact hA.false
  obtain ⟨t,ht,hx,hv⟩ := hne
  exact ⟨t,ht,hx,hv.trans (by linarith)⟩

end ChaosF.S7
