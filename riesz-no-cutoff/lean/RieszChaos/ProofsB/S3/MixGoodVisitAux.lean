module

public import RieszChaos.ProofsB.S3.MixGoodVisit

/-!
# Measurability of the visit occupation time and its interval integrability
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_vis_occupation_stronglyMeasurable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hT : 0 < T) {s r h : ℝ} (hh0 : 0 ≤ h) (w' : Phase) :
    StronglyMeasurable (fun w : Phase =>
      ∫ u in (0 : ℝ)..h,
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume) := by
  classical
  let S : Set (ℝ × Phase) := {q : ℝ × Phase |
    ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
      position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r}
  have hSmeas : MeasurableSet S := s2VisSet_joint_measurable hframe hT s r w'
  let SR : ℝ × Phase → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hSRmeas : Measurable SR := measurable_const.indicator hSmeas
  have hpointeq : ∀ (u : ℝ) (w : Phase),
      (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w = SR (u, w) := by
    intro u w
    by_cases hw : w ∈ s2VisSet T Φ s r w' u
    · have hmem : (u, w) ∈ S := by simpa [S, s2VisSet] using hw
      simp [SR, Set.indicator, hw, hmem]
    · have hmem : (u, w) ∉ S := by
        intro hm; exact hw (by simpa [S, s2VisSet] using hm)
      simp [SR, Set.indicator, hw, hmem]
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) h)
  have hstrong : StronglyMeasurable (fun w : Phase => ∫ u : ℝ, SR (u, w) ∂ρ) :=
    MeasureTheory.StronglyMeasurable.integral_prod_left' (μ := ρ) hSRmeas.stronglyMeasurable
  have heq : (fun w : Phase => ∫ u in (0 : ℝ)..h,
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume) =
      fun w : Phase => ∫ u : ℝ, SR (u, w) ∂ρ := by
    funext w
    rw [intervalIntegral.integral_of_le (μ := volume) hh0]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact (hpointeq u w).symm
  rw [heq]
  exact hstrong

lemma mix_vis_indicator_intervalIntegrable {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ)
    (hT : 0 < T) {s r h : ℝ} (hh0 : 0 ≤ h) (w' w : Phase) :
    IntervalIntegrable (fun u : ℝ =>
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w) volume 0 h := by
  classical
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh0]
  have hSmeas : MeasurableSet {q : ℝ × Phase |
      ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
        position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} :=
    s2VisSet_joint_measurable hframe hT s r w'
  have hpairw : Measurable (fun u : ℝ => (u, w)) :=
    measurable_id.prodMk (measurable_const (a := w))
  have hpred : MeasurableSet {u : ℝ | (u, w) ∈
      {q : ℝ × Phase |
        ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
          position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r}} :=
    hSmeas.preimage hpairw
  have hmeas : AEStronglyMeasurable (fun u : ℝ =>
      (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w)
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) h)) := by
    have heq : (fun u : ℝ => (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w) =
        fun u : ℝ => if (u, w) ∈ {q : ℝ × Phase |
          ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
            position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} then (1 : ℝ) else 0 := by
      funext u
      by_cases hw : w ∈ s2VisSet T Φ s r w' u
      · have hmem : (u, w) ∈ {q : ℝ × Phase |
            ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
              position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} := by
          simpa [s2VisSet] using hw
        simp [Set.indicator, hw, hmem]
      · have hmem : (u, w) ∉ {q : ℝ × Phase |
            ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
              position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} := by
          intro hm; exact hw (by simpa [s2VisSet] using hm)
        simp [Set.indicator, hw, hmem]
    rw [heq]
    exact (measurable_const.ite hpred measurable_const).aestronglyMeasurable
  have hfin : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) h) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine MeasureTheory.IntegrableOn.of_bound hfin hmeas 1 ?_
  refine Eventually.of_forall fun u => ?_
  by_cases hw : w ∈ s2VisSet T Φ s r w' u <;> simp [hw, Set.indicator]

end RieszChaos.ProofsB
