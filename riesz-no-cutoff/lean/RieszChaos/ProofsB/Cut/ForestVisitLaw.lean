module

public import RieszChaos.ProofsB.Cut.ForestAttached
public import RieszChaos.ProofsB.Cut.ForestVisit
public import RieszChaos.ProofsB.Cut.ForestSwitch

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

def cut_visit_anchor {N : ℕ} {κ : Type} {i j : Fin N}
    (V : CutVisitLabels κ i j) (a : κ) : Fin N := if V.near a then i else j

theorem cut_visit_root_depth {N : ℕ} {κ : Type} {i j : Fin N}
    (V : CutVisitLabels κ i j) : (cut_visit_forest V).depth j = 0 := by
  change cut_visit_depth V j = 0
  simp [cut_visit_depth,V.seed.symm,show ¬ ∃ a, V.leaf a = j from fun ⟨a,h⟩ => V.off_j a h]

set_option maxHeartbeats 650000 in
theorem cut_forest_visit_law {N : ℕ} {κ : Type} [Fintype κ] {i j : Fin N}
    (V : CutVisitLabels κ i j) {r : ScalesRow} (hr : IsSignScaleRow r)
    (hn : 1 ≤ N) {U : ℝ} (hu : 0 ≤ U)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {c : ℝ≥0∞} (hν : ν ≤ c • (volume : Measure Pos))
    {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (Option κ → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section (cut_visit_forest V) Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤
        C • (volume : Measure (Option κ → Pos)))
    (S : Pos → ℝ≥0∞) (hs : Measurable S) {B : ℝ≥0∞} (hb : (∫⁻ y, S y) ≤ B)
    (hdom : ∀ Z ∈ G, L Z ≤ S (Y Z none) *
      ∏ a, cut_forest_switch r N U (velocity (Z (cut_visit_anchor V a)))
        (velocity (Z (V.leaf a))) (Y Z (some a))) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤ C * B *
      ((ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r U c (ν univ)) ^
        Fintype.card κ * ν univ) := by
  let A := fun (Z : Config N) (u : Pos) (a : κ) => if V.near a then u else velocity (Z j)
  let w := fun (Z : Config N) (v : Option κ → Pos) (b : Option κ) =>
    match b with
    | none => S
    | some a => cut_forest_switch r N U (A Z (v none) a) (v (some a))
  let q := ENNReal.ofReal (5400 * signM r N)
  let W := fun Z u a v => q * cut_forest_speed r N U (A Z u a - v)
  let K := fun _ : κ => q * cut_forest_speed_cost r U c (ν univ)
  have hm (Z v b) : Measurable (w Z v b) := by
    cases b with
    | none => exact hs
    | some a => exact cut_forest_switch_meas r hn U _ _
  have ha (Z u) : Measurable (fun p : Pos × Pos => A Z p.1 u) := by
    cases e : V.near u <;> simp [A,e,measurable_fst]
  have hw (Z a) : Measurable (fun p : Pos × Pos => W Z p.1 a p.2) :=
    measurable_const.mul ((cut_forest_speed_meas r N U).comp ((ha Z a).sub measurable_snd))
  have hk (Z u a) : (∫⁻ v, W Z u a v ∂ν) ≤ K a := by
    unfold W
    have hh : Measurable (fun v => cut_forest_speed r N U (A Z u a - v)) :=
      (cut_forest_speed_meas r N U).comp (measurable_const.sub measurable_id)
    rw [lintegral_const_mul _ hh]
    exact mul_le_mul' le_rfl (cut_forest_speed_integral hr hn ν hν hu _)
  have hd (Z v x) : let z := cut_forest_section (cut_visit_forest V) Z v x
      z ∈ G → L z ≤ ∏ b, w Z v b (Y z b) := by
    intro z hz
    have hv (b) : velocity (z ((cut_visit_forest V).child b)) = v b := by
      simp [z,cut_forest_section,cut_forest_replace_child,velocity]
    have hi : velocity (z i) = v none := hv none
    have hj : z j = Z j := cut_forest_replace_root _ _ _ _ (cut_visit_root_depth V)
    have hleaf (a) : velocity (z (V.leaf a)) = v (some a) := hv (some a)
    have ha' (a) : velocity (z (cut_visit_anchor V a)) = A Z (v none) a := by
      cases e : V.near a <;> simp [cut_visit_anchor,A,e,hi,hj]
    rw [Fintype.prod_option]
    simpa only [ha',hleaf] using hdom z hz
  have H := cut_forest_attached (cut_visit_forest V) h hL hG hY hchart w hm hd B
    (fun _ _ => hb) W hw (fun _ _ _ => cut_forest_switch_integral hr hn U _ _) K hk
  simpa only [K,q,Finset.prod_const,Finset.card_univ] using H

end RieszChaos.ProofsB
