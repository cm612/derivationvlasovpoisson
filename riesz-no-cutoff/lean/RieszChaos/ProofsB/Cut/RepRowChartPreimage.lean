module

public import RieszChaos.ProofsB.Cut.RepRowChartApply

@[expose] public section

namespace RieszChaos.ProofsB

open Set S7

/-- Two good preimages of the spatial chart at the same velocity are
close when the chart is close to a coercive independent characteristic. -/
theorem cut_repeat_chart_preimages_close {X I : Phase → Pos} {G : Set Phase} {b ε : ℝ}
    (hε : 4 * ε ≤ b / 2)
    (hclose : ∀ z ∈ G, ‖X z - I z‖ ≤ ε)
    (hI : ∀ z z' : Phase, velocity z = velocity z' →
      ‖position z - position z'‖ / 2 ≤ ‖I z - I z'‖) :
    ∀ z ∈ G, ∀ z' ∈ G, velocity z = velocity z' → X z = X z' →
      ‖position z - position z'‖ ≤ (1 / 2 : ℝ) * b := by
  intro z hz z' hz' hvel heq
  have hsep : ‖I z - I z'‖ ≤ ε + ε := calc
    _ = ‖(I z - X z) + (X z' - I z')‖ := by rw [← heq, sub_add_sub_cancel]
    _ ≤ ‖I z - X z‖ + ‖X z' - I z'‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_sub_rev (I z)]; exact add_le_add (hclose z hz) (hclose z' hz')
  linarith [hI z z' hvel]

/-- Local spatial derivative control on the good neighbourhood suffices
for global injectivity on each fixed-velocity section of the good fibre. -/
theorem cut_repeat_chart_injective_of_close {X I : Phase → Pos} {S G : Set Phase} {b h ε : ℝ}
    (hb : 0 < b) (hh : 0 < h) (hε : 4 * ε ≤ b / 2)
    (hclose : ∀ z ∈ G, ‖X z - I z‖ ≤ ε)
    (hI : ∀ z z' : Phase, velocity z = velocity z' →
      ‖position z - position z'‖ / 2 ≤ ‖I z - I z'‖)
    (hzone : ∀ z z' : Phase, z ∈ G → fiberScaledDist b h z z' ≤ 1 → z' ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun x' : Pos => X (x', velocity z)) (position z))
    (hderiv : ∀ z ∈ S, ‖fderiv ℝ (fun x' : Pos => X (x', velocity z)) (position z) -
        ContinuousLinearMap.id ℝ Pos‖ ≤ (1 / 20 : ℝ)) :
    ∀ v : Pos, InjOn (fun x : Pos => X (x, v)) {x | (x, v) ∈ G} :=
  injOn_x_section_of_estimates hb hh hzone hdiff hderiv
    (cut_repeat_chart_preimages_close hε hclose hI)

end RieszChaos.ProofsB
