module

public import RieszChaos.ProofsB.Dense.RetainedVelocityCells
public import RieszChaos.ProofsB.Dense.GridDiagonalCompression

/-! # One measurable retained pair envelope per velocity group -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory

/-- The union of the exact retained bump-pair supports. -/
noncomputable def denseRetainedCellEnvelope (C : Finset Phase) (m : ℕ) : Set (Phase×Phase) :=
  ⋃ q∈C ×ˢ C, ball q.1 (1/(2*(m:ℝ))) ×ˢ ball q.2 (1/(2*(m:ℝ)))

/-- The actual measured pair cells lie in the required physical
position and velocity region at every relevant earlier time. -/
theorem dense_retained_cell_envelope (C : Finset Phase) (m : ℕ)
    (Φ : ℝ→ℝ→Phase→Phase) (v : Pos) {ξ R t : ℝ}
    (hm : (1:ℝ)/(2*m)≤ξ/4)
    (hC : ∀ a∈C,‖a.2-v‖≤(3/2)*ξ)
    (hV : ∀ s∈Ioc 0 t,∀ p : Phase,‖(Φ s 0 p).2-p.2‖≤ξ/4)
    (hX : ∀ s∈Ioc 0 t,∀ a∈C,∀ p∈ball a (1/(2*(m:ℝ))),
      (Φ s 0 p).1∈closedBall (0:Pos) R) :
    MeasurableSet (denseRetainedCellEnvelope C m) ∧
    ∀ p∈denseRetainedCellEnvelope C m,∀ s∈Ioc 0 t,let q := densePairFlow Φ s 0 p
      q.1.1∈closedBall (0:Pos) R ∧ q.1.2∈closedBall v (2*ξ) ∧
        q.2.2-q.1.2∈ball (0:Pos) (4*ξ) := by
  constructor
  · exact (C ×ˢ C).measurableSet_biUnion (fun _ _=>measurableSet_ball.prod measurableSet_ball)
  · intro p hp s hs
    obtain ⟨q,hq,hp'⟩ := mem_iUnion₂.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hq
    have H := dense_retained_velocity_cell (Φ:=Φ s 0) hm hp'
      (hC q.1 ha) (hC q.2 hb) (hV s hs p.1) (hV s hs p.2)
    exact ⟨hX s hs q.1 ha p.1 hp'.1,ball_subset_closedBall H.1,H.2⟩

end RieszChaos.ProofsB
