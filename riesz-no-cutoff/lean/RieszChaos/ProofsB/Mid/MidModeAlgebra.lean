module

public import RieszChaos.ProofsB.Mid.MidCenterCommute

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Bounded measurable test kernels suffice for all finite projections. -/
def MidRegular {X : Type} [MeasurableSpace X] {n : ℕ} (V : (Fin n→X)→ℝ) : Prop :=
  Measurable V ∧ ∃ B : ℝ, 0≤B ∧ ∀ z,|V z|≤B

variable {X : Type} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- One coordinate selects either its integrated or centered component. -/
noncomputable def midOp (s : Finset (Fin n)) (a : Fin n) (V : (Fin n→X)→ℝ) :=
  if a∈s then midP μ a V else midC μ a V

theorem midOp_regular (s : Finset (Fin n)) (a : Fin n) {V : (Fin n→X)→ℝ}
    (hV : MidRegular V) : MidRegular (midOp μ s a V) := by
  obtain ⟨hm,B,hB,hb⟩ := hV
  by_cases hs : a∈s
  · rw [midOp,if_pos hs]
    obtain ⟨h1,h2,_,_⟩ := midP_basic μ a V hm hb
    exact ⟨h1,B,hB,h2⟩
  · rw [midOp,if_neg hs]
    obtain ⟨h1,h2,_⟩ := midC_basic μ a V hm hb
    exact ⟨h1,2*B,by positivity,h2⟩

/-- A previously imposed conditional mean (either identity or zero)
is preserved by every other projection operation. -/
theorem midOp_preserves (s : Finset (Fin n)) (a b : Fin n) {V : (Fin n→X)→ℝ}
    (hV : MidRegular V) :
    (midP μ b V=V → midP μ b (midOp μ s a V)=midOp μ s a V) ∧
    (midP μ b V=0 → midP μ b (midOp μ s a V)=0) := by
  obtain ⟨hm,B,hB,hb⟩ := hV
  by_cases hs : a∈s
  · rw [midOp,if_pos hs,midP_comm μ b a V hm hb]
    constructor <;> intro h <;> rw [h]
    all_goals try rfl
    funext z; simp [midP,Pi.zero_apply]
  · rw [midOp,if_neg hs,midP_midC_comm μ b a V hm hb]
    constructor <;> intro h <;> rw [h]
    all_goals try rfl
    have hzero : midP μ a (0 : (Fin n→X)→ℝ)=0 := by funext z; simp [midP,Pi.zero_apply]
    simp [midC,hzero]

/-- Select the component in every listed coordinate. -/
noncomputable def midMode (s : Finset (Fin n)) (V : (Fin n→X)→ℝ) : List (Fin n)→(Fin n→X)→ℝ
  | [] => V
  | a::l => midOp μ s a (midMode s V l)

/-- All the mean constraints selected by a list are valid
simultaneously in its mode. -/
theorem midMode_constraints (s : Finset (Fin n)) (V : (Fin n→X)→ℝ)
    (hV : MidRegular V) (l : List (Fin n)) :
    MidRegular (midMode μ s V l) ∧
    (∀ b∈l,midP μ b (midMode μ s V l)=if b∈s then midMode μ s V l else 0) ∧
    (∀ b,midP μ b V=0 → midP μ b (midMode μ s V l)=0) := by
  induction l with
  | nil => exact ⟨hV,by simp [midMode],by simp [midMode]⟩
  | cons a l ih =>
    obtain ⟨hreg,hl,h0⟩ := ih
    refine ⟨midOp_regular μ s a hreg,?_,fun b hb=>(midOp_preserves μ s a b hreg).2 (h0 b hb)⟩
    intro b hb
    change midP μ b (midOp μ s a (midMode μ s V l))=_
    rcases List.mem_cons.mp hb with rfl|hb
    · obtain ⟨hm,B,hB,hbd⟩ := hreg
      by_cases hs : b∈s
      · simp only [midMode,midOp,if_pos hs]
        exact (midP_basic μ b _ hm hbd).2.2.2
      · simp only [midMode,midOp,if_neg hs]
        exact (midC_basic μ b _ hm hbd).2.2
    · by_cases hs : b∈s
      · simp only [midMode,if_pos hs]
        exact (midOp_preserves μ s a b hreg).1 (by simpa [hs] using hl b hb)
      · simp only [if_neg hs]
        exact (midOp_preserves μ s a b hreg).2 (by simpa [hs] using hl b hb)

end RieszChaos.ProofsB
