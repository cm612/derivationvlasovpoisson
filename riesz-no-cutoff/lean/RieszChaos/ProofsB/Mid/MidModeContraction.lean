module

public import RieszChaos.ProofsB.Mid.MidModeAlgebra

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Type} [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Raw projection keeps only the conditional integration operations. -/
noncomputable def midRaw (s : Finset (Fin n)) (V : (Fin n→X)→ℝ) : List (Fin n)→(Fin n→X)→ℝ
  | [] => V
  | a::l => if a∈s then midP μ a (midRaw s V l) else midRaw s V l

/-- Center the complement of the selected marks. -/
noncomputable def midCtr (s : Finset (Fin n)) (V : (Fin n→X)→ℝ) : List (Fin n)→(Fin n→X)→ℝ
  | [] => V
  | a::l => if a∈s then midCtr s V l else midC μ a (midCtr s V l)

theorem midRaw_regular (s : Finset (Fin n)) {V : (Fin n→X)→ℝ} (hV : MidRegular V)
    (l : List (Fin n)) : MidRegular (midRaw μ s V l) := by
  induction l with
  | nil => exact hV
  | cons a l ih =>
    by_cases ha:a∈s
    · simp only [midRaw,if_pos ha]
      simpa [midOp,ha] using midOp_regular μ s a ih
    · simpa [midRaw,ha] using ih

theorem midCtr_regular (s : Finset (Fin n)) {V : (Fin n→X)→ℝ} (hV : MidRegular V)
    (l : List (Fin n)) : MidRegular (midCtr μ s V l) := by
  induction l with
  | nil => exact hV
  | cons a l ih =>
    by_cases ha:a∈s
    · simpa [midCtr,ha] using ih
    · simp only [midCtr,if_neg ha]
      simpa [midOp,ha] using midOp_regular μ s a ih

theorem midP_ctr_comm (s : Finset (Fin n)) (a : Fin n) {V : (Fin n→X)→ℝ}
    (hV : MidRegular V) (l : List (Fin n)) :
    midP μ a (midCtr μ s V l)=midCtr μ s (midP μ a V) l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb:b∈s
    · simpa [midCtr,hb] using ih
    · obtain ⟨hm,B,hB,hbd⟩ := midCtr_regular μ s hV l
      simp only [midCtr,if_neg hb,midP_midC_comm μ a b _ hm hbd,ih]

/-- Centering operations can be placed after all the raw projections. -/
theorem midMode_eq_ctr_raw (s : Finset (Fin n)) {V : (Fin n→X)→ℝ}
    (hV : MidRegular V) (l : List (Fin n)) :
    midMode μ s V l=midCtr μ s (midRaw μ s V l) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha:a∈s
    · simp only [midMode,midOp,if_pos ha,ih,midRaw,midCtr]
      exact midP_ctr_comm μ s a (midRaw_regular μ s hV l) l
    · simp only [midMode,midOp,if_neg ha,ih,midRaw,midCtr]

/-- All Hoeffding modes contract the L² norm of their corresponding
raw projection. This is the sharp N7 estimate before label counting. -/
theorem midMode_norm_le (s : Finset (Fin n)) {V : (Fin n→X)→ℝ}
    (hV : MidRegular V) (l : List (Fin n)) :
    (∫ z,midMode μ s V l z^2 ∂(Measure.pi fun _ : Fin n=>μ))≤
      ∫ z,midRaw μ s V l z^2 ∂(Measure.pi fun _ : Fin n=>μ) := by
  have hc (W : (Fin n→X)→ℝ) (hW : MidRegular W) (l' : List (Fin n)) :
      (∫ z,midCtr μ s W l' z^2 ∂(Measure.pi fun _ : Fin n=>μ))≤
      ∫ z,W z^2 ∂(Measure.pi fun _ : Fin n=>μ) := by
    induction l' with
    | nil => rfl
    | cons a l' ih =>
      by_cases ha:a∈s
      · simpa [midCtr,ha] using ih
      · obtain ⟨hm,B,hB,hbd⟩ := midCtr_regular μ s hW l'
        have he := mid_projection_orthogonal (μ:=μ) a _ hm hB hbd
        simp only [midCtr,if_neg ha]
        have hp : 0≤∫ z,midP μ a (midCtr μ s W l') z^2 ∂(Measure.pi fun _ : Fin n=>μ) :=
          integral_nonneg (fun _=>sq_nonneg _)
        linarith
  rw [midMode_eq_ctr_raw μ s hV l]
  exact hc _ (midRaw_regular μ s hV l) l

end RieszChaos.ProofsB
