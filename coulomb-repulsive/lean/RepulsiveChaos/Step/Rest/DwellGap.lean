module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical

/-- Time-gap from a nearly constant velocity on a reference pair path.
Either r/D dominates or the reference velocity sticks near its launch value. -/
theorem time_gap_from_velocity (a b D r ε : ℝ) (hD : 0 < D) (hr : 0 < r) (hab : b-a ≤ D)
    (X W : ℝ → Pos) (U : Pos)
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt X (W t) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, ‖W t-U‖ ≤ max ‖U‖ (r/D)/2)
    (hmin : ∀ t ∈ Icc a b, r ≤ max ε ‖X t‖) :
    ∀ t ∈ Icc a b, ∀ v ∈ Icc a b,
      |t-v| ≤ 2*(max ε ‖X t‖+max ε ‖X v‖)/(max ‖U‖ (r/D)) := by
  let u := max ‖U‖ (r/D)
  have hu : 0 < u := (div_pos hr hD).trans_le (le_max_right _ _)
  have hordered (t v : ℝ) (ht : t ∈ Icc a b) (hv : v ∈ Icc a b) (hvt : v ≤ t) :
      t-v ≤ 2*(max ε ‖X t‖+max ε ‖X v‖)/u := by
    by_cases h : ‖U‖ ≤ r/D
    · have he : u=r/D := max_eq_right h
      rw [he]
      apply (le_div_iff₀ (div_pos hr hD)).2
      have htv : t-v ≤ D := by linarith [ht.2,hv.1]
      calc
        _ ≤ D*(r/D) := mul_le_mul_of_nonneg_right htv (div_nonneg hr.le hD.le)
        _ = r := by field_simp
        _ ≤ _ := by linarith [hmin t ht,hmin v hv]
    · have he : u=‖U‖ := max_eq_left (le_of_not_ge h)
      let G (t : ℝ) := X t-t • U
      have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (W t-U) (Icc a b) t := by
        have hU : HasDerivAt (fun t : ℝ => t • U) U t := by simpa using (hasDerivAt_id t).smul_const U
        exact (hZ t ht).sub hU.hasDerivWithinAt
      have hsec := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hW hv ht
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hvt)] at hsec
      have hEq : G t-G v = X t-X v-(t-v) • U := by dsimp [G]; rw [sub_smul]; abel
      rw [hEq] at hsec
      -- Bound the projected displacement by the error and the actual displacement.
      have htriangle : ‖(t-v) • U‖ ≤ ‖X t-X v‖+‖X t-X v-(t-v) • U‖ := by
        calc
          _ = ‖(X t-X v)-(X t-X v-(t-v) • U)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hvt),← he] at htriangle
      have hnorm := norm_sub_le (X t) (X v)
      have hh : ‖X t-X v‖ ≤ max ε ‖X t‖+max ε ‖X v‖ := hnorm.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
      exact (le_div_iff₀ hu).2 (by nlinarith)
  intro t ht v hv
  rcases le_total v t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered t v ht hv h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),add_comm (max ε ‖X t‖)]
    exact hordered v t hv ht h

end RepulsiveChaos.StepRest
