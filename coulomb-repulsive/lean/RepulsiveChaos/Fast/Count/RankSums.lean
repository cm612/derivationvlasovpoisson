module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.NumberTheory.Harmonic.Bounds
public import RepulsiveChaos.Fast.PassageDefs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem rank_sqrt_sum (n : ℕ) :
    (∑ i : Fin n, (Real.sqrt ((i:ℕ)+1:ℝ))⁻¹) ≤ 2*Real.sqrt n := by
  rw [Fin.sum_univ_eq_sum_range (f:=fun i : ℕ => (Real.sqrt ((i:ℝ)+1))⁻¹)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hle : Real.sqrt n ≤ Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hp : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    have he : (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)*(Real.sqrt ((n:ℝ)+1)+Real.sqrt n)=1 := by
      rw [show ∀ a b : ℝ,(a-b)*(a+b)=a^2-b^2 from fun _ _ => by ring,
        Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    have hstep : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      rw [← one_div]
      apply (div_le_iff₀ hp).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hle)]
    push_cast
    linarith

theorem rank_harmonic_sum (n : ℕ) :
    (∑ i : Fin n, (((i:ℕ)+1:ℝ))⁻¹) ≤ 1+Real.log n := by
  rw [Fin.sum_univ_eq_sum_range (f:=fun i : ℕ => ((i:ℝ)+1)⁻¹)]
  simpa [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log n

/-- P1.4: sort a finite tuple and sum the two classical rank profiles. -/
theorem rank_sum_bounds {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) {A : ℝ} (hA : 0 < A)
    (hrank : ∀ r > 0, ∀ m : ℕ, 1 ≤ m → m ≤ (Finset.univ.filter (fun j => r ≤ x j)).card →
      r ≤ A / Real.sqrt m) :
    (∑ j, x j ≤ 2 * A * Real.sqrt n) ∧ (∑ j, x j ^ 2 ≤ A ^ 2 * (1 + Real.log n)) := by
  classical
  let e := Tuple.sortDesc x
  have he : Antitone (x ∘ e) := Tuple.antitone_sortDesc x
  have hpoint (k : Fin n) : x (e k) ≤ A/Real.sqrt ((k:ℕ)+1:ℝ) := by
    by_cases hpos : 0 < x (e k)
    · have hcard' : (k:ℕ)+1 ≤ (Finset.univ.filter (fun j => x (e k) ≤ x j)).card := by
        have hsub : (Finset.Iic k).map e.toEmbedding ⊆ Finset.univ.filter (fun j => x (e k) ≤ x j) := by
          intro j hj
          obtain ⟨i,hi,rfl⟩ := Finset.mem_map.1 hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he (Finset.mem_Iic.mp hi)⟩
        have hcard := Finset.card_le_card hsub
        rwa [Finset.card_map,Fin.card_Iic] at hcard
      simpa [Nat.cast_add] using hrank _ hpos ((k:ℕ)+1) (by omega) hcard'
    · exact (le_of_not_gt hpos).trans (by positivity)
  constructor
  · rw [← Equiv.sum_comp e x]
    calc
      _ ≤ ∑ k : Fin n, A/Real.sqrt ((k:ℕ)+1:ℝ) := Finset.sum_le_sum (fun k _ => hpoint k)
      _ = A*(∑ k : Fin n, (Real.sqrt ((k:ℕ)+1:ℝ))⁻¹) := by simp [div_eq_mul_inv,Finset.mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (rank_sqrt_sum n) hA.le
        linarith
  · rw [← Equiv.sum_comp e (fun j => x j ^ 2)]
    calc
      _ ≤ ∑ k : Fin n, (A/Real.sqrt ((k:ℕ)+1:ℝ))^2 := Finset.sum_le_sum (fun k _ =>
        pow_le_pow_left₀ (hx _) (hpoint k) 2)
      _ = A^2*(∑ k : Fin n, (((k:ℕ)+1:ℝ))⁻¹) := by
        simp_rw [div_pow,Real.sq_sqrt (by positivity : 0 ≤ ((_:ℕ):ℝ)+1),div_eq_mul_inv,Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rank_harmonic_sum n) (sq_nonneg _)

end RepulsiveChaos
