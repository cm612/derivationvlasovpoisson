module

public import ChaosF.Section3.Proofs.CpDefs

/-! # Part F, Section 3: tail of the box weights with a linear weight (FILE CpHessE, prefix `cp_`)

For a phase point `p` the weights `mx_be (p - mx_pt e)` over boxes `e` at distance `≥ R`
from `p` have summable weight `(‖p - pt e‖ + 9)`, with a bound `C exp(-R/8)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Pointwise: `(y + 9) exp(-S) ≤ 11 exp(-S/4) exp(-R/4)` for `R ≤ y ≤ S`. -/
lemma cp_tail_pt (q : Phase) (R : ℝ) (hR : 0 ≤ R) (hRq : R ≤ ‖q‖) :
    (‖q‖ + 9) * mx_be q ≤
      11 * (Real.exp (-(1 / 4 * √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) * Real.exp (-R / 4)) := by
  set S := √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hyS : ‖q‖ ≤ S := by
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖q.2‖]))
    · exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖q.1‖]))
  have hRS : R ≤ S := le_trans hRq hyS
  have hbe : mx_be q = Real.exp (-S / 2) * Real.exp (-S / 2) := by
    unfold mx_be
    rw [← Real.exp_add]; congr 1; rw [← hSdef]; ring
  set E := Real.exp (-S / 2) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hEinv : E * Real.exp (S / 2) = 1 := by
    have h0 : -S / 2 + S / 2 = 0 := by ring
    rw [hEdef, ← Real.exp_add, h0, Real.exp_zero]
  have h1 : S / 2 + 1 ≤ Real.exp (S / 2) := by linarith [Real.add_one_le_exp (S / 2)]
  have hEle : E * (S / 2 + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 hE0.le
    linarith
  have hE1 : E ≤ 1 := by nlinarith
  have hy9 : ‖q‖ + 9 ≤ S + 9 := by linarith
  have hSE : (S + 9) * E ≤ 9 := by nlinarith
  have hA : (‖q‖ + 9) * mx_be q ≤ 9 * E := by
    rw [hbe]
    have h2 : (‖q‖ + 9) * (E * E) ≤ (S + 9) * (E * E) :=
      mul_le_mul_of_nonneg_right hy9 (by positivity)
    have h3 : (S + 9) * (E * E) = ((S + 9) * E) * E := by ring
    nlinarith [mul_le_mul_of_nonneg_right hSE hE0.le]
  have hF : Real.exp (-(1 / 4 * S)) * Real.exp (-(1 / 4 * S)) = E := by
    rw [hEdef, ← Real.exp_add]; congr 1; ring
  have hFG : Real.exp (-(1 / 4 * S)) ≤ Real.exp (-R / 4) :=
    Real.exp_le_exp.2 (by linarith)
  have hF0 : 0 ≤ Real.exp (-(1 / 4 * S)) := (Real.exp_pos _).le
  have hG0 : 0 ≤ Real.exp (-R / 4) := (Real.exp_pos _).le
  have hEFG : E ≤ Real.exp (-(1 / 4 * S)) * Real.exp (-R / 4) := by
    rw [← hF]; exact mul_le_mul_of_nonneg_left hFG hF0
  linarith

/-- **Tail of the weights**: boxes at distance `≥ R` from `p`, with the linear weight `‖p - pt e‖+9`. -/
theorem cp_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Phase) (𝒞 : Finset cp_Lat) (R : ℝ), 0 ≤ R →
    ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖), (‖p - mx_pt e‖ + 9) * mx_be (p - mx_pt e)
      ≤ C * Real.exp (-R / 8) := by
  obtain ⟨C0, hC0, hC⟩ := mx_pack_gen (l := 1 / 4) (by norm_num)
  refine ⟨11 * C0, by positivity, fun p 𝒞 R hR => ?_⟩
  have hsum : ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖), (‖p - mx_pt e‖ + 9) * mx_be (p - mx_pt e)
      ≤ ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
          11 * (Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) * Real.exp (-R / 4)) :=
    Finset.sum_le_sum fun e he => cp_tail_pt (p - mx_pt e) R hR (Finset.mem_filter.1 he).2
  have hsub : ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
      Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2)))
      ≤ ∑ e ∈ 𝒞, Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have hT : ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
      11 * (Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) * Real.exp (-R / 4))
      = 11 * (∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
          Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2)))) * Real.exp (-R / 4) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hG : Real.exp (-R / 4) ≤ Real.exp (-R / 8) :=
    Real.exp_le_exp.2 (by linarith)
  have hS1 : ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
      Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) ≤ C0 :=
    hsub.trans (hC p 𝒞)
  have hS0 : 0 ≤ ∑ e ∈ 𝒞.filter (fun e => R ≤ ‖p - mx_pt e‖),
      Real.exp (-(1 / 4 * √(1 + ‖(p - mx_pt e).1‖ ^ 2 + ‖(p - mx_pt e).2‖ ^ 2))) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hexp0 : 0 ≤ Real.exp (-R / 4) := (Real.exp_pos _).le
  calc _ ≤ _ := hsum
    _ = _ := hT
    _ ≤ 11 * C0 * Real.exp (-R / 4) := by
        apply mul_le_mul_of_nonneg_right _ hexp0
        linarith
    _ ≤ 11 * C0 * Real.exp (-R / 8) :=
        mul_le_mul_of_nonneg_left hG (by positivity)

end ChaosF.Proofs
