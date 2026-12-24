module
public import RepulsiveChaos.Step.Rest.Packing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Finite dyadic column sum. Each shell has O(C (R/d)^3) labels,
canceling the inverse-cube factor; the part beyond radius 1 costs q per
label. No assumptions about the source's own component. -/
theorem dyadic_inverse_cube_sum {ι : Type*} (S : Finset ι) (ρ : ι → ℝ) (q d C : ℝ)
    (hq : 0 ≤ q) (hd : 0 < d) (hC : 0 ≤ C) (J : ℕ) (hJ : 1 ≤ (2:ℝ)^J*d)
    (hcount : ∀ R : ℝ, d ≤ R → ((S.filter (fun i => ρ i ≤ R)).card:ℝ) ≤ C*(R/d)^3) :
    (∑ i ∈ S,q/(max d (ρ i))^3) ≤ 8*C*J*q/d^3+q*S.card := by
  let radius (m : ℕ) := (2:ℝ)^m*d
  let W (m : ℕ) := q/(radius m)^3
  have hr (m : ℕ) : 0 < radius m := by dsimp [radius]; positivity
  have hW (m : ℕ) : 0 ≤ W m := div_nonneg hq (by positivity)
  have hterm (i : ι) : q/(max d (ρ i))^3 ≤ q+∑ m ∈ Finset.range J,(if ρ i ≤ radius (m+1) then W m else 0) := by
    have hp : 0 < max d (ρ i) := hd.trans_le (le_max_left _ _)
    by_cases hf : radius J ≤ max d (ρ i)
    · have h1 : 1 ≤ max d (ρ i) := hJ.trans hf
      have hh : q/(max d (ρ i))^3 ≤ q := (div_le_self hq (by nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) h1 3]))
      exact hh.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun m hm => by split_ifs; exact hW m; exact le_rfl))
    · have hratio : 1 ≤ max d (ρ i)/d := (one_le_div hd).2 (le_max_left _ _)
      obtain ⟨m,hm1,hm2⟩ := exists_nat_pow_near hratio (by norm_num : (1:ℝ)<2)
      have hm1' : radius m ≤ max d (ρ i) := (le_div_iff₀ hd).mp hm1
      have hm2' : max d (ρ i) < radius (m+1) := (div_lt_iff₀ hd).mp hm2
      have hmJ : m < J := by
        by_contra! h
        have hh : radius J ≤ radius m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hd.le
        exact hf (hh.trans hm1')
      have hi : ρ i ≤ radius (m+1) := (le_max_right _ _).trans hm2'.le
      have hh : q/(max d (ρ i))^3 ≤ W m :=
        div_le_div_of_nonneg_left hq (by positivity) (pow_le_pow_left₀ (hr m).le hm1' 3)
      have hsum : W m ≤ ∑ k ∈ Finset.range J,(if ρ i ≤ radius (k+1) then W k else 0) := by
        calc
          _ = (if ρ i ≤ radius (m+1) then W m else 0) := (if_pos hi).symm
          _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ => if ρ i ≤ radius (k+1) then W k else 0) (fun (k : ℕ) _ => by split_ifs; exact hW k; exact le_rfl) (Finset.mem_range.mpr hmJ)
      exact hh.trans (hsum.trans (le_add_of_nonneg_left hq))
  have hbin (m : ℕ) : (∑ i ∈ S,if ρ i ≤ radius (m+1) then W m else 0) ≤ 8*C*q/d^3 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hrd : d ≤ radius (m+1) := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have hc := hcount (radius (m+1)) hrd
    calc
      _ ≤ (C*(radius (m+1)/d)^3)*W m := mul_le_mul_of_nonneg_right hc (hW m)
      _ = _ := by
        unfold W radius
        rw [pow_succ]
        have hp : (2:ℝ)^m ≠ 0 := by positivity
        field_simp [hd.ne',hp]
        ring
  calc
    _ ≤ ∑ i ∈ S,(q+∑ m ∈ Finset.range J,(if ρ i ≤ radius (m+1) then W m else 0)) := Finset.sum_le_sum fun i _ => hterm i
    _ = q*S.card+∑ m ∈ Finset.range J,∑ i ∈ S,(if ρ i ≤ radius (m+1) then W m else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.sum_comm]
      ring
    _ ≤ q*S.card+∑ m ∈ Finset.range J,8*C*q/d^3 := add_le_add le_rfl (Finset.sum_le_sum fun m _ => hbin m)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

end RepulsiveChaos.StepRest
