module
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
namespace ChaosF.Proofs

/-- In the differentiated shell score, a derivative hitting the score
costs no inverse lag width, so the recovered width is dominated by W.
A derivative not hitting the score retains the relative-velocity gain. -/
theorem shell_inner_derivative_bound {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S K : X → V) (hS : ContDiff ℝ 3 S) (hK : ContDiff ℝ 3 K)
    (e W C B : ℝ) (he : 0<e) (he1 : e ≤ 1) (hW : e ≤ W) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (x : X) (hS0 : ‖S x‖ ≤ C*W)
    (hSj : ∀ j,1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j S x‖ ≤ C)
    (hKj : ∀ j ≤ 3,‖iteratedFDeriv ℝ j K x‖ ≤ B*(e^j)⁻¹)
    (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun x=>inner ℝ (S x) (K x)) x‖ ≤ 8*C*B*(e^n)⁻¹*W := by
  have hW0 := he.le.trans hW
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (n.choose i : ℝ)*‖iteratedFDeriv ℝ i S x‖*‖iteratedFDeriv ℝ (n-i) K x‖  ≤ 
        (n.choose i : ℝ)*(C*B*(e^n)⁻¹*W) := by
    have hin : i ≤ n := by simpa [Finset.mem_range] using hi
    have hni : n-i ≤ 3 := (Nat.sub_le _ _).trans hn
    have hKi := hKj (n-i) hni
    by_cases hi0 : i=0
    · subst i
      rw [norm_iteratedFDeriv_zero,Nat.sub_zero]
      calc
        _  ≤  (n.choose 0 : ℝ)*(C*W)*(B*(e^n)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hS0 (by positivity)) (hKj n hn) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hi1 : 1 ≤ i := by omega
      have hSj' := hSj i hi1 (hin.trans hn)
      have hp : e^i ≤ W := by
        exact ((pow_le_pow_of_le_one (by positivity) he1 hi1).trans_eq (pow_one e)).trans hW
      have heq : (e^(n-i))⁻¹ = e^i*(e^n)⁻¹ := by
        have hpow : e^n=e^(n-i)*e^i := by rw [← pow_add,Nat.sub_add_cancel hin]
        rw [hpow]
        field_simp
      calc
        _  ≤  (n.choose i : ℝ)*C*(B*(e^(n-i))⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSj' (by positivity)) hKi (norm_nonneg _) (by positivity)
        _ = (n.choose i : ℝ)*(C*B*(e^n)⁻¹*e^i) := by rw [heq]; ring
        _  ≤  _ := by gcongr
  have hnorm := (innerSL ℝ (E:=V)).norm_iteratedFDeriv_le_of_bilinear_of_le_one hS hK x
    (by exact_mod_cast hn) (norm_innerSL_le ℝ)
  refine hnorm.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
  have h8 : ((2^n : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (show 2^n ≤ 8 by exact pow_le_pow_right₀ (by decide) hn)
  calc
    _  ≤  8*(C*B*(e^n)⁻¹*W) := mul_le_mul_of_nonneg_right h8 (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
