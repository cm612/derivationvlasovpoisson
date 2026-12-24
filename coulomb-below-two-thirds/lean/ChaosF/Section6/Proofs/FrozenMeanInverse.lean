module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S6
open Set

/-- Inverse images under two nearby position maps differ by the forward
error times the inverse Lipschitz constant of the first map. -/
theorem frozen_inverse_match {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : Set X) (φ ψ : X → Y) (K ε : ℝ) (hK : 0 ≤ K)
    (hφ : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ K*dist (φ x) (φ y))
    (hgap : ∀ x ∈ S, dist (φ x) (ψ x) ≤ ε)
    (x y : X) (hx : x ∈ S) (hy : y ∈ S) (heq : φ x = ψ y) :
    dist x y ≤ K*ε := by
  refine (hφ x hx y hy).trans ?_
  rw [heq,dist_comm]
  exact mul_le_mul_of_nonneg_left (hgap y hy) hK

/-- Compare densities obtained by dividing bounded bump values by
positive Jacobians. -/
theorem frozen_jacobian_quotient (a b A B d M p q : ℝ) (hd : 0 < d)
    (hA : d ≤ A) (hB : d ≤ B) (hM : 0 ≤ M)
    (hb : |b| ≤ M) (hab : |a-b| ≤ p) (hAB : |A-B| ≤ q) :
    |a/A-b/B| ≤ p/d+M*q/d^2 := by
  have hA₀ := hd.trans_le hA
  have hB₀ := hd.trans_le hB
  have hp := (abs_nonneg _).trans hab
  have hq := (abs_nonneg _).trans hAB
  have hsplit : a/A-b/B = (a-b)/A+b*((B-A)/(A*B)) := by
    field_simp [hA₀.ne',hB₀.ne']
    ring
  rw [hsplit]
  have h₁ : |(a-b)/A| ≤ p/d := by
    rw [abs_div,abs_of_pos hA₀]
    exact (div_le_div_of_nonneg_right hab hA₀.le).trans
      (div_le_div_of_nonneg_left hp hd hA)
  have h₀ : d^2 ≤ A*B := by
    simpa only [pow_two] using mul_le_mul hA hB hd.le hA₀.le
  have h₂ : |b*((B-A)/(A*B))| ≤ M*q/d^2 := by
    rw [abs_mul,abs_div,abs_of_pos (mul_pos hA₀ hB₀),abs_sub_comm B A,
      ←mul_div_assoc]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hb hAB (abs_nonneg _) hM) (mul_nonneg hA₀.le hB₀.le)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hM hq) (pow_pos hd _) h₀)
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end ChaosF.S6
