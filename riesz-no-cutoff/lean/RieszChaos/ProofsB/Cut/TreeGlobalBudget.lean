module

public import RieszChaos.ProofsB.Cut.TreeForestBudget

@[expose] public section
namespace RieszChaos.ProofsB

/-- Count the full forest together. Each of the distinct-seed components
uses two of the ordinary prediction edges. Each repeated seed uses two
occurrences of its single selected edge. -/
theorem cut_tree_global_budget {N R T A M ρ : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (h₀ : N*R^2 ≤ ρ^2) (h₁ : T ≤ ρ^2)
    (h₂ : R ≤ ρ) (h₃ : A/N ≤ ρ) (h₄ : N*M ≤ 1)
    {v l c s p t w : ℕ} (hpred : 2*c ≤ p) (hv : v = c+s+p+s+t) (hl : l = p+2*s+w) :
    N^v * (R^p * T^s * A^w * M^t) / N^l ≤ ρ^l := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hpred
  subst v l
  have he : N^(c+s+(2*c+d)+s+t) * (R^(2*c+d)*T^s*A^w*M^t) / N^((2*c+d)+2*s+w) =
      (N*R^2)^c * T^s * R^d * (A/N)^w * (N*M)^t := by
    simp only [pow_add,pow_mul,mul_pow,div_pow]
    field_simp
    ring
  rw [he]
  have H : ((N*R^2)^c*T^s*R^d*(A/N)^w) * (N*M)^t ≤ (N*R^2)^c*T^s*R^d*(A/N)^w :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₄)
  refine H.trans ?_
  have H' : (N*R^2)^c*T^s*R^d*(A/N)^w ≤ (ρ^2)^c*(ρ^2)^s*ρ^d*ρ^w := by
    gcongr
  refine H'.trans_eq ?_
  simp only [← pow_mul,← pow_add]
  congr 1
  omega

end RieszChaos.ProofsB
