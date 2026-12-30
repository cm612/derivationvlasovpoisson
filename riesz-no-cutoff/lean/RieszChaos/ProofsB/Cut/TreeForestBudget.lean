module

public import RieszChaos.ProofsB.Cut.TreeMomentScales

@[expose] public section
namespace RieszChaos.ProofsB

/-- Counting the labels in one component cancels the normalization of
the retained prediction factors, while switches are paid by (NM).
A seed with (q) labels incorporates its own (l) factors. -/
theorem cut_tree_forest_budget {N seed cost step drop visit rate : ℝ}
    (hN : 0 < N) (hcost : 0 ≤ cost) (hstep : 0 ≤ step)
    (hdrop : 0 ≤ drop) (hvisit : 0 ≤ visit) (hrate : 0 ≤ rate)
    {q l p t w : ℕ}
    (hseed : 0 ≤ seed) (hseed' : N^q * seed / N^l ≤ cost)
    (hs : step ≤ rate) (hd : drop/N ≤ rate) (hv : N*visit ≤ 1) :
    N^(q+p+t) * (seed * step^p * drop^w * visit^t) / N^(l+p+w) ≤
      cost * rate^(p+w) := by
  have hcancel : N^(q+p+t) * (seed * step^p * drop^w * visit^t) / N^(l+p+w) =
      (N^q * seed / N^l) * step^p * (drop/N)^w * (N*visit)^t := by
    simp only [pow_add,mul_pow,div_pow]
    field_simp
  rw [hcancel, pow_add]
  have hh : 0 ≤ N^q * seed / N^l := by positivity
  have ht : (N*visit)^t ≤ 1 := pow_le_one₀ (by positivity) hv
  calc
    _ ≤ (N^q * seed / N^l) * step^p * (drop/N)^w := mul_le_of_le_one_right (by positivity) ht
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul hseed' (pow_le_pow_left₀ hstep hs p)
        (pow_nonneg hstep _) hcost) (pow_le_pow_left₀ (by positivity : 0 ≤ drop/N) hd w)
        (by positivity) (mul_nonneg hcost (pow_nonneg hrate _))

/-- Distinct and repeated two-block seeds have the same final budget,
even though they use three and two prediction labels respectively. -/
theorem cut_tree_forest_seed_budget {N R T A M ρ : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (h₀ : N * R^2 ≤ ρ^2) (h₁ : T ≤ ρ^2)
    (h₂ : R ≤ ρ) (h₃ : A/N ≤ ρ) (h₄ : N*M ≤ 1) (p t w : ℕ) :
    N^(3+p+t) * (R^2 * R^p * A^w * M^t) / N^(2+p+w) ≤ ρ^(2+p+w) ∧
      N^(2+p+t) * (T * R^p * A^w * M^t) / N^(2+p+w) ≤ ρ^(2+p+w) := by
  have hD : N^3 * R^2 / N^2 = N*R^2 := by
    field_simp
  have hT' : N^2 * T / N^2 = T := by
    field_simp
  have he : ρ^2 * ρ^(p+w) = ρ^(2+p+w) := by rw [← pow_add,Nat.add_assoc]
  exact ⟨(cut_tree_forest_budget (p := p) (w := w) (t := t) hN (sq_nonneg _) hR hA hM hρ
    (sq_nonneg _) (hD.trans_le h₀) h₂ h₃ h₄).trans_eq he,
    (cut_tree_forest_budget (p := p) (w := w) (t := t) hN (sq_nonneg _) hR hA hM hρ
      hT (hT'.trans_le h₁) h₂ h₃ h₄).trans_eq he⟩

end RieszChaos.ProofsB
