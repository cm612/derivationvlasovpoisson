module

public import RieszChaos.ProofsB.InfoGram.Spectral

/-! # Sum the squared crossing gain on disjoint scales -/

@[expose] public section
namespace RieszChaos
open scoped BigOperators

/-- Uniform per-scale lower bounds are added only on disjoint sets of
matrix entries. The conclusion is the L² information scale, provided the
number of radii is at least c log m. -/
theorem infoGram_scale_sum {ℓ n m : ℕ} (L t c d : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ) (S : Fin n → Finset (Fin ℓ × Fin ℓ))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hscale : ∀ i, c*L^2*t ≤ ∑ ab ∈ S i, (B ab.1 ab.2)^2)
    (hn : d*Real.log m ≤ n) :
    c*d*L^2*t*Real.log m ≤ matrixHSSq B := by
  classical
  let w : Fin ℓ × Fin ℓ → ℝ := fun ab => (B ab.1 ab.2)^2
  have hS : ∀ i, c*L^2*t ≤ ∑ ab ∈ S i, w ab := hscale
  have hcount : c*d*L^2*t*Real.log m ≤ (n:ℝ)*(c*L^2*t) := by
    have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ c*L^2*t by positivity)
    convert h using 1 <;> ring
  calc
    _ ≤ (n:ℝ)*(c*L^2*t) := hcount
    _ ≤ ∑ i : Fin n, ∑ ab ∈ S i, w ab := by
      simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hS i)
    _ = ∑ ab ∈ Finset.univ.biUnion S, w ab := by
      symm
      exact Finset.sum_biUnion (fun i _ j _ hij => hdisj hij)
    _ ≤ ∑ ab ∈ (Finset.univ : Finset (Fin ℓ)) ×ˢ (Finset.univ : Finset (Fin ℓ)), w ab := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ab _
        exact Finset.mem_product.2 ⟨Finset.mem_univ _,Finset.mem_univ _⟩
      · intro ab _ _
        exact sq_nonneg _
    _ = matrixHSSq B := by rw [Finset.sum_product]; rfl

end RieszChaos
