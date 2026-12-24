module
public import ChaosF.Section5.Proofs.FutureMatrixMask

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

/-- Algebraic expansion of the two weighted matrix energy terms. -/
theorem future_matrix_energy_identity {N : ℕ} (J B : Fin N→Fin N→ℝ) :
    (∑ i : Fin N,(∑ j,J i j)*((∑ k,B i k)^2+∑ k,B i k*(∑ l,B k l)))=
      (∑ p : FutureQuad N,J p.1 p.2.1*B p.1 p.2.2.1*B p.1 p.2.2.2)+
      (∑ p : FutureQuad N,J p.1 p.2.1*B p.1 p.2.2.1*B p.2.2.1 p.2.2.2) := by
  simp only [Fintype.sum_prod_type, mul_add, sum_add_distrib]
  congr 1
  · apply sum_congr rfl; intro i _
    symm
    calc
      _ = ∑ j : Fin N,∑ k : Fin N,J i j*B i k*(∑ l : Fin N,B i l) := by simp_rw [← mul_sum]
      _ = ∑ j : Fin N,J i j*(∑ k : Fin N,B i k)*(∑ l : Fin N,B i l) := by
        apply sum_congr rfl; intro j _
        rw [← sum_mul,← mul_sum]
      _ = _ := by rw [← sum_mul,← sum_mul,pow_two]; ring
  · apply sum_congr rfl; intro i _
    symm
    calc
      _ = ∑ j : Fin N,∑ k : Fin N,J i j*B i k*(∑ l : Fin N,B k l) := by simp_rw [← mul_sum]
      _ = ∑ j : Fin N,J i j*(∑ k : Fin N,B i k*(∑ l : Fin N,B k l)) := by simp_rw [mul_assoc,← mul_sum]
      _ = _ := by rw [← sum_mul]

/-- Deterministic assembly on a sampled configuration. Every allowed
adaptive retained list S and frozen source S₀ is covered by the same
two tuple budgets. -/
theorem future_matrix_energy {α : Type} {N : ℕ} (J B : α→α→ℝ)
    (Z : Fin N→α) (S S₀ : Finset (Fin N)) (hsub : S⊆S₀)
    (hJ : ∀ x y,0≤J x y) (hB : ∀ x y,0≤B x y)
    (hJs : ∀ x y,J x y=J y x) (hBs : ∀ x y,B x y=B y x)
    (L M A C n : ℝ) (hL : 0≤L) (hM : 0≤M)
    (hJr : ∀ i∈S,∑ j∈S.erase i,J (Z i) (Z j)≤L)
    (hBr : ∀ i∈S₀,∑ j∈S₀.erase i,B (Z i) (Z j)≤M)
    (hStar : ∀ w : FutureQuad N→ℝ,(∀ p,0≤w p ∧ w p≤1) → ∀ R : ℝ,0≤R →
      (∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤R) →
        ∑ p,w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z≤2*Real.exp 1*A+8*n*R)
    (hChain : ∀ w : FutureQuad N→ℝ,(∀ p,0≤w p ∧ w p≤1) → ∀ R : ℝ,0≤R →
      (∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤R) →
        ∑ p,w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z≤2*Real.exp 1*C+8*n*R) :
    let J' := futureMasked S (fun i j=>J (Z i) (Z j))
    let B' := futureMasked S₀ (fun i j=>B (Z i) (Z j))
    (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤
      2*Real.exp 1*(A+C)+64*n*L*M^2 := by
  let J' := futureMasked S (fun i j=>J (Z i) (Z j))
  let B' := futureMasked S₀ (fun i j=>B (Z i) (Z j))
  let w := futureQuadMask S S₀
  obtain ⟨hJn,hJsy,hJrow⟩ := future_masked_facts S (fun i j=>J (Z i) (Z j)) (fun i j=>hJ _ _) (fun i j=>hJs _ _) L hL hJr
  obtain ⟨hBn,hBsy,hBrow⟩ := future_masked_facts S₀ (fun i j=>B (Z i) (Z j)) (fun i j=>hB _ _) (fun i j=>hBs _ _) M hM hBr
  have hw := future_quad_mask_bounds S S₀
  have hI₁ (i : Fin N) : (∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤4*L*M^2 := by
    simp_rw [w,future_star_mask S S₀ hsub J B Z]
    exact future_star_incidence J' B' L M hL hM hJn hBn hJsy hBsy hJrow hBrow i
  have hI₂ (i : Fin N) : (∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤4*L*M^2 := by
    simp_rw [w,future_chain_mask S S₀ hsub J B Z]
    exact future_chain_incidence J' B' L M hL hM hJn hBn hJsy hBsy hJrow hBrow i
  have hT₁ := hStar w hw (4*L*M^2) (by positivity) hI₁
  have hT₂ := hChain w hw (4*L*M^2) (by positivity) hI₂
  simp_rw [w,future_star_mask S S₀ hsub J B Z] at hT₁
  simp_rw [w,future_chain_mask S S₀ hsub J B Z] at hT₂
  change (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤_
  rw [future_matrix_energy_identity]
  exact (add_le_add hT₁ hT₂).trans_eq (by ring)

end ChaosF.Proofs
