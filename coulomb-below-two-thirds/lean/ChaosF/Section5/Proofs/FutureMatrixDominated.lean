module
public import ChaosF.Section5.Proofs.FutureMatrixEnergy

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- A single disjoint-tuple budget controls every pointwise dominated
array, without imposing measurability of the adaptive mask. -/
theorem future_dominated_tuple_budget {N : ℕ} (F G : FutureQuad N→ℝ)
    (h : ∀ p,0≤G p ∧ G p≤F p) (A n : ℝ)
    (hT : ∀ w : FutureQuad N→ℝ,(∀ p,0≤w p ∧ w p≤1) → ∀ R : ℝ,0≤R →
      (∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*F p)≤R) →
        ∑ p,w p*F p≤2*Real.exp 1*A+8*n*R)
    (R : ℝ) (hR : 0≤R)
    (hI : ∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),G p)≤R) :
    ∑ p,G p≤2*Real.exp 1*A+8*n*R := by
  let w := fun p=>G p/F p
  have hw (p : FutureQuad N) : 0≤w p ∧ w p≤1 := by
    by_cases hp : F p=0
    · simp [w,hp]
    · have hf : 0<F p := lt_of_le_of_ne ((h p).1.trans (h p).2) (Ne.symm hp)
      exact ⟨div_nonneg (h p).1 hf.le,(div_le_one hf).2 (h p).2⟩
  have he (p : FutureQuad N) : w p*F p=G p := by
    by_cases hp : F p=0
    · have hg : G p=0 := le_antisymm (hp ▸ (h p).2) (h p).1
      simp [hp,hg]
    · exact div_mul_cancel₀ _ hp
  have ht := hT w hw R hR (by simpa only [he] using hI)
  simpa only [he] using ht

/-- The actual step matrix can be shorter than the testing horizon.
Use its actual row bounds on the original frozen source list, and use
the full-horizon matrix only for the probabilistic tuple budget. -/
theorem future_matrix_energy_dominated {α : Type} {N : ℕ} (J B : α→α→ℝ)
    (Z : Fin N→α) (J' B' : Fin N→Fin N→ℝ)
    (hJ : ∀ i j,0≤J' i j ∧ J' i j≤J (Z i) (Z j))
    (hB : ∀ i j,0≤B' i j ∧ B' i j≤B (Z i) (Z j))
    (hJd : ∀ i,J' i i=0) (hBd : ∀ i,B' i i=0)
    (hJs : ∀ i j,J' i j=J' j i) (hBs : ∀ i j,B' i j=B' j i)
    (L M A C n : ℝ) (hL : 0≤L) (hM : 0≤M)
    (hJr : ∀ i,∑ j,J' i j≤L) (hBr : ∀ i,∑ j,B' i j≤M)
    (hStar : ∀ w : FutureQuad N→ℝ,(∀ p,0≤w p ∧ w p≤1) → ∀ R : ℝ,0≤R →
      (∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤R) →
        ∑ p,w p*futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z≤2*Real.exp 1*A+8*n*R)
    (hChain : ∀ w : FutureQuad N→ℝ,(∀ p,0≤w p ∧ w p≤1) → ∀ R : ℝ,0≤R →
      (∀ i,(∑ p∈univ.filter (fun p=>i∈futureQuadSupport p),w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z)≤R) →
        ∑ p,w p*futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z≤2*Real.exp 1*C+8*n*R) :
    (∑ i : Fin N,(∑ j,J' i j)*((∑ k,B' i k)^2+∑ k,B' i k*(∑ l,B' k l)))≤
      2*Real.exp 1*(A+C)+64*n*L*M^2 := by
  have hJn := fun i j=>(hJ i j).1
  have hBn := fun i j=>(hB i j).1
  have hS (p : FutureQuad N) :
      0≤J' p.1 p.2.1*B' p.1 p.2.2.1*B' p.1 p.2.2.2 ∧
      J' p.1 p.2.1*B' p.1 p.2.2.1*B' p.1 p.2.2.2≤futureStarTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z := by
    rcases p with ⟨i,j,k,l⟩
    refine ⟨mul_nonneg (mul_nonneg (hJn _ _) (hBn _ _)) (hBn _ _),?_⟩
    unfold futureStarTerm
    split
    · exact mul_le_mul (mul_le_mul (hJ i j).2 (hB i k).2 (hBn _ _) ((hJn _ _).trans (hJ _ _).2))
        (hB i l).2 (hBn _ _) (mul_nonneg ((hJn _ _).trans (hJ _ _).2) ((hBn _ _).trans (hB _ _).2))
    · rename_i hn
      by_cases hij : i=j
      · subst j; simp [hJd]
      by_cases hik : i=k
      · subst k; simp [hBd]
      by_cases hil : i=l
      · subst l; simp [hBd]
      exact (hn (by simpa using And.intro hij (And.intro hik hil))).elim
  have hC (p : FutureQuad N) :
      0≤J' p.1 p.2.1*B' p.1 p.2.2.1*B' p.2.2.1 p.2.2.2 ∧
      J' p.1 p.2.1*B' p.1 p.2.2.1*B' p.2.2.1 p.2.2.2≤futureChainTerm J B p.1 p.2.1 p.2.2.1 p.2.2.2 Z := by
    rcases p with ⟨i,j,k,l⟩
    refine ⟨mul_nonneg (mul_nonneg (hJn _ _) (hBn _ _)) (hBn _ _),?_⟩
    unfold futureChainTerm
    split
    · exact mul_le_mul (mul_le_mul (hJ i j).2 (hB i k).2 (hBn _ _) ((hJn _ _).trans (hJ _ _).2))
        (hB k l).2 (hBn _ _) (mul_nonneg ((hJn _ _).trans (hJ _ _).2) ((hBn _ _).trans (hB _ _).2))
    · rename_i hn
      by_cases hij : i=j
      · subst j; simp [hJd]
      by_cases hik : i=k
      · subst k; simp [hBd]
      by_cases hkl : k=l
      · subst l; simp [hBd]
      exact (hn (by simpa using And.intro hij (And.intro hik hkl))).elim
  have hT₁ := future_dominated_tuple_budget _ _ hS A n hStar (4*L*M^2) (by positivity)
    (future_star_incidence J' B' L M hL hM hJn hBn hJs hBs hJr hBr)
  have hT₂ := future_dominated_tuple_budget _ _ hC C n hChain (4*L*M^2) (by positivity)
    (future_chain_incidence J' B' L M hL hM hJn hBn hJs hBs hJr hBr)
  rw [future_matrix_energy_identity]
  exact (add_le_add hT₁ hT₂).trans_eq (by ring)
end ChaosF.Proofs
