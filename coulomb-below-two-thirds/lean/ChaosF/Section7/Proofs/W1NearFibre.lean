module
public import ChaosF.Section7.Proofs.MktFourA
public import ChaosF.Section7.Proofs.MktTupDeg

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

variable {N : ℕ}

/-- For the dense derivative tube, the two ends of a past edge are
fixed first. Only actual fine pairs in the tube are counted. -/
theorem w1_near_quad_dense_target (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin N×Fin N)) (M : Fin N→Finset (Fin N×Fin N))
    (h : ∀ x∈𝒮,(x 2,x 3)∈P ∧ (x 0,x 1)∈M (x 2))
    (D : ℕ) (hD : ∀ e∈P,(M e.1).card≤D) :
    𝒮.card≤P.card*D := by
  let T := P.sigma (fun e=>M e.1)
  have hT : 𝒮.card≤T.card := by
    refine Finset.card_le_card_of_injOn (fun x=>⟨(x 2,x 3),(x 0,x 1)⟩) ?_ ?_
    · intro x hx
      exact mem_sigma.mpr (h x hx)
    · intro x hx y hy he
      have h₂ : x 2=y 2 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.1.1) he
      have h₃ : x 3=y 3 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.1.2) he
      have h₀ : x 0=y 0 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.2.1) he
      have h₁ : x 1=y 1 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.2.2) he
      exact mkt_ext4 x y h₀ h₁ h₂ h₃
  refine hT.trans ?_
  rw [Finset.card_sigma]
  exact (Finset.sum_le_sum hD).trans_eq (by simp)

/-- In the dense past regime, fix a fine pair first. The only pairs
counted in its derivative tube are actual past near edges. -/
theorem w1_near_quad_dense_past (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin N×Fin N)) (M : Fin N→Finset (Fin N×Fin N))
    (h : ∀ x∈𝒮,(x 0,x 1)∈P ∧ (x 2,x 3)∈M (x 0))
    (D : ℕ) (hD : ∀ e∈P,(M e.1).card≤D) :
    𝒮.card≤P.card*D := by
  let T := P.sigma (fun e=>M e.1)
  have hT : 𝒮.card≤T.card := by
    refine Finset.card_le_card_of_injOn (fun x=>⟨(x 0,x 1),(x 2,x 3)⟩) ?_ ?_
    · intro x hx
      exact mem_sigma.mpr (h x hx)
    · intro x hx y hy he
      have h₀ : x 0=y 0 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.1.1) he
      have h₁ : x 1=y 1 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.1.2) he
      have h₂ : x 2=y 2 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.2.1) he
      have h₃ : x 3=y 3 := congrArg (fun a : (e : Fin N×Fin N)×(Fin N×Fin N)=>a.2.2) he
      exact mkt_ext4 x y h₀ h₁ h₂ h₃
  refine hT.trans ?_
  rw [Finset.card_sigma]
  exact (Finset.sum_le_sum hD).trans_eq (by simp)

/-- For an i-l past edge and a dense middle row, first count the
three marks i,j,l, then multiply by the ordinary tube degree. -/
theorem w1_near_quad_dense_row (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin 3→Fin N)) (M : Fin N→Finset (Fin N))
    (h : ∀ x∈𝒮,(![x 0,x 1,x 3] : Fin 3→Fin N)∈P ∧ x 2∈M (x 0))
    (D : ℕ) (hD : ∀ e∈P,(M (e 0)).card≤D) :
    𝒮.card≤P.card*D := by
  let T := P.sigma (fun e=>M (e 0))
  have hT : 𝒮.card≤T.card := by
    refine Finset.card_le_card_of_injOn (fun x=>⟨![x 0,x 1,x 3],x 2⟩) ?_ ?_
    · intro x hx
      exact mem_sigma.mpr (h x hx)
    · intro x hx y hy he
      have H := congrArg (fun a : (e : Fin 3→Fin N)×Fin N=>a.1) he
      have h₂ : x 2=y 2 := congrArg (fun a : (e : Fin 3→Fin N)×Fin N=>a.2) he
      exact mkt_ext4 x y (congrFun H 0) (congrFun H 1) h₂ (congrFun H 2)
  refine hT.trans ?_
  rw [Finset.card_sigma]
  exact (Finset.sum_le_sum hD).trans_eq (by simp)

/-- The sparse regime has bounded incidence on the actual witness
relations, not on the full derivative graph. -/
theorem w1_near_quad_sparse_degree {S : Finset (Fin N)}
    {R₁ R₂ R₃ : Fin N→Fin N→Prop} [DecidableRel R₁] [DecidableRel R₂] [DecidableRel R₃]
    (D : ℕ) (hd : MktBd S R₁ R₂ R₃ D) (𝒮 : Finset (Fin 4→Fin N))
    (c : Fin 4) (hc : c=0∨c=2)
    (h𝒮 : ∀ x∈𝒮,(∀ i,x i∈S) ∧ R₁ (x 0) (x 1) ∧ R₂ (x 0) (x 2) ∧ R₃ (x c) (x 3)) :
    ∀ v, (𝒮.filter fun x=>∃ i,x i=v).card≤4*D^3 :=
  mkt_tuple_degree4 hd c hc 𝒮 h𝒮

end ChaosF.Proofs
