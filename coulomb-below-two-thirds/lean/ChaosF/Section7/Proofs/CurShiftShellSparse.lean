module
public import ChaosF.Section7.Proofs.CurShiftShellTest

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Sparse source costs on one shell can be trimmed at any positive
threshold. The estimate holds after any further deletions. -/
theorem cur_shift_sparse_shell {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r U Cf c : ℝ) (hc : 0≤c) (f : Bool) (p : Config N×(Fin N→Pos)) (S S₀ : Finset (Fin N))
    (hS : S⊆S₀) (Λ : ℝ) (hS₀ : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (hnear : ∀ i j,curShiftFine F L χ B r f p i j→L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j))
    (hcoarse : ∀ i∈S,∀ j∈S,curShiftFine F L χ B r f p i j→curCoarseVisit F L (7*scRf N) U Cf (p.1 i) (p.1 j))
    (K : (Phase×Pos)→(Phase×Pos)→ℝ) (J : Fin N→Fin N→ℝ) (hJ : ∀ i j,0≤J i j)
    (hK : ∀ i j,K (p.1 i,p.2 i) (p.1 j,p.2 j)=c*J i j)
    (Q : Fin N→Fin N→Prop) (hQ : ∀ i j,0<curRow N S J i j→Q i j)
    (E m ell : ℝ) (hE : 0≤E) (hm : 0≤m) (hell : 0<ell)
    (hr : ∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤E)
    (hcol : ∀ k,((Finset.univ.filter (fun i=>Q i k)).card:ℝ)≤E)
    (hG : CurStarEvent (n:=n) (fun t=>curShiftTriple F L χ B r U Cf f K t p) m) :
    ∃ O : Finset (Fin N),
      O.card≤3*⌈2*Real.exp 1*m/ell+2*(n:ℝ)*3⌉₊*⌈3*(max 0 Λ)*E⌉₊ ∧
      ∀ O' : Finset (Fin N), O⊆O' →
      (∑ i∈S\O',∑ j∈(S\O').erase i,(if curShiftFine F L χ B r f p i j then c else 0)*
        (∑ k∈(Finset.univ.erase i).erase j,J i k))≤
        2*Real.exp 1*m+2*(n:ℝ)*3*(ell*⌈3*(max 0 Λ)*E⌉₊) := by
  let A := curFineMatrix F L χ B r c f p S
  let H := curRow N S J
  let R := fun i j=>i∈S ∧ j∈S ∧ i≠j ∧ curShiftFine F L χ B r f p i j
  have hR (i j : Fin N) (h : R i j) : i≠j ∧ i∈S₀ ∧ j∈S₀ ∧ L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j) :=
    ⟨h.2.2.1,hS h.1,hS h.2.1,hnear i j h.2.2.2⟩
  obtain ⟨hrow,hcol'⟩ := cur_price_degree L F.E Λ S₀ _ hS₀ R hR
  have hA : ∀ i j,0≤A i j := fun i j=>by unfold A curFineMatrix; split_ifs <;> first | exact hc | exact le_rfl
  have hAs (i j : Fin N) (h : 0<A i j) : R i j := by
    by_contra hn
    have he : A i j=0 := by unfold A curFineMatrix; rw [if_neg hn]
    linarith
  let T := fun t=>curShiftTriple F L χ B r U Cf f K t p
  have hT0 (t : Fin 3→Fin N) : 0≤T t := by
    unfold T curShiftTriple
    split_ifs <;> first | rw [hK]; exact mul_nonneg hc (hJ _ _) | exact le_rfl
  obtain ⟨O,hO,ho⟩ := cur_star_trim S A H hA (cur_row_nonneg S J hJ) R Q hAs hQ (max 0 Λ) E
    (le_max_left _ _) hE hrow hcol' hr hcol T hT0 m ell hm hell
    (fun t ht ht' ht''=>cur_triple_star_eq L χ B r U Cf c f p S K J hK hcoarse t ht ht' ht'') hG
  refine ⟨O,hO,?_⟩
  intro O' hO'
  refine le_trans (le_of_eq ?_) (ho O' hO')
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hi' := (Finset.mem_sdiff.mp hi).1
  have hj' := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).1
  have hij := (Finset.mem_erase.mp hj).1.symm
  have he : (∑ k∈(Finset.univ.erase i).erase j,H i k)=∑ k∈(Finset.univ.erase i).erase j,J i k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [H,curRow,hi',(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm]
  rw [he]
  simp [A,curFineMatrix,hi',hj',hij]

end ChaosF.Proofs
