module
public import ChaosF.Section7.Proofs.CurShiftShellDense
public import ChaosF.Section7.Proofs.CurShiftTripleDef
public import ChaosF.Section7.Proofs.CurShiftMassDef

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Adaptive confidence for the concrete ordered-triple test. -/
def CurStarEvent {N n : ℕ} (T : (Fin 3→Fin N)→ℝ) (m : ℝ) : Prop :=
  ∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
    (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t≤J)→
    (∑ t,w t*T t)≤2*Real.exp 1*m+2*(n:ℝ)*3*J

/-- The three distinct-label kernel is exactly a star on retained
work endpoints. Its third label ranges over every source. -/
theorem cur_triple_star_eq {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r U Cf c : ℝ) (f : Bool) (p : Config N×(Fin N→Pos)) (S : Finset (Fin N))
    (K : (Phase×Pos)→(Phase×Pos)→ℝ) (J : Fin N→Fin N→ℝ)
    (hK : ∀ i j,K (p.1 i,p.2 i) (p.1 j,p.2 j)=c*J i j)
    (hcoarse : ∀ i∈S,∀ j∈S,curShiftFine F L χ B r f p i j→curCoarseVisit F L (7*scRf N) U Cf (p.1 i) (p.1 j))
    (t : Fin 3→Fin N) (h0 : t 0∈S) (h1 : t 1∈S.erase (t 0)) (h2 : t 2∈(Finset.univ.erase (t 0)).erase (t 1)) :
    curShiftTriple F L χ B r U Cf f K t p=
      curFineMatrix F L χ B r c f p S (t 0) (t 1)*curRow N S J (t 0) (t 2) := by
  classical
  have h01 := (Finset.mem_erase.mp h1).1.symm
  have h02 := (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1.symm
  have h12 := (Finset.mem_erase.mp h2).1.symm
  have hti : Function.Injective t := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  have h1' := (Finset.mem_erase.mp h1).2
  by_cases hf : curShiftFine F L χ B r f p (t 0) (t 1)
  · simp [curShiftTriple,curFineMatrix,curRow,hti,h0,h1',h01,h02,hf,hcoarse _ h0 _ h1' hf,hK]
  · simp [curShiftTriple,curFineMatrix,hf]

/-- A weighted fine matrix is controlled by the step-near degree,
using the same retained list for the columns. -/
theorem cur_fine_matrix_rows {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r c : ℝ) (hc : 0≤c) (f : Bool) (p : Config N×(Fin N→Pos)) (S S₀ : Finset (Fin N))
    (hS : S⊆S₀) (Λ : ℝ) (hS₀ : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (hnear : ∀ i j,curShiftFine F L χ B r f p i j→L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j)) :
    let A := curFineMatrix F L χ B r c f p S
    (∀ i j,0≤A i j) ∧ (∀ i,∑ j,A i j≤max 0 Λ*c) ∧ ∀ j,∑ i,A i j≤max 0 Λ*c := by
  intro A
  let Q := fun i j=>i∈S ∧ j∈S ∧ i≠j ∧ curShiftFine F L χ B r f p i j
  have hQ (i j : Fin N) (h : Q i j) : i≠j ∧ i∈S₀ ∧ j∈S₀ ∧ L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j) :=
    ⟨h.2.2.1,hS h.1,hS h.2.1,hnear i j h.2.2.2⟩
  obtain ⟨hrow,hcol⟩ := cur_price_degree L F.E Λ S₀ _ hS₀ Q hQ
  refine ⟨fun i j=>by unfold A curFineMatrix; split_ifs <;> first | exact hc | exact le_rfl,?_⟩
  obtain ⟨H₁,H₂⟩ := cur_degree_weight Q c (max 0 Λ) hc hrow hcol
  have he (i j : Fin N) : A i j=(if Q i j then c else 0) := by
    unfold A curFineMatrix Q
    split_ifs <;> rfl
  constructor
  · intro i
    convert H₁ i using 1
    apply Finset.sum_congr rfl
    intro j _
    unfold A curFineMatrix Q
    split_ifs <;> rfl
  · intro j
    convert H₂ j using 1
    apply Finset.sum_congr rfl
    intro i _
    unfold A curFineMatrix Q
    split_ifs <;> rfl

/-- Dense cost for a single shell. The row/column controls for the
source factor may be supplied by the coarse receiver tests. -/
theorem cur_shift_dense_shell {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r U Cf c : ℝ) (hc : 0≤c) (f : Bool) (p : Config N×(Fin N→Pos)) (S S₀ : Finset (Fin N))
    (hS : S⊆S₀) (Λ : ℝ) (hS₀ : L.I.Prices F.E false Λ S₀ (shift p.1 p.2))
    (hnear : ∀ i j,curShiftFine F L χ B r f p i j→L.I.near F.E false (shift p.1 p.2 i) (shift p.1 p.2 j))
    (hcoarse : ∀ i∈S,∀ j∈S,curShiftFine F L χ B r f p i j→curCoarseVisit F L (7*scRf N) U Cf (p.1 i) (p.1 j))
    (K : (Phase×Pos)→(Phase×Pos)→ℝ) (J : Fin N→Fin N→ℝ) (hJ : ∀ i j,0≤J i j)
    (hK : ∀ i j,K (p.1 i,p.2 i) (p.1 j,p.2 j)=c*J i j)
    (E m : ℝ) (hE : 0≤E)
    (hr : ∀ i∈S,∑ k∈Finset.univ.erase i,J i k≤E)
    (hcol : ∀ k,∑ i∈S.erase k,J i k≤E)
    (hG : CurStarEvent (n:=n) (fun t=>curShiftTriple F L χ B r U Cf f K t p) m)
    (O : Finset (Fin N)) :
    (∑ i∈S\O,∑ j∈(S\O).erase i,(if curShiftFine F L χ B r f p i j then c else 0)*
      (∑ k∈(Finset.univ.erase i).erase j,J i k))≤
      2*Real.exp 1*m+2*(n:ℝ)*3*(3*(max 0 Λ*c)*E) := by
  let A := curFineMatrix F L χ B r c f p S
  let H := curRow N S J
  obtain ⟨hA,hAr,hAc⟩ := cur_fine_matrix_rows L χ B r c hc f p S S₀ hS Λ hS₀ hnear
  obtain ⟨hHr,hHc⟩ := cur_row_sum S J E hE hr hcol
  have H' := cur_star_test_sum_fin S O A H hA (cur_row_nonneg S J hJ) (max 0 Λ*c) E (by positivity) hE
    hAr hAc hHr hHc (fun t=>curShiftTriple F L χ B r U Cf f K t p) (2*Real.exp 1*m) (2*(n:ℝ)*3)
    (fun t ht ht' ht''=>cur_triple_star_eq L χ B r U Cf c f p S K J hK hcoarse t
      (Finset.mem_sdiff.mp ht).1
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht').1,(Finset.mem_sdiff.mp (Finset.mem_erase.mp ht').2).1⟩) ht'') hG
  refine le_trans (le_of_eq ?_) H'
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
