module
public import ChaosF.Section5.Proofs.BallVisitIncidence
public import ChaosF.Section5.Proofs.CoefPairBudget

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset

/-- Pair budget with both retained endpoints and a symmetric
dominating visit row. -/
theorem central_diag_pair_apply {α : Type} {N : ℕ} (Z : Fin N→α)
    (W K : α→α→ℝ) (hK : ∀ x y,0≤K x y ∧ K x y≤W x y)
    (hKs : ∀ x y,K x y=K y x) (S : Finset (Fin N)) {J : ℝ} (hJ : 0≤J)
    (hrow : ∀ i,∑ j∈S.erase i,W (Z i) (Z j)≤J)
    (m : ℝ) (n : ℕ)
    (hTest : FutureTupleBudget coefPairSupport (fun p=>coefPairValue K p Z) m n 2) :
    (∑ i∈S,∑ j∈S.erase i,K (Z i) (Z j))≤2*Real.exp 1*m+8*(n:ℝ)*J := by
  have hrow' (i : Fin N) : ∑ j∈S.erase i,K (Z i) (Z j)≤J :=
    (sum_le_sum fun j _=>(hK _ _).2).trans (hrow i)
  have he (p : Fin N×Fin N) : ballPairTerm (Set.univ : Set α) K p Z=coefPairValue K p Z := by
    by_cases h : p.1=p.2 <;> simp [ballPairTerm,coefPairValue,h]
  have hh := ball_visit_pair_apply Z (Set.univ : Set α) K (fun x y=>(hK x y).1) hKs S hJ hrow' n (2*Real.exp 1*m)
    (fun w hw J' hJ' hInc=>by
      simp_rw [he] at hInc ⊢
      have h := hTest w hw J' hJ' hInc
      simpa only [Nat.cast_ofNat] using h.trans_eq (by ring))
  simpa only [Set.mem_univ,ite_true] using hh

end ChaosF.Proofs
