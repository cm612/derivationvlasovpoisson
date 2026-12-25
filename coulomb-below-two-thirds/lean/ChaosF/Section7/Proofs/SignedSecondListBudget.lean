module
public import ChaosF.Section7.Proofs.SignedSquareListFromTuples
public import ChaosF.Section7.Proofs.SignedDistinctRoots
public import ChaosF.Section7.Proofs.SignedDiagonalTupleBudget

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- Put the three exact rooted star budgets back in the original order. -/
theorem signed_distinct_tuple_budget {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) (M : ℝ) :
    let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    let Bp := charge N/scRf N^2
    let J := fun i => ‖Jhat F L χ Z i‖^2
    let W := signedDistinctWeight (F:=F) L A Z S
    (∀ v : Fin 3, Bp*(∑ t∈I,W v t*J (t 0)) ≤ M) →
      Bp*(∑ t∈I,W 0 t*(2*J (t 0)+J (t 2)+J (t 3))) ≤ 4*M := by
  classical
  dsimp only
  intro hM
  let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let Bp := charge N/scRf N^2
  let J := fun i => ‖Jhat F L χ Z i‖^2
  let W := signedDistinctWeight (F:=F) L A Z S
  have h₂ := signed_distinct_reindex (F:=F) L A Z S 1 (fun i _ => J i)
  have h₃ := signed_distinct_reindex (F:=F) L A Z S 2 (fun i _ => J i)
  change (∑ t∈I,W 0 t*J (t 2)) = ∑ t∈I,W 1 t*J (t 0) at h₂
  change (∑ t∈I,W 0 t*J (t 3)) = ∑ t∈I,W 2 t*J (t 0) at h₃
  change Bp*(∑ t∈I,W 0 t*(2*J (t 0)+J (t 2)+J (t 3))) ≤ _
  calc
    _ = 2*(Bp*(∑ t∈I,W 0 t*J (t 0))) + Bp*(∑ t∈I,W 0 t*J (t 2)) +
        Bp*(∑ t∈I,W 0 t*J (t 3)) := by
      simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (W 0 _),←Finset.mul_sum]
      ring
    _ ≤ _ := by rw [h₂,h₃]; linarith [hM 0,hM 1,hM 2]

/-- Exact quadratic list estimate from the simultaneous two diagonal
and three distinct-source root moment bounds. -/
theorem signed_second_list_budget_of_roots {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) (Md Ms : ℝ) :
    let I₃ := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let I₄ := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    let Bp := charge N/scRf N^2
    let J := fun i => ‖Jhat F L χ Z i‖^2
    (∀ v : Bool, Bp*(∑ t∈I₃,signedDiagonalWeight (F:=F) L A Z S v t*J (t 0)) ≤ Md) →
    (∀ v : Fin 3, Bp*(∑ t∈I₄,signedDistinctWeight (F:=F) L A Z S v t*J (t 0)) ≤ Ms) →
    Bp*(∑ e∈signedSuffixEdges (F:=F) L A Z S, (edgeDprime (F:=F) L χ Z e)^2) ≤
      16*scTau N^2*(Md+Ms) := by
  classical
  dsimp only
  intro hd hs
  let Bp := charge N/scRf N^2
  let J := fun i => ‖Jhat F L χ Z i‖^2
  let I₃ := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let I₄ := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let D := ∑ t∈I₃,signedDiagonalWeight (F:=F) L A Z S false t*(2*J (t 0)+2*J (t 2))
  let W := ∑ t∈I₄,signedDistinctWeight (F:=F) L A Z S 0 t*(2*J (t 0)+J (t 2)+J (t 3))
  have he (t : Fin 4 → Fin N) : signedDistinctWeight (F:=F) L A Z S 0 t =
      signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 3) := by
    unfold signedDistinctWeight
    rw [Fin.prod_univ_three]
    rfl
  have hSq := signed_square_list_from_tuples (F:=F) L χ A Z S
  have hS' : (∑ e∈signedSuffixEdges (F:=F) L A Z S, (edgeDprime (F:=F) L χ Z e)^2) ≤
      4*scTau N^2*(D+W) := by simpa only [D,W,he] using hSq
  have hD := signed_diagonal_tuple_budget (F:=F) L χ A Z S Md hd
  have hW := signed_distinct_tuple_budget (F:=F) L χ A Z S Ms hs
  calc
    _ ≤ Bp*(4*scTau N^2*(D+W)) := mul_le_mul_of_nonneg_left hS' (by unfold Bp charge; positivity)
    _ = (4*scTau N^2)*(Bp*D+Bp*W) := by ring
    _ ≤ (4*scTau N^2)*(4*Md+4*Ms) := mul_le_mul_of_nonneg_left (add_le_add hD hW) (by positivity)
    _ = _ := by ring

end ChaosF.S7
