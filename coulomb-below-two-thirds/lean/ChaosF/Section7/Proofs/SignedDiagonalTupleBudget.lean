module
public import ChaosF.Section7.Proofs.SignedDiagonalRootReindex
public import ChaosF.Section7.Proofs.SignedDiagonalWeights

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- Put the two checked diagonal roots back into the coincident-source
part of the square list, without changing its label or directed weight. -/
theorem signed_diagonal_tuple_budget {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) (M : ℝ) :
    let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let Bp := charge N/scRf N^2
    let J := fun i => ‖Jhat F L χ Z i‖^2
    let W := signedDiagonalWeight (F:=F) L A Z S
    (∀ v : Bool, Bp*(∑ t∈I,W v t*J (t 0)) ≤ M) →
    Bp*(∑ t∈I,W false t*(2*J (t 0)+2*J (t 2))) ≤ 4*M := by
  classical
  dsimp only
  intro hM
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let Bp := charge N/scRf N^2
  let J := fun i => ‖Jhat F L χ Z i‖^2
  let W := signedDiagonalWeight (F:=F) L A Z S
  have hre := signed_diagonal_root_reindex (F:=F) L A Z S (fun i _ => J i)
  dsimp only at hre
  simp only [←signed_diagonal_weight_false,←signed_diagonal_weight_true] at hre
  change (∑ t∈I,W false t*J (t 2)) = ∑ t∈I,W true t*J (t 0) at hre
  change Bp*(∑ t∈I,W false t*(2*J (t 0)+2*J (t 2))) ≤ _
  calc
    _ = 2*(Bp*(∑ t∈I,W false t*J (t 0))+Bp*(∑ t∈I,W false t*J (t 2))) := by
      simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (W false _),←Finset.mul_sum]
      ring
    _ ≤ _ := by rw [hre]; linarith [hM false,hM true]

end ChaosF.S7
