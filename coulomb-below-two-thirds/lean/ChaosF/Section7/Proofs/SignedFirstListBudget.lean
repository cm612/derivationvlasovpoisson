module
public import ChaosF.Section7.Proofs.SignedFirstRootPlacements

@[expose] public section
namespace ChaosF.S7
open S6 Classical

/-- The two literal rooted impulse estimates give the first whole-list
price with its physical outer prefactor. -/
theorem signed_first_list_budget_of_root_bounds {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (Z : Config N) (S : Finset (Fin N)) (C₀ C₂ : ℝ) :
    let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
    let B := charge N/scRf N^2
    let J := fun i => ‖Jhat F L χ Z i‖
    let a := fun (t : Fin 3 → Fin N) =>
      signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
    let b := fun (t : Fin 3 → Fin N) =>
      signedRetainedEdge (F:=F) L A Z S .suffix (t 1) (t 0)*
        signedRetainedEdge (F:=F) L A Z S .visit (t 1) (t 2)
    B*(∑ t∈I, a t*J (t 0)) ≤ C₀*((N:ℝ)*scTau N^3*L.sq) →
    B*(∑ t∈I, b t*J (t 0)) ≤ C₂*((N:ℝ)*scTau N^3*L.sq) →
    B*(∑ e∈signedSuffixEdges (F:=F) L A Z S, edgeDprime (F:=F) L χ Z e)  ≤ 
       (2*(C₀+C₂))*((N:ℝ)*scTau N^4*L.sq) := by
  dsimp only
  intro h₀ h₂
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let B := charge N/scRf N^2
  let J := fun i => ‖Jhat F L χ Z i‖
  let a := fun (t : Fin 3 → Fin N) =>
    signedRetainedEdge (F:=F) L A Z S .visit (t 0) (t 1)*
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
  let b := fun (t : Fin 3 → Fin N) =>
    signedRetainedEdge (F:=F) L A Z S .suffix (t 1) (t 0)*
      signedRetainedEdge (F:=F) L A Z S .visit (t 1) (t 2)
  have hB : 0 ≤ B := by unfold B charge; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have h := signed_linear_list_from_tuples (F:=F) L χ A Z S
  change _  ≤  2*scTau N*(∑ t∈I, a t*(J (t 0)+J (t 2))) at h
  rw [signed_first_root_placements (F:=F) L A Z S J] at h
  calc
    _  ≤  B*(2*scTau N*((∑ t∈I, a t*J (t 0))+(∑ t∈I, b t*J (t 0)))) :=
      mul_le_mul_of_nonneg_left h hB
    _ = (2*scTau N)*(B*(∑ t∈I, a t*J (t 0))+B*(∑ t∈I, b t*J (t 0))) := by ring
    _  ≤  (2*scTau N)*(C₀*((N:ℝ)*scTau N^3*L.sq)+C₂*((N:ℝ)*scTau N^3*L.sq)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₀ h₂) (by positivity)
    _ = _ := by ring

end ChaosF.S7
