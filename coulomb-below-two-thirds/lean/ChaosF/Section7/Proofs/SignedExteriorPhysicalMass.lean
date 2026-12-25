module
public import ChaosF.Section7.Proofs.SignedExteriorRoots
public import ChaosF.Section7.Proofs.SignedEdgeMassLog

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- Both full-edge attachments and both orientations of the exterior tree
share the smallest ordinary physical mass. -/
theorem signed_exterior_physical_mass (A K Cf cf : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ v : Bool,
      let Bp := charge N/scRf N^2
      Bp*(2*Real.exp 1*(N:ℝ)^5*(∏ j, signedEdgeCost N A K Cf cf (signedExteriorKind v j))) ≤
        C*logScale N^8*((N:ℝ)*scTau N^5*ff N) := by
  obtain ⟨C,hC,hProd⟩ := signed_product_edge_mass_log A K Cf cf hA hK hCf
  refine ⟨2*Real.exp 1*C^4,by positivity,?_⟩
  intro N hN v
  dsimp only
  let B := charge N/scRf N^2
  let J := scTau N*scRf N^2
  let H := charge N*scTau N^2
  have hBp : 0 ≤ B := by unfold B charge; positivity
  have hℓ : 1 ≤ logScale N := (coarse_scale_bounds N hN).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ logScale N := by linarith
  have hx : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hr := (signed_tuple_masses N hN).2.2.2.2
  have hEq : (∏ e : Fin 4, signedEdgeBaseCost N (signedExteriorKind v e)) = J*J*H*H := by
    rw [Fin.prod_univ_four]
    cases v
    · change J*H*J*H = J*J*H*H
      ring
    · change H*J*H*J = J*J*H*H
      ring
  have hB := hProd N hN (signedExteriorKind v)
  rw [hEq,show (2:ℕ)*4=8 by decide] at hB
  calc
    _ ≤ B*(2*Real.exp 1*(N:ℝ)^5*(C^4*logScale N^8*(J*J*H*H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) hBp
    _ = (2*Real.exp 1*C^4)*logScale N^8*((N:ℝ)^5*B*J*J*H*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr.le (by positivity)

end ChaosF.S7
