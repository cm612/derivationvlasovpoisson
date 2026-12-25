module
public import ChaosF.Section7.Proofs.SignedCrossRoots
public import ChaosF.Section7.Proofs.SignedEdgeMassLog

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The two orientations of the first restoration price have the exact mixed
normalized mass with the small factor ff. -/
theorem signed_cross_physical_mass (A K Cf cf : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 2 ≤ N →
      let Bp := charge N/scRf N^2
      Bp*(2*Real.exp 1*(N:ℝ)^4*(∏ j, signedEdgeCost N A K Cf cf (signedCrossKind j))) ≤
        C*logScale N^6*((N:ℝ)*scTau N^3*ff N) := by
  obtain ⟨C,hC,hProd⟩ := signed_product_edge_mass_log A K Cf cf hA hK hCf
  refine ⟨2*Real.exp 1*C^3,by positivity,?_⟩
  intro N hN
  dsimp only
  let B := charge N/scRf N^2
  let J := scTau N*scRf N^2
  let H := charge N*scTau N^2
  have hBp : 0 ≤ B := by unfold B charge; positivity
  have hℓ : 1 ≤ logScale N := (coarse_scale_bounds N hN).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ logScale N := by linarith
  have hx : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hr := (signed_tuple_masses N hN).2.2.2.1
  have hEq : (∏ e : Fin 3, signedEdgeBaseCost N (signedCrossKind e)) = J*J*H := by
    rw [Fin.prod_univ_three]
    change J*H*J = J*J*H
    ring
  have hB := hProd N hN (signedCrossKind)
  rw [hEq,show (2:ℕ)*3=6 by decide] at hB
  calc
    _ ≤ B*(2*Real.exp 1*(N:ℝ)^4*(C^3*logScale N^6*(J*J*H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) hBp
    _ = (2*Real.exp 1*C^3)*logScale N^6*((N:ℝ)^4*B*J*J*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr.le (by positivity)

theorem signed_min_mass_le_cross (N : ℕ) (hN : 2 ≤ N) :
    (N:ℝ)*scTau N^5*ff N ≤ (N:ℝ)*scTau N^3*ff N := by
  have hτ₁ := (coarse_scale_bounds N hN).2.2.2.1
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hW : 0 ≤ (N:ℝ)*scTau N^3*ff N := by unfold ff scTau scRf powScale; positivity
  calc
    _ = ((N:ℝ)*scTau N^3*ff N)*scTau N^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right hW (pow_le_one₀ hτ hτ₁)

end ChaosF.S7
