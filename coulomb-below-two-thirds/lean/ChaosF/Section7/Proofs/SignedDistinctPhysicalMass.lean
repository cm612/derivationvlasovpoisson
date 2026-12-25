module
public import ChaosF.Section7.Proofs.SignedDistinctRoots
public import ChaosF.Section7.Proofs.SignedEdgeMassLog

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- All three roots of the four-label star share the distinct-source
mass, which is bounded by the same quadratic budget as the diagonal. -/
theorem signed_distinct_physical_mass (A K Cf cf : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ v : Fin 3,
      let Bp := charge N/scRf N^2
      Bp*(2*Real.exp 1*(N:ℝ)^4*(∏ j, signedEdgeCost N A K Cf cf (signedDistinctKind v j))) ≤
        C*logScale N^6*((N:ℝ)*scTau N^3*gg N) := by
  obtain ⟨C,hC,hProd⟩ := signed_product_edge_mass_log A K Cf cf hA hK hCf
  refine ⟨2*Real.exp 1*C^3,by positivity,?_⟩
  intro N hN v
  dsimp only
  let B := charge N/scRf N^2
  let J := scTau N*scRf N^2
  let H := charge N*scTau N^2
  have hBp : 0 ≤ B := by unfold B charge; positivity
  have hℓ : 1 ≤ logScale N := (coarse_scale_bounds N hN).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ logScale N := by linarith
  have hx : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hr := (signed_tuple_masses N hN).2.2.1
  have hEq : (∏ e : Fin 3, signedEdgeBaseCost N (signedDistinctKind v e)) = J*H*H := by
    rw [Fin.prod_univ_three]
    by_cases hv : v=0
    · subst v; rfl
    · unfold signedDistinctKind
      rw [if_neg hv]
      change H*J*H = J*H*H
      ring
  have hB := hProd N hN (signedDistinctKind v)
  rw [hEq,show (2:ℕ)*3=6 by decide] at hB
  calc
    _ ≤ B*(2*Real.exp 1*(N:ℝ)^4*(C^3*logScale N^6*(J*H*H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) hBp
    _ = (2*Real.exp 1*C^3)*logScale N^6*((N:ℝ)^4*B*J*H*H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

end ChaosF.S7
