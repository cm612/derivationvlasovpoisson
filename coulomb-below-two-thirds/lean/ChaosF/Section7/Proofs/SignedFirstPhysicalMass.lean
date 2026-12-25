module
public import ChaosF.Section7.Proofs.SignedEdgeMassLog
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- Both exact rooted forms of the first visit–suffix tree have the
same unscaled leaf means and physical normalized mass. -/
theorem signed_first_physical_mass (A K Cf cf : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 2 ≤ N →
      let x : ℝ := N
      let Bp := charge N/scRf N^2
      Bp*(2*Real.exp 1*x^3*(∏ j : Fin 2, signedEdgeCost N A K Cf cf (![.visit,.suffix] j)))  ≤ 
        C*logScale N^4*(x*scTau N^3) ∧
      Bp*(2*Real.exp 1*x^3*(∏ j : Fin 2, signedEdgeCost N A K Cf cf (![.suffix,.visit] j)))  ≤ 
        C*logScale N^4*(x*scTau N^3) := by
  obtain ⟨C,hC,hprod⟩ := signed_product_edge_mass_log A K Cf cf hA hK hCf
  refine ⟨2*Real.exp 1*C^2,by positivity,?_⟩
  intro N hN
  dsimp only
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hBp : 0 ≤ charge N/scRf N^2 := by unfold charge; positivity
  have h := (signed_tuple_masses N hN).1
  have h₁ := hprod N hN (![SignedEdgeKind.visit,.suffix] : Fin 2 → SignedEdgeKind)
  have h₂ := hprod N hN (![SignedEdgeKind.suffix,.visit] : Fin 2 → SignedEdgeKind)
  have hr₁ : (∏ j : Fin 2, signedEdgeBaseCost N (![.visit,.suffix] j)) =
      (scTau N*scRf N^2)*(charge N*scTau N^2) := by
    rw [Fin.prod_univ_two]
    rfl
  have hr₂ : (∏ j : Fin 2, signedEdgeBaseCost N (![.suffix,.visit] j)) =
      (scTau N*scRf N^2)*(charge N*scTau N^2) := by
    rw [Fin.prod_univ_two]
    exact mul_comm _ _
  rw [hr₁,show (2:ℕ)*2=4 by decide] at h₁
  rw [hr₂,show (2:ℕ)*2=4 by decide] at h₂
  have he :
      (charge N/scRf N^2)*(2*Real.exp 1*(N:ℝ)^3*(C^2*logScale N^4*
        ((scTau N*scRf N^2)*(charge N*scTau N^2)))) =
      (2*Real.exp 1*C^2)*logScale N^4*((N:ℝ)*scTau N^3) := by
    rw [←h]
    ring
  exact ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) hBp).trans_eq he,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) hBp).trans_eq he⟩

end ChaosF.S7
