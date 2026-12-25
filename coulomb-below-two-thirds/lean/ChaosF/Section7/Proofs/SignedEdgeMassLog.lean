module
public import ChaosF.Section7.Proofs.SignedTypedPlacement
public import ChaosF.Section7.Proofs.SignedTupleScales

@[expose] public section
namespace ChaosF.S7
open S6 ChaosF.Proofs

/-- The separation of physical edge powers from fixed logarithmic
losses preserves the diagonal suffix cost. -/
noncomputable def signedEdgeBaseCost (N : ℕ) (e : SignedEdgeKind) : ℝ :=
  match e with
  | .visit => scTau N*scRf N^2
  | .suffix | .full => charge N*scTau N^2
  | .diagonal => charge N*scTau N^2*gg N

theorem signed_edge_mass_log (A K Cf cf : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2 ≤ N → ∀ e,
      0 ≤ signedEdgeCost N A K Cf cf e ∧ 0 ≤ signedEdgeBaseCost N e ∧
        signedEdgeCost N A K Cf cf e ≤ C*logScale N^2*signedEdgeBaseCost N e := by
  let V := 16*K*coarseMassK Cf cf*((A+1)^3+(A+1)^2*(1+Cf))
  let S := 32*K*coarseMassK Cf cf+1
  let D := (3*K*(coarseMassK Cf cf+64*Cf*RepulsiveChaos.spatialBallConstant^2)+1)*17^2
  let C := V+S+D+1
  have hM := coarseMassK_nonneg Cf cf hCf
  have hV : 0 ≤ V := by unfold V; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N hN e
  obtain ⟨hR,_,hτ,_,_,_,_,_,_,_,_,hl,_⟩ := coarse_scale_bounds N hN
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hg : 0 ≤ gg N := by unfold gg; positivity
  have hl₀ : 0 ≤ logScale N := by linarith
  have hl₂ : logScale N ≤ logScale N^2 := by nlinarith [mul_nonneg hl₀ (sub_nonneg.mpr hl)]
  have hl₃ : 1 ≤ logScale N^2 := one_le_pow₀ hl
  have hMid : 0 ≤ S*charge N*scTau N^2*logScale N ∧
      0 ≤ charge N*scTau N^2 ∧
      S*charge N*scTau N^2*logScale N ≤ C*logScale N^2*(charge N*scTau N^2) := by
    refine ⟨by positivity,by positivity,?_⟩
    calc
      _ = (S*logScale N)*(charge N*scTau N^2) := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (show S ≤ C by unfold C; linarith) hl₂ hl₀ hC.le) (by positivity)
  cases e
  · change 0 ≤ V*scTau N*scRf N^2*logScale N^2 ∧ 0 ≤ scTau N*scRf N^2 ∧
        V*scTau N*scRf N^2*logScale N^2 ≤ C*logScale N^2*(scTau N*scRf N^2)
    refine ⟨by positivity,by positivity,?_⟩
    calc
      _ = V*(logScale N^2*(scTau N*scRf N^2)) := by ring
      _  ≤  C*(logScale N^2*(scTau N*scRf N^2)) :=
        mul_le_mul_of_nonneg_right (show V ≤ C by unfold C; linarith) (by positivity)
      _ = _ := by ring
  · exact hMid
  · change 0 ≤ D*charge N*scTau N^2*gg N ∧ 0 ≤ charge N*scTau N^2*gg N ∧
        D*charge N*scTau N^2*gg N ≤ C*logScale N^2*(charge N*scTau N^2*gg N)
    refine ⟨by positivity,by positivity,?_⟩
    calc
      _ = D*(charge N*scTau N^2*gg N) := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_right
        ((show D ≤ C by unfold C; linarith).trans (le_mul_of_one_le_right hC.le hl₃)) (by positivity)
  · exact hMid

/-- The cost packet multiplies the edge logarithms along a labelled tree. -/
theorem signed_product_edge_mass_log (A K Cf cf : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0<C ∧ ∀ {m : ℕ} (N : ℕ), 2 ≤ N → ∀ kind : Fin m → SignedEdgeKind,
      (∏ j, signedEdgeCost N A K Cf cf (kind j)) ≤ 
        C^m*logScale N^(2*m)*(∏ j, signedEdgeBaseCost N (kind j)) := by
  obtain ⟨C,hC,h⟩ := signed_edge_mass_log A K Cf cf hA hK hCf
  refine ⟨C,hC,?_⟩
  intro m N hN kind
  calc
    _  ≤  ∏ j, (C*logScale N^2)*signedEdgeBaseCost N (kind j) :=
      Finset.prod_le_prod₀ (fun j _ => (h N hN (kind j)).1) (fun j _ => (h N hN (kind j)).2.2)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,pow_mul]

end ChaosF.S7
