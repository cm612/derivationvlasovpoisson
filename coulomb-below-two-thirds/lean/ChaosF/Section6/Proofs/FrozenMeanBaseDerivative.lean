module
public import ChaosF.Section6.Proofs.FrozenMeanNearPath

@[expose] public section
namespace ChaosF.S6
open Set ChaosF.Proofs

/-- The affine reference term has derivative (-R I+O(Rτ)). -/
theorem frozen_base_derivative_close {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0<scRf N) (hτ : 0 ≤ scTau N) (z : Phase) (t : ℝ)
    (ht : t∈Icc s F.θ) (x : Pos) (hx : DifferentiableAt ℝ (frozenLeftPath F (N:=N) s z t) x) :
    ‖fderiv ℝ (frozenLeftPath F (N:=N) s z t) x+scRf N • ContinuousLinearMap.id ℝ Pos‖  ≤ 
      2*scRf N*scTau N := by
  let X := frozenLeftPath F (N:=N) s z t
  let L := scRf N • ContinuousLinearMap.id ℝ Pos
  let W := fun x => X x+L x
  have hD : fderiv ℝ W x = fderiv ℝ X x+L :=
    (hx.hasFDerivAt.add L.hasFDerivAt).fderiv
  have hl (y : Pos) : ‖W y-W x‖ ≤ 2*scRf N*scTau N*‖y-x‖ := by
    have he : W y-W x = X y-X x+scRf N • (y-x) := by
      unfold W X L
      change (X y+scRf N • y)-(X x+scRf N • x) = _
      rw [smul_sub]
      abel
    rw [he]
    exact frozen_left_path_near_translation s P Bs T pad Cf cf h hexp hR z t ht y x
  change ‖fderiv ℝ X x+L‖ ≤ _
  rw [←hD]
  exact norm_fderiv_le_of_lip' ℝ (by positivity) (Filter.Eventually.of_forall hl)

end ChaosF.S6
