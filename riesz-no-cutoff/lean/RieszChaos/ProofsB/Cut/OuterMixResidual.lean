module
public import RieszChaos.ProofsB.Cut.OuterMixScoreLag
public import RieszChaos.ProofsB.IndDResid

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

noncomputable def cut_outer_soft_g (D : CutTrial) (N : ℕ) (a r h s : ℝ)
    (z w : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ (fun y : Phase => micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r))
    D.flow.Φ s y w) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)

noncomputable def cut_outer_soft_mean (D : CutTrial) (N : ℕ) (a r h s : ℝ)
    (z w : Phase) : ℝ :=
  h⁻¹ * ∫ u in (0:ℝ)..h, bKernel (cut_outer_soft_pair D N a r) (micClamp D.T (s+u))
    (D.flow.Φ (micClamp D.T (s+u)) s z) (D.flow.Φ (micClamp D.T (s+u)) s w)

theorem cut_outer_soft_force_eq (D : CutTrial) {N : ℕ} (a r h s : ℝ)
    (Z : Config N) (i j : Fin N) :
    let q := bKernel (cut_outer_soft_pair D N a r)
    let p := micTriKernel D.T h q D.flow.Φ
    let G := cut_outer_soft_g D N a r h s
    let v := fun k => rieszAcceleration D.α Z k - rieszField D.α D.g s (position (Z k))
    micForcePair D.α D.g p s Z i j = G (Z i) (Z j) (v i) + G (Z j) (Z i) (v j) := by
  intro q p G v
  have hsym (t : ℝ) (z w : Phase) : q t z w = q t w z :=
    add_comm (cut_outer_soft_pair D N a r t z w) (cut_outer_soft_pair D N a r t w z)
  have he : (fun y => p s (Z i) y) = (fun y => p s y (Z i)) :=
    funext fun y => mic_tri_symmetric hsym s (Z i) y
  unfold micForcePair
  rw [he]
  rfl

set_option maxHeartbeats 680000 in
theorem cut_outer_soft_residual (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hn : 1 ≤ N)
    {a r h s : ℝ} (hp : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Icc 0 D.T)
    {Z : Config N} (hz : IsCollisionFree Z) :
    let q := bKernel (cut_outer_soft_pair D N a r)
    let G := cut_outer_soft_g D N a r h s
    let v := fun k => rieszAcceleration D.α Z k - rieszField D.α D.g s (position (Z k))
    particleTransportDerivative D.T (D.S N) (mshPClamp D.T h q D.flow.Φ) s Z +
      pairKernelAverage (q s) Z =
      pairKernelAverage (cut_outer_soft_mean D N a r h s) Z +
        (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then G (Z i) (Z j) (v i) else 0 := by
  intro q G v
  let p := micTriKernel D.T h q D.flow.Φ
  have hs' := profileTimeInterval_subset hs
  rw [ind_transport_clamp_eq hs' Z,(cut_outer_mix_soft_lag D hm ha hn hp har hh).2 hs' hz]
  have hd : micTriDrift D.T h q D.flow.Φ s =
      fun z w => cut_outer_soft_mean D N a r h s z w - q s z w := rfl
  have he : (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair D.α D.g p s Z i j else 0) =
      (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then G (Z i) (Z j) (v i) else 0 := by
    rw [← indd_pair_swap (fun i j => G (Z i) (Z j)) v]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact cut_outer_soft_force_eq D a r h s Z i j
    · rfl
  rw [hd,indd_pairAvg_sub,he]
  ring

end RieszChaos.ProofsB
