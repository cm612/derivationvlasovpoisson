module
public import CoulombCutoff.Setting.PhaseSpace
public import ChaosF.Section7.Proofs.SignedIncrQuarterCover

@[expose] public section
namespace ChaosF.S7
open Set Metric
open CoulombCutoff (Pos)
open scoped NNReal

/-- An inverse on the common image ball is continuous and has a
two-Lipschitz estimate. This needs only quarter distortion. -/
theorem signed_incr_quarter_inverse (φ : Pos → Pos)
    (ha : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0))
    (hc : dist (φ 0) 0 ≤ 1/8) :
    let U := ball (0:Pos) 3
    let V := ball (0:Pos) 2
    let g := Function.invFunOn φ U
    InjOn φ U ∧ V ⊆ φ '' U ∧ MapsTo g V U ∧ ContinuousOn g V ∧
      ∀ x ∈ U, ∀ z ∈ U, dist x z ≤ 2*dist (φ x) (φ z) := by
  let U := ball (0:Pos) 3
  let V := ball (0:Pos) 2
  let g := Function.invFunOn φ U
  have hanti (x : Pos) (hx : x ∈ U) (z : Pos) (hz : z ∈ U) :
      dist x z ≤ 2*dist (φ x) (φ z) := by
    have hh := ha x hx z hz
    change ‖φ x-φ z-(x-z)‖ ≤ ((1/4:ℝ≥0):ℝ)*‖x-z‖ at hh
    have hh' : ‖φ x-φ z-(x-z)‖ ≤ (1/4:ℝ)*‖x-z‖ := by simpa using hh
    have hn := norm_sub_le (φ x-φ z) (φ x-φ z-(x-z))
    rw [sub_sub_cancel] at hn
    simp only [dist_eq_norm]
    linarith [norm_nonneg (x-z)]
  have hI : InjOn φ U := fun x hx z hz he => by
    have h := hanti x hx z hz
    rwa [he,dist_self,mul_zero,dist_le_zero] at h
  have hV : V ⊆ φ '' U := signed_incr_map_covers_inner_ball φ 0 ha hc
  have hg (y : Pos) (hy : y ∈ V) : g y ∈ U ∧ φ (g y)=y := by
    obtain ⟨x,hx,rfl⟩ := hV hy
    unfold g
    rw [hI.leftInvOn_invFunOn hx]
    exact ⟨hx,rfl⟩
  have hl : LipschitzOnWith 2 g V := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    have h := hanti (g x) (hg x hx).1 (g z) (hg z hz).1
    rwa [(hg x hx).2,(hg z hz).2] at h
  exact ⟨hI,hV,fun y hy => (hg y hy).1,hl.continuousOn,hanti⟩

end ChaosF.S7
