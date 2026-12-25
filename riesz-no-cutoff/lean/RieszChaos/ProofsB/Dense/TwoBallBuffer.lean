module

public import RieszChaos.ProofsB.Dense.TwoBallVolume

/-! # A crossing buffer survives perturbing the two grid centres -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

noncomputable def denseVelocitySide (v : Pos) (ξ : ℝ) (z : Phase) : Bool :=
  if ‖z.2-v‖ ≤ 2*ξ then true else false

/-- Use one fixed position aperture, smaller velocity radii, and
small displacements. Grid centres present in the stable box necessarily
have opposite sides under the fixed initial-velocity partition. -/
theorem dense_two_ball_buffer (Φ : Phase → Phase) (δ ξ r ε M : ℝ)
    (x v w e : Pos) (hδ : 0 ≤ δ) (hξ : 0 < ξ) (hξδ : ξ ≤ δ/2)
    (hξmax : ξ ≤ 1/8) (hr : 0 ≤ r) (hε : ε ≤ ξ/4)
    (hM : 0 ≤ M) (hDr : M*ε ≤ δ*r/4) (hDδ : M*ε ≤ δ/4)
    (hsep : 1 ≤ ‖v-w‖)
    (hLip : ∀ z p : Phase, ‖Φ z-Φ p‖ ≤ M*dist z p)
    (hVel : ∀ z : Phase, ‖(Φ z).2-z.2‖ ≤ ξ/4)
    {p q z z' : Phase}
    (hp : (Φ p,Φ q) ∈ infoGram_encounterBox
      (closedBall x (δ/2)) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r (δ/2))
    (hz : dist z p ≤ ε) (hz' : dist z' q ≤ ε) :
    (Φ z,Φ z') ∈ tbStates x v w e δ r ∧
      denseVelocitySide v ξ z ≠ denseVelocitySide v ξ z' := by
  obtain ⟨hx,hv,hw,hy⟩ := hp
  have hx' := mem_closedBall_iff_norm.mp hx
  have hv' := mem_closedBall_iff_norm.mp hv
  have hw' := mem_closedBall_iff_norm.mp hw
  have hy' := mem_closedBall_iff_norm.mp hy
  have hzp : ‖Φ z-Φ p‖ ≤ M*ε := (hLip z p).trans (mul_le_mul_of_nonneg_left hz hM)
  have hzq : ‖Φ z'-Φ q‖ ≤ M*ε := (hLip z' q).trans (mul_le_mul_of_nonneg_left hz' hM)
  have hpc : ‖Φ p-(x,v)‖ ≤ δ/2 := by
    rw [Prod.norm_def]
    exact max_le hx' (hv'.trans hξδ)
  have hZx : ‖Φ z-(x,v)‖ ≤ δ := by
    have H := norm_add_le (Φ z-Φ p) (Φ p-(x,v))
    rw [sub_add_sub_cancel] at H
    linarith [hzp.trans hDδ]
  have hZv : ‖(Φ z').2-w‖ ≤ δ := by
    have H := norm_add_le ((Φ z').2-(Φ q).2) ((Φ q).2-w)
    rw [sub_add_sub_cancel] at H
    have hn := (norm_snd_le (Φ z'-Φ q)).trans (hzq.trans hDδ)
    change ‖(Φ z').2-(Φ q).2‖ ≤ δ/4 at hn
    linarith
  have hY : ‖(Φ z).1-(Φ z').1-r • e‖ ≤ δ*r := by
    let A := (Φ z).1-(Φ p).1
    let B := (Φ z').1-(Φ q).1
    let Y := (Φ q).1-((Φ p).1-r • e)
    have hA : ‖A‖ ≤ δ*r/4 := (norm_fst_le (Φ z-Φ p)).trans (hzp.trans hDr)
    have hB : ‖B‖ ≤ δ*r/4 := (norm_fst_le (Φ z'-Φ q)).trans (hzq.trans hDr)
    have hYS : (Φ z).1-(Φ z').1-r • e = A-B-Y := by dsimp [A,B,Y]; abel
    rw [hYS]
    exact (norm_sub_le _ _).trans (by linarith only [norm_sub_le A B,hA,hB,hy'])
  have sideBound {z p v : Phase} (h1 : dist z p ≤ ε)
      (h2 : ‖(Φ p).2-v.2‖ ≤ ξ) : ‖z.2-v.2‖ ≤ 2*ξ := by
    have hpos : ‖z.2-p.2‖ ≤ ε := (norm_snd_le (z-p)).trans (by
      rwa [← dist_eq_norm])
    have H := norm_add_le (z.2-p.2) (p.2-(Φ p).2+((Φ p).2-v.2))
    have H' := norm_add_le (p.2-(Φ p).2) ((Φ p).2-v.2)
    rw [norm_sub_rev] at H'
    have he : z.2-p.2+(p.2-(Φ p).2+((Φ p).2-v.2))=z.2-v.2 := by abel
    rw [he] at H
    linarith [hVel p]
  have hvz := sideBound (v := (0,v)) hz hv'
  have hwz := sideBound (v := (0,w)) hz' hw'
  have hfar : ¬‖z'.2-v‖ ≤ 2*ξ := by
    intro hc
    have H := norm_add_le (v-z'.2) (z'.2-w)
    rw [sub_add_sub_cancel,norm_sub_rev v z'.2] at H
    linarith
  exact ⟨⟨hZx,hZv,hY⟩,by simp [denseVelocitySide,hvz,hfar]⟩

end RieszChaos.ProofsB
