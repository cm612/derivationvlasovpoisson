module
public import ChaosF.Section7.Proofs.SignedIncrMarkerError
public import ChaosF.Section7.Proofs.SignedIncrMarkerPathError
public import ChaosF.Section7.Proofs.SignedIncrMarkerSupport

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6 ChaosF.Proofs
open scoped NNReal

/-- Replace each actual marker path by the coarse path translated at
launch. Equal launch velocities allow a square of the marker window
length, and the convolution never requires a derivative of the
time supremum. -/
theorem signed_incr_actual_marker_error {F : Pred} {N : ℕ}
    (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0<scRf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (Em : ℝ → ℝ) (hEm : ∀ t,0 ≤ Em t ∧ Em t ≤ 1)
    (H : ℝ) (hH : 0 ≤ H) (hwindow : ∀ t ∈ Icc F.α F.θ,Em t≠0 → |t-s| ≤ H)
    (L : ℝ≥0) (hLip : LipschitzWith L F.P.ωm) (i k : Fin N) :
    let Y := fun t => (F.rel s Zh i k t).1+scRf N • (ξ k-ξ i)
    |F.mw s (shift Zh ξ) Em i k-
      PartF.Level1.markerW Em Y (scRf N) F.P.ωm F.P.ψm F.α F.θ|  ≤ 
      (L:ℝ)*(4*Cf*H^2) := by
  let R := scRf N
  let Y := fun t => (F.rel s Zh i k t).1+R • (ξ k-ξ i)
  let X := fun t => (F.rel s (shift Zh ξ) i k t).1
  have hCf := h.env.data.C_pos.le
  have hψc : HasCompactSupport F.P.ψm :=
    HasCompactSupport.intro (isCompact_closedBall (0:Pos) (1/10))
      (fun x hx => hP.ψm.support x (by simpa [mem_closedBall,dist_zero_right] using hx))
  have hψ : Integrable F.P.ψm := hP.ψm.smooth.continuous.integrable_of_hasCompactSupport hψc
  apply signed_incr_marker_error Em X Y R (4*Cf*H^2) hR (by positivity) F.P.ωm L hLip
    hP.ωm.2.1 F.P.ψm hψ hP.ψm.nonneg hP.ψm.one F.α F.θ h.ok.order hEm
  intro t ht htE
  have hb (l : Fin N) :
      ‖(F.path s (shift Zh ξ) l t).1-(F.path s Zh l t).1-(-(R • ξ l))‖ ≤ 2*Cf*R*H^2 := by
    have hh := signed_incr_launch_translation s t P Bs T pad Cf cf h hexp ht (Zh l) (-(R • ξ l))
    change ‖(F.path s (shift Zh ξ) l t).1-(F.path s Zh l t).1-(-(R • ξ l))‖  ≤  _ at hh
    have hr0 : 0 ≤ R := hR.le
    have hnorm : ‖-(R • ξ l)‖ ≤ R := by
      rw [norm_neg,norm_smul,Real.norm_of_nonneg hr0]
      exact mul_le_of_le_one_right hr0 (hξ l)
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) (hwindow t ht htE) 2) (by positivity) (by positivity))
  have he : X t-Y t=
      ((F.path s (shift Zh ξ) i t).1-(F.path s Zh i t).1-(-(R • ξ i)))-
      ((F.path s (shift Zh ξ) k t).1-(F.path s Zh k t).1-(-(R • ξ k))) := by
    simp only [X,Y,Pred.rel,Prod.fst_sub,smul_sub]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (hb i) (hb k)).trans_eq (by ring))

end ChaosF.S7
