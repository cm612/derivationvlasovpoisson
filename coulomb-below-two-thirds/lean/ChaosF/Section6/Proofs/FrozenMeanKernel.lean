module
public import ChaosF.Section6.Proofs.FrozenMeanMass
public import ChaosF.Section6.Proofs.FrozenMeanMoments
public import ChaosF.Section6.Proofs.RestoreFineWeight
public import ChaosF.Level0.Proofs.MomentCancellation

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs

/-- The fine force has the multilinear moments needed by the
order-eight Taylor cancellation estimate. -/
theorem frozen_fine_mean_kernel {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) :
    let D := fineK F.E F.Kt N
    Integrable D ∧ (∀ x, scRho N ≤ ‖x‖ → D x = 0) ∧
      (∫ x, ‖D x‖) ≤ (4*Real.pi*(2+max 0 (Bs 0)))*scRho N ∧
      ∀ j < 8, ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) ℝ,
        ∫ x, L (fun _ => x) • D x = 0 := by
  dsimp only
  let D := fineK F.E F.Kt N
  have hD : Continuous D := (pi_core_continuous hζ he).sub hsm.smooth.continuous
  have hzero (x : Pos) (hx : scRho N ≤ ‖x‖) : D x = 0 :=
    cap_fine_support hζ hsm he heρ hx
  obtain ⟨hc,hi,hmass⟩ := frozen_supported_force_mass D hD (scRho N) (2+max 0 (Bs 0))
    (he.trans_le heρ) (by positivity) hzero (restore_fine_size hζ he heρ hsm)
  exact ⟨hi,hzero,hmass,fun j hj L =>
    frozen_multilinear_moment D hD hc j (hsm.moments j hj) L⟩

/-- Apply the analytic moment cancellation to an approximating density
and a bounded error on the fine ball. -/
theorem frozen_fine_mean_cancel {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    {K η : ℝ} (hR : 0 < scRf N) (f g : Pos → ℝ)
    (hf : ContDiffOn ℝ 8 f (closedBall 0 (scRho N)))
    (hf8 : ∀ x ∈ closedBall (0:Pos) (scRho N),
      ‖iteratedFDerivWithin ℝ 8 f (closedBall 0 (scRho N)) x‖ ≤ K*scRf N^(-(11:ℝ)))
    (hg : ∀ x ∈ closedBall (0:Pos) (scRho N), |g x| ≤ K*scRf N^(-(3:ℝ))*η) :
    ‖∫ x, (f x+g x) • fineK F.E F.Kt N x‖ ≤
      (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))*
        ((scRho N/scRf N)^8+η) := by
  obtain ⟨hi,hzero,hmass,hmom⟩ := frozen_fine_mean_kernel hζ he heρ hsm
  refine moment_cancellation_proof 8 (he.trans_le heρ) hR
    (fineK F.E F.Kt N) hi (fun x hh => hzero x hh.le) hmass hmom f g hf ?_ hg
  intro x hx
  have h := hf8 x hx
  norm_num at h ⊢
  exact h

end ChaosF.S6
