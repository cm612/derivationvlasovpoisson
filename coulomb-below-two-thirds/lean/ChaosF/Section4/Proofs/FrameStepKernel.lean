module
public import ChaosF.Section4.Proofs.PairKernelSecant
public import ChaosF.Section4.Proofs.FrameStepDerivativeEnvelope

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Metric
open scoped Topology ContDiff

theorem frame_step_core_contDiffAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε)
    {x : Pos} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (coreForce ζ ε) x := by
  have hn := norm_pos_iff.mpr hx
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖) x := contDiffAt_norm ℝ hx
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖/ε) x :=
    hnorm.div contDiffAt_const hε.ne'
  have hζp : ContDiffAt ℝ (⊤ : ℕ∞) ζ (‖x‖/ε) :=
    hζ.smooth.contDiffAt (Ici_mem_nhds (div_pos hn hε))
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ζ (‖z‖/ε)) x := hζp.comp x hr
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => coreProfile ζ (‖z‖/ε)) x := by
    unfold coreProfile
    exact (hc.mul (hr.rpow_const_of_ne (div_ne_zero hn.ne' hε.ne'))).add
      ((contDiffAt_const.sub hc).mul (hr.rpow_const_of_ne (div_ne_zero hn.ne' hε.ne')))
  have hh : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : Pos => (ε^(-(2:ℝ))*coreProfile ζ (‖z‖/ε)) • (‖z‖⁻¹ • z)) x :=
    (contDiffAt_const.mul hp).smul ((hnorm.inv hn.ne').smul contDiffAt_id)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp only [coreForce,if_neg hy]

/-- Local differentiation of the uniform secant avoids choosing any
constant after the core profile. -/
theorem frame_step_kernel_deriv {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (C : ℝ) (hC : 0≤C) :
    ∃ B : ℝ, 0<B ∧ ∀ ζ : ℝ→ℝ, Cutoff ζ → CutoffBound C ζ →
      ∀ ε R : ℝ,0<ε → 3*ε≤R → ∀ x : Pos,x≠0 →
      ‖fderiv ℝ (radialForce χ (coreForce ζ ε) R) x‖≤
        B*(if ‖x‖≤ε then ε^(-3:ℝ)*(ε/‖x‖)^(1+sigmaStar) else ‖x‖^(-3:ℝ)) := by
  obtain ⟨L,hL,hsec⟩ := pair_kernel_secant hχ
  let A := L*(1+C)
  have hA : 0<A := by unfold A; positivity
  refine ⟨4*A,by positivity,?_⟩
  intro ζ hζ hζC ε R hε hR x hx
  exact frame_step_deriv_envelope (radialForce χ (coreForce ζ ε) R) A ε sigmaStar hA hε
    (by norm_num [sigmaStar,eta])
    (fun y x hx Δ hΔ hΔ₁ hxy=>hsec C hC ζ hζ hζC ε R hε hR y x hx Δ hΔ hΔ₁ hxy
      (radialForce χ (coreForce ζ ε) R) (by simp)) x hx

theorem frame_step_kernel {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (Cf : ℝ) (hCf : 0≤Cf) :
    ∃ CK : ℝ, 0<CK ∧ ∀ N : ℕ,∀ E : Env,∀ pad cf : ℝ,E.Good pad Cf cf → 2≤N →
      3*E.ε N≤scTau N →
      (∃ g : ℝ→ℝ,∀ x,nearK E χ N x=g ‖x‖ • x) ∧
      ContDiffOn ℝ 2 (nearK E χ N) {x | x≠0} ∧
      (∀ x,2<‖x‖ → nearK E χ N x=0) ∧
      (∀ x,x≠0 → ‖fderiv ℝ (nearK E χ N) x‖≤CK*(if ‖x‖≤E.ε N then E.ε N^(-3:ℝ)*(E.ε N/‖x‖)^(1+sigmaStar) else ‖x‖^(-3:ℝ))) := by
  obtain ⟨CK,hCK,hderiv⟩ := frame_step_kernel_deriv hχ Cf hCf
  refine ⟨CK,hCK,?_⟩
  intro N E pad cf hE hN hsmall
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have he : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hR : 0<scTau N := by unfold scTau powScale; positivity
  have hR₁ : scTau N≤1 := by unfold scTau powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  refine ⟨⟨fun r=>χ (r/scTau N)*(E.ε N^(-2:ℝ)*coreProfile E.ζ (r/E.ε N))*r⁻¹,?_⟩,?_,?_,?_⟩
  · intro x
    by_cases hx : x=0
    · subst x; simp [nearK,radialForce,Env.K,coreForce]
    · simp only [nearK,radialForce,Env.K,coreForce,if_neg hx,smul_smul]; congr 1; ring
  · intro x hx
    have hdiff := (hχ.smooth.contDiffAt.comp x ((contDiffAt_norm ℝ hx).div contDiffAt_const hR.ne')).smul
      (frame_step_core_contDiffAt hE.cut he hx)
    exact (hdiff.of_le (by simp)).contDiffWithinAt
  · intro x hx
    have h := hχ.outer _ ((le_div_iff₀ hR).2 (by linarith))
    simp [nearK,radialForce,h]
  · exact hderiv E.ζ hE.cut hE.core (E.ε N) (scTau N) he hsmall
end ChaosF.Proofs
