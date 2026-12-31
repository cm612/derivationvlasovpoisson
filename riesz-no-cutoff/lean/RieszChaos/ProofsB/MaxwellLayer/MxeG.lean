module

public import RieszChaos.ProofsB.MaxwellLayer.MxeF

/-! # Particle flow derivatives and integrability of the velocity

Along a collision-free configuration the particles of a Riesz particle flow are differentiable in
time, with the velocities as the derivatives of the positions; the velocities are continuous, hence
bounded on compact time intervals; and the velocity is integrable against the initial density. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The flow, read at the time `u - s`, is differentiable in `u` at every time. -/
theorem mxe_flow_hasDerivAt {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z) (s t : ℝ) :
    HasDerivAt (fun u : ℝ => S (u - s) Z) (rieszParticleField 2 (S (t - s) Z)) t := by
  have h := hS.deriv (t - s) Z hZ
  exact h.comp_sub_const t s

/-- The position of particle `i` along the flow has velocity `velocity (S (t - s) Z i)`. -/
theorem mxe_flow_pos_hasDerivAt {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z) (s t : ℝ) (i : Fin N) :
    HasDerivAt (fun u : ℝ => position (S (u - s) Z i)) (velocity (S (t - s) Z i)) t := by
  have h := (hasDerivAt_pi.1 (mxe_flow_hasDerivAt hS hZ s t)) i
  exact h.fst

/-- The velocities of the flow are continuous in the time. -/
theorem mxe_flow_vel_continuous {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z) (s : ℝ) (i : Fin N) :
    Continuous (fun u : ℝ => velocity (S (u - s) Z i)) := by
  have hc : Continuous (fun u : ℝ => S (u - s) Z) :=
    continuous_iff_continuousAt.2 fun u => (mxe_flow_hasDerivAt hS hZ s u).continuousAt
  exact continuous_snd.comp ((continuous_apply i).comp hc)

/-- The velocity of each particle along the flow is bounded on the time interval. -/
theorem mxe_flow_vel_bound {T : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {Z : Config N} (hZ : IsCollisionFree Z) (s : ℝ) (i : Fin N) :
    ∃ V : ℝ, ∀ t ∈ profileTimeInterval T, ‖velocity (S (t - s) Z i)‖ ≤ V := by
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
    (mxe_flow_vel_continuous hS hZ s i).continuousOn
  exact ⟨V, fun t ht => hV t ht⟩

/-- The velocity is integrable against the initial density of a polynomial profile. -/
theorem mxe_vel_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) :
    Integrable (fun z : Phase => ‖velocity z‖) (vlasovMeasure f 0) := by
  obtain ⟨M, hM, B⟩ := h.schwartz.bound 0 9
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hfc : Continuous (f 0) := (h.schwartz.contDiff 0 h0).continuous
  rw [vlasovMeasure, integrable_withDensity_iff_integrable_smul'
    (hfc.measurable.ennreal_ofReal) (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine Integrable.mono' ((RieszChaos.Proofs.pr_jb_rpow_integrable (r := 8)
    (by norm_num)).const_mul (2 * M)) ?_ ?_
  · exact (ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp hfc.measurable)
      |>.smul continuous_snd.norm.measurable).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    have hpos : 0 ≤ f 0 z := (h.positive 0 h0 z).le
    have hjb1 : 1 ≤ japaneseBracket z := one_le_japaneseBracket z
    have hjbpos : (0 : ℝ) < japaneseBracket z := by linarith
    have hBz : japaneseBracket z ^ 9 * f 0 z ≤ M := by
      have := B 0 h0 z
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hpos] at this
    have hv : ‖velocity z‖ ≤ 2 * japaneseBracket z := by
      have h1 : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
      have h2 := RieszChaos.Proofs.pr_jb_ge z
      linarith
    have hpow : (0 : ℝ) < japaneseBracket z ^ 8 := by positivity
    have hfl : f 0 z * japaneseBracket z ≤ M / japaneseBracket z ^ 8 := by
      rw [le_div_iff₀ hpow]
      have : f 0 z * japaneseBracket z * japaneseBracket z ^ 8 =
          japaneseBracket z ^ 9 * f 0 z := by ring
      linarith
    have hrp : (M / japaneseBracket z ^ 8) = M * japaneseBracket z ^ (-(8 : ℝ)) := by
      rw [Real.rpow_neg hjbpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        div_eq_mul_inv]
    rw [ENNReal.toReal_ofReal hpos, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hpos (norm_nonneg _))]
    calc f 0 z * ‖velocity z‖ ≤ f 0 z * (2 * japaneseBracket z) :=
          mul_le_mul_of_nonneg_left hv hpos
      _ = 2 * (f 0 z * japaneseBracket z) := by ring
      _ ≤ 2 * (M * japaneseBracket z ^ (-(8 : ℝ))) := by
          rw [← hrp]; linarith
      _ = (2 * M) * japaneseBracket z ^ (-(8 : ℝ)) := by ring

end ProofsB.Mxw
end RieszChaos
