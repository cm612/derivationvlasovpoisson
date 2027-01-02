module

public import VPFPChaos.Tracking.Core.Reg.ConvBound
public import VPFPChaos.Tracking.BackwardRefData
public import VPFPChaos.Tracking.MollifyDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Item (1): the kernel `x ↦ J_a(y,x)` is smooth with bounded derivatives of every order

`J_a(y,x)_jc = (φ_a ⋆ kC)(y - x)_jc`.  The smooth compactly supported factor `φ_a` carries the
derivatives; the Coulomb kernel `kC(x) = ‖x‖⁻³ x` is locally integrable and bounded outside the
unit ball, so its integrals over closed balls are uniformly bounded (`trkCR_kC_ball_bound`).

Main declarations: `trkCR_Ja_cd` (the statement of `trkCK_Ja_cd` in `Kolm/OpenBackward.lean`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3

/-- `‖kC t‖ ≤ 1` outside the unit ball. -/
lemma trkCR_kC_norm_le_one {t : Pos} (h : 1 < ‖t‖) : ‖kC t‖ ≤ 1 := by
  simp only [kC, norm_smul, norm_inv, norm_pow, norm_norm]
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  have h2 : 1 ≤ ‖t‖ ^ 2 := one_le_pow₀ h.le
  nlinarith [norm_nonneg t]

/-- Uniform bound of the integrals of `‖kC‖` over closed balls of a fixed radius. -/
lemma trkCR_kC_ball_bound (R : ℝ) : ∃ C : ℝ, ∀ x : Pos, ∫ t in closedBall x R, ‖kC t‖ ≤ C := by
  have hloc : LocallyIntegrable kC (volume : Measure Pos) := VPFPChaos.Tracking.A2.trkA2_kC_locallyIntegrable
  have hIind : Integrable ((closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hloc.integrableOn_isCompact (isCompact_closedBall (0 : Pos) 1)).norm)
  have hind0 : ∀ t, 0 ≤ (closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖) t := by
    intro t
    by_cases h : t ∈ closedBall (0 : Pos) 1
    · rw [indicator_of_mem h]; exact norm_nonneg _
    · rw [indicator_of_notMem h]
  have hpt : ∀ t, ‖kC t‖ ≤ (closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖) t + 1 := by
    intro t
    by_cases h : t ∈ closedBall (0 : Pos) 1
    · rw [indicator_of_mem h]; linarith [norm_nonneg (kC t)]
    · rw [indicator_of_notMem h]
      rw [mem_closedBall_zero_iff, not_le] at h
      linarith [trkCR_kC_norm_le_one h]
  refine ⟨(∫ t, (closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖) t) +
    (volume (closedBall (0 : Pos) R)).toReal, fun x => ?_⟩
  have hS : volume (closedBall x R) = volume (closedBall (0 : Pos) R) :=
    Measure.addHaar_closedBall_center volume x R
  have hkC : IntegrableOn (fun t => ‖kC t‖) (closedBall x R) volume :=
    (hloc.integrableOn_isCompact (isCompact_closedBall x R)).norm
  have hone : IntegrableOn (fun _ : Pos => (1 : ℝ)) (closedBall x R) volume :=
    integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne
  calc ∫ t in closedBall x R, ‖kC t‖
      ≤ ∫ t in closedBall x R,
          ((closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖) t + 1) :=
        setIntegral_mono_on hkC (hIind.integrableOn.add hone) measurableSet_closedBall
          (fun t _ => hpt t)
    _ = (∫ t in closedBall x R, (closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖) t) +
          (volume (closedBall x R)).toReal := by
        rw [integral_add hIind.integrableOn hone]
        simp [Measure.real]
    _ ≤ (∫ t, (closedBall (0 : Pos) 1).indicator (fun t => ‖kC t‖) t) +
          (volume (closedBall (0 : Pos) R)).toReal := by
        have h3 := setIntegral_le_integral (s := closedBall x R) hIind (Eventually.of_forall hind0)
        rw [hS]
        linarith

/-- The mollified kernel `φ_a` is smooth with compact support. -/
lemma trkCR_phiA_cd {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (trkP3_phiA φ a) ∧ HasCompactSupport (trkP3_phiA φ a) := by
  refine ⟨?_, ?_⟩
  · unfold trkP3_phiA
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => a⁻¹ • x) := contDiff_id.const_smul a⁻¹
    exact contDiff_const.mul (hφ.contDiff.comp hs)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) (a / 2)) (fun x hx => ?_)
    have h0 : φ (a⁻¹ • x) = 0 := by
      by_contra h
      have h2 := hφ.support _ h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha] at h2
      apply hx
      rw [mem_closedBall_zero_iff]
      linarith
    simp [trkP3_phiA, h0]

/-- `kernelConv` is the convolution `φ ⋆ kC`. -/
lemma trkCR_kernelConv_eq (ψ : Pos → ℝ) (z : Pos) :
    trkP3_kernelConv ψ z =
      (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := Pos), volume] kC) z := by
  simp only [trkP3_kernelConv, convolution_def, ContinuousLinearMap.lsmul_apply]

/-- The convolution `G = φ_a ⋆ kC` is smooth, with derivatives of every order bounded on `Pos`. -/
lemma trkCR_G_bound {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (trkP3_phiA φ a ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := Pos), volume] kC) ∧
      ∀ j : ℕ, ∃ M : ℝ, ∀ z : Pos,
        ‖iteratedFDeriv ℝ j
          (trkP3_phiA φ a ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := Pos), volume] kC) z‖ ≤ M := by
  obtain ⟨hK, hKc⟩ := trkCR_phiA_cd hφ ha
  have hloc : LocallyIntegrable kC (volume : Measure Pos) :=
    VPFPChaos.Tracking.A2.trkA2_kC_locallyIntegrable
  refine ⟨hKc.contDiff_convolution_left _ hK hloc, fun j => ?_⟩
  exact trkCR_conv_iteratedFDeriv_bound j (trkP3_phiA φ a)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := Pos)) trkP3_lsmul_norm_le hK hKc kC hloc
    trkCR_kC_ball_bound

/-- **Item (1).**  `x ↦ J_a(y,x)_jc` is `C^∞` and every derivative is bounded on `Pos`.
Statement of `trkCK_Ja_cd` in `Kolm/OpenBackward.lean`. -/
theorem trkCR_Ja_cd {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos)
    (jc : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => trkP3_Ja φ a y x jc) ∧
      ∀ j : ℕ, ∃ M : ℝ, ∀ x : Pos, ‖iteratedFDeriv ℝ j (fun x : Pos => trkP3_Ja φ a y x jc) x‖ ≤ M := by
  obtain ⟨hGcd, hGb⟩ := trkCR_G_bound hφ ha
  set G := trkP3_phiA φ a ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := Pos), volume] kC with hG
  let ℓ : Pos →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) jc
  let σ : Pos ≃ₗᵢ[ℝ] Pos := LinearIsometryEquiv.neg ℝ
  have hHσ : ContDiff ℝ (⊤ : ℕ∞) ((fun z : Pos => G (z + y)) ∘ σ) :=
    (hGcd.comp (contDiff_id.add contDiff_const)).comp σ.contDiff
  have hfun : (fun x : Pos => trkP3_Ja φ a y x jc) = ℓ ∘ ((fun z : Pos => G (z + y)) ∘ σ) := by
    funext x
    rw [trkP3_Ja, trkCR_kernelConv_eq]
    simp [ℓ, σ, neg_add_eq_sub, hG]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => trkP3_Ja φ a y x jc) := by
    rw [hfun]
    exact ℓ.contDiff.comp hHσ
  refine ⟨hcd, fun j => ?_⟩
  obtain ⟨M, hM⟩ := hGb j
  refine ⟨‖ℓ‖ * M, fun x => ?_⟩
  have hH : ‖iteratedFDeriv ℝ j ((fun z : Pos => G (z + y)) ∘ σ) x‖ ≤ M := by
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right σ (fun z : Pos => G (z + y)) x j]
    rw [iteratedFDeriv_comp_add_right]
    exact hM _
  rw [hfun]
  calc ‖iteratedFDeriv ℝ j (ℓ ∘ ((fun z : Pos => G (z + y)) ∘ σ)) x‖
      ≤ ‖ℓ‖ * ‖iteratedFDeriv ℝ j ((fun z : Pos => G (z + y)) ∘ σ) x‖ :=
        ContinuousLinearMap.norm_iteratedFDeriv_comp_left ℓ (hHσ.contDiffAt) (by exact_mod_cast le_top)
    _ ≤ ‖ℓ‖ * M := mul_le_mul_of_nonneg_left hH (norm_nonneg _)

end VPFPChaos.Tracking.Core
