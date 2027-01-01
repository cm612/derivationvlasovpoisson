module

public import VPFPChaos.Tracking.Interface.R3
public import VPFPChaos.Tracking.L.Basic
public import VPFPChaos.Tracking.L.InitialForce
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Block R3: the deterministic per-particle path inequality

For a fixed sample whose particle path solves `IsSol` and whose reference path solves
`IsRef` with the same initial point and noise, the noises cancel in the velocity
equations.  Hence the distance between a particle and its reference path is bounded by
`(1 + T)` times the time integral of the force discrepancy
`|forceC N (Z s) i - E s (γ_i(s).1)|`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

set_option maxHeartbeats 800000 in
/-- Pointwise distance bound for one particle at every time `s ∈ [0,h]`. -/
lemma trkR3_path_delta_le {N : ℕ} {T : ℝ} {ν : ℝ}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hsol : IsSol ν T ω.1 ω.2 (Z ω))
    (href : ∀ i : Fin N, IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)))
    (hg_int : ∀ i : Fin N,
      IntervalIntegrable (fun r => ‖forceC N (Z ω r) i -
        E r (γ (ω.1 i, ω.2 i) r).1‖) volume 0 T)
    (i : Fin N) {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) :
    ∀ s ∈ Icc (0 : ℝ) h,
      ‖(Z ω s i).1 - (γ (ω.1 i, ω.2 i) s).1‖ +
        ‖(Z ω s i).2 - (γ (ω.1 i, ω.2 i) s).2‖ ≤
      (1 + T) * (∫ r in (0 : ℝ)..h,
        ‖forceC N (Z ω r) i - E r (γ (ω.1 i, ω.2 i) r).1‖) := by
  let Zω : ℝ → Config N := Z ω
  let γi : ℝ → Phase := γ (ω.1 i, ω.2 i)
  let g : ℝ → ℝ := fun r => ‖forceC N (Zω r) i - E r (γi r).1‖
  let v : ℝ → ℝ := fun r => ‖(Zω r i).2 - (γi r).2‖
  let x : ℝ → ℝ := fun r => ‖(Zω r i).1 - (γi r).1‖
  have hTnonneg : 0 ≤ T := hh0.trans hhT
  have hZcont : ContinuousOn Zω (Icc (0 : ℝ) T) := hsol.continuousOn
  have hγcont : ContinuousOn γi (Icc (0 : ℝ) T) := (href i).continuousOn
  have hprojX : Continuous (fun z : Config N => (z i).1) :=
    continuous_fst.comp (continuous_apply i)
  have hprojV : Continuous (fun z : Config N => (z i).2) :=
    continuous_snd.comp (continuous_apply i)
  have hXcont : ContinuousOn (fun s => (Zω s i).1) (Icc (0 : ℝ) T) :=
    hprojX.comp_continuousOn hZcont
  have hVcont : ContinuousOn (fun s => (Zω s i).2) (Icc (0 : ℝ) T) :=
    hprojV.comp_continuousOn hZcont
  have hYcont : ContinuousOn (fun s => (γi s).1) (Icc (0 : ℝ) T) :=
    continuous_fst.comp_continuousOn hγcont
  have hWcont : ContinuousOn (fun s => (γi s).2) (Icc (0 : ℝ) T) :=
    continuous_snd.comp_continuousOn hγcont
  have hsubIcc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) h) : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) T :=
    Icc_subset_Icc le_rfl (hs.2.trans hhT)
  have hVint : ∀ s ∈ Icc (0 : ℝ) h,
      IntervalIntegrable (fun r => (Zω r i).2) volume 0 s := by
    intro s hs
    exact ContinuousOn.intervalIntegrable_of_Icc hs.1 (hVcont.mono (hsubIcc hs))
  have hWint : ∀ s ∈ Icc (0 : ℝ) h,
      IntervalIntegrable (fun r => (γi r).2) volume 0 s := by
    intro s hs
    exact ContinuousOn.intervalIntegrable_of_Icc hs.1 (hWcont.mono (hsubIcc hs))
  have hforce_contOn : ContinuousOn (fun r => forceC N (Zω r) i) (Icc (0 : ℝ) T) := by
    intro r hr
    exact trkL_forceC_continuousWithinAt hr hZcont hsol.noCollision i
  have hForceInt : ∀ s ∈ Icc (0 : ℝ) h,
      IntervalIntegrable (fun r => forceC N (Zω r) i) volume 0 s := by
    intro s hs
    exact ContinuousOn.intervalIntegrable_of_Icc hs.1 (hforce_contOn.mono (hsubIcc hs))
  have hEInt : ∀ s ∈ Icc (0 : ℝ) h,
      IntervalIntegrable (fun r => E r (γi r).1) volume 0 s := by
    intro s hs
    have hbase : IntervalIntegrable (fun r => E r (γi r).1) volume 0 T := (href i).integrable
    refine hbase.mono_set ?_
    rw [uIcc_of_le hs.1, uIcc_of_le hTnonneg]
    exact Icc_subset_Icc le_rfl (hs.2.trans hhT)
  have hpos_diff : ∀ s ∈ Icc (0 : ℝ) h,
      (Zω s i).1 - (γi s).1 = ∫ r in (0 : ℝ)..s, ((Zω r i).2 - (γi r).2) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hhT⟩
    have h1 := hsol.position s hsT i
    have h2 := (href i).position s hsT
    have hV' : IntervalIntegrable (fun r => (Z ω r i).2) volume (0 : ℝ) s := by
      simpa [Zω] using hVint s hs
    have hW' : IntervalIntegrable (fun r => (γ (ω.1 i, ω.2 i) r).2) volume (0 : ℝ) s := by
      simpa [γi] using hWint s hs
    simp only [Zω, γi] at h1 h2 ⊢
    rw [h1, h2]
    have hz : ((ω.1 i).1 + ∫ (s : ℝ) in (0 : ℝ)..s, (Z ω s i).2) -
        ((ω.1 i).1 + ∫ (s : ℝ) in (0 : ℝ)..s, (γ (ω.1 i, ω.2 i) s).2) =
        (∫ (s : ℝ) in (0 : ℝ)..s, (Z ω s i).2) -
          ∫ (s : ℝ) in (0 : ℝ)..s, (γ (ω.1 i, ω.2 i) s).2 := by abel
    rw [hz, ← intervalIntegral.integral_sub hV' hW']
  have hx_le : ∀ s ∈ Icc (0 : ℝ) h, x s ≤ ∫ r in (0 : ℝ)..s, v r := by
    intro s hs
    dsimp [x, v]
    rw [hpos_diff s hs]
    exact intervalIntegral.norm_integral_le_integral_norm hs.1
  have hvel_diff : ∀ s ∈ Icc (0 : ℝ) h,
      (Zω s i).2 - (γi s).2 = ∫ r in (0 : ℝ)..s, (forceC N (Zω r) i - E r (γi r).1) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hhT⟩
    have h1 := hsol.velocity s hsT i
    have h2 := (href i).velocity s hsT
    have hF' : IntervalIntegrable (fun r => forceC N (Z ω r) i) volume (0 : ℝ) s := by
      simpa [Zω] using hForceInt s hs
    have hE' : IntervalIntegrable (fun r => E r (γ (ω.1 i, ω.2 i) r).1) volume (0 : ℝ) s := by
      simpa [γi] using hEInt s hs
    simp only [Zω, γi] at h1 h2 ⊢
    rw [h1, h2]
    have hz : ((ω.1 i).2 + ∫ (s : ℝ) in (0 : ℝ)..s, forceC N (Z ω s) i) +
          Real.sqrt (2 * ν) • noiseAt (ω.2 i) s -
        (((ω.1 i).2 + ∫ (s : ℝ) in (0 : ℝ)..s,
            E s (γ (ω.1 i, ω.2 i) s).1) +
          Real.sqrt (2 * ν) • noiseAt (ω.2 i) s) =
        (∫ (s : ℝ) in (0 : ℝ)..s, forceC N (Z ω s) i) -
          ∫ (s : ℝ) in (0 : ℝ)..s, E s (γ (ω.1 i, ω.2 i) s).1 := by abel
    rw [hz, ← intervalIntegral.integral_sub hF' hE']
  have hv_le : ∀ s ∈ Icc (0 : ℝ) h, v s ≤ ∫ r in (0 : ℝ)..s, g r := by
    intro s hs
    dsimp [v, g]
    rw [hvel_diff s hs]
    exact intervalIntegral.norm_integral_le_integral_norm hs.1
  have hg_nonneg : ∀ r, 0 ≤ g r := fun r => norm_nonneg _
  have hgT : IntervalIntegrable g volume (0 : ℝ) T := by
    simpa [g, Zω, γi] using hg_int i
  have hgh : IntervalIntegrable g volume (0 : ℝ) h :=
    hgT.mono_set (by
      rw [uIcc_of_le hh0, uIcc_of_le hTnonneg]
      exact Icc_subset_Icc le_rfl hhT)
  have hGmono : ∀ s ∈ Icc (0 : ℝ) h, ∫ r in (0 : ℝ)..s, g r ≤ ∫ r in (0 : ℝ)..h, g r := by
    intro s hs
    refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_ hgh
    exact Filter.Eventually.of_forall (fun r => hg_nonneg r)
  have hG_nonneg : 0 ≤ ∫ r in (0 : ℝ)..h, g r :=
    intervalIntegral.integral_nonneg hh0 (fun r _ => hg_nonneg r)
  have hx_le_G : ∀ s ∈ Icc (0 : ℝ) h, x s ≤ T * (∫ r in (0 : ℝ)..h, g r) := by
    intro s hs
    have h1 := hx_le s hs
    have hvcont : ContinuousOn v (Icc (0 : ℝ) s) := by
      have : ContinuousOn v (Icc (0 : ℝ) T) :=
        hVcont.sub hWcont |>.norm
      exact this.mono (hsubIcc hs)
    have hvI : IntervalIntegrable v volume (0 : ℝ) s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1 hvcont
    have hG_const_int : IntervalIntegrable (fun _ : ℝ => ∫ q in (0 : ℝ)..h, g q) volume (0 : ℝ) s :=
      intervalIntegrable_const
    have hmono : ∫ r in (0 : ℝ)..s, v r ≤ ∫ r in (0 : ℝ)..s, (∫ q in (0 : ℝ)..h, g q) := by
      refine intervalIntegral.integral_mono_on hs.1 hvI hG_const_int ?_
      intro r hr
      exact (hv_le r ⟨hr.1, hr.2.trans hs.2⟩).trans (hGmono r ⟨hr.1, hr.2.trans hs.2⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hsT : s ≤ T := hs.2.trans hhT
    calc x s ≤ ∫ r in (0 : ℝ)..s, v r := h1
      _ ≤ s * (∫ q in (0 : ℝ)..h, g q) := hmono
      _ ≤ T * (∫ q in (0 : ℝ)..h, g q) := by
          exact mul_le_mul_of_nonneg_right hsT hG_nonneg
  have hdelta_le : ∀ s ∈ Icc (0 : ℝ) h,
      ‖(Zω s i).1 - (γi s).1‖ + ‖(Zω s i).2 - (γi s).2‖ ≤
        (1 + T) * (∫ r in (0 : ℝ)..h, g r) := by
    intro s hs
    have hx := hx_le_G s hs
    have hv := (hv_le s hs).trans (hGmono s hs)
    have hv'' : ‖(Zω s i).2 - (γi s).2‖ ≤ (∫ r in (0 : ℝ)..h, g r) := by
      simpa [v] using hv
    have hx'' : ‖(Zω s i).1 - (γi s).1‖ ≤ T * (∫ r in (0 : ℝ)..h, g r) := by
      simpa [x] using hx
    have hsum := add_le_add hx'' hv''
    have hring : T * (∫ r in (0 : ℝ)..h, g r) + (∫ r in (0 : ℝ)..h, g r) =
        (1 + T) * (∫ r in (0 : ℝ)..h, g r) := by ring
    exact hsum.trans_eq hring
  exact hdelta_le

set_option maxHeartbeats 300000 in
/-- The deterministic pathwise bound for one particle on `[0,h]`. -/
lemma trkR3_path_pointwise {N : ℕ} {T : ℝ} {ν : ℝ}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hsol : IsSol ν T ω.1 ω.2 (Z ω))
    (href : ∀ i : Fin N, IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)))
    (hg_int : ∀ i : Fin N,
      IntervalIntegrable (fun r => ‖forceC N (Z ω r) i -
        E r (γ (ω.1 i, ω.2 i) r).1‖) volume 0 T)
    (i : Fin N) {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) :
    trkR3E N Z γ ω i h ≤
      ENNReal.ofReal ((1 + T) *
        (∫ s in (0 : ℝ)..h,
          ‖forceC N (Z ω s) i - E s (γ (ω.1 i, ω.2 i) s).1‖)) := by
  have hdelta := trkR3_path_delta_le hsol href hg_int i hh0 hhT
  unfold trkR3E dev dPhase
  refine iSup₂_le ?_
  intro s hs
  have hds := hdelta s hs
  have hnonneg : 0 ≤ (1 + T) * (∫ r in (0 : ℝ)..h,
      ‖forceC N (Z ω r) i - E r (γ (ω.1 i, ω.2 i) r).1‖) := by
    have hTnn : 0 ≤ T := hh0.trans hhT
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..h,
        ‖forceC N (Z ω r) i - E r (γ (ω.1 i, ω.2 i) r).1‖ :=
      intervalIntegral.integral_nonneg hh0 (fun r _ => norm_nonneg _)
    positivity
  exact ENNReal.ofReal_le_ofReal hds

end VPFPChaos.Tracking.R3
