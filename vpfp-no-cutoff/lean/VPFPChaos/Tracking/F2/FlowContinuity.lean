module

public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.S3.FieldMeas
public import VPFPChaos.Tracking.S3.Compare

/-!
# Block F2: continuity of the two-parameter reference flow in the noise

This file generalizes the comparison and continuity lemmas of block S3 from start time
`0` to an arbitrary start time `s ∈ [0,T]`.  In particular it proves that the endpoint
`trkS2_refFlow hE hT hν p s z t` (together with the noise shift) is continuous in the
noise path `p` and the initial phase `z`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.S3
open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Grönwall comparison of two Carathéodory solutions on `[s,T]` with different fields. -/
lemma trkF2_solOn_dist_le_from
    {F₁ F₂ : ℝ → Phase → Phase} {T L D s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) (hL : 0 ≤ L) (hD0 : 0 ≤ D)
    (hlip₂ : ∀ r ∈ Icc s T, ∀ z z' : Phase,
      ‖F₂ r z - F₂ r z'‖ ≤ L * ‖z - z'‖)
    (hD : ∀ r ∈ Icc s T, ∀ z : Phase, ‖F₁ r z - F₂ r z‖ ≤ D)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F₁ s T γ₁)
    (h₂ : trkS2_IsSolOn F₂ s T γ₂) :
    ∀ u ∈ Icc s T,
      ‖γ₁ u - γ₂ u‖ ≤ (‖γ₁ s - γ₂ s‖ + D * T) * Real.exp (L * T) := by
  set d : ℝ → ℝ := fun r => ‖γ₁ r - γ₂ r‖ with hd_def
  have hd_cont : ContinuousOn d (Icc s T) :=
    (h₁.continuousOn.sub h₂.continuousOn).norm
  have hd_nn : ∀ r ∈ Icc s T, 0 ≤ d r := fun r _ => norm_nonneg _
  have hineq : ∀ t ∈ Icc s T,
      d t ≤ (‖γ₁ s - γ₂ s‖ + D * T) + L * ∫ r in s..t, d r := by
    intro t ht
    have hsub_t : uIcc s t ⊆ uIcc s T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hsT]
      exact Icc_subset_Icc le_rfl ht.2
    have hint₁ : IntervalIntegrable (fun r => F₁ r (γ₁ r)) volume s t :=
      h₁.integrable.mono_set hsub_t
    have hint₂ : IntervalIntegrable (fun r => F₂ r (γ₂ r)) volume s t :=
      h₂.integrable.mono_set hsub_t
    have hdiff_int : IntervalIntegrable
        (fun r => F₁ r (γ₁ r) - F₂ r (γ₂ r)) volume s t := hint₁.sub hint₂
    have hEq : γ₁ t - γ₂ t = (γ₁ s - γ₂ s) +
        ∫ r in s..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r)) := by
      rw [h₁.eq ht, h₂.eq ht]
      rw [intervalIntegral.integral_sub hint₁ hint₂]
      abel
    have hsubI : Icc s t ⊆ Icc s T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
    have hd_int_t : IntervalIntegrable (fun r => d r) volume s t :=
      (hd_cont.mono hsubI).intervalIntegrable_of_Icc ht.1
    have hbound_int : IntervalIntegrable (fun r => D + L * d r) volume s t :=
      intervalIntegrable_const.add (hd_int_t.const_mul L)
    have hpoint : ∀ r ∈ Icc s t,
        ‖F₁ r (γ₁ r) - F₂ r (γ₂ r)‖ ≤ D + L * d r := by
      intro r hr
      have hrT : r ∈ Icc s T := hsubI hr
      calc ‖F₁ r (γ₁ r) - F₂ r (γ₂ r)‖
          = ‖(F₁ r (γ₁ r) - F₂ r (γ₁ r)) + (F₂ r (γ₁ r) - F₂ r (γ₂ r))‖ := by
              abel_nf
        _ ≤ ‖F₁ r (γ₁ r) - F₂ r (γ₁ r)‖ + ‖F₂ r (γ₁ r) - F₂ r (γ₂ r)‖ :=
              norm_add_le _ _
        _ ≤ D + L * ‖γ₁ r - γ₂ r‖ := by
              refine add_le_add (hD r hrT (γ₁ r)) ?_
              exact hlip₂ r hrT (γ₁ r) (γ₂ r)
    have hnorm_int : ‖∫ r in s..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r))‖ ≤
        ∫ r in s..t, (D + L * d r) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1 hdiff_int.norm hbound_int hpoint
    have hint_le : ∫ r in s..t, (D + L * d r) =
        D * (t - s) + L * ∫ r in s..t, d r := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hd_int_t.const_mul L)]
      rw [intervalIntegral.integral_const_mul]
      have hconst : ∫ r in s..t, D = D * (t - s) := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [hconst]
    have h := norm_add_le (γ₁ s - γ₂ s)
      (∫ r in s..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r)))
    rw [← hEq] at h
    have h2 : d t ≤ ‖γ₁ s - γ₂ s‖ + ∫ r in s..t, (D + L * d r) :=
      h.trans (add_le_add (le_refl _) hnorm_int)
    rw [hint_le] at h2
    have hDle : D * (t - s) ≤ D * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2, hs0]) hD0
    linarith
  have hT0 : 0 ≤ T := le_trans hs0 hsT
  have hc_nn : 0 ≤ ‖γ₁ s - γ₂ s‖ + D * T :=
    add_nonneg (norm_nonneg _) (mul_nonneg hD0 hT0)
  have hu_gron : ∀ t ∈ Icc s T,
      d t ≤ (‖γ₁ s - γ₂ s‖ + D * T) * Real.exp (L * (t - s)) :=
    trkS2_gronwall_integral (a := s) (b := T) (c := ‖γ₁ s - γ₂ s‖ + D * T)
      (L := L) (u := d) hsT hd_cont hd_nn hc_nn hL hineq
  intro u hu
  have hexp : Real.exp (L * (u - s)) ≤ Real.exp (L * T) := by
    apply Real.exp_le_exp.mpr
    have hle : u - s ≤ T := by linarith [hu.2, hs0]
    nlinarith [hL, hle]
  calc d u ≤ (‖γ₁ s - γ₂ s‖ + D * T) * Real.exp (L * (u - s)) := hu_gron u hu
    _ ≤ (‖γ₁ s - γ₂ s‖ + D * T) * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left hexp hc_nn

/-- Noise increments of two paths differing by `δ` on `[0,T]` differ by at most `2δ`
in the transformed velocity slot, from any start time `s ∈ [0,T]`. -/
lemma trkF2_refField_noise_diff_from {T ν δ : ℝ} {E : ℝ → Pos → Pos}
    {p p' : C(ℝ≥0, Pos)} (hT : 0 ≤ T)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hδ0 : 0 ≤ δ)
    (hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤ δ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T)
    (r : ℝ) (hr : r ∈ Icc s T) (z : Phase) :
    ‖trkS2_refField T ν E p s r z - trkS2_refField T ν E p' s r z‖ ≤
      2 * Real.sqrt 2 * δ := by
  have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hs.1.trans hr.1, hr.2⟩
  have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hr0
  have hval : trkS2_refField T ν E p s r z - trkS2_refField T ν E p' s r z =
      (trkS2_noise ν p s r - trkS2_noise ν p' s r, 0) := by
    apply Prod.ext
    · simp [trkS2_refField, hcl]
    · simp [trkS2_refField, hcl]
  rw [hval, Prod.norm_def]
  have h0 : ‖(0 : Pos)‖ = 0 := norm_zero
  have hD0 : 0 ≤ 2 * Real.sqrt 2 * δ := by
    have hsq := Real.sqrt_nonneg 2
    nlinarith
  rw [h0]
  refine max_le ?_ hD0
  have hsqrt_le : Real.sqrt (2 * ν) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
  have hinner : ‖(noiseAt p r - noiseAt p s) - (noiseAt p' r - noiseAt p' s)‖ ≤ 2 * δ := by
    calc ‖(noiseAt p r - noiseAt p s) - (noiseAt p' r - noiseAt p' s)‖
        = ‖(noiseAt p r - noiseAt p' r) - (noiseAt p s - noiseAt p' s)‖ := by
            congr 1; abel
      _ ≤ ‖noiseAt p r - noiseAt p' r‖ + ‖noiseAt p s - noiseAt p' s‖ := norm_sub_le _ _
      _ ≤ δ + δ := by
          refine add_le_add (hpd r hr0) ?_
          exact hpd s hs
      _ = 2 * δ := by ring
  have hnoise : ‖trkS2_noise ν p s r - trkS2_noise ν p' s r‖ ≤ 2 * Real.sqrt 2 * δ := by
    unfold trkS2_noise
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsqrt_nn]
    calc Real.sqrt (2 * ν) * ‖(noiseAt p r - noiseAt p s) - (noiseAt p' r - noiseAt p' s)‖
        ≤ Real.sqrt (2 * ν) * (2 * δ) :=
          mul_le_mul_of_nonneg_left hinner hsqrt_nn
      _ = 2 * (Real.sqrt (2 * ν) * δ) := by ring
      _ ≤ 2 * (Real.sqrt 2 * δ) := by
          have hδ0' : 0 ≤ 2 * δ := by linarith
          have := mul_le_mul_of_nonneg_right hsqrt_le hδ0
          nlinarith
      _ = 2 * Real.sqrt 2 * δ := by ring
  exact hnoise

/-- Stability of the start-`s` reference flow in the initial phase and the noise. -/
lemma trkF2_refFlow_dist_from {T C₀ ν δ : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hδ0 : 0 ≤ δ) {p p' : C(ℝ≥0, Pos)}
    (hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤ δ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z z' : Phase) {u : ℝ} (hu : u ∈ Icc s T) :
    ‖trkS2_refFlow hE hT hν0 p s z u - trkS2_refFlow hE hT hν0 p' s z' u‖ ≤
      (‖z - z'‖ + (2 * Real.sqrt 2 * δ) * T) * Real.exp ((max 1 C₀) * T) := by
  have hsol := (trkS2_refFlow_spec hE hT hν0 p hs z).1
  have hsol' := (trkS2_refFlow_spec hE hT hν0 p' hs z').1
  have hinit := (trkS2_refFlow_spec hE hT hν0 p hs z).2.1
  have hinit' := (trkS2_refFlow_spec hE hT hν0 p' hs z').2.1
  have hL : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  have hD0 : 0 ≤ 2 * Real.sqrt 2 * δ := by
    have := Real.sqrt_nonneg 2
    positivity
  have hD : ∀ r ∈ Icc s T, ∀ w : Phase,
      ‖trkS2_refField T ν E p s r w - trkS2_refField T ν E p' s r w‖ ≤
        2 * Real.sqrt 2 * δ :=
    fun r hr w => trkF2_refField_noise_diff_from hT hν0 hν1 hδ0 hpd hs r hr w
  have hlip : ∀ r ∈ Icc s T, ∀ w w' : Phase,
      ‖trkS2_refField T ν E p' s r w - trkS2_refField T ν E p' s r w'‖ ≤
        max 1 C₀ * ‖w - w'‖ :=
    fun r _ w w' => trkS3_refField_lip hT hE.lip r w w'
  have := trkF2_solOn_dist_le_from (F₁ := trkS2_refField T ν E p s)
    (F₂ := trkS2_refField T ν E p' s) hs.1 hs.2 hL hD0 hlip hD hsol hsol'
  simpa [hinit, hinit'] using this u hu

/-- The start-`s` reference endpoint is continuous in the noise and initial phase. -/
lemma trkF2_refFlow_continuous_eval_from {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ Icc s T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkS2_refFlow hE hT hν0 q.1 s q.2 t) := by
  classical
  let K := trkS3_compactIcc T
  rw [continuous_iff_continuousAt]
  intro q
  rcases q with ⟨p, z⟩
  let δ : C(ℝ≥0, Pos) × Phase → ℝ := fun q' =>
    dist (q'.1.restrict K) (p.restrict K)
  let f : C(ℝ≥0, Pos) × Phase → Phase := fun q' =>
    trkS2_refFlow hE hT hν0 q'.1 s q'.2 t
  let g : C(ℝ≥0, Pos) × Phase → ℝ := fun q' =>
    (dist q'.2 z + (2 * Real.sqrt 2 * δ q') * T) * Real.exp ((max 1 C₀) * T)
  have hbound : ∀ q', ‖f q' - f (p, z)‖ ≤ g q' := by
    intro q'
    have hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt q'.1 r - noiseAt p r‖ ≤ δ q' := by
      intro r hr
      simpa [δ, K] using (trkS3_noiseAt_dist_le hT q'.1 p r hr)
    have hd0 : 0 ≤ δ q' := dist_nonneg
    have := trkF2_refFlow_dist_from hE hT hν0 hν1 hd0 hpd hs q'.2 z ht
    simpa [f, g, δ, K, dist_eq_norm, norm_sub_rev] using this
  have hδ_cont : Continuous δ := by
    unfold δ
    exact ((ContinuousMap.continuous_restrict K).comp continuous_fst).dist continuous_const
  have hg_cont : Continuous g := by
    dsimp [g]
    have h1 : Continuous fun q' : C(ℝ≥0, Pos) × Phase => dist q'.2 z :=
      continuous_snd.dist continuous_const
    have h2 : Continuous fun q' : C(ℝ≥0, Pos) × Phase =>
        (2 * Real.sqrt 2 * δ q') * T :=
      (continuous_const.mul hδ_cont).mul continuous_const
    exact (h1.add h2).mul continuous_const
  have hg_zero : g (p, z) = 0 := by
    simp [g, δ]
  have hg : Tendsto g (𝓝 (p, z)) (𝓝 0) := by
    rw [← hg_zero]
    exact hg_cont.continuousAt.tendsto
  have hnorm : Tendsto (fun q' => ‖f q' - f (p, z)‖) (𝓝 (p, z)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun q' => norm_nonneg (f q' - f (p, z))) hbound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- The start-`s` reference path in phase space, with the noise shift added, is continuous
in the noise and initial phase at any terminal time `t ∈ [s,T]`. -/
lemma trkF2_refFlowPath_continuous_eval_from {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ Icc s T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      ((trkS2_refFlow hE hT hν0 q.1 s q.2 t).1,
        (trkS2_refFlow hE hT hν0 q.1 s q.2 t).2 + trkS2_noise ν q.1 s t)) := by
  have hy := trkF2_refFlow_continuous_eval_from hE hT hν0 hν1 hs ht
  have hy1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      (trkS2_refFlow hE hT hν0 q.1 s q.2 t).1) := continuous_fst.comp hy
  have hy2 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      (trkS2_refFlow hE hT hν0 q.1 s q.2 t).2) := continuous_snd.comp hy
  have hnoise : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkS2_noise ν q.1 s t) := by
    unfold trkS2_noise noiseAt
    have h1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase => q.1 t.toNNReal) :=
      (continuous_eval_const t.toNNReal).comp continuous_fst
    have h2 : Continuous (fun q : C(ℝ≥0, Pos) × Phase => q.1 s.toNNReal) :=
      (continuous_eval_const s.toNNReal).comp continuous_fst
    exact (continuous_const : Continuous fun _ : C(ℝ≥0, Pos) × Phase => Real.sqrt (2 * ν)).smul
      (h1.sub h2)
  exact hy1.prodMk (hy2.add hnoise)

end VPFPChaos.Tracking.F2
