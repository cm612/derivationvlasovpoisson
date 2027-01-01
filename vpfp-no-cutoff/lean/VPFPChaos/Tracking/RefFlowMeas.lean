module

public import VPFPChaos.Tracking.RefData
public import VPFPChaos.Tracking.S3.Compare
public import VPFPChaos.Tracking.S2.RefFlow

/-!
# P3 support: noise continuity of the S2 reference flow at an arbitrary starting time

Block S3 proves that the chosen S2 reference flow is continuous in `(noise, initial
phase)` when started at time `0`.  For the backward test `P_{s,t} J_a` with `s ∈ [0,t]`
we need the same statement when started at an arbitrary `s ∈ [0,T]`.  This file copies
the three comparison lemmas of `S3/Compare.lean` with a general starting time `s`.

Main declarations: `trkP3_refField_noise_diff_s`, `trkP3_refFlow_dist_s`,
`trkP3_refFlow_continuous_eval_s`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2

/-- Noise increments of two noise paths differing by `δ` differ by at most `2δ` in the
transformed velocity slot, for an arbitrary starting time `s`. -/
lemma trkP3_refField_noise_diff_s {T ν δ : ℝ} {E : ℝ → Pos → Pos}
    {p p' : C(ℝ≥0, Pos)} {s : ℝ} (hT : 0 ≤ T)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hδ0 : 0 ≤ δ) (hs : s ∈ Icc (0 : ℝ) T)
    (hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤ δ)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (z : Phase) :
    ‖trkS2_refField T ν E p s r z - trkS2_refField T ν E p' s r z‖ ≤
      2 * Real.sqrt 2 * δ := by
  have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hr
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
      _ ≤ δ + δ := add_le_add (hpd r hr) (hpd s hs)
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

/-- Grönwall comparison of two Carathéodory solutions on `[a,T]`, a generalisation of
`trkS3_solOn_dist_le` with an arbitrary left endpoint `a ∈ [0,T]`. -/
lemma trkP3_solOn_dist_le_s
    {F₁ F₂ : ℝ → Phase → Phase} {T L D a : ℝ} (hT : 0 ≤ T) (ha : a ∈ Icc (0 : ℝ) T)
    (hL : 0 ≤ L) (hD0 : 0 ≤ D)
    (hlip₂ : ∀ r ∈ Icc a T, ∀ z z' : Phase, ‖F₂ r z - F₂ r z'‖ ≤ L * ‖z - z'‖)
    (hD : ∀ r ∈ Icc a T, ∀ z : Phase, ‖F₁ r z - F₂ r z‖ ≤ D)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F₁ a T γ₁) (h₂ : trkS2_IsSolOn F₂ a T γ₂)
    {z₁ z₂ : Phase} (hinit₁ : γ₁ a = z₁) (hinit₂ : γ₂ a = z₂) :
    ∀ u ∈ Icc a T,
      ‖γ₁ u - γ₂ u‖ ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * T) := by
  set d : ℝ → ℝ := fun r => ‖γ₁ r - γ₂ r‖ with hd_def
  have hT' : a ≤ T := ha.2
  have hd_cont : ContinuousOn d (Icc a T) :=
    (h₁.continuousOn.sub h₂.continuousOn).norm
  have hd_nn : ∀ r ∈ Icc a T, 0 ≤ d r := fun r _ => norm_nonneg _
  have hineq : ∀ t ∈ Icc a T,
      d t ≤ (‖z₁ - z₂‖ + D * T) + L * ∫ r in a..t, d r := by
    intro t ht
    have hsub_t : uIcc a t ⊆ uIcc a T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT']
      exact Icc_subset_Icc le_rfl ht.2
    have hint₁ : IntervalIntegrable (fun r => F₁ r (γ₁ r)) volume a t :=
      h₁.integrable.mono_set hsub_t
    have hint₂ : IntervalIntegrable (fun r => F₂ r (γ₂ r)) volume a t :=
      h₂.integrable.mono_set hsub_t
    have hdiff_int : IntervalIntegrable
        (fun r => F₁ r (γ₁ r) - F₂ r (γ₂ r)) volume a t := hint₁.sub hint₂
    have hEq : γ₁ t - γ₂ t = (z₁ - z₂) +
        ∫ r in a..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r)) := by
      rw [h₁.eq ht, h₂.eq ht, hinit₁, hinit₂]
      rw [intervalIntegral.integral_sub hint₁ hint₂]
      abel
    have hsubI : Icc a t ⊆ Icc a T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
    have hd_int_t : IntervalIntegrable (fun r => d r) volume a t :=
      (hd_cont.mono hsubI).intervalIntegrable_of_Icc ht.1
    have hbound_int : IntervalIntegrable (fun r => D + L * d r) volume a t :=
      intervalIntegrable_const.add (hd_int_t.const_mul L)
    have hpoint : ∀ r ∈ Icc a t,
        ‖F₁ r (γ₁ r) - F₂ r (γ₂ r)‖ ≤ D + L * d r := by
      intro r hr
      have hrT : r ∈ Icc a T := hsubI hr
      calc ‖F₁ r (γ₁ r) - F₂ r (γ₂ r)‖
          = ‖(F₁ r (γ₁ r) - F₂ r (γ₁ r)) + (F₂ r (γ₁ r) - F₂ r (γ₂ r))‖ := by abel_nf
        _ ≤ ‖F₁ r (γ₁ r) - F₂ r (γ₁ r)‖ + ‖F₂ r (γ₁ r) - F₂ r (γ₂ r)‖ := norm_add_le _ _
        _ ≤ D + L * ‖γ₁ r - γ₂ r‖ := by
            refine add_le_add (hD r hrT (γ₁ r)) ?_
            exact hlip₂ r hrT (γ₁ r) (γ₂ r)
    have hnorm_int : ‖∫ r in a..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r))‖ ≤
        ∫ r in a..t, (D + L * d r) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1 hdiff_int.norm hbound_int hpoint
    have hint_le : ∫ r in a..t, (D + L * d r) =
        D * (t - a) + L * ∫ r in a..t, d r := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hd_int_t.const_mul L)]
      rw [intervalIntegral.integral_const_mul]
      have hconst : ∫ r in a..t, D = D * (t - a) := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [hconst]
    have h := norm_add_le (z₁ - z₂)
      (∫ r in a..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r)))
    rw [← hEq] at h
    have h2 : d t ≤ ‖z₁ - z₂‖ + ∫ r in a..t, (D + L * d r) :=
      h.trans (add_le_add (le_refl _) hnorm_int)
    rw [hint_le] at h2
    have hDt : D * (t - a) ≤ D * T := by
      have hta : t - a ≤ T := by linarith [ht.2, ha.1]
      exact mul_le_mul_of_nonneg_left hta hD0
    linarith
  have hc_nn : 0 ≤ ‖z₁ - z₂‖ + D * T :=
    add_nonneg (norm_nonneg _) (mul_nonneg hD0 hT)
  have hu_gron : ∀ t ∈ Icc a T,
      d t ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * (t - a)) :=
    trkS2_gronwall_integral (a := a) (b := T) (c := ‖z₁ - z₂‖ + D * T)
      (L := L) (u := d) hT' hd_cont hd_nn hc_nn hL hineq
  intro u hu
  have hexp : Real.exp (L * (u - a)) ≤ Real.exp (L * T) := by
    apply Real.exp_le_exp.mpr
    have hua : u - a ≤ T := by linarith [hu.2, ha.1]
    exact mul_le_mul_of_nonneg_left hua hL
  calc d u ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * (u - a)) := hu_gron u hu
    _ ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left hexp hc_nn

/-- `trkS2_refFlow` started at an arbitrary `s ∈ [0,T]` is Lipschitz in the initial
phase and bounded in the noise difference. -/
lemma trkP3_refFlow_dist_s {T C₀ ν δ : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hδ0 : 0 ≤ δ) {p p' : C(ℝ≥0, Pos)}
    (hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤ δ)
    (z z' : Phase) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc s T) :
    ‖trkS2_refFlow hE hT hν0 p s z u - trkS2_refFlow hE hT hν0 p' s z' u‖ ≤
      (‖z - z'‖ + (2 * Real.sqrt 2 * δ) * T) * Real.exp ((max 1 C₀) * T) := by
  have hsol := (trkS2_refFlow_spec hE hT hν0 p (s := s) hs z).1
  have hsol' := (trkS2_refFlow_spec hE hT hν0 p' (s := s) hs z').1
  have hinit := (trkS2_refFlow_spec hE hT hν0 p (s := s) hs z).2.1
  have hinit' := (trkS2_refFlow_spec hE hT hν0 p' (s := s) hs z').2.1
  have hL : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  have hD0 : 0 ≤ 2 * Real.sqrt 2 * δ := by
    have := Real.sqrt_nonneg 2; positivity
  have hD : ∀ r ∈ Icc s T, ∀ w : Phase,
      ‖trkS2_refField T ν E p s r w - trkS2_refField T ν E p' s r w‖ ≤
        2 * Real.sqrt 2 * δ :=
    fun r hr w => trkP3_refField_noise_diff_s hT hν0 hν1 hδ0 hs hpd r
      ⟨le_trans hs.1 hr.1, hr.2⟩ w
  have hlip : ∀ r ∈ Icc s T, ∀ w w' : Phase,
      ‖trkS2_refField T ν E p' s r w - trkS2_refField T ν E p' s r w'‖ ≤
        max 1 C₀ * ‖w - w'‖ :=
    fun r _ w w' => trkS3_refField_lip hT hE.lip r w w'
  have h := trkP3_solOn_dist_le_s (F₁ := trkS2_refField T ν E p s)
    (F₂ := trkS2_refField T ν E p' s) hT hs hL hD0 hlip hD hsol hsol' hinit hinit' u hu
  simpa [hinit, hinit'] using h

/-- The chosen S2 reference flow started at an arbitrary `s ∈ [0,T]` is continuous in
`(noise, initial phase)` at any fixed time `t ∈ [s,T]`. -/
lemma trkP3_refFlow_continuous_eval_s {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T) :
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
    have h := trkP3_refFlow_dist_s hE hT hν0 hν1 hd0 hpd q'.2 z hs ht
    simpa [f, g, δ, K, dist_eq_norm, norm_sub_rev] using h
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

/-- Irreducible wrapper around the chosen S2 reference flow started at time `s`, used to
keep the large `Classical.choose` term out of definitional unfolding. -/
@[irreducible] noncomputable def trkP3_rf {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (w : C(ℝ≥0, Pos)) (s : ℝ) (z : Phase) : ℝ → Phase :=
  trkS2_refFlow hField hT hν0 w s z

lemma trkP3_rf_eq {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (w : C(ℝ≥0, Pos)) (s : ℝ) (z : Phase) (r : ℝ) :
    trkP3_rf hField hT hν0 w s z r = trkS2_refFlow hField hT hν0 w s z r := by
  simp only [trkP3_rf]

/-- Continuity in `(noise, initial phase)` of the irreducible wrapper, at fixed `s,t`. -/
lemma trkP3_rf_continuous_eval_s {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkP3_rf hField hT hν0 q.1 s q.2 t) := by
  simpa only [trkP3_rf] using trkP3_refFlow_continuous_eval_s hField hT hν0 hν1 hs ht

end VPFPChaos.Tracking.P3
