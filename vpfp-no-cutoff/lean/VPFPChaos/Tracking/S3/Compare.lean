module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.S2.All
public import VPFPChaos.Tracking.S1.PosExistence
public import VPFPChaos.Infra.Wiener.MaxBound

/-!
# Comparison and measurability of reference solutions (block S3)

This file collects the stability facts for reference processes used in block S3:

* Grönwall comparison of two Carathéodory solutions with different fields;
* continuity of the chosen S2 reference flow `trkS2_refFlow` in the initial phase and
  noise path;
* existence of the reference process for a smooth field at almost every sample;
* comparison of two `IsRef` solutions for fields differing by `D`.

Main declarations: `trkS3_solOn_dist_le`, `trkS3_refFlow_continuous_eval`,
`trkS3_refPath_isRef`, `trkS3_isRef_dist_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open scoped NNReal ENNReal

/-- Grönwall comparison of two Carathéodory solutions on `[0,T]` with different fields,
provided the second field is `L`-Lipschitz and the fields differ by at most `D`. -/
lemma trkS3_solOn_dist_le
    {F₁ F₂ : ℝ → Phase → Phase} {T L D : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hD0 : 0 ≤ D)
    (hlip₂ : ∀ r ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ‖F₂ r z - F₂ r z'‖ ≤ L * ‖z - z'‖)
    (hD : ∀ r ∈ Icc (0 : ℝ) T, ∀ z : Phase, ‖F₁ r z - F₂ r z‖ ≤ D)
    {γ₁ γ₂ : ℝ → Phase} (h₁ : trkS2_IsSolOn F₁ 0 T γ₁) (h₂ : trkS2_IsSolOn F₂ 0 T γ₂)
    {z₁ z₂ : Phase} (hinit₁ : γ₁ 0 = z₁) (hinit₂ : γ₂ 0 = z₂) :
    ∀ u ∈ Icc (0 : ℝ) T,
      ‖γ₁ u - γ₂ u‖ ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * T) := by
  set d : ℝ → ℝ := fun r => ‖γ₁ r - γ₂ r‖ with hd_def
  have hd_cont : ContinuousOn d (Icc (0 : ℝ) T) :=
    (h₁.continuousOn.sub h₂.continuousOn).norm
  have hd_nn : ∀ r ∈ Icc (0 : ℝ) T, 0 ≤ d r := fun r _ => norm_nonneg _
  have hineq : ∀ t ∈ Icc (0 : ℝ) T,
      d t ≤ (‖z₁ - z₂‖ + D * T) + L * ∫ r in (0 : ℝ)..t, d r := by
    intro t ht
    have hsub_t : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    have hint₁ : IntervalIntegrable (fun r => F₁ r (γ₁ r)) volume 0 t :=
      h₁.integrable.mono_set hsub_t
    have hint₂ : IntervalIntegrable (fun r => F₂ r (γ₂ r)) volume 0 t :=
      h₂.integrable.mono_set hsub_t
    have hdiff_int : IntervalIntegrable
        (fun r => F₁ r (γ₁ r) - F₂ r (γ₂ r)) volume 0 t := hint₁.sub hint₂
    have hEq : γ₁ t - γ₂ t = (z₁ - z₂) +
        ∫ r in (0 : ℝ)..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r)) := by
      rw [h₁.eq ht, h₂.eq ht, hinit₁, hinit₂]
      rw [intervalIntegral.integral_sub hint₁ hint₂]
      abel
    have hsubI : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
    have hd_int_t : IntervalIntegrable (fun r => d r) volume 0 t :=
      (hd_cont.mono hsubI).intervalIntegrable_of_Icc ht.1
    have hbound_int : IntervalIntegrable (fun r => D + L * d r) volume 0 t :=
      intervalIntegrable_const.add (hd_int_t.const_mul L)
    have hpoint : ∀ r ∈ Icc (0 : ℝ) t,
        ‖F₁ r (γ₁ r) - F₂ r (γ₂ r)‖ ≤ D + L * d r := by
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T := hsubI hr
      calc ‖F₁ r (γ₁ r) - F₂ r (γ₂ r)‖
          = ‖(F₁ r (γ₁ r) - F₂ r (γ₁ r)) + (F₂ r (γ₁ r) - F₂ r (γ₂ r))‖ := by abel_nf
        _ ≤ ‖F₁ r (γ₁ r) - F₂ r (γ₁ r)‖ + ‖F₂ r (γ₁ r) - F₂ r (γ₂ r)‖ := norm_add_le _ _
        _ ≤ D + L * ‖γ₁ r - γ₂ r‖ := by
            refine add_le_add (hD r hrT (γ₁ r)) ?_
            exact hlip₂ r hrT (γ₁ r) (γ₂ r)
    have hnorm_int : ‖∫ r in (0 : ℝ)..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r))‖ ≤
        ∫ r in (0 : ℝ)..t, (D + L * d r) := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      refine intervalIntegral.integral_mono_on ht.1 hdiff_int.norm hbound_int hpoint
    have hint_le : ∫ r in (0 : ℝ)..t, (D + L * d r) =
        D * t + L * ∫ r in (0 : ℝ)..t, d r := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hd_int_t.const_mul L)]
      rw [intervalIntegral.integral_const_mul]
      have hconst : ∫ r in (0 : ℝ)..t, D = D * t := by
        simp [intervalIntegral.integral_const, mul_comm]
      rw [hconst]
    have h := norm_add_le (z₁ - z₂)
      (∫ r in (0 : ℝ)..t, (F₁ r (γ₁ r) - F₂ r (γ₂ r)))
    rw [← hEq] at h
    have h2 : d t ≤ ‖z₁ - z₂‖ + ∫ r in (0 : ℝ)..t, (D + L * d r) :=
      h.trans (add_le_add (le_refl _) hnorm_int)
    rw [hint_le] at h2
    have hDt : D * t ≤ D * T := mul_le_mul_of_nonneg_left ht.2 hD0
    linarith
  have hc_nn : 0 ≤ ‖z₁ - z₂‖ + D * T :=
    add_nonneg (norm_nonneg _) (mul_nonneg hD0 hT)
  have hu_gron : ∀ t ∈ Icc (0 : ℝ) T,
      d t ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * (t - 0)) :=
    trkS2_gronwall_integral (a := (0 : ℝ)) (b := T) (c := ‖z₁ - z₂‖ + D * T)
      (L := L) (u := d) hT hd_cont hd_nn hc_nn hL hineq
  intro u hu
  have hexp : Real.exp (L * (u - 0)) ≤ Real.exp (L * T) := by
    apply Real.exp_le_exp.mpr
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left hu.2 hL
  calc d u ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * (u - 0)) := hu_gron u hu
    _ ≤ (‖z₁ - z₂‖ + D * T) * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left hexp hc_nn

/-- The transformed reference field is Lipschitz in phase with constant `max 1 C₀`. -/
lemma trkS3_refField_lip {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} {p : C(ℝ≥0, Pos)} {s : ℝ}
    (hT : 0 ≤ T)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    (r : ℝ) (z z' : Phase) :
    ‖trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z'‖ ≤
      max 1 C₀ * ‖z - z'‖ := by
  have hCmax : C₀ ≤ max 1 C₀ := le_max_right _ _
  have hCm_nn : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  have hfst : (trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z').1 =
      z.2 - z'.2 := by
    simp only [trkS2_refField, Prod.fst_sub]
    abel
  have hsnd : (trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z').2 =
      E (trkS2_clamp 0 T r) z.1 - E (trkS2_clamp 0 T r) z'.1 := by
    simp only [trkS2_refField, Prod.snd_sub]
  rw [Prod.norm_def, hfst, hsnd]
  refine max_le ?_ ?_
  · have hn2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by simpa using norm_snd_le (z - z')
    have hn0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
    calc ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := hn2
      _ = 1 * ‖z - z'‖ := (one_mul _).symm
      _ ≤ max 1 C₀ * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hn0
  · have hrT : trkS2_clamp 0 T r ∈ Icc (0 : ℝ) T := trkS2_clamp_mem hT r
    have hlip := hE_lip _ hrT z.1 z'.1
    have hn1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by simpa using norm_fst_le (z - z')
    have hn0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
    calc ‖E (trkS2_clamp 0 T r) z.1 - E (trkS2_clamp 0 T r) z'.1‖
        ≤ C₀ * ‖z.1 - z'.1‖ := hlip
      _ ≤ max 1 C₀ * ‖z.1 - z'.1‖ :=
          mul_le_mul_of_nonneg_right hCmax (norm_nonneg _)
      _ ≤ max 1 C₀ * ‖z - z'‖ := mul_le_mul_of_nonneg_left hn1 hCm_nn


/-- The noise increments of two noise paths differing by `δ` differ by at most `2δ`
(in the transformed velocity slot). -/
lemma trkS3_refField_noise_diff {T ν δ : ℝ} {E : ℝ → Pos → Pos}
    {p p' : C(ℝ≥0, Pos)} (hT : 0 ≤ T)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hδ0 : 0 ≤ δ)
    (hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤ δ)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (z : Phase) :
    ‖trkS2_refField T ν E p 0 r z - trkS2_refField T ν E p' 0 r z‖ ≤
      2 * Real.sqrt 2 * δ := by
  have hcl : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hr
  have hval : trkS2_refField T ν E p 0 r z - trkS2_refField T ν E p' 0 r z =
      (trkS2_noise ν p 0 r - trkS2_noise ν p' 0 r, 0) := by
    apply Prod.ext
    · simp [trkS2_refField, hcl]
    · simp [trkS2_refField, hcl]
  rw [hval, Prod.norm_def]
  have h0 : ‖(0 : Pos)‖ = 0 := norm_zero
  have hD0 : 0 ≤ 2 * Real.sqrt 2 * δ := by
    have hs := Real.sqrt_nonneg 2
    nlinarith
  rw [h0]
  refine max_le ?_ hD0
  have hsqrt_le : Real.sqrt (2 * ν) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
  have hinner : ‖(noiseAt p r - noiseAt p 0) - (noiseAt p' r - noiseAt p' 0)‖ ≤ 2 * δ := by
    calc ‖(noiseAt p r - noiseAt p 0) - (noiseAt p' r - noiseAt p' 0)‖
        = ‖(noiseAt p r - noiseAt p' r) - (noiseAt p 0 - noiseAt p' 0)‖ := by
            congr 1; abel
      _ ≤ ‖noiseAt p r - noiseAt p' r‖ + ‖noiseAt p 0 - noiseAt p' 0‖ := norm_sub_le _ _
      _ ≤ δ + δ := by
          refine add_le_add (hpd r hr) ?_
          exact hpd 0 ⟨le_refl 0, hT⟩
      _ = 2 * δ := by ring
  have hnoise : ‖trkS2_noise ν p 0 r - trkS2_noise ν p' 0 r‖ ≤ 2 * Real.sqrt 2 * δ := by
    unfold trkS2_noise
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hsqrt_nn]
    calc Real.sqrt (2 * ν) * ‖(noiseAt p r - noiseAt p 0) - (noiseAt p' r - noiseAt p' 0)‖
        ≤ Real.sqrt (2 * ν) * (2 * δ) :=
          mul_le_mul_of_nonneg_left hinner hsqrt_nn
      _ = 2 * (Real.sqrt (2 * ν) * δ) := by ring
      _ ≤ 2 * (Real.sqrt 2 * δ) := by
          have hδ0' : 0 ≤ 2 * δ := by linarith
          have := mul_le_mul_of_nonneg_right hsqrt_le hδ0
          nlinarith
      _ = 2 * Real.sqrt 2 * δ := by ring
  exact hnoise

/-- `trkS2_refFlow` is `L`-Lipschitz in the initial phase and bounded in the noise
difference. -/
lemma trkS3_refFlow_dist {T C₀ ν δ : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hδ0 : 0 ≤ δ) {p p' : C(ℝ≥0, Pos)}
    (hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤ δ)
    (z z' : Phase) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    ‖trkS2_refFlow hE hT hν0 p 0 z u - trkS2_refFlow hE hT hν0 p' 0 z' u‖ ≤
      (‖z - z'‖ + (2 * Real.sqrt 2 * δ) * T) * Real.exp ((max 1 C₀) * T) := by
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT⟩
  have hsol := (trkS2_refFlow_spec hE hT hν0 p (s := 0) hmem0 z).1
  have hsol' := (trkS2_refFlow_spec hE hT hν0 p' (s := 0) hmem0 z').1
  have hinit := (trkS2_refFlow_spec hE hT hν0 p (s := 0) hmem0 z).2.1
  have hinit' := (trkS2_refFlow_spec hE hT hν0 p' (s := 0) hmem0 z').2.1
  have hL : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  have hD0 : 0 ≤ 2 * Real.sqrt 2 * δ := by
    have := Real.sqrt_nonneg 2; positivity
  have hD : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      ‖trkS2_refField T ν E p 0 r w - trkS2_refField T ν E p' 0 r w‖ ≤
        2 * Real.sqrt 2 * δ :=
    fun r hr w => trkS3_refField_noise_diff hT hν0 hν1 hδ0 hpd r hr w
  have hlip : ∀ r ∈ Icc (0 : ℝ) T, ∀ w w' : Phase,
      ‖trkS2_refField T ν E p' 0 r w - trkS2_refField T ν E p' 0 r w'‖ ≤
        max 1 C₀ * ‖w - w'‖ :=
    fun r _ w w' => trkS3_refField_lip hT hE.lip r w w'
  have := trkS3_solOn_dist_le (F₁ := trkS2_refField T ν E p 0)
    (F₂ := trkS2_refField T ν E p' 0) hT hL hD0 hlip hD hsol hsol' hinit hinit' u hu
  -- rewrite `trkS2_refFlow ... 0 z 0 = z`
  simpa [hinit, hinit'] using this

/-- A compact interval inside `ℝ≥0` adapted to a real time horizon `T`. -/
noncomputable def trkS3_compactIcc (T : ℝ) : Set ℝ≥0 :=
  Set.Icc (0 : ℝ≥0) (Real.toNNReal (max T 0))

/-- The compact interval `trkS3_compactIcc T` is compact. -/
instance trkS3_compactIcc_compactSpace (T : ℝ) : CompactSpace (trkS3_compactIcc T) := by
  unfold trkS3_compactIcc
  infer_instance

/-- Restriction-distance bound for `noiseAt` on `[0,T]`. -/
lemma trkS3_noiseAt_dist_le {T : ℝ} (hT : 0 ≤ T) (p p' : C(ℝ≥0, Pos)) :
    ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r - noiseAt p' r‖ ≤
      dist (p.restrict (trkS3_compactIcc T)) (p'.restrict (trkS3_compactIcc T)) := by
  intro r hr
  have hrnn : r.toNNReal ≤ Real.toNNReal (max T 0) :=
    Real.toNNReal_le_toNNReal (le_trans hr.2 (le_max_left T 0))
  let s : trkS3_compactIcc T := ⟨r.toNNReal, by
    rw [trkS3_compactIcc, Set.mem_Icc]
    exact ⟨zero_le, hrnn⟩⟩
  have hdist := ContinuousMap.dist_apply_le_dist
    (f := p.restrict (trkS3_compactIcc T)) (g := p'.restrict (trkS3_compactIcc T)) s
  have hvalp : (p.restrict (trkS3_compactIcc T)) s = noiseAt p r := rfl
  have hvalp' : (p'.restrict (trkS3_compactIcc T)) s = noiseAt p' r := rfl
  rw [hvalp, hvalp'] at hdist
  exact hdist


/-- The chosen S2 reference flow is continuous in `(noise, initial phase)` at any fixed
time `t ∈ [0,T]`. -/
lemma trkS3_refFlow_continuous_eval {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkS2_refFlow hE hT hν0 q.1 0 q.2 t) := by
  classical
  let K := trkS3_compactIcc T
  rw [continuous_iff_continuousAt]
  intro q
  rcases q with ⟨p, z⟩
  let δ : C(ℝ≥0, Pos) × Phase → ℝ := fun q' =>
    dist (q'.1.restrict K) (p.restrict K)
  let f : C(ℝ≥0, Pos) × Phase → Phase := fun q' =>
    trkS2_refFlow hE hT hν0 q'.1 0 q'.2 t
  let g : C(ℝ≥0, Pos) × Phase → ℝ := fun q' =>
    (dist q'.2 z + (2 * Real.sqrt 2 * δ q') * T) * Real.exp ((max 1 C₀) * T)
  have hbound : ∀ q', ‖f q' - f (p, z)‖ ≤ g q' := by
    intro q'
    have hpd : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt q'.1 r - noiseAt p r‖ ≤ δ q' := by
      intro r hr
      simpa [δ, K] using (trkS3_noiseAt_dist_le hT q'.1 p r hr)
    have hd0 : 0 ≤ δ q' := dist_nonneg
    have := trkS3_refFlow_dist hE hT hν0 hν1 hd0 hpd q'.2 z ht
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

/-- The reference path of the chosen S2 flow, with the noise shift added back. -/
noncomputable def trkS3_refPath {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) (z : Phase) : ℝ → Phase :=
  fun u =>
    let y := trkS2_refFlow hE hT hν p 0 z
    ((y u).1, (y u).2 + trkS2_noise ν p 0 u)

/-- The chosen S2 reference path satisfies `IsRef` whenever the noise starts at zero. -/
lemma trkS3_refPath_isRef {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) (z : Phase) (hzero : noiseAt p 0 = 0) :
    IsRef ν E T z p (trkS3_refPath hE hT hν p z) := by
  let y := trkS2_refFlow hE hT hν p 0 z
  have hspec := trkS2_refFlow_spec hE hT hν p (s := 0) ⟨le_refl 0, hT⟩ z
  have hRF : trkS2IsRefFrom ν E 0 T z p
      (fun u => ((y u).1, (y u).2 + trkS2_noise ν p 0 u)) := by
    have h := trkS2_solOn_to_refFrom hT (le_refl 0) hT (le_refl T) hspec.1
    simpa [y, hspec.2.1] using h
  refine ⟨hRF.1, hRF.2.1, ?_, ?_⟩
  · intro u hu
    simpa [trkS3_refPath, y] using hRF.2.2.2.1 u hu
  · intro u hu
    have h := hRF.2.2.2.2 u hu
    dsimp only at h
    rw [hzero, sub_zero] at h
    dsimp [trkS3_refPath, y]
    exact h

/-- At a fixed time in `[0,T]`, the reference path depends continuously on noise and phase. -/
lemma trkS3_refPath_continuous_eval {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase => trkS3_refPath hE hT hν0 q.1 q.2 t) := by
  have hy := trkS3_refFlow_continuous_eval hE hT hν0 hν1 ht
  have hy1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      (trkS2_refFlow hE hT hν0 q.1 0 q.2 t).1) := continuous_fst.comp hy
  have hy2 : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      (trkS2_refFlow hE hT hν0 q.1 0 q.2 t).2) := continuous_snd.comp hy
  have hnoise : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      trkS2_noise ν q.1 0 t) := by
    unfold trkS2_noise noiseAt
    have h1 : Continuous (fun q : C(ℝ≥0, Pos) × Phase => q.1 t.toNNReal) :=
      (continuous_eval_const t.toNNReal).comp continuous_fst
    have h2 : Continuous (fun q : C(ℝ≥0, Pos) × Phase => q.1 (Real.toNNReal (0 : ℝ))) :=
      (continuous_eval_const (Real.toNNReal (0 : ℝ))).comp continuous_fst
    exact (continuous_const : Continuous fun _ : C(ℝ≥0, Pos) × Phase => Real.sqrt (2 * ν)).smul
      (h1.sub h2)
  have htot : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      ((trkS2_refFlow hE hT hν0 q.1 0 q.2 t).1,
       (trkS2_refFlow hE hT hν0 q.1 0 q.2 t).2 + trkS2_noise ν q.1 0 t)) :=
    hy1.prodMk (hy2.add hnoise)
  simpa [trkS3_refPath] using htot

/-- An `IsRef` solution with zero initial noise is an `IsRefFrom` solution from `0`. -/
lemma trkS3_isRef_to_refFrom {ν T : ℝ} {E : ℝ → Pos → Pos} {z : Phase} {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase}
    (hT : 0 ≤ T) (hγ : IsRef ν E T z p γ) (hzero : noiseAt p 0 = 0) :
    trkS2IsRefFrom ν E 0 T z p γ := by
  have h0pos : (γ 0).1 = z.1 := by
    simpa using hγ.position 0 ⟨le_refl 0, hT⟩
  have h0vel : (γ 0).2 = z.2 := by
    have h := hγ.velocity 0 ⟨le_refl 0, hT⟩
    simpa [hzero] using h
  have hγ0 : γ 0 = z := Prod.ext h0pos h0vel
  refine ⟨hγ.continuousOn, hγ.integrable, hγ0, ?_, ?_⟩
  · intro u hu
    simpa using hγ.position u hu
  · intro u hu
    have h := hγ.velocity u hu
    simpa [hzero] using h

/-- Comparison of two `IsRef` solutions with the same initial phase and zero initial noise,
for fields differing by `D`. -/
lemma trkS3_isRef_dist_le {T C₀ ν D : ℝ} (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    {E₁ E₂ : ℝ → Pos → Pos}
    (hE₁_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖E₁ t x - E₁ t y‖ ≤ C₀ * ‖x - y‖)
    (hE₂_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖E₂ t x - E₂ t y‖ ≤ C₀ * ‖x - y‖)
    (hD : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E₁ t x - E₂ t x‖ ≤ D)
    (hD0 : 0 ≤ D)
    {z : Phase} {p : C(ℝ≥0, Pos)} {γ₁ γ₂ : ℝ → Phase}
    (hzero : noiseAt p 0 = 0) (h₁ : IsRef ν E₁ T z p γ₁) (h₂ : IsRef ν E₂ T z p γ₂) :
    ∀ u ∈ Icc (0 : ℝ) T,
      ‖γ₁ u - γ₂ u‖ ≤ D * T * Real.exp ((max 1 C₀) * T) := by
  have hRF₁ := trkS3_isRef_to_refFrom hT h₁ hzero
  have hRF₂ := trkS3_isRef_to_refFrom hT h₂ hzero
  let η₁ : ℝ → Phase := fun u =>
    ((γ₁ u).1, (γ₁ u).2 - trkS2_noise ν p 0 u)
  let η₂ : ℝ → Phase := fun u =>
    ((γ₂ u).1, (γ₂ u).2 - trkS2_noise ν p 0 u)
  have hsol₁ : trkS2_IsSolOn (trkS2_refField T ν E₁ p 0) 0 T η₁ :=
    trkS2_refFrom_to_solOn hT (le_refl 0) hT (le_refl T) hRF₁
  have hsol₂ : trkS2_IsSolOn (trkS2_refField T ν E₂ p 0) 0 T η₂ :=
    trkS2_refFrom_to_solOn hT (le_refl 0) hT (le_refl T) hRF₂
  have hL : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  have hdiff : ∀ r ∈ Icc (0 : ℝ) T, ∀ w : Phase,
      ‖trkS2_refField T ν E₁ p 0 r w - trkS2_refField T ν E₂ p 0 r w‖ ≤ D := by
    intro r hr w
    have hrT : trkS2_clamp 0 T r ∈ Icc (0 : ℝ) T := trkS2_clamp_mem hT r
    have hval : trkS2_refField T ν E₁ p 0 r w - trkS2_refField T ν E₂ p 0 r w =
        (0, E₁ (trkS2_clamp 0 T r) w.1 - E₂ (trkS2_clamp 0 T r) w.1) := by
      apply Prod.ext <;> simp [trkS2_refField]
    rw [hval, Prod.norm_def]
    have h0 : ‖(0 : Pos)‖ = 0 := norm_zero
    rw [h0]
    exact max_le hD0 (hD _ hrT w.1)
  have hinit₁ : η₁ 0 = z := by
    have hγ₀ : γ₁ 0 = z := hRF₁.2.2.1
    apply Prod.ext
    · simp [η₁, hγ₀]
    · simp [η₁, hγ₀, trkS2_noise_zero]
  have hinit₂ : η₂ 0 = z := by
    have hγ₀ : γ₂ 0 = z := hRF₂.2.2.1
    apply Prod.ext
    · simp [η₂, hγ₀]
    · simp [η₂, hγ₀, trkS2_noise_zero]
  have hsolBound := trkS3_solOn_dist_le (F₁ := trkS2_refField T ν E₁ p 0)
    (F₂ := trkS2_refField T ν E₂ p 0) (D := D) hT hL hD0
    (fun r hr w w' => trkS3_refField_lip hT hE₂_lip r w w')
    hdiff hsol₁ hsol₂ hinit₁ hinit₂
  intro u hu
  have h := hsolBound u hu
  have heq : η₁ u - η₂ u = γ₁ u - γ₂ u := by
    apply Prod.ext
    · simp [η₁, η₂]
    · simp [η₁, η₂]
  rw [heq] at h
  simpa using h


/-- The reference path agrees at every time in `[0,T]` with the S2 flow map starting at zero. -/
lemma trkS3_refPath_eq_flowMap {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν : 0 ≤ ν)
    (p : C(ℝ≥0, Pos)) (z : Phase) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkS3_refPath hE hT hν p z t = trkS2_flowMap hE hT hν p 0 t z := by
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_refl 0, hT⟩
  have hcond : (0 : ℝ) ∈ Icc (0 : ℝ) T ∧ t ∈ Icc (0 : ℝ) T := ⟨hmem, ht⟩
  simp [trkS3_refPath, trkS2_flowMap, hcond]

end VPFPChaos.Tracking.S3
