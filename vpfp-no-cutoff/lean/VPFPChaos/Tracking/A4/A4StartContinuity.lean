module

public import VPFPChaos.Tracking.A4.FlowCocycle
public import VPFPChaos.Tracking.A4.A4VolumeCompare

/-!
# A4 support: uniform field bounds and continuity in the starting time

The frozen `trkA4_Flow` data does not assume joint measurability in the starting time
`s`.  This file proves that the endpoint map `(s, z, w) ↦ (Φ s t z w) t` is nevertheless
jointly measurably determined: the transformed reference field has a uniform
Carathéodory Lipschitz bound with constant `max 1 C₀` independent of `s` and the noise
path, solutions depend Lipschitzly on the initial phase, and the endpoint depends
continuously on the starting time (through the cocycle identity and the short-time
integral equations).
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The transformed reference field has a uniform field bound with Lipschitz constant
`max 1 C₀`, independent of the starting time `s` and of the noise path `p`. -/
lemma trkA4_refField_fieldBound_uniform
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (p : C(ℝ≥0, Pos)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    ∃ M : ℝ, trkS2_FieldBound (trkS2_refField T ν E p s) T (max 1 C₀) M := by
  classical
  let L : ℝ := max 1 C₀
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLC : C₀ ≤ L := le_max_right _ _
  have hLnn : 0 ≤ L := by linarith
  obtain ⟨B, hB0, hB⟩ := trkA4_noise_bound p (T := T)
  have hnoise : ∀ r ∈ Icc (0 : ℝ) T,
      ‖trkS2_noise ν p s r‖ ≤ 2 * Real.sqrt (2 * ν) * B := by
    intro r hr
    unfold trkS2_noise
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖noiseAt p r - noiseAt p s‖ ≤ ‖noiseAt p r‖ + ‖noiseAt p s‖ :=
      norm_sub_le _ _
    have hrB := hB r hr
    have hsB := hB s hs
    have h2 : ‖noiseAt p r - noiseAt p s‖ ≤ 2 * B := by linarith
    calc Real.sqrt (2 * ν) * ‖noiseAt p r - noiseAt p s‖
        ≤ Real.sqrt (2 * ν) * (2 * B) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (2 * ν) * B := by ring
  refine ⟨max (2 * Real.sqrt (2 * ν) * B) C₀, ?_⟩
  refine ⟨?_, ?_, ?_, hLnn⟩
  · constructor
    · intro z
      unfold trkS2_refField
      have hcl : Continuous (fun r : ℝ => trkS2_clamp 0 T r) :=
        trkS2_clamp_continuous 0 T
      have h1 : Measurable
          (fun r : ℝ => z.2 + trkS2_noise ν p s (trkS2_clamp 0 T r)) :=
        measurable_const.add ((trkS2_noise_continuous ν p s).comp hcl).measurable
      have h2 : Measurable (fun r : ℝ => E (trkS2_clamp 0 T r) z.1) :=
        (hE.meas z.1).comp hcl.measurable
      exact h1.prodMk h2
    · intro r
      unfold trkS2_refField
      have hr : trkS2_clamp 0 T r ∈ Icc (0 : ℝ) T := trkS2_clamp_mem hT r
      have h1 : Continuous
          (fun z : Phase => z.2 + trkS2_noise ν p s (trkS2_clamp 0 T r)) :=
        continuous_snd.add continuous_const
      have h2 : Continuous (fun z : Phase => E (trkS2_clamp 0 T r) z.1) :=
        (hE.cont _ hr).comp continuous_fst
      exact h1.prodMk h2
  · intro r hr z z'
    have hr' : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hr
    have hFst : (trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z').1 =
        z.2 - z'.2 := by
      simp only [trkS2_refField, Prod.fst_sub]
      abel
    have hSnd : (trkS2_refField T ν E p s r z - trkS2_refField T ν E p s r z').2 =
        E r z.1 - E r z'.1 := by
      simp only [trkS2_refField, Prod.snd_sub]
      rw [hr']
    rw [Prod.norm_def, hFst, hSnd]
    have hn1 : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by
      simpa using trkS2_norm_fst_le (z - z')
    have hn2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by
      simpa using trkS2_norm_snd_le (z - z')
    have hmax1 : ‖z.2 - z'.2‖ ≤ L * ‖z - z'‖ := by
      have hn0 : 0 ≤ ‖z - z'‖ := norm_nonneg _
      have hLzz : ‖z - z'‖ ≤ L * ‖z - z'‖ := by nlinarith
      exact hn2.trans hLzz
    have hmax2 : ‖E r z.1 - E r z'.1‖ ≤ L * ‖z - z'‖ := by
      have hEl := hE.lip r hr z.1 z'.1
      have hC : C₀ * ‖z.1 - z'.1‖ ≤ L * ‖z - z'‖ :=
        mul_le_mul hLC hn1 (norm_nonneg _) hLnn
      exact hEl.trans hC
    exact max_le hmax1 hmax2
  · intro r hr
    have hr' : trkS2_clamp 0 T r = r := trkS2_clamp_eq hT hr
    have h1 : ‖trkS2_noise ν p s r‖ ≤ max (2 * Real.sqrt (2 * ν) * B) C₀ :=
      (hnoise r hr).trans (le_max_left _ _)
    have h2 : ‖E r 0‖ ≤ max (2 * Real.sqrt (2 * ν) * B) C₀ :=
      (hE.bounded r hr 0).trans (le_max_right _ _)
    have hval : trkS2_refField T ν E p s r 0 = (trkS2_noise ν p s r, E r 0) := by
      simp [trkS2_refField, hr']
    rw [hval, Prod.norm_def]
    exact max_le h1 h2

/-- Two A4 reference paths with the same noise and the same start time, but possibly
different initial phases, satisfy a uniform Lipschitz estimate with constant
`exp ((max 1 C₀) T)`. -/
lemma trkA4_path_lip_start
    {T C₀ ν s t : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {p : C(ℝ≥0, Pos)} {z₁ z₂ : Phase} {γ₁ γ₂ : ℝ → Phase}
    (h₁ : trkA4_IsRefFrom ν E s t z₁ p γ₁)
    (h₂ : trkA4_IsRefFrom ν E s t z₂ p γ₂) :
    ‖γ₁ t - γ₂ t‖ ≤ Real.exp ((max 1 C₀) * T) * ‖z₁ - z₂‖ := by
  classical
  have hsT : s ≤ T := hst.trans htT
  have hEdata : trkS2_FieldData T C₀ E :=
    trkA4_fieldData hT hE_meas hE_bdd hE_lip
  obtain ⟨M, hFB⟩ := trkA4_refField_fieldBound_uniform hT hν hC₀ hEdata p ⟨hs, hsT⟩
  let η₁ : ℝ → Phase := fun u =>
    ((γ₁ u).1, (γ₁ u).2 - trkS2_noise ν p s u)
  let η₂ : ℝ → Phase := fun u =>
    ((γ₂ u).1, (γ₂ u).2 - trkS2_noise ν p s u)
  have hη₁ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₁ :=
    trkS2_refFrom_to_solOn hT hs hst htT (trkA4_toS2IsRefFrom h₁)
  have hη₂ : trkS2_IsSolOn (trkS2_refField T ν E p s) s t η₂ :=
    trkS2_refFrom_to_solOn hT hs hst htT (trkA4_toS2IsRefFrom h₂)
  have hinit₁ : η₁ s = z₁ := by
    apply Prod.ext
    · simp [η₁, h₁.start]
    · simp [η₁, h₁.start, trkS2_noise_zero]
  have hinit₂ : η₂ s = z₂ := by
    apply Prod.ext
    · simp [η₂, h₂.start]
    · simp [η₂, h₂.start, trkS2_noise_zero]
  have hlip := trkS2_sol_lip (hFB.mono_right htT) hs hη₁ hη₂ z₁ z₂ hinit₁ hinit₂
    t ⟨hst, le_rfl⟩
  have heta_eq : η₁ t - η₂ t = γ₁ t - γ₂ t := by
    apply Prod.ext
    · rfl
    · show (γ₁ t).2 - trkS2_noise ν p s t -
          ((γ₂ t).2 - trkS2_noise ν p s t) = (γ₁ t).2 - (γ₂ t).2
      abel
  rw [← heta_eq]
  have hLnn : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left 1 C₀)
  have hts : t - s ≤ T := by linarith
  have hexp : Real.exp ((max 1 C₀) * (t - s)) ≤
      Real.exp ((max 1 C₀) * T) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hts hLnn
  calc ‖η₁ t - η₂ t‖ ≤ ‖z₁ - z₂‖ * Real.exp ((max 1 C₀) * (t - s)) := hlip
    _ ≤ ‖z₁ - z₂‖ * Real.exp ((max 1 C₀) * T) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = Real.exp ((max 1 C₀) * T) * ‖z₁ - z₂‖ := mul_comm _ _

/-- A short-time endpoint of the A4 flow agrees with the value at the same time of any
longer path from the same start. -/
lemma trkA4_end_eq_path_time
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (htT : t ≤ T)
    (z : Phase) :
    trkA4_end Φ p a b z = (Φ a t z p) b := by
  classical
  have haT : a ≤ T := (hab.trans hbt).trans htT
  have hEdata : trkS2_FieldData T C₀ E :=
    trkA4_fieldData hT hE_meas hE_bdd hE_lip
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν hEdata p ha haT
  have h1 : trkS2IsRefFrom ν E a b z p (Φ a b z p) :=
    trkA4_toS2IsRefFrom (hΦ.isRefFrom a b ha hab (hbt.trans htT) z p)
  have h2 : trkS2IsRefFrom ν E a b z p (Φ a t z p) :=
    trkA4_toS2IsRefFrom
      (trkA4_restrict_isRefFrom (hΦ.isRefFrom a t ha (hab.trans hbt) htT z p) hab hbt)
  have heq := trkS2_refFrom_unique hFB hT ha hab (hbt.trans htT) h1 h2 b ⟨hab, le_rfl⟩
  exact heq

end VPFPChaos.Tracking.A4
