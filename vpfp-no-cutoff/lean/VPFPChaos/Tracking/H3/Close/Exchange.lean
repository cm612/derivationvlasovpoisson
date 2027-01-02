module

public import VPFPChaos.Tracking.H3.Close.PermPath
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exchangeability of the H3 weighted marginal

Permutation invariance of the H3 weight and weighted marginal, and the
identification of the exterior `A`-profile with the tail-label flux.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3
open VPFPChaos.Tracking.H3

namespace VPFPChaos.Tracking.H3Close

/-- The bad event depends only on the instantaneous configuration. -/
lemma trkH3_bad_congr_point {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z₁ Z₂ : ℝ → Config n} {t : ℝ}
    (h : Z₁ t = Z₂ t) :
    trkH3_bad φ m N b E Z₁ t ↔ trkH3_bad φ m N b E Z₂ t := by
  unfold trkH3_bad trkH3_c trkH3_D
  rw [h]

/-- The stopping time depends only on the path on `[0,T]`. -/
lemma trkH3_tau_congr_path {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z₁ Z₂ : ℝ → Config n}
    (hT : 0 < T) (hpath : ∀ r ∈ Icc (0 : ℝ) T, Z₁ r = Z₂ r) :
    trkH3_tau φ m N b M0 T E Z₁ = trkH3_tau φ m N b M0 T E Z₂ := by
  unfold trkH3_tau
  have h0 : Z₁ 0 = Z₂ 0 := hpath 0 ⟨le_rfl, hT.le⟩
  have hinit : trkH3_initOK N M0 (fun i : Fin n => (Z₁ 0 i).1) ↔
      trkH3_initOK N M0 (fun i : Fin n => (Z₂ 0 i).1) := by
    rw [h0]
  have hset : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z₁ t} =
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z₂ t} := by
    ext t
    by_cases h0t : 0 ≤ t
    · by_cases htT : t ≤ T
      · have hbad := trkH3_bad_congr_point (φ := φ) (m := m) (N := N) (b := b)
          (E := E) (hpath t ⟨h0t, htT⟩)
        simp [h0t, htT, hbad]
      · simp [h0t, htT]
    · simp [h0t]
  by_cases hi : trkH3_initOK N M0 (fun i : Fin n => (Z₂ 0 i).1)
  · have hi1 : trkH3_initOK N M0 (fun i : Fin n => (Z₁ 0 i).1) := hinit.mpr hi
    rw [if_neg (not_not.mpr hi1), if_neg (not_not.mpr hi)]
    by_cases hne : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z₂ t}.Nonempty
    · have hne1 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z₁ t}.Nonempty := by
        rwa [hset]
      rw [dif_pos hne1, dif_pos hne, hset]
    · have hne1 : ¬ {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH3_bad φ m N b E Z₁ t}.Nonempty := by
        rwa [hset]
      rw [dif_neg hne1, dif_neg hne]
  · have hi1 : ¬ trkH3_initOK N M0 (fun i : Fin n => (Z₁ 0 i).1) :=
      fun h => hi (hinit.mp h)
    rw [if_pos hi1, if_pos hi]

/-- The stopping indicator depends only on the path on `[0,T]`. -/
lemma trkH3_chi_congr_path {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z₁ Z₂ : ℝ → Config n} {s : ℝ}
    (hT : 0 < T) (hpath : ∀ r ∈ Icc (0 : ℝ) T, Z₁ r = Z₂ r) :
    trkH3_chi φ m N b M0 T E Z₁ s = trkH3_chi φ m N b M0 T E Z₂ s := by
  unfold trkH3_chi
  rw [trkH3_tau_congr_path hT hpath]

/-- The path weight depends only on the path on `[0,T]`. -/
lemma trkH3WeightPath_congr_path {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z₁ Z₂ : ℝ → Config n} {t s : ℝ}
    (hT : 0 < T) (hs : s ∈ Icc (0 : ℝ) t) (ht : t ≤ T)
    (hpath : ∀ r ∈ Icc (0 : ℝ) T, Z₁ r = Z₂ r) :
    trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun Z₁ t s =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun Z₂ t s := by
  unfold trkH3WeightPath
  have hchi := trkH3_chi_congr_path (φ := φ) (m := m) (N := N) (b := b)
    (M0 := M0) (T := T) (E := E) (s := s) hT hpath
  rw [hchi]
  congr 1
  have hsumS : (∑ j : Fin n, if k ≤ (j : ℕ) then (u s (Z₁ s j) - mfun t) else 0) =
      ∑ j : Fin n, if k ≤ (j : ℕ) then (u s (Z₂ s j) - mfun t) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpath s ⟨hs.1, hs.2.trans ht⟩]
  have hint : (∫ r in (0 : ℝ)..s, ∑ j : Fin n,
        inner ℝ (trkH3_c φ (trkH3_a N) N E Z₁ r j) (Gfun r (Z₁ r j))) =
      ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
        inner ℝ (trkH3_c φ (trkH3_a N) N E Z₂ r j) (Gfun r (Z₂ r j)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hrT : r ∈ Icc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hs.1] at hr
      exact ⟨hr.1, hr.2.trans (hs.2.trans ht)⟩
    have hc : trkH3_c φ (trkH3_a N) N E Z₁ r = trkH3_c φ (trkH3_a N) N E Z₂ r := by
      unfold trkH3_c trkH3_D
      rw [hpath r hrT]
    rw [hc, hpath r hrT]
  rw [hsumS, hint]

/-- Permutation invariance of the interface H3 weight at the sample level. -/
lemma trkH3_weight_perm_ae
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} {m : ℝ} {b M0 : ℝ} {E : ℝ → Pos → Pos}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, (i : ℕ) < k → σ i = i) :
    ∀ᵐ ω ∂(sampleLaw n fIn W),
      trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s
          (trkX3_permSample σ ω) =
        trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω := by
  have hpath := trkH3_path_perm_ae (T := T) (C0 := C0) (m := m) (κ := κ)
    (ν := ν) (L0 := L0) (C₀' := C₀') (N := N) (n := n)
    hT hN hL0 hIn hnlow hD hZ σ
  filter_upwards [hpath] with ω hω
  have h1 : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s
        (trkX3_permSample σ ω) =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun
        (fun r => Z (trkX3_permSample σ ω) r) t s := by
    unfold trkH3_weight trkH3WeightPath
    rfl
  have h2 : trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω =
      trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun
        (fun r => Z ω r) t s := by
    unfold trkH3_weight trkH3WeightPath
    rfl
  rw [h1, h2]
  have hpath' : ∀ r ∈ Icc (0 : ℝ) T,
      (fun r => Z (trkX3_permSample σ ω) r) r =
        (fun r => trkX3_permConfig σ (Z ω r)) r := by
    intro r hr
    simpa [trkX3_permConfig] using hω r hr
  calc trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun
        (fun r => Z (trkX3_permSample σ ω) r) t s
      = trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun
          (fun r => trkX3_permConfig σ (Z ω r)) t s :=
        trkH3WeightPath_congr_path hT hs ht.2 hpath'
    _ = trkH3WeightPath φ m N b M0 T E k hk α u Gfun mfun
          (fun r => Z ω r) t s :=
        trkH3WeightPath_permPath φ m N b M0 T E k hk α u Gfun mfun
          (fun r => Z ω r) t s σ hfix

/-- Permutation invariance of the H3 weighted marginal measure. -/
lemma trkH3_m6_μw_map_perm
    {T C0 m κ ν L0 C₀' : ℝ} {N n : ℕ}
    {φ : Pos → ℝ} {m : ℝ} {b M0 : ℝ} {E : ℝ → Pos → Pos}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hN : 2 ≤ N) (hL0 : 0 < L0) (hIn : InRange L0 ν N)
    (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (σ : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, (i : ℕ) < k → σ i = i) :
    Measure.map (trkX3_permSampleEquiv (N := n) σ)
        (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) =
      trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s := by
  let Eperm := trkX3_permSampleEquiv (N := n) σ
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let wt : Config n × Noise n → ℝ :=
    fun ω => trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
  have hmp : MeasurePreserving Eperm P P :=
    trkH3_measurePreserving_permSample_ref (N := N) hD σ
  have hwt_ae : ∀ᵐ ω ∂P, wt (trkX3_permSample σ ω) = wt ω :=
    trkH3_weight_perm_ae (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν)
      (L0 := L0) (C₀' := C₀') (N := N) (n := n) hT hN hL0 hIn hnlow hD hZ hk
      ht hs σ hfix
  rw [Measure.ext_iff]
  intro B hB
  have hmap_apply : Measure.map Eperm
      (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) B =
      (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
        (Eperm ⁻¹' B) := by
    exact Measure.map_apply Eperm.measurable hB
  rw [hmap_apply]
  change (P.withDensity (fun ω => ENNReal.ofReal (wt ω))) (Eperm ⁻¹' B) =
    (P.withDensity (fun ω => ENNReal.ofReal (wt ω))) B
  rw [withDensity_apply _ (Eperm.measurable hB), withDensity_apply _ hB]
  -- prove the reversed equality by changing variables by `Eperm`
  have hchange : (∫⁻ ω in B, ENNReal.ofReal (wt ω) ∂P) =
      ∫⁻ ω in Eperm ⁻¹' B, ENNReal.ofReal (wt ω) ∂P := by
    rw [← lintegral_indicator hB]
    let F : Config n × Noise n → ℝ≥0∞ :=
      B.indicator (fun ω => ENNReal.ofReal (wt ω))
    have hcomp : (∫⁻ ω, F ω ∂P) = ∫⁻ ω, F (Eperm ω) ∂P := by
      calc (∫⁻ ω, F ω ∂P) = ∫⁻ ω, F ω ∂(Measure.map Eperm P) := by rw [hmp.map_eq]
        _ = ∫⁻ ω, F (Eperm ω) ∂P := MeasureTheory.lintegral_map_equiv F Eperm
    rw [hcomp]
    have hae : (fun ω => F (Eperm ω)) =ᵐ[P]
        fun ω => (Eperm ⁻¹' B).indicator (fun ω => ENNReal.ofReal (wt ω)) ω := by
      filter_upwards [hwt_ae] with ω hω
      have hω' : wt (Eperm ω) = wt ω := by
        rw [trkX3_permSampleEquiv_apply]
        exact hω
      by_cases hb : Eperm ω ∈ B
      · have hb' : ω ∈ Eperm ⁻¹' B := hb
        simp [F, hb, hb', Set.indicator_of_mem hb, Set.indicator_of_mem hb',
          ENNReal.ofReal, hω']
      · have hb' : ω ∉ Eperm ⁻¹' B := hb
        simp [F, hb, hb', Set.indicator_of_notMem hb, Set.indicator_of_notMem hb']
    rw [lintegral_congr_ae hae]
    exact lintegral_indicator (Eperm.measurable hB)
      (fun ω => ENNReal.ofReal (wt ω))
  exact hchange.symm
end VPFPChaos.Tracking.H3Close
