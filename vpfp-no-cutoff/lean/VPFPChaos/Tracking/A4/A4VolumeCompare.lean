module

public import VPFPChaos.Tracking.A4.A4VolumeApprox
public import VPFPChaos.Tracking.S2.DerivativeBound
public import VPFPChaos.Tracking.S2.Gronwall

/-!
# A4 support: forward comparison and endpoint bounds for reference flows

Two ingredients for the approximation proof of phase-volume preservation:

* `trkA4_isRefFrom_of_s2`: the S2 reference equation is the A4 reference equation.
* `trkA4_forward_diff_le`: two reference trajectories driven by the same noise,
  starting from the same phase, with Lipschitz fields differing by at most `D`,
  satisfy the forward Grönwall estimate `‖γ t - γ' t‖ ≤ D (t-s) exp ((1+C₀)(t-s))`.
* `trkA4_initial_bound_of_endpoint`: an explicit bound on the initial phase in
  terms of the terminal phase and the noise supremum, uniform in the field scale.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The S2 reference equation unfolds to the A4 reference equation. -/
lemma trkA4_isRefFrom_of_s2 {ν : ℝ} {E : ℝ → Pos → Pos} {s t : ℝ} {z : Phase}
    {p : C(ℝ≥0, Pos)} {γ : ℝ → Phase} (h : trkS2IsRefFrom ν E s t z p γ) :
    trkA4_IsRefFrom ν E s t z p γ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Forward Grönwall comparison of two reference trajectories driven by the same
noise, with the same initial phase and fields differing by at most `D`. -/
lemma trkA4_forward_diff_le
    {T C₀ ν D s t : ℝ}
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {E E' : ℝ → Pos → Pos}
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    (hEdiff : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x - E' r x‖ ≤ D)
    {p : C(ℝ≥0, Pos)} {z : Phase} {γ γ' : ℝ → Phase}
    (hγ : trkA4_IsRefFrom ν E s t z p γ)
    (hγ' : trkA4_IsRefFrom ν E' s t z p γ') :
    ‖γ t - γ' t‖ ≤ D * (t - s) * Real.exp ((1 + C₀) * (t - s)) := by
  classical
  have hh : 0 ≤ t - s := sub_nonneg.mpr hst
  let f : ℝ → ℝ := fun r => ‖(γ r).1 - (γ' r).1‖
  let g : ℝ → ℝ := fun r => ‖(γ r).2 - (γ' r).2‖
  let h : ℝ → ℝ := fun r => f r + g r
  have hcont_γ : ContinuousOn γ (Icc s t) := hγ.continuousOn
  have hcont_γ' : ContinuousOn γ' (Icc s t) := hγ'.continuousOn
  have hcont_f : ContinuousOn f (Icc s t) :=
    continuous_norm.comp_continuousOn
      ((continuous_fst.comp_continuousOn hcont_γ).sub
        (continuous_fst.comp_continuousOn hcont_γ'))
  have hcont_g : ContinuousOn g (Icc s t) :=
    continuous_norm.comp_continuousOn
      ((continuous_snd.comp_continuousOn hcont_γ).sub
        (continuous_snd.comp_continuousOn hcont_γ'))
  have hcont_h : ContinuousOn h (Icc s t) := hcont_f.add hcont_g
  -- difference equations for velocity and position
  have hvel_diff : ∀ u ∈ Icc s t,
      (γ u).2 - (γ' u).2 =
        ∫ r in s..u, (E r (γ r).1 - E' r (γ' r).1) := by
    intro u hu
    have hintγ : IntervalIntegrable (fun r => E r (γ r).1) volume s u :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hintγ' : IntervalIntegrable (fun r => E' r (γ' r).1) volume s u :=
      hγ'.integrable.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have h1 := hγ.velocity u hu
    have h2 := hγ'.velocity u hu
    calc (γ u).2 - (γ' u).2
        = ((z.2 + (∫ r in s..u, E r (γ r).1) +
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s)) -
            (z.2 + (∫ r in s..u, E' r (γ' r).1) +
              Real.sqrt (2 * ν) • (noiseAt p u - noiseAt p s))) := by rw [h1, h2]
      _ = (∫ r in s..u, E r (γ r).1) - ∫ r in s..u, E' r (γ' r).1 := by abel
      _ = ∫ r in s..u, (E r (γ r).1 - E' r (γ' r).1) :=
          (intervalIntegral.integral_sub hintγ hintγ').symm
  have hpos_diff : ∀ u ∈ Icc s t,
      (γ u).1 - (γ' u).1 = ∫ r in s..u, ((γ r).2 - (γ' r).2) := by
    intro u hu
    have hintγ : IntervalIntegrable (fun r => (γ r).2) volume s u := by
      have hc : ContinuousOn (fun r : ℝ => (γ r).2) (Icc s u) :=
        (continuous_snd.comp_continuousOn hcont_γ).mono
          (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hintγ' : IntervalIntegrable (fun r => (γ' r).2) volume s u := by
      have hc : ContinuousOn (fun r : ℝ => (γ' r).2) (Icc s u) :=
        (continuous_snd.comp_continuousOn hcont_γ').mono
          (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have h1 := hγ.position u hu
    have h2 := hγ'.position u hu
    calc (γ u).1 - (γ' u).1
        = ((z.1 + ∫ r in s..u, (γ r).2) - (z.1 + ∫ r in s..u, (γ' r).2)) := by
          rw [h1, h2]
      _ = ∫ r in s..u, ((γ r).2 - (γ' r).2) := by
          rw [intervalIntegral.integral_sub hintγ hintγ']
          abel
  -- pointwise bounds for g and f
  have hf_nonneg : ∀ r ∈ Icc s t, 0 ≤ f r := fun _ _ => norm_nonneg _
  have hg_nonneg : ∀ r ∈ Icc s t, 0 ≤ g r := fun _ _ => norm_nonneg _
  have hg_bound : ∀ u ∈ Icc s t, g u ≤ C₀ * (∫ r in s..u, f r) + D * (u - s) := by
    intro u hu
    have hintγ : IntervalIntegrable (fun r => E r (γ r).1) volume s u :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hintγ' : IntervalIntegrable (fun r => E' r (γ' r).1) volume s u :=
      hγ'.integrable.mono_set (by
        rw [uIcc_of_le hu.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hu.2)
    have hintdiff : IntervalIntegrable
        (fun r => E r (γ r).1 - E' r (γ' r).1) volume s u := hintγ.sub hintγ'
    have hf_int : IntervalIntegrable f volume s u := by
      have hc : ContinuousOn f (Icc s u) :=
        hcont_f.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hconst_int : IntervalIntegrable (fun _ : ℝ => D) volume s u :=
      intervalIntegrable_const
    have hmono : ∀ r ∈ Icc s u,
        ‖E r (γ r).1 - E' r (γ' r).1‖ ≤ C₀ * f r + D := by
      intro r hr
      have hrT : r ∈ Icc (0 : ℝ) T :=
        ⟨hs.trans hr.1, (hr.2.trans hu.2).trans htT⟩
      have h1 : ‖E r (γ r).1 - E' r (γ' r).1‖ ≤
          ‖E r (γ r).1 - E r (γ' r).1‖ + ‖E r (γ' r).1 - E' r (γ' r).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 : ‖E r (γ r).1 - E r (γ' r).1‖ ≤ C₀ * f r :=
        hE_lip r hrT (γ r).1 (γ' r).1
      have h3 : ‖E r (γ' r).1 - E' r (γ' r).1‖ ≤ D := hEdiff r hrT (γ' r).1
      linarith
    have hint_rhs : IntervalIntegrable (fun r => C₀ * f r + D) volume s u :=
      (hf_int.const_mul C₀).add hconst_int
    have hnorm_int : ‖∫ r in s..u, (E r (γ r).1 - E' r (γ' r).1)‖ ≤
        ∫ r in s..u, ‖E r (γ r).1 - E' r (γ' r).1‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu.1
    have hint_le : (∫ r in s..u, ‖E r (γ r).1 - E' r (γ' r).1‖) ≤
        ∫ r in s..u, (C₀ * f r + D) :=
      intervalIntegral.integral_mono_on hu.1 hintdiff.norm hint_rhs hmono
    have hsplit : (∫ r in s..u, (C₀ * f r + D)) =
        C₀ * (∫ r in s..u, f r) + D * (u - s) := by
      calc ∫ r in s..u, (C₀ * f r + D)
          = (∫ r in s..u, C₀ * f r) + ∫ _r in s..u, D :=
              intervalIntegral.integral_add (hf_int.const_mul C₀) hconst_int
        _ = C₀ * (∫ r in s..u, f r) + D * (u - s) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_const, smul_eq_mul]
              ring
    calc g u = ‖(γ u).2 - (γ' u).2‖ := rfl
      _ = ‖∫ r in s..u, (E r (γ r).1 - E' r (γ' r).1)‖ := by rw [hvel_diff u hu]
      _ ≤ ∫ r in s..u, ‖E r (γ r).1 - E' r (γ' r).1‖ := hnorm_int
      _ ≤ ∫ r in s..u, (C₀ * f r + D) := hint_le
      _ = C₀ * (∫ r in s..u, f r) + D * (u - s) := hsplit
  have hf_bound : ∀ u ∈ Icc s t, f u ≤ ∫ r in s..u, g r := by
    intro u hu
    have hg_int : IntervalIntegrable g volume s u := by
      have hc : ContinuousOn g (Icc s u) :=
        hcont_g.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hint : IntervalIntegrable (fun r => (γ r).2 - (γ' r).2) volume s u := by
      have hc : ContinuousOn (fun r : ℝ => (γ r).2 - (γ' r).2) (Icc s u) :=
        (continuous_snd.comp_continuousOn hcont_γ).sub
          (continuous_snd.comp_continuousOn hcont_γ') |>.mono
            (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hnorm_int : ‖∫ r in s..u, ((γ r).2 - (γ' r).2)‖ ≤ ∫ r in s..u, g r := by
      have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun r => (γ r).2 - (γ' r).2) hu.1
      simpa [g] using h
    calc f u = ‖(γ u).1 - (γ' u).1‖ := rfl
      _ = ‖∫ r in s..u, ((γ r).2 - (γ' r).2)‖ := by rw [hpos_diff u hu]
      _ ≤ ∫ r in s..u, g r := hnorm_int
  have hh_bound : ∀ u ∈ Icc s t,
      h u ≤ D * (t - s) + (1 + C₀) * (∫ r in s..u, h r) := by
    intro u hu
    have hf_int : IntervalIntegrable f volume s u := by
      have hc : ContinuousOn f (Icc s u) := hcont_f.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hg_int : IntervalIntegrable g volume s u := by
      have hc : ContinuousOn g (Icc s u) := hcont_g.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hh_int : IntervalIntegrable h volume s u := by
      have hc : ContinuousOn h (Icc s u) := hcont_h.mono (Icc_subset_Icc le_rfl hu.2)
      exact hc.intervalIntegrable_of_Icc hu.1
    have hfh : ∫ r in s..u, f r ≤ ∫ r in s..u, h r := by
      refine intervalIntegral.integral_mono_on hu.1 hf_int hh_int ?_
      intro r _
      dsimp [h]
      linarith [norm_nonneg ((γ r).2 - (γ' r).2)]
    have hgh : ∫ r in s..u, g r ≤ ∫ r in s..u, h r := by
      refine intervalIntegral.integral_mono_on hu.1 hg_int hh_int ?_
      intro r _
      dsimp [h]
      linarith [norm_nonneg ((γ r).1 - (γ' r).1)]
    have hI_nn : 0 ≤ ∫ r in s..u, h r :=
      intervalIntegral.integral_nonneg hu.1 (fun r _ => by
        dsimp [h, f, g]
        exact add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsum : C₀ * (∫ r in s..u, f r) + (∫ r in s..u, g r) ≤
        (1 + C₀) * (∫ r in s..u, h r) := by
      have h1 : C₀ * (∫ r in s..u, f r) ≤ C₀ * (∫ r in s..u, h r) :=
        mul_le_mul_of_nonneg_left hfh hC₀
      have h2 : (∫ r in s..u, g r) ≤ ∫ r in s..u, h r := hgh
      nlinarith
    have hDterm : D * (u - s) ≤ D * (t - s) :=
      mul_le_mul_of_nonneg_left (by linarith [hu.2]) hD
    calc h u = f u + g u := rfl
      _ ≤ (∫ r in s..u, g r) + (C₀ * (∫ r in s..u, f r) + D * (u - s)) := by
          linarith [hf_bound u hu, hg_bound u hu]
      _ = D * (u - s) + (C₀ * (∫ r in s..u, f r) + ∫ r in s..u, g r) := by ring
      _ ≤ D * (t - s) + (1 + C₀) * ∫ r in s..u, h r := by
          have : D * (u - s) + (C₀ * (∫ r in s..u, f r) + ∫ r in s..u, g r) ≤
              D * (t - s) + (1 + C₀) * (∫ r in s..u, h r) := by linarith
          simpa [add_assoc] using this
  have hh_cont : ContinuousOn h (Icc s t) := hcont_h
  have hh_nn : ∀ u ∈ Icc s t, 0 ≤ h u := fun u hu => by
    dsimp [h, f, g]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc_nn : 0 ≤ D * (t - s) := mul_nonneg hD hh
  have hL_nn : 0 ≤ 1 + C₀ := by linarith
  have hgron := trkS2_gronwall_integral (u := h) (a := s) (b := t)
    (c := D * (t - s)) (L := 1 + C₀) hst hh_cont hh_nn hc_nn hL_nn hh_bound
  have hht := hgron t ⟨hst, le_rfl⟩
  have hnorm_le : ‖γ t - γ' t‖ ≤ h t := by
    have := trkS2_norm_phase_le (γ t - γ' t)
    dsimp [h, f, g] at this ⊢
    exact this
  exact hnorm_le.trans hht

/-- Bound on the noise path on `[0,T]`. -/
lemma trkA4_noise_bound (p : C(ℝ≥0, Pos)) {T : ℝ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r‖ ≤ B := by
  have hcont : Continuous (fun r : ℝ => noiseAt p r) :=
    p.continuous.comp (continuous_real_toNNReal)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun r hr => (hB r hr).trans (le_max_left _ _)⟩

/-- Initial phase controlled by the terminal phase and the noise supremum. -/
lemma trkA4_initial_bound_of_endpoint
    {T C₀ ν s t : ℝ} (hT : 0 ≤ T) (_hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {E : ℝ → Pos → Pos}
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    {p : C(ℝ≥0, Pos)} {z : Phase} {γ : ℝ → Phase}
    (hγ : trkA4_IsRefFrom ν E s t z p γ)
    {B : ℝ} (hB : ∀ r ∈ Icc (0 : ℝ) T, ‖noiseAt p r‖ ≤ B) :
    ‖z‖ ≤ ‖(γ t).1‖ +
      (t - s + 1) * (‖(γ t).2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := by
  classical
  have hB0 : 0 ≤ B := by
    have hb := hB 0 ⟨le_rfl, hT⟩
    exact (norm_nonneg (noiseAt p 0)).trans hb
  have hdrift_nn : 0 ≤ C₀ * T := mul_nonneg hC₀ hT
  have hnoise_nn : 0 ≤ 2 * Real.sqrt (2 * ν) * B := by
    have hsq : 0 ≤ Real.sqrt (2 * ν) := Real.sqrt_nonneg _
    positivity
  let M : ℝ := ‖(γ t).2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    linarith [norm_nonneg (γ t).2]
  have hcont_γ : ContinuousOn γ (Icc s t) := hγ.continuousOn
  -- velocity formula from any r in [s,t] to t
  have hvel_formula : ∀ r ∈ Icc s t,
      (γ r).2 = (γ t).2 - (∫ τ in r..t, E τ (γ τ).1)
        - Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r) := by
    intro r hr
    have hint_rt : IntervalIntegrable (fun τ => E τ (γ τ).1) volume r t :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hr.2, uIcc_of_le hst]
        exact Icc_subset_Icc hr.1 le_rfl)
    have hint_sr : IntervalIntegrable (fun τ => E τ (γ τ).1) volume s r :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hr.2)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_sr hint_rt
    have hr_eq := hγ.velocity r hr
    have ht_eq := hγ.velocity t ⟨hst, le_rfl⟩
    have hvec : Real.sqrt (2 * ν) • (noiseAt p r - noiseAt p s) =
        Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p s) -
          Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r) := by
      rw [← smul_sub]
      congr 1
      abel
    calc (γ r).2
        = z.2 + (∫ τ in s..r, E τ (γ τ).1) +
            Real.sqrt (2 * ν) • (noiseAt p r - noiseAt p s) := hr_eq
      _ = z.2 + (∫ τ in s..r, E τ (γ τ).1) +
            (Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p s) -
              Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r)) := by rw [hvec]
      _ = (z.2 + (∫ τ in s..r, E τ (γ τ).1) +
              Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p s)) -
            Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r) := by abel
      _ = (z.2 + ((∫ τ in s..r, E τ (γ τ).1) + ∫ τ in r..t, E τ (γ τ).1) +
              Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p s)) -
            (∫ τ in r..t, E τ (γ τ).1) -
            Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r) := by abel
      _ = (γ t).2 - (∫ τ in r..t, E τ (γ τ).1)
            - Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r) := by
          rw [hsplit, ht_eq]
  -- pointwise velocity bound
  have hvel_bound : ∀ r ∈ Icc s t, ‖(γ r).2‖ ≤ M := by
    intro r hr
    have hint_rt : IntervalIntegrable (fun τ => E τ (γ τ).1) volume r t :=
      hγ.integrable.mono_set (by
        rw [uIcc_of_le hr.2, uIcc_of_le hst]
        exact Icc_subset_Icc hr.1 le_rfl)
    have hnorm_int : ‖∫ τ in r..t, E τ (γ τ).1‖ ≤
        ∫ τ in r..t, ‖E τ (γ τ).1‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr.2
    have hEbdd_int : (∫ τ in r..t, ‖E τ (γ τ).1‖) ≤ C₀ * T := by
      have hconst : IntervalIntegrable (fun _ : ℝ => C₀) volume r t :=
        intervalIntegrable_const
      have hmono : ∀ τ ∈ Icc r t, ‖E τ (γ τ).1‖ ≤ C₀ := by
        intro τ hτ
        have hτT : τ ∈ Icc (0 : ℝ) T :=
          ⟨hs.trans (hr.1.trans hτ.1), hτ.2.trans htT⟩
        exact hE_bdd τ hτT (γ τ).1
      have := intervalIntegral.integral_mono_on hr.2 hint_rt.norm hconst hmono
      calc (∫ τ in r..t, ‖E τ (γ τ).1‖) ≤ ∫ _τ in r..t, C₀ := this
        _ = C₀ * (t - r) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              ring
        _ ≤ C₀ * T := mul_le_mul_of_nonneg_left
              (by linarith [hr.2, htT, hs.trans hr.1]) hC₀
    have hnoise_rt : ‖Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r)‖ ≤
        2 * Real.sqrt (2 * ν) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : ‖noiseAt p t - noiseAt p r‖ ≤ ‖noiseAt p t‖ + ‖noiseAt p r‖ :=
        norm_sub_le _ _
      have htB : ‖noiseAt p t‖ ≤ B := hB t ⟨hs.trans hst, htT⟩
      have hrB : ‖noiseAt p r‖ ≤ B := hB r ⟨hs.trans hr.1, hr.2.trans htT⟩
      have h2 : ‖noiseAt p t - noiseAt p r‖ ≤ 2 * B := by linarith
      calc Real.sqrt (2 * ν) * ‖noiseAt p t - noiseAt p r‖
          ≤ Real.sqrt (2 * ν) * (2 * B) :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (2 * ν) * B := by ring
    have hnorm_vel : ‖(γ r).2‖ ≤
        ‖(γ t).2‖ + ‖∫ τ in r..t, E τ (γ τ).1‖ +
          ‖Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r)‖ := by
      rw [hvel_formula r hr]
      have h1 : ‖(γ t).2 - (∫ τ in r..t, E τ (γ τ).1)‖ ≤
          ‖(γ t).2‖ + ‖∫ τ in r..t, E τ (γ τ).1‖ := norm_sub_le _ _
      have h2 : ‖(γ t).2 - (∫ τ in r..t, E τ (γ τ).1) -
          Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r)‖ ≤
          ‖(γ t).2 - (∫ τ in r..t, E τ (γ τ).1)‖ +
            ‖Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r)‖ := norm_sub_le _ _
      linarith
    calc ‖(γ r).2‖ ≤ ‖(γ t).2‖ + ‖∫ τ in r..t, E τ (γ τ).1‖ +
          ‖Real.sqrt (2 * ν) • (noiseAt p t - noiseAt p r)‖ := hnorm_vel
      _ ≤ ‖(γ t).2‖ + (C₀ * T) + (2 * Real.sqrt (2 * ν) * B) := by
          have h1 : ‖∫ τ in r..t, E τ (γ τ).1‖ ≤ C₀ * T :=
            hnorm_int.trans hEbdd_int
          linarith
      _ = M := rfl
  have hpos_bound : ‖z.1‖ ≤ ‖(γ t).1‖ + (t - s) * M := by
    have hcont_v : ContinuousOn (fun τ : ℝ => (γ τ).2) (Icc s t) :=
      continuous_snd.comp_continuousOn hcont_γ
    have hint_v : IntervalIntegrable (fun τ : ℝ => (γ τ).2) volume s t :=
      hcont_v.intervalIntegrable_of_Icc hst
    have hint_norm_v : IntervalIntegrable (fun τ : ℝ => ‖(γ τ).2‖) volume s t :=
      hcont_v.norm.intervalIntegrable_of_Icc hst
    have hpos_t := hγ.position t ⟨hst, le_rfl⟩
    have hz1 : z.1 = (γ t).1 - ∫ τ in s..t, (γ τ).2 := by
      rw [hpos_t]
      abel
    have hint_le : (∫ τ in s..t, ‖(γ τ).2‖) ≤ ∫ _τ in s..t, M := by
      refine intervalIntegral.integral_mono_on hst hint_norm_v intervalIntegrable_const ?_
      intro τ hτ
      exact hvel_bound τ hτ
    calc ‖z.1‖ = ‖(γ t).1 - ∫ τ in s..t, (γ τ).2‖ := by rw [hz1]
      _ ≤ ‖(γ t).1‖ + ‖∫ τ in s..t, (γ τ).2‖ := norm_sub_le _ _
      _ ≤ ‖(γ t).1‖ + ∫ τ in s..t, ‖(γ τ).2‖ := by
          have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun τ : ℝ => (γ τ).2) hst
          linarith
      _ ≤ ‖(γ t).1‖ + ∫ _τ in s..t, M := by linarith
      _ = ‖(γ t).1‖ + (t - s) * M := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hz2 : ‖z.2‖ ≤ M := by
    have hstart := hγ.start
    have hval := hvel_bound s ⟨le_rfl, hst⟩
    simpa [hstart] using hval
  calc ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := trkS2_norm_phase_le z
    _ ≤ (‖(γ t).1‖ + (t - s) * M) + M := add_le_add hpos_bound hz2
    _ = ‖(γ t).1‖ + (t - s + 1) * M := by ring
    _ = ‖(γ t).1‖ +
        (t - s + 1) * (‖(γ t).2‖ + C₀ * T + 2 * Real.sqrt (2 * ν) * B) := rfl

end VPFPChaos.Tracking.A4
