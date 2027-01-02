module

public import VPFPChaos.Tracking.BackwardRefData
public import VPFPChaos.Tracking.A4.FlowCocycle
public import VPFPChaos.Tracking.S3.Compare

/-!
# Basic facts on the fixed-noise flow map (for the Kolmogorov backward core)

* `trkCK_end_eq_flowMap`: the endpoint of the A4-style path of `trkP3_flowA4` is `trkS2_flowMap`.
* `trkCK_flowMap_comp`: the cocycle (flow) property `Φ_{s,t} = Φ_{r,t} ∘ Φ_{s,r}`.
* `trkCK_flowMap_lip`: the endpoint map is `exp(max 1 C₀ T)`-Lipschitz in the initial phase.
* `trkCK_refFlow_small`: the solution started at `z` at time `a` stays within `K (b - a)` of `z`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open VPFPChaos.Tracking.A4 VPFPChaos.Tracking.S3
open scoped NNReal ENNReal

/-- The endpoint of the A4-style path of `trkP3_flowA4` is the fixed-noise flow map. -/
lemma trkCK_end_eq_flowMap {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T) (z : Phase) (w : C(ℝ≥0, Pos)) :
    trkA4_end (trkP3_flowA4 hField hT hν0) w s t z = trkS2_flowMap hField hT hν0 w s t z := by
  unfold trkA4_end
  rw [trkP3_flowA4_apply, trkP3_flowMap_eq_refFlow hField hT hν0 hs ht z w]

/-- The cocycle property of the fixed-noise flow map. -/
lemma trkCK_flowMap_comp {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) (hField : trkS2_FieldData T C₀ E)
    (hEm : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (W : Measure C(ℝ≥0, Pos)) (w : C(ℝ≥0, Pos)) {s r t : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htT : t ≤ T) (z : Phase) :
    trkS2_flowMap hField hT.le hν0 w s t z =
      trkS2_flowMap hField hT.le hν0 w r t (trkS2_flowMap hField hT.le hν0 w s r z) := by
  have hflow := trkP3_flowA4_isFlow hField hT hν0 hν1 W
  have hc := trkA4_end_cocycle hT.le hν0 hEm hField.bounded hField.lip hflow w hs hsr hrt htT z
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hsr.trans (hrt.trans htT)⟩
  have hst : t ∈ Icc s T := ⟨hsr.trans hrt, htT⟩
  have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hsr, hrt.trans htT⟩
  have hrt' : t ∈ Icc r T := ⟨hrt, htT⟩
  have hsr' : r ∈ Icc s T := ⟨hsr, hrt.trans htT⟩
  rw [← trkCK_end_eq_flowMap hField hT.le hν0 hsT hst z w,
    ← trkCK_end_eq_flowMap hField hT.le hν0 hsT hsr' z w,
    ← trkCK_end_eq_flowMap hField hT.le hν0 hrT hrt' _ w]
  exact hc

/-- Adding the same vector to the velocity does not increase the distance. -/
lemma trkCK_phase_add_norm_le (x y : Phase) (c : Pos) :
    ‖((x.1, x.2 + c) : Phase) - ((y.1, y.2 + c) : Phase)‖ ≤ ‖x - y‖ := by
  simp [Prod.norm_def]

/-- The endpoint map is Lipschitz in the initial phase, with the constant of
`trkP3_refFlow_dist_s`. -/
lemma trkCK_flowMap_lip {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (w : C(ℝ≥0, Pos)) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hu : u ∈ Icc s T) (z z' : Phase) :
    ‖trkS2_flowMap hField hT.le hν0 w s u z - trkS2_flowMap hField hT.le hν0 w s u z'‖ ≤
      Real.exp (max 1 C₀ * T) * ‖z - z'‖ := by
  rw [trkP3_flowMap_eq_refFlow hField hT.le hν0 hs hu z w,
    trkP3_flowMap_eq_refFlow hField hT.le hν0 hs hu z' w]
  have h := trkP3_refFlow_dist_s hField hT.le hν0 hν1 (le_refl (0 : ℝ)) (p := w) (p' := w)
    (fun r _ => by simp) z z' hs hu
  have key := trkCK_phase_add_norm_le (trkS2_refFlow hField hT.le hν0 w s z u)
    (trkS2_refFlow hField hT.le hν0 w s z' u) (trkS2_noise ν w s u)
  have h0 : (‖z - z'‖ + 2 * Real.sqrt 2 * 0 * T) = ‖z - z'‖ := by ring
  rw [h0] at h
  exact key.trans (h.trans_eq (mul_comm _ _))

/-- Uniform small-step bound: the solution started at `z` at time `a` stays within
`K (b - a) exp(L (b - a))` of `z` at time `b`, with `K` and `L = max 1 C₀` independent of `a`. -/
lemma trkCK_refFlow_small {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hE : trkS2_FieldData T C₀ E)
    (hT : 0 < T) (hν0 : 0 ≤ ν) (p : C(ℝ≥0, Pos)) (z : Phase) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      ‖trkS2_refFlow hE hT.le hν0 p a z b - z‖ ≤ K * (b - a) * Real.exp (max 1 C₀ * (b - a)) := by
  classical
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hE.bounded 0 ⟨le_rfl, hT.le⟩ 0)
  have hnc : Continuous (fun r : ℝ => noiseAt p r) := by
    unfold noiseAt; exact p.continuous.comp continuous_real_toNNReal
  obtain ⟨Q, hQ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hnc.continuousOn
  set N : ℝ := Real.sqrt (2 * ν) * (2 * |Q|) with hN
  have hN0 : 0 ≤ N := by positivity
  have hnoise : ∀ a r : ℝ, a ∈ Icc (0 : ℝ) T → r ∈ Icc (0 : ℝ) T →
      ‖trkS2_noise ν p a r‖ ≤ N := by
    intro a r ha hr
    unfold trkS2_noise
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have h1 := hQ r hr
    have h2 := hQ a ha
    have h3 := norm_sub_le (noiseAt p r) (noiseAt p a)
    have h4 := le_abs_self Q
    have h5 : 0 ≤ |Q| := abs_nonneg Q
    linarith
  set K0 : ℝ := ‖z‖ + N + C₀ with hK0
  have hK0nn : 0 ≤ K0 := by
    have := norm_nonneg z
    linarith
  refine ⟨K0, hK0nn, fun a b ha hab hbT => ?_⟩
  have hL : 0 ≤ max 1 C₀ := le_trans zero_le_one (le_max_left _ _)
  have hamem : a ∈ Icc (0 : ℝ) T := ⟨ha, hab.trans hbT⟩
  have hsol := trkS2_refFlow_spec hE hT.le hν0 p hamem z
  obtain ⟨hIS, hz0, -⟩ := hsol
  obtain ⟨-, hcont, hint, heq⟩ := hIS
  set γ : ℝ → Phase := trkS2_refFlow hE hT.le hν0 p a z with hγ
  -- pointwise bound of the field along the solution
  have hpt : ∀ r ∈ Icc a b, ‖trkS2_refField T ν E p a r (γ r)‖ ≤ K0 + max 1 C₀ * ‖γ r - z‖ := by
    intro r hr
    have hr0 : r ∈ Icc (0 : ℝ) T := ⟨ha.trans hr.1, hr.2.trans hbT⟩
    have hlip := trkS3_refField_lip (ν := ν) (s := a) (p := p) hT.le hE.lip r (γ r) z
    have hFz : ‖trkS2_refField T ν E p a r z‖ ≤ K0 := by
      unfold trkS2_refField
      simp only [trkS2_clamp_eq hT.le hr0]
      rw [Prod.norm_def]
      apply max_le
      · have h1 := norm_add_le z.2 (trkS2_noise ν p a r)
        have h2 := norm_snd_le z
        have h3 := hnoise a r hamem hr0
        have h4 : 0 ≤ C₀ := hC₀
        simp only [hK0]
        linarith
      · have h1 : ‖E r z.1‖ ≤ C₀ := hE.bounded r hr0 z.1
        simp only [hK0]
        linarith [norm_nonneg z, norm_nonneg (trkS2_noise ν p a r)]
    have hsub := norm_sub_norm_le (trkS2_refField T ν E p a r (γ r))
      (trkS2_refField T ν E p a r z)
    linarith
  have hu_cont : ContinuousOn (fun r => ‖γ r - z‖) (Icc a b) :=
    ((hcont.mono (Icc_subset_Icc le_rfl hbT)).sub continuousOn_const).norm
  have hu_nn : ∀ t ∈ Icc a b, 0 ≤ ‖γ t - z‖ := fun t _ => norm_nonneg _
  have hGron : ∀ t ∈ Icc a b, ‖γ t - z‖ ≤ K0 * (b - a) + max 1 C₀ * ∫ r in a..t, ‖γ r - z‖ := by
    intro t ht
    have hat : a ≤ t := ht.1
    have htT : t ≤ T := ht.2.trans hbT
    have hγt : γ t - z = ∫ r in a..t, trkS2_refField T ν E p a r (γ r) := by
      rw [heq t ⟨hat, htT⟩, hz0, add_sub_cancel_left]
    have hsubset : uIcc a t ⊆ uIcc a T := by
      rw [uIcc_of_le hat, uIcc_of_le (hat.trans htT)]
      exact Icc_subset_Icc le_rfl htT
    have hintt : IntervalIntegrable (fun r => trkS2_refField T ν E p a r (γ r)) volume a t :=
      hint.mono_set hsubset
    have hcon : ContinuousOn (fun r => K0 + max 1 C₀ * ‖γ r - z‖) (Icc a t) :=
      continuousOn_const.add (continuousOn_const.mul
        (((hcont.mono (Icc_subset_Icc le_rfl htT)).sub continuousOn_const).norm))
    have hIu : IntervalIntegrable (fun r => ‖γ r - z‖) volume a t :=
      (((hcont.mono (Icc_subset_Icc le_rfl htT)).sub continuousOn_const).norm).intervalIntegrable_of_Icc hat
    have hmono : ∫ r in a..t, ‖trkS2_refField T ν E p a r (γ r)‖ ≤
        ∫ r in a..t, (K0 + max 1 C₀ * ‖γ r - z‖) :=
      intervalIntegral.integral_mono_on hat hintt.norm (hcon.intervalIntegrable_of_Icc hat)
        (fun r hr => hpt r ⟨hr.1, hr.2.trans ht.2⟩)
    have hsplit : ∫ r in a..t, (K0 + max 1 C₀ * ‖γ r - z‖) =
        K0 * (t - a) + max 1 C₀ * ∫ r in a..t, ‖γ r - z‖ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hIu.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]
      ring
    have hnorm : ‖∫ r in a..t, trkS2_refField T ν E p a r (γ r)‖ ≤
        ∫ r in a..t, ‖trkS2_refField T ν E p a r (γ r)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hat
    have hKt : K0 * (t - a) ≤ K0 * (b - a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK0nn
    rw [hγt]
    linarith
  have hG := trkS2_gronwall_integral (u := fun r => ‖γ r - z‖) (a := a) (b := b)
    (c := K0 * (b - a)) (L := max 1 C₀) hab hu_cont hu_nn (mul_nonneg hK0nn (sub_nonneg.mpr hab))
    hL hGron
  exact hG b ⟨hab, le_rfl⟩

end VPFPChaos.Tracking.Core
