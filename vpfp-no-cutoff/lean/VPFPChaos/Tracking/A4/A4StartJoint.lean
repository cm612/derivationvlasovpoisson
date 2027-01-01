module

public import VPFPChaos.Tracking.A4.A4StartTimeCont
public import VPFPChaos.Tracking.A4.UncurryMeasurable
public import VPFPChaos.Tracking.S2.LocalFlow
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# A4 support: joint measurability of the flow endpoint in `(s, z, w)`

The frozen `Interface.trkA4_Flow` gives continuity of the endpoint in the starting
time `s` for fixed noise `w` and phase `z` (`trkA4_end_continuous_start`), and
`AEMeasurable` in `w` for fixed `s` and `z` (`hΦ.aemeasurable`).  Using the uniform
Lipschitz bound in the initial phase (`trkA4_path_lip_start`) we obtain joint
continuity of the endpoint in `(s, z)` for fixed `w`, and then the Carathéodory
lemma `trkA4_aemeasurable_uncurry_of_continuous_of_aemeasurable` yields joint
`AEMeasurable` in `((s, z), w)` on the restricted time range `s ∈ (0, t]`.

This is the missing joint-measurability step indicated by the docstrings of
`A4StartContinuity.lean` and `A4StartTimeCont.lean`.  It is stated for the
unclamped endpoint on `Ioc 0 t`; the clamped auxiliary map used in the proof is
continuously extended to all real `s`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- Joint continuity of the clamped endpoint `(s, z) ↦ trkA4_end Φ w (clamp 0 t s) t z`
for fixed noise path `w`.  The Lipschitz constant in `z` is uniform in `s`. -/
lemma trkA4_end_continuous_clamped
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (w : C(ℝ≥0, Pos)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Continuous (fun p : ℝ × Phase =>
      trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2) := by
  classical
  let K : ℝ := Real.exp ((max 1 C₀) * T)
  have hKpos : 0 < K := Real.exp_pos _
  let F : ℝ × Phase → Phase := fun p =>
    trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2
  have hcont_s : ∀ z : Phase, Continuous (fun s : ℝ =>
      trkA4_end Φ w (trkS2_clamp 0 t s) t z) := by
    intro z
    have hcs := trkA4_end_continuous_start hT hν hC₀ hE_meas hE_bdd hE_lip hΦ w z ht0 htT
    exact hcs.comp_continuous (trkS2_clamp_continuous 0 t) (fun s => trkS2_clamp_mem ht0 s)
  have hlip_z : ∀ (s : ℝ) (z₁ z₂ : Phase),
      ‖F (s, z₁) - F (s, z₂)‖ ≤ K * ‖z₁ - z₂‖ := by
    intro s z₁ z₂
    have hmem : trkS2_clamp 0 t s ∈ Icc (0 : ℝ) t := trkS2_clamp_mem ht0 s
    exact trkA4_path_lip_start hT hν hC₀ hE_meas hE_bdd hE_lip hmem.1 hmem.2 htT
      (hΦ.isRefFrom (trkS2_clamp 0 t s) t hmem.1 hmem.2 htT z₁ w)
      (hΦ.isRefFrom (trkS2_clamp 0 t s) t hmem.1 hmem.2 htT z₂ w)
  rw [continuous_iff_continuousAt]
  intro p₀
  let g : ℝ × Phase → ℝ := fun p =>
    K * dist p.2 p₀.2 + dist (F (p.1, p₀.2)) (F p₀)
  have hg_cont : ContinuousAt g p₀ := by
    have h2a : Continuous (fun p : ℝ × Phase => K * dist p.2 p₀.2) :=
      continuous_const.mul (continuous_snd.dist continuous_const)
    have h2b : Continuous (fun p : ℝ × Phase => F (p.1, p₀.2)) :=
      (hcont_s p₀.2).comp continuous_fst
    have h2c : Continuous (fun p : ℝ × Phase => dist (F (p.1, p₀.2)) (F p₀)) :=
      h2b.dist continuous_const
    exact (h2a.add h2c).continuousAt
  have hg0 : g p₀ = 0 := by
    simp [g]
  have hg_lim : Tendsto g (𝓝 p₀) (𝓝 0) := by
    simpa [hg0] using hg_cont.tendsto
  have hbound : ∀ p : ℝ × Phase, dist (F p) (F p₀) ≤ g p := by
    intro p
    have htri := dist_triangle (F p) (F (p.1, p₀.2)) (F p₀)
    have hz : dist (F p) (F (p.1, p₀.2)) ≤ K * dist p.2 p₀.2 := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip_z p.1 p.2 p₀.2
    calc dist (F p) (F p₀)
        ≤ dist (F p) (F (p.1, p₀.2)) + dist (F (p.1, p₀.2)) (F p₀) := htri
      _ ≤ K * dist p.2 p₀.2 + dist (F (p.1, p₀.2)) (F p₀) := by linarith
  have hdist_lim : Tendsto (fun p : ℝ × Phase => dist (F p) (F p₀)) (𝓝 p₀) (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) hbound hg_lim
  exact tendsto_iff_dist_tendsto_zero.mpr hdist_lim

/-- Joint `AEMeasurable` of the A4 endpoint map in `(s, z, w)` for `s ∈ (0, t]`.
The measure is `((volume.restrict (Ioc 0 t)).prod volume).prod W`. -/
theorem trkA4_end_aemeasurable_start
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    AEMeasurable
      (fun p : (ℝ × Phase) × C(ℝ≥0, Pos) => trkA4_end Φ p.2 p.1.1 t p.1.2)
      (((volume.restrict (Ioc (0 : ℝ) t)).prod volume).prod W) := by
  classical
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  let μ : Measure ((ℝ × Phase) × C(ℝ≥0, Pos)) :=
    ((volume.restrict (Ioc (0 : ℝ) t)).prod volume).prod W
  let u : (ℝ × Phase) → C(ℝ≥0, Pos) → Phase := fun p w =>
    trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2
  have hu_cont : ∀ w : C(ℝ≥0, Pos), Continuous (fun p : ℝ × Phase => u p w) :=
    fun w => trkA4_end_continuous_clamped hT hν hC₀ hE_meas hE_bdd hE_lip hΦ w ht0 htT
  have hu_meas : ∀ p : ℝ × Phase,
      AEMeasurable (fun w : C(ℝ≥0, Pos) => u p w) W := by
    intro p
    have hmem : trkS2_clamp 0 t p.1 ∈ Icc (0 : ℝ) t := trkS2_clamp_mem ht0 p.1
    exact hΦ.aemeasurable (trkS2_clamp 0 t p.1) t hmem.1 hmem.2 htT p.2
  have huncurry : AEMeasurable (Function.uncurry u) μ :=
    trkA4_aemeasurable_uncurry_of_continuous_of_aemeasurable hu_cont hu_meas
  -- Replace the clamped starting time by `s` on the restricted time interval.
  have hmem_ae : ∀ᵐ p ∂μ, p.1.1 ∈ Ioc (0 : ℝ) t := by
    have hinner : ∀ᵐ q ∂((volume.restrict (Ioc (0 : ℝ) t)).prod (volume : Measure Phase)),
        q.1 ∈ Ioc (0 : ℝ) t := by
      rw [Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioc (0 : ℝ) t))
        (ν := (volume : Measure Phase)) (p := fun q : ℝ × Phase => q.1 ∈ Ioc (0 : ℝ) t)
        (show MeasurableSet {q : ℝ × Phase | q.1 ∈ Ioc (0 : ℝ) t} from
          measurableSet_Ioc.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact Eventually.of_forall fun _ => hs
    rw [Measure.ae_prod_iff_ae_ae (μ := (volume.restrict (Ioc (0 : ℝ) t)).prod (volume : Measure Phase))
      (ν := W) (p := fun p : (ℝ × Phase) × C(ℝ≥0, Pos) => p.1.1 ∈ Ioc (0 : ℝ) t)
      (show MeasurableSet
        {p : (ℝ × Phase) × C(ℝ≥0, Pos) | p.1.1 ∈ Ioc (0 : ℝ) t} from
          measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))]
    filter_upwards [hinner] with q hq
    exact Eventually.of_forall fun _ => hq
  have hae_eq : Function.uncurry u =ᵐ[μ]
      (fun p : (ℝ × Phase) × C(ℝ≥0, Pos) => trkA4_end Φ p.2 p.1.1 t p.1.2) := by
    filter_upwards [hmem_ae] with p hp
    change trkA4_end Φ p.2 (trkS2_clamp 0 t p.1.1) t p.1.2 =
      trkA4_end Φ p.2 p.1.1 t p.1.2
    rw [trkS2_clamp_eq ht0 (Ioc_subset_Icc_self hp)]
  exact huncurry.congr hae_eq

end VPFPChaos.Tracking.A4
