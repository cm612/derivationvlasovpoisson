module

public import VPFPChaos.Tracking.A4.A4StartUMeasurable
public import VPFPChaos.Tracking.S2.SpatialDensityMain
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A4 support: joint measurability of the velocity gradient `G(s, z)` in `(s, z)`

The backward function `u(s, z)` is jointly continuous in `(s, z)` after clamping the
starting time into `[0, t]` (dominated convergence using `trkA4_Ja_bound` and the
endpoint joint continuity `trkA4_end_continuous_clamped`).  Hence, writing
`f (s, x) v = u(s, (x, v))`, the parameterized derivative theorem
`measurable_fderiv_with_param` makes `fderiv` — and therefore the gradient
`G(s, z) = ∇_v u(s, z)` — jointly Borel measurable in `(s, z)`.

Restricting to `s ∈ Ioc 0 t` removes the clamp.  As a consequence, the weighted
`L²` slice of `G` is measurable in `s`; this is the measurability conjunct of the
energy input, with no energy estimate claimed here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2
open InnerProductSpace

/-- Joint continuity of the clamped backward function `(s, z) ↦ u(s, z)` for fixed
terminal time `t`. -/
lemma trkA4_u_continuous_clamped
    {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (y : Pos) (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Continuous (fun p : ℝ × Phase =>
      trkA4_u φ a W Φ (trkS2_clamp 0 t p.1) t y k p.2) := by
  classical
  have : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨C, hC0, hC⟩ := trkA4_Ja_bound hφ
  let F : (ℝ × Phase) → C(ℝ≥0, Pos) → ℝ := fun p w =>
    trkA4_Ja φ a y ((trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2).1) k
  have hF_meas : ∀ p : ℝ × Phase, AEStronglyMeasurable (F p) W := by
    intro p
    have hmem : trkS2_clamp 0 t p.1 ∈ Icc (0 : ℝ) t := trkS2_clamp_mem ht0 p.1
    have hae0 : AEMeasurable
        (fun w : C(ℝ≥0, Pos) => (Φ (trkS2_clamp 0 t p.1) t p.2 w) t) W :=
      hΦ.aemeasurable (trkS2_clamp 0 t p.1) t hmem.1 hmem.2 htT p.2
    have hae : AEMeasurable
        (fun w : C(ℝ≥0, Pos) => (Φ (trkS2_clamp 0 t p.1) t p.2 w t).1) W :=
      continuous_fst.measurable.comp_aemeasurable hae0
    have hae' : AEMeasurable
        (fun w : C(ℝ≥0, Pos) =>
          (trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2).1) W := by
      simpa [trkA4_end, Function.comp_def] using hae
    exact ((trkA4_Ja_continuous hφ ha y k).measurable.comp_aemeasurable
      hae').aestronglyMeasurable
  have hF_bound : ∀ p : ℝ × Phase, ∀ᵐ w ∂W, ‖F p w‖ ≤ C * a ^ (-(2 : ℝ)) := by
    intro p
    filter_upwards with w
    exact hC a ha y ((trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2).1) k
  have hbound_int : Integrable (fun _ : C(ℝ≥0, Pos) => C * a ^ (-(2 : ℝ))) W :=
    integrable_const _
  have hF_cont : ∀ᵐ w ∂W, Continuous fun p : ℝ × Phase => F p w := by
    filter_upwards with w
    have hend := trkA4_end_continuous_clamped hT hν hC₀ hE_meas hE_bdd hE_lip hΦ w ht0 htT
    have hfst : Continuous (fun p : ℝ × Phase =>
        (trkA4_end Φ w (trkS2_clamp 0 t p.1) t p.2).1) :=
      continuous_fst.comp hend
    exact (trkA4_Ja_continuous hφ ha y k).comp hfst
  have hmain := continuous_of_dominated hF_meas hF_bound hbound_int hF_cont
  simpa [F, trkA4_u, trkA4_end] using hmain

/-- Joint Borel measurability of the clamped velocity gradient
`(s, z) ↦ G(s, z) = ∇_v u(s, z)`. -/
lemma trkA4_G_measurable_clamped
    {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (y : Pos) (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Measurable (fun p : ℝ × Phase =>
      trkA4_G φ a W Φ (trkS2_clamp 0 t p.1) t y k p.2) := by
  classical
  let U : ℝ × Phase → ℝ := fun p =>
    trkA4_u φ a W Φ (trkS2_clamp 0 t p.1) t y k p.2
  have hU : Continuous U :=
    trkA4_u_continuous_clamped hφ ha hT hν hC₀ hE_meas hE_bdd hE_lip hW hΦ y k ht0 htT
  let f : (ℝ × Pos) → Pos → ℝ := fun q v => U (q.1, (q.2, v))
  have hf : Continuous (Function.uncurry f) := by
    have hmap : Continuous (fun q : (ℝ × Pos) × Pos => (q.1.1, (q.1.2, q.2))) := by
      fun_prop
    exact hU.comp hmap
  have hmeas_fd : Measurable (fun q : (ℝ × Pos) × Pos =>
      fderiv ℝ (f q.1) q.2) :=
    measurable_fderiv_with_param ℝ (f := f) hf
  have hto : Measurable (fun L : StrongDual ℝ Pos => (toDual ℝ Pos).symm L) :=
    (toDual ℝ Pos).symm.continuous.measurable
  have hcomp : Measurable (fun q : (ℝ × Pos) × Pos =>
      trkA4_G φ a W Φ (trkS2_clamp 0 t q.1.1) t y k (q.1.2, q.2)) := by
    have hrew : (fun q : (ℝ × Pos) × Pos =>
        trkA4_G φ a W Φ (trkS2_clamp 0 t q.1.1) t y k (q.1.2, q.2)) =
        (fun L : StrongDual ℝ Pos => (toDual ℝ Pos).symm L) ∘
          (fun q : (ℝ × Pos) × Pos => fderiv ℝ (f q.1) q.2) := by
      funext q
      simp [trkA4_G, gradient, f, U]
    rw [hrew]
    exact hto.comp hmeas_fd
  have hmap2 : Measurable (fun p : ℝ × Phase => ((p.1, p.2.1), p.2.2)) := by
    fun_prop
  have hres := hcomp.comp hmap2
  simpa [Function.comp_def] using hres

/-- Joint `AEMeasurable` of `G(s, z)` in `(s, z)` for `s ∈ (0, t]`. -/
theorem trkA4_G_aemeasurable_start
    {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (y : Pos) (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    AEMeasurable
      (fun p : ℝ × Phase => trkA4_G φ a W Φ p.1 t y k p.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) := by
  have hcl : AEMeasurable
      (fun p : ℝ × Phase => trkA4_G φ a W Φ (trkS2_clamp 0 t p.1) t y k p.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
    (trkA4_G_measurable_clamped hφ ha hT hν hC₀ hE_meas hE_bdd hE_lip hW hΦ
      y k ht0 htT).aemeasurable
  have hmem_ae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) t)).prod (volume : Measure Phase)),
      p.1 ∈ Ioc (0 : ℝ) t := by
    rw [Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioc (0 : ℝ) t))
      (ν := (volume : Measure Phase))
      (p := fun q : ℝ × Phase => q.1 ∈ Ioc (0 : ℝ) t)
      (show MeasurableSet {q : ℝ × Phase | q.1 ∈ Ioc (0 : ℝ) t} from
        measurableSet_Ioc.preimage measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Eventually.of_forall fun _ => hs
  refine hcl.congr ?_
  filter_upwards [hmem_ae] with p hp
  rw [trkS2_clamp_eq ht0 (Ioc_subset_Icc_self hp)]

/-- Measurability in `s` of the weighted `L²` slice of `G` on `(0, t]`. -/
theorem trkA4_G_energy_slice_aemeasurable
    {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {T C₀ ν : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) (hC₀ : 0 ≤ C₀)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (y : Pos) (k : Fin 3) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (m lam : ℝ) :
    AEMeasurable
      (fun s : ℝ =>
        ∫⁻ z : Phase,
          ENNReal.ofReal (trkA4_w m lam z) *
            ENNReal.ofReal (‖trkA4_G φ a W Φ s t y k z‖ ^ 2) ∂volume)
      (volume.restrict (Ioc (0 : ℝ) t)) := by
  have hG := trkA4_G_aemeasurable_start hφ ha hT hν hC₀ hE_meas hE_bdd hE_lip hW hΦ
    y k ht0 htT
  have hw : Measurable (fun z : Phase => trkA4_w m lam z) := by
    simpa [trkA4_w_eq_trkS2_weight] using trkS2_weight_measurable m lam
  have hw2 : Measurable (fun p : ℝ × Phase => trkA4_w m lam p.2) :=
    hw.comp measurable_snd
  have hG2 : AEMeasurable
      (fun p : ℝ × Phase => ‖trkA4_G φ a W Φ p.1 t y k p.2‖ ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
    (hG.norm.pow_const 2)
  have hf : AEMeasurable
      (fun p : ℝ × Phase =>
        ENNReal.ofReal (trkA4_w m lam p.2) *
          ENNReal.ofReal (‖trkA4_G φ a W Φ p.1 t y k p.2‖ ^ 2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) :=
    ((ENNReal.measurable_ofReal.comp hw2).aemeasurable).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable hG2)
  simpa using AEMeasurable.lintegral_prod_right' hf

end VPFPChaos.Tracking.A4
