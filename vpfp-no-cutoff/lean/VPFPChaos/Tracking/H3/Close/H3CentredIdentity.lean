module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.F2.BiasRefData
public import VPFPChaos.Tracking.H3.Close.Kernel
public import VPFPChaos.Tracking.H3.Close.H3UniformMoments
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Map

/-!
# H3 centred identity and the centred mean

This module isolates the analytic centred identity of the H3 block as a
standalone proposition `trkH3Close_CentredIdentity` and derives from it the
first-moment part of `trkH3Close_MomentInput`: integrability of
`(u 0 - m_t) f_in`, the equality `∫ u 0 f_in = m_t`, and vanishing of the
centred mean.  The general Dynkin lemma proving the identity is the chief's
responsibility; nothing here duplicates it.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.F2
open VPFPChaos.Tracking.S2

/-- **H3 centred identity.**  For every backward test `u` satisfying the
repaired predicate `trkH3_Backward` with terminal value `J_a(y0, ·, jc0)`,
the initial value is the expectation of `J_a` along the canonical fixed-noise
reference flow started at `z` at time `0` and evaluated at time `t`. -/
def trkH3Close_CentredIdentity : Prop :=
  ∀ (T C₀ m κ ν C₀' : ℝ) (N : ℕ) (hT : 0 < T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hN : 2 ≤ N),
  ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
    (hD : trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ) →
  ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
  ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
    trkH3_Backward ν t E u Gfun →
  ∀ (φ : Pos → ℝ), trkH3_Mollifier φ →
  ∀ (y0 : Pos) (jc0 : Fin 3),
    (∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) →
  ∀ z : Phase,
    u 0 z = ∫ w : C(ℝ≥0, Pos),
      trkH3_Ja φ (trkH3_a N) y0
        (trkS2_flowMap (trkP3_RefData_s2Field hD) hT.le hν0 w 0 t z).1 jc0 ∂W

/-- Integrals against `initialMeasure fIn` are integrals against `fIn dz`. -/
lemma trkH3Cent_integral_initialMeasure (fIn g : Phase → ℝ)
    (hf : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) :
    (∫ z : Phase, g z ∂(initialMeasure fIn)) =
      ∫ z : Phase, fIn z * g z := by
  unfold initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_ofReal (hnn z), smul_eq_mul]
  · exact (ENNReal.measurable_ofReal.comp hf)
  · exact ae_of_all _ fun z => ENNReal.ofReal_lt_top

/-- A probability density `fIn` has Lebesgue integral one. -/
lemma trkH3Cent_integral_fIn_eq_one {fIn : Phase → ℝ} (hfIn_int : Integrable fIn volume)
    (hnn : ∀ z, 0 ≤ fIn z)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) :
    (∫ z : Phase, fIn z) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal hfIn_int (ae_of_all _ hnn)
  rw [hmass] at h
  have h2 := congrArg ENNReal.toReal h
  have h3 : 0 ≤ ∫ z : Phase, fIn z := integral_nonneg hnn
  simpa [ENNReal.toReal_ofReal h3] using h2

set_option maxHeartbeats 800000 in
/-- The fixed-noise flow map endpoint is continuous in `(noise, initial phase)`
at fixed time `t`. -/
lemma trkH3Cent_flowMap_continuous
    {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} {hField : trkS2_FieldData T C₀ E}
    (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      (trkS2_flowMap hField hT hν0 q.1 0 t q.2).1) := by
  have hcont := VPFPChaos.Tracking.S3.trkS3_refPath_continuous_eval hField hT hν0 hν1 ht
  have hfst : Continuous (fun q : C(ℝ≥0, Pos) × Phase =>
      (VPFPChaos.Tracking.S3.trkS3_refPath hField hT hν0 q.1 q.2 t).1) :=
    continuous_fst.comp hcont
  refine hfst.congr fun q => ?_
  simp only [VPFPChaos.Tracking.S3.trkS3_refPath_eq_flowMap hField hT hν0 q.1 q.2 ht]

set_option maxHeartbeats 800000 in
/-- **Mean from the centred identity.**  Under the centred identity,
`∫ u 0 f_in = m_t`. -/
theorem trkH3Cent_integral_mul_eq_m
    (hCent : trkH3Close_CentredIdentity)
    {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hN : 2 ≤ N)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun)
    {y0 : Pos} {jc0 : Fin 3}
    (hJa : ∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0) :
    (∫ z : Phase, u 0 z * fIn z) =
      trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0 := by
  classical
  have ha : 0 < trkH3_a N := trkH3_a_pos hN
  let g : Phase × C(ℝ≥0, Pos) → ℝ := fun p =>
    trkH3_Ja φ (trkH3_a N) y0
      (trkS2_flowMap (trkP3_RefData_s2Field hD) hT.le hν0 p.2 0 t p.1).1 jc0
  -- The centred identity, integrated against the initial law.
  have hcent_z : ∀ z : Phase,
      u 0 z = ∫ w : C(ℝ≥0, Pos), g (z, w) ∂W := by
    intro z
    exact hCent T C0 m κ ν C₀' N hT hν0 hν1 hN fIn W E γ hD
      t ht u Gfun hB φ hφ y0 jc0 hJa z
  -- Measurability and boundedness of `g` on the product space.
  have hX_cont : Continuous (fun p : Phase × C(ℝ≥0, Pos) =>
      (trkS2_flowMap (trkP3_RefData_s2Field hD) hT.le hν0 p.2 0 t p.1).1) := by
    have hcont := VPFPChaos.Tracking.S3.trkS3_refPath_continuous_eval
      (trkP3_RefData_s2Field hD) hT.le hν0 hν1 ht
    have hcomp : Continuous (fun p : Phase × C(ℝ≥0, Pos) => (p.2, p.1)) :=
      continuous_snd.prodMk continuous_fst
    have h := hcont.comp hcomp
    refine (continuous_fst.comp h).congr fun p => ?_
    simp only [Function.comp_apply]
    rw [VPFPChaos.Tracking.S3.trkS3_refPath_eq_flowMap
      (trkP3_RefData_s2Field hD) hT.le hν0 p.2 p.1 ht]
  have hg_cont : Continuous g :=
    (trkH3M7_Ja_continuous hφ ha y0 jc0).comp hX_cont
  obtain ⟨CJ, hCJ0, hCJ⟩ := trkH3M7_Ja_bound hφ
  let M : ℝ := CJ * (trkH3_a N) ^ (-(2 : ℝ))
  have hM0 : 0 ≤ M := mul_nonneg hCJ0 (Real.rpow_nonneg ha.le _)
  have hg_bound : ∀ p, ‖g p‖ ≤ M := fun p => by
    dsimp [g, M]
    exact hCJ (trkH3_a N) ha y0 _ jc0
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hInt : Integrable g ((initialMeasure fIn).prod W) :=
    Integrable.of_bound hg_cont.measurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall hg_bound)
  -- Rewrite `∫ u 0 f_in` through `initialMeasure` and Fubini.
  have hInitSwap :
      (∫ z : Phase, (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) * fIn z)
        = ∫ z : Phase, (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) ∂(initialMeasure fIn) := by
    rw [trkH3Cent_integral_initialMeasure fIn
      (fun z : Phase => ∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) hD.measurable hD.nonneg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) * fIn z =
      fIn z * (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W)
    exact mul_comm _ _
  have hFub :
      (∫ z : Phase, (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) ∂(initialMeasure fIn))
        = ∫ p : Phase × C(ℝ≥0, Pos), g p ∂((initialMeasure fIn).prod W) :=
    (integral_prod g hInt).symm
  -- Almost sure agreement of the reference path with the fixed-noise flow.
  have hFlowEq : ∀ᵐ p ∂(oneLaw fIn W),
      g p = trkH3_Ja φ (trkH3_a N) y0 (γ p t).1 jc0 := by
    filter_upwards [VPFPChaos.Tracking.F2.trkP3_RefData_eq_refPath hT hD hν0] with p hp
    have hpt := hp t ht
    have hfm : VPFPChaos.Tracking.S3.trkS3_refPath (trkP3_RefData_s2Field hD)
          hT.le hν0 p.2 p.1 t
        = trkS2_flowMap (trkP3_RefData_s2Field hD) hT.le hν0 p.2 0 t p.1 :=
      VPFPChaos.Tracking.S3.trkS3_refPath_eq_flowMap
        (trkP3_RefData_s2Field hD) hT.le hν0 p.2 p.1 ht
    dsimp [g]
    rw [hpt, hfm]
  have hflowInt :
      (∫ p : Phase × C(ℝ≥0, Pos), g p ∂((initialMeasure fIn).prod W))
        = ∫ p : Phase × C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0 (γ p t).1 jc0 ∂(oneLaw fIn W) :=
    integral_congr_ae hFlowEq
  -- Pushforward to the reference spatial law.
  have hrho_ae : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
      (oneLaw fIn W) :=
    continuous_fst.measurable.comp_aemeasurable (hD.aemeasurable t ht)
  have hrho_int :
      (∫ p : Phase × C(ℝ≥0, Pos), trkH3_Ja φ (trkH3_a N) y0 (γ p t).1 jc0
          ∂(oneLaw fIn W))
        = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0 := by
    have hmap' : (∫ x : Pos, trkH3_Ja φ (trkH3_a N) y0 x jc0
          ∂((oneLaw fIn W).map fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1))
        = ∫ p : Phase × C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0 (γ p t).1 jc0 ∂(oneLaw fIn W) :=
      integral_map hrho_ae (trkH3M7_Ja_continuous hφ ha y0 jc0).aestronglyMeasurable
    calc (∫ p : Phase × C(ℝ≥0, Pos),
            trkH3_Ja φ (trkH3_a N) y0 (γ p t).1 jc0 ∂(oneLaw fIn W))
        = ∫ x : Pos, trkH3_Ja φ (trkH3_a N) y0 x jc0
            ∂((oneLaw fIn W).map fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1) := hmap'.symm
      _ = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0 := rfl
  calc (∫ z : Phase, u 0 z * fIn z)
      = ∫ z : Phase, (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) * fIn z := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change u 0 z * fIn z = (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) * fIn z
        rw [hcent_z z]
    _ = ∫ z : Phase, (∫ w : C(ℝ≥0, Pos), g (z, w) ∂W) ∂(initialMeasure fIn) := hInitSwap
    _ = ∫ p : Phase × C(ℝ≥0, Pos), g p ∂((initialMeasure fIn).prod W) := hFub
    _ = ∫ p : Phase × C(ℝ≥0, Pos),
          trkH3_Ja φ (trkH3_a N) y0 (γ p t).1 jc0 ∂(oneLaw fIn W) := hflowInt
    _ = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0 := hrho_int

/-- **First-moment integrability and mean equality from the centred identity.** -/
theorem trkH3Cent_centred_mean_of_centred
    (hCent : trkH3Close_CentredIdentity)
    {T C0 m κ ν C₀' : ℝ} {N : ℕ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hN : 2 ≤ N)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun)
    {y0 : Pos} {jc0 : Fin 3}
    (hJa : ∀ z : Phase, u t z = trkH3_Ja φ (trkH3_a N) y0 z.1 jc0)
    {mfun : ℝ → ℝ}
    (hmf : ∀ r ∈ Icc (0 : ℝ) T,
      mfun r = trkH3_m φ (trkH3_a N) fIn W γ r y0 jc0) :
    Integrable (fun z : Phase => (u 0 z - mfun t) * fIn z) volume ∧
      (∫ z : Phase, (u 0 z - mfun t) * fIn z = 0) := by
  classical
  have hmean := trkH3Cent_integral_mul_eq_m hCent hT hm hκ hν0 hν1 hN hφ hD ht hB hJa
  have hf_int : Integrable fIn volume := trkH3CloseU_trkH3_fIn_integrable hD hm hκ
  obtain ⟨Mu, hMu⟩ := hB.u_bounded
  have hu_bdd : ∀ z : Phase, ‖u 0 z‖ ≤ Mu := fun z => by
    have h := hMu 0 ⟨le_rfl, ht.1⟩ z
    simpa [Real.norm_eq_abs] using h
  have hu_meas : AEStronglyMeasurable (fun z : Phase => u 0 z) volume := by
    have hcd : ContDiff ℝ 3 (u 0) := hB.contDiff_z 0 ⟨le_rfl, ht.1⟩
    exact hcd.continuous.measurable.aestronglyMeasurable
  have hu_fin : Integrable (fun z : Phase => u 0 z * fIn z) volume :=
    hf_int.bdd_mul hu_meas (Filter.Eventually.of_forall hu_bdd)
  have hm_fin : Integrable (fun z : Phase => mfun t * fIn z) volume := by
    have h := hf_int.mul_const (mfun t)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    ring
  have hsub_fin : Integrable (fun z : Phase => (u 0 z - mfun t) * fIn z) volume := by
    have h := hu_fin.sub hm_fin
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    show u 0 z * fIn z - mfun t * fIn z = (u 0 z - mfun t) * fIn z
    ring
  refine ⟨hsub_fin, ?_⟩
  have hf_one : (∫ z : Phase, fIn z) = 1 :=
    trkH3Cent_integral_fIn_eq_one hf_int hD.nonneg hD.mass
  have hm_eq : mfun t = trkH3_m φ (trkH3_a N) fIn W γ t y0 jc0 := hmf t ht
  have hsplit : (fun z : Phase => (u 0 z - mfun t) * fIn z)
      = fun z => u 0 z * fIn z - mfun t * fIn z := by
    funext z; ring
  rw [hsplit, integral_sub hu_fin hm_fin, hmean]
  have hmul : (∫ z : Phase, mfun t * fIn z) = mfun t := by
    rw [integral_const_mul, hf_one, mul_one]
  rw [hmul, hm_eq, sub_self]

end VPFPChaos.Tracking.H3Close
