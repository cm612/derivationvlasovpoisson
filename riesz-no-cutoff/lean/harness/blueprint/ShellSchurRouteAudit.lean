module

public import RieszChaos.ProofsB.TimeIntegralKernel
public import RieszChaos.ProofsB.PulledBackJointIntegrable
public import RieszChaos.ProofsB.JointMeasurable
public import RieszChaos.ProofsB.KernelNorm
public import RieszChaos.ProofsB.UniformPulledBack
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import RieszChaos.Infra.Asymptotics

/-!
# Audit of the direct uniform-Schur route to `ShellKernelBound`

This file records what can and cannot be obtained in Lean for the alternative
route through the existing uniform Schur bounds of `UniformPulledBack.lean`
and `RowBound.lean`, without the dyadic-space / two-time visit estimate.

Main results:

* `audit_timeKernel_row_col_le` and
  `audit_pulledBack_timeIntegrated_row_col_bound`: a uniform Schur `L¹`
  row/column bound `C` on `K_t` transfers to the pointwise time-integrated
  kernel with constant `C * (b - a)` (so `O(s)` on `[0,s]`), not `O(√s)`.
* `audit_row_sq_implies_hs`: a uniform row `L²` bound `R` on a kernel on a
  probability space does imply `IsHilbertSchmidtKernel` and
  `kernelHSNormSq ≤ R.toReal` (the "row L² suffices" comparison).
* `audit_uniformSchur_not_imply_HS` and `audit_not_hs`: uniform `L¹`
  Schur bounds alone do not imply Hilbert--Schmidt membership, even for a
  time-constant jointly measurable kernel on a probability space; hence the
  direct Schur route cannot replace the dyadic `L²` shell estimate.
* `audit_integrableOn_ball_rieszKernel_sq_iff` and
  `audit_direct_one_time_shell_summable_iff`: the instantaneous Riesz kernel
  `|x|^{-α}` on `ℝ³` is locally `L²` iff `α < 3/2`, and the one-time dyadic
  shell exponent `3 - 2α` is summable iff `α < 3/2`; the two-time exponent
  `4 - 2α` is summable for every `α < 2` (in particular on the frozen range
  `1 < α ≤ maxSubcriticalAlpha = 1927/1000`, which straddles `3/2`).

Dependencies: the file imports existing definition/proof modules of the
repository (`TimeIntegralKernel`, `PulledBackJointIntegrable`, `JointMeasurable`,
`KernelNorm`, `UniformPulledBack`) because the repository does not separate
definitions from statements; the audit results themselves only use the frozen
definitions `pulledBackKernel`, `timeIntegratedKernel`, `vlasovMeasure`,
`rieszKernel`, `Pos`, and standard Mathlib.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace
open RieszChaos RieszChaos.Proofs
open ProbabilityTheory

namespace RieszChaos.ProofsB



private theorem aeStronglyMeasurable_section_x
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℝ → X → X → ℝ}
    (hKm : AEStronglyMeasurable (fun q : ℝ × (X × X) => K q.1 q.2.1 q.2.2)
      (ν.prod (μ.prod μ))) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable (fun p : ℝ × X => K p.1 x p.2) (ν.prod μ) := by
  let e1 : X × (ℝ × X) ≃ᵐ (ℝ × X) × X := MeasurableEquiv.prodComm
  let e2 : (ℝ × X) × X ≃ᵐ ℝ × (X × X) := MeasurableEquiv.prodAssoc
  let e3 : ℝ × (X × X) ≃ᵐ ℝ × (X × X) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.prodComm)
  let e : X × (ℝ × X) ≃ᵐ ℝ × (X × X) := (e1.trans e2).trans e3
  have hmp1 : MeasurePreserving e1 (μ.prod (ν.prod μ)) ((ν.prod μ).prod μ) :=
    Measure.measurePreserving_swap (μ := μ) (ν := ν.prod μ)
  have hmp2 : MeasurePreserving e2 ((ν.prod μ).prod μ) (ν.prod (μ.prod μ)) :=
    MeasureTheory.measurePreserving_prodAssoc ν μ μ
  have hmp3 : MeasurePreserving e3 (ν.prod (μ.prod μ)) (ν.prod (μ.prod μ)) :=
    (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hmp : MeasurePreserving e (μ.prod (ν.prod μ)) (ν.prod (μ.prod μ)) :=
    hmp3.comp (hmp2.comp hmp1)
  have hcomp : AEStronglyMeasurable (fun q : X × (ℝ × X) => K (e q).1 (e q).2.1 (e q).2.2)
      (μ.prod (ν.prod μ)) := hKm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hfun : (fun q : X × (ℝ × X) => K (e q).1 (e q).2.1 (e q).2.2) =
      fun q : X × (ℝ × X) => K q.2.1 q.1 q.2.2 := by
    funext q
    rfl
  have hcomp' : AEStronglyMeasurable (fun q : X × (ℝ × X) => K q.2.1 q.1 q.2.2)
      (μ.prod (ν.prod μ)) := hfun ▸ hcomp
  exact hcomp'.prodMk_left

private theorem aeStronglyMeasurable_swap_kernel
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℝ → X → X → ℝ}
    (hKm : AEStronglyMeasurable (fun q : ℝ × (X × X) => K q.1 q.2.1 q.2.2)
      (ν.prod (μ.prod μ))) :
    AEStronglyMeasurable (fun q : ℝ × (X × X) => K q.1 q.2.2 q.2.1)
      (ν.prod (μ.prod μ)) := by
  let s : (X × X) ≃ᵐ (X × X) := MeasurableEquiv.prodComm
  have hmp_prod : MeasurePreserving s (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hmp : MeasurePreserving (fun p : ℝ × (X × X) => (p.1, s p.2))
      (ν.prod (μ.prod μ)) (ν.prod (μ.prod μ)) :=
    (MeasurePreserving.id ν).prod hmp_prod
  exact hKm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving

private theorem aeStronglyMeasurable_section_y
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℝ → X → X → ℝ}
    (hKm : AEStronglyMeasurable (fun q : ℝ × (X × X) => K q.1 q.2.1 q.2.2)
      (ν.prod (μ.prod μ))) :
    ∀ᵐ y ∂μ, AEStronglyMeasurable (fun p : ℝ × X => K p.1 p.2 y) (ν.prod μ) :=
  aeStronglyMeasurable_section_x (K := fun s a b => K s b a)
    (aeStronglyMeasurable_swap_kernel hKm)

noncomputable def audit_timeKernel {X : Type*} (K : ℝ → X → X → ℝ) (a b : ℝ) :
    X → X → ℝ :=
  fun x y => ∫ s in a..b, K s x y

theorem audit_timeKernel_row_col_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [SigmaFinite μ]
    {K : ℝ → X → X → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hKm : AEStronglyMeasurable
      (fun q : ℝ × (X × X) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    {C : ℝ≥0∞}
    (hrow : ∀ᵐ s ∂(volume.restrict (Set.uIoc a b)), ∀ x : X,
      ∫⁻ y, ‖K s x y‖ₑ ∂μ ≤ C)
    (hcol : ∀ᵐ s ∂(volume.restrict (Set.uIoc a b)), ∀ y : X,
      ∫⁻ x, ‖K s x y‖ₑ ∂μ ≤ C) :
    (∀ᵐ x ∂μ, ∫⁻ y, ‖audit_timeKernel K a b x y‖ₑ ∂μ ≤
      C * ENNReal.ofReal (b - a)) ∧
    (∀ᵐ y ∂μ, ∫⁻ x, ‖audit_timeKernel K a b x y‖ₑ ∂μ ≤
      C * ENNReal.ofReal (b - a)) := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  have hvol : ν Set.univ = ENNReal.ofReal (b - a) := by
    simp only [ν, Measure.restrict_apply_univ, Real.volume_uIoc,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  have hInt : ∀ (x y : X), audit_timeKernel K a b x y =
      ∫ s, K s x y ∂ν := by
    intro x y
    simp only [audit_timeKernel, ν]
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc (fun s => K s x y) a b volume,
      ite_eq_left hab, one_smul]
  have hrow' : ∀ᵐ x ∂μ, ∫⁻ y, ‖audit_timeKernel K a b x y‖ₑ ∂μ ≤
      C * ENNReal.ofReal (b - a) := by
    filter_upwards [aeStronglyMeasurable_section_x (ν := ν) hKm] with x hx
    calc ∫⁻ y, ‖audit_timeKernel K a b x y‖ₑ ∂μ
        ≤ ∫⁻ y, ∫⁻ s, ‖K s x y‖ₑ ∂ν ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [hInt x y]
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s, ∫⁻ y, ‖K s x y‖ₑ ∂μ ∂ν := by
          apply lintegral_lintegral_swap
          have hun : AEMeasurable
              (Function.uncurry (fun (y : X) (s : ℝ) => ‖K s x y‖ₑ)) (μ.prod ν) := by
            have h := hx.eNorm.comp_quasiMeasurePreserving
              (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
            convert h using 1
            funext p
            rfl
          exact hun
      _ ≤ ∫⁻ s, C ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hrow] with s hs
          exact hs x
      _ = C * ENNReal.ofReal (b - a) := by
          rw [lintegral_const, hvol]
  have hcol' : ∀ᵐ y ∂μ, ∫⁻ x, ‖audit_timeKernel K a b x y‖ₑ ∂μ ≤
      C * ENNReal.ofReal (b - a) := by
    filter_upwards [aeStronglyMeasurable_section_y (ν := ν) hKm] with y hy
    calc ∫⁻ x, ‖audit_timeKernel K a b x y‖ₑ ∂μ
        ≤ ∫⁻ x, ∫⁻ s, ‖K s x y‖ₑ ∂ν ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [hInt x y]
          exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s, ∫⁻ x, ‖K s x y‖ₑ ∂μ ∂ν := by
          apply lintegral_lintegral_swap
          have hun : AEMeasurable
              (Function.uncurry (fun (x : X) (s : ℝ) => ‖K s x y‖ₑ)) (μ.prod ν) := by
            have h := hy.eNorm.comp_quasiMeasurePreserving
              (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
            convert h using 1
            funext p
            rfl
          exact hun
      _ ≤ ∫⁻ s, C ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hcol] with s hs
          exact hs y
      _ = C * ENNReal.ofReal (b - a) := by
          rw [lintegral_const, hvol]
  exact ⟨hrow', hcol'⟩

theorem audit_pulledBack_timeIntegrated_row_col_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ENNReal, C < ⊤ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) t,
        (∀ᵐ z ∂(vlasovMeasure f 0),
          ∫⁻ z', ‖timeIntegratedKernel (pulledBackKernel α f Φ) 0 s z z'‖ₑ
            ∂(vlasovMeasure f 0) ≤ C * ENNReal.ofReal s) ∧
        (∀ᵐ z' ∂(vlasovMeasure f 0),
          ∫⁻ z, ‖timeIntegratedKernel (pulledBackKernel α f Φ) 0 s z z'‖ₑ
            ∂(vlasovMeasure f 0) ≤ C * ENNReal.ofReal s) := by
  obtain ⟨C, hCtop, hC⟩ := pulledBackKernel_uniform_schur hbase hα hframe
  have : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  refine ⟨C, hCtop, fun s hs => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hsProf : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
  have hab : (0 : ℝ) ≤ s := hs.1
  have hKm := aeStronglyMeasurable_pulledBackKernel_joint hbase hα hframe h0 hsProf
  have hrow : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 s)), ∀ z : Phase,
      ∫⁻ z', ‖pulledBackKernel α f Φ r z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Set.uIoc_of_le hab] at hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) s := Set.Ioc_subset_Icc_self hr
    have hrProf : r ∈ profileTimeInterval T :=
      ⟨hrIcc.1, by linarith [hrIcc.2, hs.2, ht.2]⟩
    exact fun z => (hC r hrProf z).1
  have hcol : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 s)), ∀ z' : Phase,
      ∫⁻ z, ‖pulledBackKernel α f Φ r z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [Set.uIoc_of_le hab] at hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) s := Set.Ioc_subset_Icc_self hr
    have hrProf : r ∈ profileTimeInterval T :=
      ⟨hrIcc.1, by linarith [hrIcc.2, hs.2, ht.2]⟩
    exact fun z' => (hC r hrProf z').2 z'
  have hres := audit_timeKernel_row_col_le (μ := vlasovMeasure f 0)
    (K := pulledBackKernel α f Φ) (a := 0) (b := s) hab hKm hrow hcol
  have hEq : audit_timeKernel (pulledBackKernel α f Φ) 0 s =
      timeIntegratedKernel (pulledBackKernel α f Φ) 0 s := rfl
  simpa [hEq] using hres

theorem audit_row_sq_implies_hs
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ}
    (hKm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ ≤ R) :
    IsHilbertSchmidtKernel μ K ∧ kernelHSNormSq μ K ≤ R.toReal := by
  have hprod_meas : AEMeasurable (fun p : X × X => ‖K p.1 p.2‖ₑ ^ 2) (μ.prod μ) :=
    hKm.eNorm.pow_const 2
  have hlin : ∫⁻ p : X × X, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) ≤ R := by
    rw [lintegral_prod (fun p : X × X => ‖K p.1 p.2‖ₑ ^ 2) hprod_meas]
    calc ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ ∂μ
        ≤ ∫⁻ x, R ∂μ := lintegral_mono_ae hrow
      _ = R := by rw [lintegral_const, measure_univ, mul_one]
  have hfin : HasFiniteIntegral (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)]
    have he : ∀ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) = ‖K p.1 p.2‖ₑ ^ 2 := by
      intro p
      exact (op_enorm_sq (K p.1 p.2)).symm
    simp only [he]
    exact lt_of_le_of_lt hlin (lt_top_iff_ne_top.mpr hR)
  have hker : IsHilbertSchmidtKernel μ K := by
    unfold IsHilbertSchmidtKernel
    rw [memLp_two_iff_integrable_sq (by simpa [Function.uncurry] using hKm)]
    refine ⟨?_, ?_⟩
    · exact hKm.pow 2
    · simpa [Function.uncurry] using hfin
  refine ⟨hker, ?_⟩
  have hint_sq : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hker.integrable_sq
  have hof : ENNReal.ofReal (kernelHSNormSq μ K) =
      ∫⁻ p : X × X, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) := by
    unfold kernelHSNormSq
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun p => sq_nonneg _)]
    apply lintegral_congr
    intro p
    exact (op_enorm_sq (K p.1 p.2)).symm
  have hle : ENNReal.ofReal (kernelHSNormSq μ K) ≤ R := by rw [hof]; exact hlin
  rwa [ENNReal.ofReal_le_iff_le_toReal hR] at hle




lemma audit_finrank_Pos : Module.finrank ℝ Pos = 3 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
  rw [finrank_euclideanSpace]
  simp

theorem audit_integrableOn_ball_rieszKernel_sq_iff {α : ℝ} :
    IntegrableOn (fun x : Pos => ‖rieszKernel α x‖ ^ 2) (Metric.ball (0 : Pos) 1) volume
      ↔ α < 3 / 2 := by
  have hEq : (fun x : Pos => ‖rieszKernel α x‖ ^ 2)
      =ᵐ[volume.restrict (Metric.ball (0 : Pos) 1)]
        fun x : Pos => ‖x‖ ^ (-(2 * α)) := by
    have h0all : ∀ᵐ x ∂(volume : Measure Pos), x ≠ 0 := by
      rw [ae_iff]
      simp
    have h0 : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Pos) 1)), x ≠ 0 :=
      ae_restrict_of_ae h0all
    filter_upwards [ae_restrict_mem measurableSet_ball, h0] with x hx hxne
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    rw [norm_rieszKernel α hxne]
    calc (‖x‖ ^ (-α)) ^ 2 = ‖x‖ ^ (-α) * ‖x‖ ^ (-α) := by ring
      _ = ‖x‖ ^ (-α + -α) := by rw [← Real.rpow_add hpos]
      _ = ‖x‖ ^ (-(2 * α)) := by congr 1; ring
  have h1 : IntegrableOn (fun x : Pos => ‖rieszKernel α x‖ ^ 2)
        (Metric.ball (0 : Pos) 1) volume ↔
      IntegrableOn (fun x : Pos => ‖x‖ ^ (-(2 * α))) (Metric.ball (0 : Pos) 1) volume := by
    unfold IntegrableOn
    constructor
    · intro h
      exact h.congr hEq
    · intro h
      exact h.congr hEq.symm
  rw [h1]
  have hrad := MeasureTheory.integrableOn_fun_norm_addHaar (μ := (volume : Measure Pos))
    (f := fun y : ℝ => y ^ (-(2 * α))) (r := 1)
  have hrad' : IntegrableOn (fun x : Pos => ‖x‖ ^ (-(2 * α)))
        (Metric.ball (0 : Pos) 1) volume ↔
      IntegrableOn (fun y : ℝ => y ^ (2 : ℝ) * y ^ (-(2 * α))) (Set.Ioo 0 1) volume := by
    simpa [audit_finrank_Pos, smul_eq_mul] using hrad
  rw [hrad']
  have hpow : IntegrableOn (fun y : ℝ => y ^ (2 : ℝ) * y ^ (-(2 * α))) (Set.Ioo 0 1) volume ↔
      IntegrableOn (fun y : ℝ => y ^ (2 - 2 * α)) (Set.Ioo 0 1) volume := by
    apply integrableOn_congr_fun _ measurableSet_Ioo
    intro y hy
    change y ^ (2 : ℝ) * y ^ (-(2 * α)) = y ^ (2 - 2 * α)
    rw [← Real.rpow_add hy.1]
    have hexp : (2 : ℝ) + -(2 * α) = 2 - 2 * α := by ring
    rw [hexp]
  rw [hpow, intervalIntegral.integrableOn_Ioo_rpow_iff (s := 2 - 2 * α) (t := 1) one_pos]
  constructor <;> intro h <;> linarith

theorem audit_not_integrableOn_ball_rieszKernel_sq {α : ℝ} (h : 3 / 2 ≤ α) :
    ¬ IntegrableOn (fun x : Pos => ‖rieszKernel α x‖ ^ 2) (Metric.ball (0 : Pos) 1) volume := by
  rw [audit_integrableOn_ball_rieszKernel_sq_iff]
  linarith

theorem audit_summable_dyadic_geometric (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun j : ℕ => ((2 : ℝ) ^ (-δ)) ^ j) :=
  summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith))

theorem audit_not_summable_dyadic_geometric_of_nonpos (δ : ℝ) (hδ : δ ≤ 0) :
    ¬ Summable (fun j : ℕ => ((2 : ℝ) ^ (-δ)) ^ j) := by
  intro hs
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-δ) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hge : ∀ j : ℕ, (1 : ℝ) ≤ ((2 : ℝ) ^ (-δ)) ^ j :=
    fun j => one_le_pow₀ h1
  have hlim : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hs.tendsto_atTop_zero (Eventually.of_forall hge)
  norm_num at hlim

theorem audit_direct_one_time_shell_summable_iff (α : ℝ) :
    Summable (fun j : ℕ => ((2 : ℝ) ^ (-(3 - 2 * α))) ^ j) ↔ α < 3 / 2 := by
  constructor
  · intro hs
    by_contra h
    have hge : 3 / 2 ≤ α := le_of_not_gt h
    exact audit_not_summable_dyadic_geometric_of_nonpos (3 - 2 * α) (by linarith) hs
  · intro h
    exact audit_summable_dyadic_geometric (3 - 2 * α) (by linarith)

theorem audit_two_time_shell_summable_of_lt_two {α : ℝ} (hα : α < 2) :
    Summable (fun j : ℕ => ((2 : ℝ) ^ (-(4 - 2 * α))) ^ j) :=
  audit_summable_dyadic_geometric (4 - 2 * α) (by linarith)

theorem audit_maxSubcriticalAlpha_lt_two : maxSubcriticalAlpha < 2 := by
  unfold maxSubcriticalAlpha
  norm_num

theorem audit_three_halves_lt_maxSubcriticalAlpha : (3 : ℝ) / 2 < maxSubcriticalAlpha := by
  unfold maxSubcriticalAlpha
  norm_num




noncomputable def audit_halfUnit : unitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩

lemma audit_halfUnit_val : (audit_halfUnit : ℝ) = 1 / 2 := rfl

noncomputable def audit_geomMeasure : Measure ℕ := geometricMeasure (p := audit_halfUnit)

noncomputable def audit_weight (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (n + 1)

noncomputable def audit_kernel (_t : ℝ) (n m : ℕ) : ℝ :=
  if n = m then (audit_weight n)⁻¹ else 0

lemma audit_p_ne_zero : audit_halfUnit ≠ 0 := by
  intro h
  have hv := congrArg (fun x : unitInterval => (x : ℝ)) h
  rw [audit_halfUnit_val] at hv
  norm_num at hv

lemma audit_weight_pos (n : ℕ) : 0 < audit_weight n := by
  unfold audit_weight
  positivity

lemma audit_weight_eq (k : ℕ) :
    (1 - (audit_halfUnit : ℝ)) ^ k * (audit_halfUnit : ℝ) = audit_weight k := by
  rw [audit_halfUnit_val]
  unfold audit_weight
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, pow_succ]

private lemma enorm_sq_eq_ofReal_sq (a : ℝ) :
    ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

private lemma ofReal_smul_ofReal {a b : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a • ENNReal.ofReal b = ENNReal.ofReal (a * b) := by
  rw [smul_eq_mul, ← ENNReal.ofReal_mul ha]

lemma audit_geom_singleton (n : ℕ) :
    audit_geomMeasure {n} = ENNReal.ofReal (audit_weight n) := by
  unfold audit_geomMeasure
  rw [geometricMeasure_singleton audit_p_ne_zero n]
  rw [audit_weight_eq]

lemma audit_row_lintegral (t : ℝ) (n : ℕ) :
    ∫⁻ m, ‖audit_kernel t n m‖ₑ ∂audit_geomMeasure = 1 := by
  unfold audit_geomMeasure
  rw [geometricMeasure_eq audit_p_ne_zero, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      ∫⁻ m, ‖audit_kernel t n m‖ₑ
        ∂(ENNReal.ofReal ((1 - (audit_halfUnit : ℝ)) ^ k * (audit_halfUnit : ℝ)) •
          Measure.dirac k) =
        if n = k then (1 : ℝ≥0∞) else 0 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac]
    unfold audit_kernel
    by_cases hkn : n = k
    · subst k
      simp only [ite_true]
      rw [audit_weight_eq n, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (inv_pos.mpr (audit_weight_pos n))]
      rw [ofReal_smul_ofReal (audit_weight_pos n).le]
      have hmul : audit_weight n * (audit_weight n)⁻¹ = 1 :=
        mul_inv_cancel₀ (ne_of_gt (audit_weight_pos n))
      rw [hmul, ENNReal.ofReal_one]
    · have hnk : ¬ n = k := hkn
      simp [hnk]
  simp_rw [hterm]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    have hkn : ¬ n = k := fun h => hk h.symm
    simp [hkn]

lemma audit_inner_sq_lintegral (t : ℝ) (n : ℕ) :
    ∫⁻ m, ‖audit_kernel t n m‖ₑ ^ 2 ∂audit_geomMeasure = ENNReal.ofReal (audit_weight n)⁻¹ := by
  unfold audit_geomMeasure
  rw [geometricMeasure_eq audit_p_ne_zero, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      ∫⁻ m, ‖audit_kernel t n m‖ₑ ^ 2
        ∂(ENNReal.ofReal ((1 - (audit_halfUnit : ℝ)) ^ k * (audit_halfUnit : ℝ)) •
          Measure.dirac k) =
        if n = k then ENNReal.ofReal (audit_weight n)⁻¹ else 0 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac]
    unfold audit_kernel
    by_cases hkn : n = k
    · subst k
      simp only [ite_true]
      rw [enorm_sq_eq_ofReal_sq, audit_weight_eq n,
        ofReal_smul_ofReal (audit_weight_pos n).le]
      have hwne : audit_weight n ≠ 0 := ne_of_gt (audit_weight_pos n)
      have hmul : audit_weight n * (audit_weight n)⁻¹ ^ 2 = (audit_weight n)⁻¹ := by
        field_simp [hwne]
      rw [hmul]
    · have hnk : ¬ n = k := hkn
      simp [hnk]
  simp_rw [hterm]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    have hkn : ¬ n = k := fun h => hk h.symm
    simp [hkn]

lemma audit_inner_sq_lintegral_top (t : ℝ) :
    ∫⁻ n, ∫⁻ m, ‖audit_kernel t n m‖ₑ ^ 2 ∂audit_geomMeasure ∂audit_geomMeasure = ⊤ := by
  simp_rw [audit_inner_sq_lintegral]
  unfold audit_geomMeasure
  rw [geometricMeasure_eq audit_p_ne_zero, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      ∫⁻ n, ENNReal.ofReal (audit_weight n)⁻¹
        ∂(ENNReal.ofReal ((1 - (audit_halfUnit : ℝ)) ^ k * (audit_halfUnit : ℝ)) •
          Measure.dirac k) = 1 := by
    intro k
    rw [lintegral_smul_measure, lintegral_dirac]
    rw [audit_weight_eq k, ofReal_smul_ofReal (audit_weight_pos k).le]
    have hmul : audit_weight k * (audit_weight k)⁻¹ = 1 :=
      mul_inv_cancel₀ (ne_of_gt (audit_weight_pos k))
    rw [hmul, ENNReal.ofReal_one]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

lemma audit_kernel_symm (t : ℝ) (n m : ℕ) :
    audit_kernel t n m = audit_kernel t m n := by
  unfold audit_kernel
  by_cases h : n = m
  · subst h
    simp
  · have h' : ¬ m = n := fun hnm => h hnm.symm
    simp [h, h']

lemma audit_not_hs (t : ℝ) :
    ¬ IsHilbertSchmidtKernel audit_geomMeasure (audit_kernel t) := by
  unfold IsHilbertSchmidtKernel
  have hmeas : AEStronglyMeasurable (Function.uncurry (audit_kernel t))
      (audit_geomMeasure.prod audit_geomMeasure) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  intro hint
  have hfin := hint.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)] at hfin
  have hlin : ∫⁻ p : ℕ × ℕ,
      ENNReal.ofReal (Function.uncurry (audit_kernel t) p ^ 2)
        ∂(audit_geomMeasure.prod audit_geomMeasure) = ⊤ := by
    have hEq : (fun p : ℕ × ℕ => ENNReal.ofReal (Function.uncurry (audit_kernel t) p ^ 2))
        = fun p : ℕ × ℕ => ‖audit_kernel t p.1 p.2‖ₑ ^ 2 := by
      funext p
      rw [enorm_sq_eq_ofReal_sq]
      rfl
    rw [hEq]
    have hprod_ae : AEMeasurable
        (fun p : ℕ × ℕ => ‖audit_kernel t p.1 p.2‖ₑ ^ 2)
        (audit_geomMeasure.prod audit_geomMeasure) :=
      (measurable_of_countable _).aemeasurable.pow_const 2
    rw [lintegral_prod _ hprod_ae]
    exact audit_inner_sq_lintegral_top t
  rw [hlin] at hfin
  exact lt_irrefl ⊤ hfin

theorem audit_uniformSchur_not_imply_HS :
    ∃ (μ : Measure ℕ), IsProbabilityMeasure μ ∧
      ∃ (K : ℕ → ℕ → ℝ),
        (∀ n : ℕ, ∫⁻ m : ℕ, ‖K n m‖ₑ ∂μ ≤ 1) ∧
        (∀ m : ℕ, ∫⁻ n : ℕ, ‖K n m‖ₑ ∂μ ≤ 1) ∧
        ¬ IsHilbertSchmidtKernel μ K := by
  refine ⟨audit_geomMeasure, ProbabilityTheory.isProbabilityMeasure_geometricMeasure,
    audit_kernel 0, ?_, ?_, audit_not_hs 0⟩
  · intro n
    exact le_of_eq (audit_row_lintegral 0 n)
  · intro m
    have hsym : (fun n : ℕ => ‖audit_kernel 0 n m‖ₑ) =
        fun n : ℕ => ‖audit_kernel 0 m n‖ₑ := by
      funext n
      rw [audit_kernel_symm 0 n m]
    simp_rw [hsym]
    exact le_of_eq (audit_row_lintegral 0 m)



theorem audit_timeKernel_constant_not_hs :
    ¬ IsHilbertSchmidtKernel audit_geomMeasure (audit_timeKernel (audit_kernel) 0 1) := by
  have hEq : audit_timeKernel (audit_kernel) 0 1 = audit_kernel 0 := by
    funext n m
    unfold audit_timeKernel audit_kernel
    simp
  rw [hEq]
  exact audit_not_hs 0

end RieszChaos.ProofsB
