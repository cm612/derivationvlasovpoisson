module

public import RieszChaos.ProofsB.DysonRep
public import RieszChaos.ProofsB.AdjointRepDefs
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.ProofsB.HSVolterra

/-!
# L² identification of the backward Dyson representative

This file proves that the scalar backward Dyson solution agrees a.e. with the
propagator adjoint `(U_{t,0})† φ_t`, and packages it as an
`AdjointRepresentative`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The pulled-back linearised kernel is a Schur kernel under `BaseProfile`,
`IsRieszExponent`, and a Vlasov frame, independently of any packaged
`LinearisedPropagatorData`. -/
lemma isSchurKernel_pulledBack_general
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hKm : Measurable (Function.uncurry (pulledBackKernel α f Φ t)) :=
    pr_uncurry_comp_measurable (K := linearisedKernel α f t)
      (pr_linK_measurable hbase.toC2 ht)
      (pr_flow_space_continuous hframe ht).measurable
  obtain ⟨CR, hCR, hrow, hcol⟩ := pr_pulled_bounds hbase.toC2 hα hframe ht
  exact ⟨hKm,
    ⟨CR.toNNReal, ae_of_all _ fun z =>
      (hrow z).trans (ENNReal.coe_toNNReal hCR.ne).ge⟩,
    ⟨CR.toNNReal, ae_of_all _ fun z' =>
      (hcol z').trans (ENNReal.coe_toNNReal hCR.ne).ge⟩⟩

/-- `genAct` on a bounded continuous phase function is a.e. equal to the
adjoint generator `(T_t)†` acting on its `L²` class. -/
lemma genAct_eq_adjoint_ae
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {g : Phase → ℝ} (hgL : MemLp g 2 (vlasovMeasure f 0)) :
    genAct α f D.Φ t g =ᵐ[vlasovMeasure f 0]
      ((((D.Tfam t)†) (hgL.toLp g) : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hK : IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f D.Φ t) :=
    isSchurKernel_pulledBack_general hbase hα1 hαmax D.frame ht
  have hTrep : RepresentsIntegralOperator (pulledBackKernel α f D.Φ t) (D.Tfam t) :=
    D.propagator.represents t ht
  have hrepOp : RepresentsIntegralOperator
      (transposedKernel (pulledBackKernel α f D.Φ t)) ((D.Tfam t)†) :=
    representsIntegralOperator_adjoint_proof (μ := vlasovMeasure f 0) hK hTrep
  have hrep := hrepOp (hgL.toLp g)
  filter_upwards [hrep] with z hz
  rw [genAct_eq_transposed D.frame ht g z]
  calc ∫ z' : Phase, transposedKernel (pulledBackKernel α f D.Φ t) z z' * g z'
        ∂(vlasovMeasure f 0)
      = ∫ z' : Phase, transposedKernel (pulledBackKernel α f D.Φ t) z z' *
          (hgL.toLp g : Phase → ℝ) z' ∂(vlasovMeasure f 0) := by
        refine integral_congr_ae ?_
        filter_upwards [hgL.coeFn_toLp] with z' hz'
        rw [hz']
    _ = ((((D.Tfam t)†) (hgL.toLp g) : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z :=
        hz.symm

/-- Pairing identity: integrating `ψ` against `genAct g` equals integrating
`g` against `T_t ψ`. -/
lemma inner_genAct_eq
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {g : Phase → ℝ} (hgL : MemLp g 2 (vlasovMeasure f 0))
    (ψ : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∫ z, (ψ : Phase → ℝ) z * genAct α f D.Φ t g z ∂(vlasovMeasure f 0) =
      ∫ z, g z * ((D.Tfam t ψ : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z
        ∂(vlasovMeasure f 0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hgaeeq := genAct_eq_adjoint_ae hbase hα1 hαmax D ht hgL
  let x : Lp ℝ 2 (vlasovMeasure f 0) := ((D.Tfam t)†) (hgL.toLp g)
  have h1 : ∫ z, (ψ : Phase → ℝ) z * genAct α f D.Φ t g z ∂(vlasovMeasure f 0) =
      ∫ z, (ψ : Phase → ℝ) z * (x : Phase → ℝ) z ∂(vlasovMeasure f 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hgaeeq] with z hz
    rw [hz]
  have h2 : ∫ z, (ψ : Phase → ℝ) z * (x : Phase → ℝ) z ∂(vlasovMeasure f 0) =
      ⟪ψ, x⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [mul_comm]
  have h3 : ⟪ψ, x⟫_ℝ = ⟪D.Tfam t ψ, hgL.toLp g⟫_ℝ := by
    change ⟪ψ, ((D.Tfam t)†) (hgL.toLp g)⟫_ℝ = _
    exact ContinuousLinearMap.adjoint_inner_right (D.Tfam t) ψ (hgL.toLp g)
  have h4 : ⟪D.Tfam t ψ, hgL.toLp g⟫_ℝ =
      ∫ z, ((D.Tfam t ψ : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z * g z
        ∂(vlasovMeasure f 0) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgL.coeFn_toLp] with z hz
    rw [hz]
    simp [mul_comm]
  calc ∫ z, (ψ : Phase → ℝ) z * genAct α f D.Φ t g z ∂(vlasovMeasure f 0)
      = ∫ z, (ψ : Phase → ℝ) z * (x : Phase → ℝ) z ∂(vlasovMeasure f 0) := h1
    _ = ⟪ψ, x⟫_ℝ := h2
    _ = ⟪D.Tfam t ψ, hgL.toLp g⟫_ℝ := h3
    _ = ∫ z, ((D.Tfam t ψ : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z * g z
        ∂(vlasovMeasure f 0) := h4
    _ = ∫ z, g z * ((D.Tfam t ψ : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z
        ∂(vlasovMeasure f 0) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        ring


/-- Joint continuity of `(r,z) ↦ genAct_r (dysonSol(t₀,r,·)) z` on `[0,T] × Phase`. -/
lemma continuousOn_genAct_dysonSol_fixed
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ContinuousOn (fun p : ℝ × Phase =>
      genAct α f D.Φ p.1 (fun y : Phase => dysonSol α f D.Φ φ t0 p.1 y) p.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hC⟩ :=
    dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  let G : Unit → ℝ → Phase → ℝ := fun _ r y => dysonSol α f D.Φ φ t0 r y
  have hGcont : ContinuousOn (fun q : Unit × ℝ × Phase =>
      G q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
    have hsol := dysonSol_continuous (hbase := hbase) (hα1 := hα1)
      (hαmax := hαmax) (hframe := D.frame) (φ := φ)
    have hmap : Continuous (fun q : Unit × ℝ × Phase =>
        (t0, q.2.1, q.2.2)) := by
      have h1 : Continuous (fun q : Unit × ℝ × Phase => q.2.1) :=
        continuous_fst.comp continuous_snd
      have h2 : Continuous (fun q : Unit × ℝ × Phase => q.2.2) :=
        continuous_snd.comp continuous_snd
      exact continuous_const.prodMk (h1.prodMk h2)
    refine ContinuousOn.comp
      (f := fun q : Unit × ℝ × Phase => (t0, q.2.1, q.2.2))
      (s := Set.univ ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (t := (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (g := fun q : ℝ × ℝ × Phase => dysonSol α f D.Φ φ q.1 q.2.1 q.2.2)
      hsol hmap.continuousOn ?_
    intro q hq
    exact ⟨ht0, hq.2.1, Set.mem_univ _⟩
  have hGbd : ∀ p ∈ (Set.univ : Set Unit), ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ z : Phase, |G p t z| ≤ C := by
    intro p hp t ht z
    exact hC t0 ht0 t ht z
  have hres := genAct_param_continuous_Icc (P := Unit) (S := Set.univ)
    (g := G) (A := C) hbase.toC2 hα D.frame hT0 hC0 hGcont hGbd
  have hmap2 : ContinuousOn (fun p : ℝ × Phase => ((), p.1, p.2))
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
    have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
    have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
    exact (continuous_const.prodMk (h1.prodMk h2)).continuousOn
  have hcomp := ContinuousOn.comp
    (f := fun p : ℝ × Phase => ((), p.1, p.2))
    (s := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
    (t := Set.univ ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
    (g := fun q : Unit × ℝ × Phase => genAct α f D.Φ q.2.1 (G q.1 q.2.1) q.2.2)
    hres hmap2 (fun p hp => ⟨Set.mem_univ _, hp.1, Set.mem_univ _⟩)
  simpa [Function.comp_def, G] using hcomp

/-- Uniform bound for the family `genAct_r (dysonSol(t₀,r,·))`. -/
lemma genAct_dysonSol_bound
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      ‖genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z‖ ≤ B := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hC⟩ :=
    dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  obtain ⟨M, hM0, hM⟩ := genAct_bound_uniform (α := α) (T := T) (f := f)
    (Φ := D.Φ) hbase.toC2 hα D.frame
  refine ⟨M * C, mul_nonneg hM0 hC0, fun r hr z => ?_⟩
  have hprof : r ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval hr
  have hg : ∀ y : Phase, |dysonSol α f D.Φ φ t0 r y| ≤ C :=
    fun y => hC t0 ht0 r hr y
  have hgen := hM (fun y : Phase => dysonSol α f D.Φ φ t0 r y) C hC0 hg r hprof z
  simpa using hgen

/-- `dysonSol(t₀,s,·)` lies in `L²(μ)` for `t₀,s ∈ [0,T]`. -/
lemma memLp_dysonSol
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    MemLp (fun z : Phase => dysonSol α f D.Φ φ t0 s z) 2
      (vlasovMeasure f 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have hcont : Continuous (fun z : Phase => dysonSol α f D.Φ φ t0 s z) := by
    have hsol := dysonSol_continuous (hbase := hbase) (hα1 := hα1)
      (hαmax := hαmax) (hframe := D.frame) (φ := φ)
    have hmap : Continuous (fun z : Phase => (t0, s, z)) := by
      have h2 : Continuous (fun z : Phase => z) := continuous_id
      exact continuous_const.prodMk (continuous_const.prodMk h2)
    exact hsol.comp_continuous hmap (fun z => ⟨ht0, hs, Set.mem_univ _⟩)
  obtain ⟨C, hC0, hC⟩ :=
    dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  exact hC t0 ht0 s hs z


/-- The `L²` class of `dysonSol(t₀,r,·)`, extended by zero off `[0,T]`. -/
noncomputable def dysonSolClass
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) (r : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) :=
  if hr : r ∈ Set.Icc (0 : ℝ) T then
    (memLp_dysonSol hbase hα1 hαmax D φ ht0 hr).toLp
      (fun z : Phase => dysonSol α f D.Φ φ t0 r z)
  else 0

/-- Joint continuity in `(t₀,s,z)` of the oriented integral of the generator
family along the backward Dyson solution. -/
lemma continuousOn_genAct_dysonSol_integral
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    ContinuousOn (fun q : ℝ × ℝ × Phase =>
      ∫ r in q.1..q.2.1,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ q.1 r y) q.2.2
        ∂(volume : Measure ℝ))
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hC⟩ :=
    dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  let G : ℝ → ℝ → Phase → ℝ := fun t0 r y => dysonSol α f D.Φ φ t0 r y
  have hGcont : ContinuousOn (fun q : ℝ × ℝ × Phase => G q.1 q.2.1 q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) :=
    dysonSol_continuous (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  have hGbd : ∀ p ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ z : Phase, |G p t z| ≤ C := by
    intro p hp t ht z
    exact hC p hp t ht z
  have hHcont : ContinuousOn (fun q : ℝ × ℝ × Phase =>
      genAct α f D.Φ q.2.1 (G q.1 q.2.1) q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
    have hres := genAct_param_continuous_Icc (P := ℝ) (S := Set.Icc (0 : ℝ) T)
      (g := G) (A := C) hbase.toC2 hα D.frame hT0 hC0 hGcont hGbd
    simpa [G] using hres
  simpa [G] using
    (continuousOn_intervalIntegral_param (T := T) hT0 hHcont)

/-- Continuity in the phase variable of the fixed-time scalar integral. -/
lemma continuous_genAct_dysonSol_integral_fixed
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Continuous (fun z : Phase =>
      ∫ r in s..t0,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ)) := by
  have hjoint := continuousOn_genAct_dysonSol_integral
    (hbase := hbase) (hα1 := hα1) (hαmax := hαmax) (D := D) (φ := φ)
  have hmap : ContinuousOn (fun p : ℝ × Phase => (t0, p.1, p.2))
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
    have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
    have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
    exact (continuous_const.prodMk (h1.prodMk h2)).continuousOn
  have hfix : ContinuousOn (fun p : ℝ × Phase =>
      ∫ r in t0..p.1,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) p.2
        ∂(volume : Measure ℝ))
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) :=
    ContinuousOn.comp
      (f := fun p : ℝ × Phase => (t0, p.1, p.2))
      (s := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
      (t := (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (g := fun q : ℝ × ℝ × Phase =>
        ∫ r in q.1..q.2.1,
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ q.1 r y) q.2.2
          ∂(volume : Measure ℝ))
      hjoint hmap (fun p hp => ⟨ht0, hp.1, Set.mem_univ _⟩)
  have hmapz : ContinuousOn (fun z : Phase => (s, z))
      (Set.univ : Set Phase) := by
    exact (continuous_const.prodMk continuous_id).continuousOn
  have hz : ContinuousOn (fun z : Phase =>
      ∫ r in t0..s,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ)) (Set.univ : Set Phase) :=
    ContinuousOn.comp
      (f := fun z : Phase => (s, z))
      (s := (Set.univ : Set Phase))
      (t := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
      (g := fun p : ℝ × Phase =>
        ∫ r in t0..p.1,
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) p.2
          ∂(volume : Measure ℝ))
      hfix hmapz (fun z _ => ⟨hs, Set.mem_univ _⟩)
  have hz' : Continuous (fun z : Phase =>
      ∫ r in t0..s,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ)) := continuousOn_univ.mp hz
  have hneg : Continuous (fun z : Phase =>
      -(∫ r in t0..s,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ))) := hz'.neg
  have hEq : (fun z : Phase =>
      ∫ r in s..t0,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ)) =
      fun z : Phase => -(∫ r in t0..s,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ)) := by
    funext z
    exact intervalIntegral.integral_symm t0 s
  rw [hEq]
  exact hneg


/-- Scalar Fubini identity: multiply the backward Dyson integral equation by
an `L²` test class and integrate over phase space. -/
lemma dysonSol_scalar_mul_integral_eq
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t0)
    (ψ : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∫ z, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 s z
        ∂(vlasovMeasure f 0) =
      (∫ z, (ψ : Phase → ℝ) z * φ.toFun t0 z ∂(vlasovMeasure f 0)) -
        ∫ r in s..t0,
          ∫ z, (ψ : Phase → ℝ) z *
            genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
            ∂(vlasovMeasure f 0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  let F : ℝ → Phase → ℝ := fun r z =>
    genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
  let J : Phase → ℝ := fun z => ∫ r in s..t0, F r z ∂(volume : Measure ℝ)
  have hψ_int : Integrable (fun z : Phase => (ψ : Phase → ℝ) z) μ :=
    (Lp.memLp ψ).integrable one_le_two
  have hψL1 : Integrable (fun z : Phase => ‖(ψ : Phase → ℝ) z‖) μ := hψ_int.norm
  obtain ⟨B, hB0, hB⟩ :=
    genAct_dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0
  have hJcont : Continuous J := by
    simpa [J, F] using continuous_genAct_dysonSol_integral_fixed
      (hbase := hbase) (hα1 := hα1) (hαmax := hαmax) (D := D) (φ := φ) ht0 hs
  have hJbound : ∀ z : Phase, ‖J z‖ ≤ B * (t0 - s) := by
    intro z
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t0) (C := B) (f := fun r : ℝ => F r z) (by
        intro r hr
        have hrI : r ∈ Set.Icc s t0 := by
          have hsub := Set.uIoc_subset_uIcc hr
          rwa [Set.uIcc_of_le hst] at hsub
        have hrT : r ∈ Set.Icc (0 : ℝ) T :=
          ⟨le_trans hs.1 hrI.1, le_trans hrI.2 ht0.2⟩
        exact hB r hrT z)
    simpa [J, abs_of_nonneg (sub_nonneg.mpr hst)] using h
  -- continuity of `φ.toFun t0`
  have hφcont : Continuous (fun z : Phase => φ.toFun t0 z) := by
    have hmap : ContinuousOn (fun z : Phase => (t0, z)) (Set.univ : Set Phase) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hcomp := ContinuousOn.comp
      (f := fun z : Phase => (t0, z))
      (s := (Set.univ : Set Phase))
      (t := (processTimeInterval T) ×ˢ (Set.univ : Set Phase))
      (g := fun p : ℝ × Phase => φ.toFun p.1 p.2)
      φ.contDiff.continuousOn hmap (fun z _ => ⟨ht0, Set.mem_univ _⟩)
    exact continuousOn_univ.mp hcomp
  obtain ⟨Bφ, hBφ0, hBφ⟩ := φ.bound_value
  have hψφ : Integrable (fun z : Phase => (ψ : Phase → ℝ) z * φ.toFun t0 z) μ := by
    refine hψ_int.mul_bdd (c := Bφ) hφcont.aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact hBφ t0 ht0 z
  have hterm2 : Integrable (fun z : Phase => (ψ : Phase → ℝ) z * J z) μ := by
    refine hψ_int.mul_bdd (c := B * (t0 - s)) hJcont.aestronglyMeasurable ?_
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact hJbound z
  -- integrability on the time–phase product
  have hset_sub : Set.Ioc s t0 ⊆ Set.Icc (0 : ℝ) T := by
    intro r hr
    exact ⟨le_trans hs.1 hr.1.le, le_trans hr.2 ht0.2⟩
  have hFcont_sub : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2)
      ((Set.Ioc s t0) ×ˢ (Set.univ : Set Phase)) :=
    (continuousOn_genAct_dysonSol_fixed
      (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0).mono (Set.prod_mono hset_sub Subset.rfl)
  have hprod_eq : (volume.restrict (Set.Ioc s t0)).prod μ =
      (volume.prod μ).restrict
        ((Set.Ioc s t0) ×ˢ (Set.univ : Set Phase)) := by
    simpa using MeasureTheory.Measure.restrict_prod_eq_prod_univ
      (μ := (volume : Measure ℝ)) (ν := μ) (s := Set.Ioc s t0)
  have hFmeas : AEStronglyMeasurable (fun p : ℝ × Phase => F p.1 p.2)
      ((volume.restrict (Set.Ioc s t0)).prod μ) := by
    rw [hprod_eq]
    exact hFcont_sub.aestronglyMeasurable
      (MeasurableSet.prod measurableSet_Ioc MeasurableSet.univ)
  have hψcomp : AEStronglyMeasurable
      (fun p : ℝ × Phase => (ψ : Phase → ℝ) p.2)
      ((volume.restrict (Set.Ioc s t0)).prod μ) :=
    (Lp.aestronglyMeasurable ψ).comp_snd
  have hp1 : ∀ᵐ p ∂((volume.restrict (Set.Ioc s t0)).prod μ),
      p.1 ∈ Set.Ioc s t0 := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae
      (MeasurableSet.preimage measurableSet_Ioc measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ae_of_all _ fun y => hr
  have hdom : Integrable
      (fun p : ℝ × Phase => B * ‖(ψ : Phase → ℝ) p.2‖)
      ((volume.restrict (Set.Ioc s t0)).prod μ) :=
    (hψL1.comp_snd (volume.restrict (Set.Ioc s t0))).const_mul B
  have hFint : Integrable
      (Function.uncurry fun (r : ℝ) (z : Phase) =>
        (ψ : Phase → ℝ) z * F r z)
      ((volume.restrict (Set.Ioc s t0)).prod μ) := by
    refine Integrable.mono' hdom (hψcomp.mul hFmeas) ?_
    filter_upwards [hp1] with p hp
    show ‖(ψ : Phase → ℝ) p.2 * F p.1 p.2‖ ≤ B * ‖(ψ : Phase → ℝ) p.2‖
    rw [norm_mul, mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact hB p.1 ⟨le_trans hs.1 hp.1.le, le_trans hp.2 ht0.2⟩ p.2
  -- pointwise scalar identity and Fubini
  have hpoint : ∀ z : Phase, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 s z =
      (ψ : Phase → ℝ) z * φ.toFun t0 z - (ψ : Phase → ℝ) z * J z := by
    intro z
    rw [show dysonSol α f D.Φ φ t0 s z =
        φ.toFun t0 z - ∫ r in s..t0,
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
          ∂(volume : Measure ℝ) from
        dysonSol_integral_eq (hbase := hbase) (hα1 := hα1)
          (hαmax := hαmax) (hframe := D.frame) (φ := φ) ht0 hs hst z]
    simp only [J, F]
    ring
  have hFubini : ∫ z, (ψ : Phase → ℝ) z * J z ∂μ =
      ∫ r in Set.Ioc s t0,
        ∫ z, (ψ : Phase → ℝ) z * F r z ∂μ := by
    have hJeq : ∀ z : Phase, J z = ∫ r in Set.Ioc s t0, F r z ∂(volume : Measure ℝ) := by
      intro z
      simp [J, intervalIntegral.integral_of_le hst]
    calc ∫ z, (ψ : Phase → ℝ) z * J z ∂μ
        = ∫ z, ∫ r in Set.Ioc s t0, (ψ : Phase → ℝ) z * F r z
            ∂(volume : Measure ℝ) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only
          rw [hJeq z, integral_const_mul]
      _ = ∫ r in Set.Ioc s t0,
            ∫ z, (ψ : Phase → ℝ) z * F r z ∂μ :=
          (integral_integral_swap hFint).symm
  calc ∫ z, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 s z ∂μ
      = ∫ z, ((ψ : Phase → ℝ) z * φ.toFun t0 z - (ψ : Phase → ℝ) z * J z) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun z => hpoint z)
    _ = (∫ z, (ψ : Phase → ℝ) z * φ.toFun t0 z ∂μ) -
          ∫ z, (ψ : Phase → ℝ) z * J z ∂μ := integral_sub hψφ hterm2
    _ = (∫ z, (ψ : Phase → ℝ) z * φ.toFun t0 z ∂μ) -
          ∫ r in Set.Ioc s t0,
            ∫ z, (ψ : Phase → ℝ) z * F r z ∂μ := by rw [hFubini]
    _ = (∫ z, (ψ : Phase → ℝ) z * φ.toFun t0 z ∂μ) -
          ∫ r in s..t0,
            ∫ z, (ψ : Phase → ℝ) z * F r z ∂μ := by
        rw [intervalIntegral.integral_of_le hst]


/-- A jointly continuous, uniformly bounded family of phase functions defines a
continuous family of `L²` classes. -/
lemma continuousOn_toLp_of_joint_continuous
    {μ : Measure Phase} [IsFiniteMeasure μ]
    {T : ℝ} {g : ℝ → Phase → ℝ}
    (hgcont : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
    {C : ℝ} (hC : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, |g r z| ≤ C)
    (hgL : ∀ r ∈ Set.Icc (0 : ℝ) T, MemLp (g r) 2 μ) :
    ContinuousOn (fun r : ℝ => if hr : r ∈ Set.Icc (0 : ℝ) T then
      (hgL r hr).toLp (g r) else 0) (Set.Icc (0 : ℝ) T) := by
  intro s hs
  let G : ℝ → Lp ℝ 2 μ := fun r =>
    if hr : r ∈ Set.Icc (0 : ℝ) T then (hgL r hr).toLp (g r) else 0
  change Tendsto G (𝓝[Set.Icc (0 : ℝ) T] s) (𝓝 (G s))
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC s hs (Classical.arbitrary Phase))
  have hslice_cont : ∀ r ∈ Set.Icc (0 : ℝ) T,
      Continuous (fun z : Phase => g r z) := by
    intro r hr
    have hslice : ContinuousOn (fun z : Phase => g r z) (Set.univ : Set Phase) :=
      ContinuousOn.comp
        (f := fun z : Phase => (r, z))
        (s := (Set.univ : Set Phase))
        (t := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
        (g := fun p : ℝ × Phase => g p.1 p.2)
        hgcont (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ => ⟨hr, Set.mem_univ _⟩)
    exact continuousOn_univ.mp hslice
  have hnorm_sq : ∀ r ∈ Set.Icc (0 : ℝ) T,
      ‖G r - G s‖ ^ 2 =
        ∫ z : Phase, (g r z - g s z) ^ 2 ∂μ := by
    intro r hr
    have hGr : G r = (hgL r hr).toLp (g r) := by
      dsimp [G]
      split_ifs
      · rfl
    have hGs : G s = (hgL s hs).toLp (g s) := by
      dsimp [G]
      split_ifs
      · rfl
    have hGr_coe : (G r : Phase → ℝ) =ᵐ[μ] g r := by
      rw [hGr]
      exact (hgL r hr).coeFn_toLp
    have hGs_coe : (G s : Phase → ℝ) =ᵐ[μ] g s := by
      rw [hGs]
      exact (hgL s hs).coeFn_toLp
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G r) (G s), hGr_coe, hGs_coe] with z hsub hrz hsz
    rw [hsub]
    change ((G r : Phase → ℝ) z - (G s : Phase → ℝ) z) *
      ((G r : Phase → ℝ) z - (G s : Phase → ℝ) z) = (g r z - g s z) ^ 2
    rw [hrz, hsz]
    ring
  have hI : Tendsto (fun r : ℝ => ∫ z : Phase, (g r z - g s z) ^ 2 ∂μ)
      (𝓝[Set.Icc (0 : ℝ) T] s) (𝓝 0) := by
    have hF_meas : ∀ᶠ r in 𝓝[Set.Icc (0 : ℝ) T] s,
        AEStronglyMeasurable (fun z : Phase => (g r z - g s z) ^ 2) μ := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (((hslice_cont r hr).sub (hslice_cont s hs)).pow 2).aestronglyMeasurable
    have h_bound : ∀ᶠ r in 𝓝[Set.Icc (0 : ℝ) T] s,
        ∀ᵐ z ∂μ, ‖(g r z - g s z) ^ 2‖ ≤ (2 * C) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |g r z - g s z| ≤ 2 * C := by
        calc |g r z - g s z| ≤ |g r z| + |g s z| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC r hr z) (hC s hs z)
          _ = 2 * C := by ring
      calc (g r z - g s z) ^ 2 = |g r z - g s z| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h_lim : ∀ᵐ z ∂μ, Tendsto (fun r : ℝ => (g r z - g s z) ^ 2)
        (𝓝[Set.Icc (0 : ℝ) T] s) (𝓝 ((fun _ : Phase => (0 : ℝ)) z)) := by
      refine ae_of_all _ fun z => ?_
      have hslice : ContinuousOn (fun r : ℝ => g r z) (Set.Icc (0 : ℝ) T) :=
        ContinuousOn.comp
          (f := fun r : ℝ => (r, z))
          (s := (Set.Icc (0 : ℝ) T))
          (t := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
          (g := fun p : ℝ × Phase => g p.1 p.2)
          hgcont (continuous_id.prodMk continuous_const).continuousOn
          (fun r hr => ⟨hr, Set.mem_univ _⟩)
      have hlim : Tendsto (fun r : ℝ => g r z) (𝓝[Set.Icc (0 : ℝ) T] s)
          (𝓝 (g s z)) := hslice.continuousWithinAt hs
      have hdiff : Tendsto (fun r : ℝ => g r z - g s z)
          (𝓝[Set.Icc (0 : ℝ) T] s) (𝓝 0) := by
        simpa using hlim.sub_const (g s z)
      have hsq := hdiff.pow 2
      simpa using hsq
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := 𝓝[Set.Icc (0 : ℝ) T] s)
      (F := fun r z => (g r z - g s z) ^ 2)
      (f := fun _ : Phase => (0 : ℝ))
      (bound := fun _ : Phase => (2 * C) ^ 2)
      hF_meas h_bound (integrable_const ((2 * C) ^ 2)) h_lim
    simpa using h
  have hsqG : Tendsto (fun r : ℝ => ‖G r - G s‖ ^ 2)
      (𝓝[Set.Icc (0 : ℝ) T] s) (𝓝 0) := by
    refine hI.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hnorm_sq r hr).symm
  have hnormG : Tendsto (fun r : ℝ => ‖G r - G s‖)
      (𝓝[Set.Icc (0 : ℝ) T] s) (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.tendsto (0 : ℝ) |>.comp hsqG
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnormG

/-- The backward Dyson classes form a continuous family in `r ∈ [0,T]`. -/
lemma continuousOn_dysonSolClass
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ContinuousOn (dysonSolClass hbase hα1 hαmax D φ ht0)
      (Set.Icc (0 : ℝ) T) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      dysonSol α f D.Φ φ t0 p.1 p.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
    have hsol := dysonSol_continuous (hbase := hbase) (hα1 := hα1)
      (hαmax := hαmax) (hframe := D.frame) (φ := φ)
    have hmap : ContinuousOn (fun p : ℝ × Phase => (t0, p.1, p.2))
        ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
      have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
      have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
      exact (continuous_const.prodMk (h1.prodMk h2)).continuousOn
    refine ContinuousOn.comp
      (f := fun p : ℝ × Phase => (t0, p.1, p.2))
      (s := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
      (t := (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (g := fun q : ℝ × ℝ × Phase => dysonSol α f D.Φ φ q.1 q.2.1 q.2.2)
      hsol hmap (fun p hp => ⟨ht0, hp.1, Set.mem_univ _⟩)
  obtain ⟨C, hC0, hC⟩ :=
    dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      |dysonSol α f D.Φ φ t0 r z| ≤ C :=
    fun r hr z => hC t0 ht0 r hr z
  have hmem : ∀ r ∈ Set.Icc (0 : ℝ) T, MemLp
      (fun z : Phase => dysonSol α f D.Φ φ t0 r z) 2 (vlasovMeasure f 0) :=
    fun r hr => memLp_dysonSol
      (hbase := hbase) (hα1 := hα1) (hαmax := hαmax) (D := D) (φ := φ) ht0 hr
  have hres := continuousOn_toLp_of_joint_continuous (μ := vlasovMeasure f 0)
    (T := T) hcont hbound hmem
  refine hres.congr (fun r hr => ?_)
  dsimp only
  unfold dysonSolClass
  rw [dite_eq_left hr]


lemma dysonSolClass_coeFn
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 r : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hr : r ∈ Set.Icc (0 : ℝ) T) :
    (dysonSolClass hbase hα1 hαmax D φ ht0 r : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
      fun z : Phase => dysonSol α f D.Φ φ t0 r z := by
  unfold dysonSolClass
  rw [dite_eq_left hr]
  exact (memLp_dysonSol hbase hα1 hαmax D φ ht0 hr).coeFn_toLp

lemma inner_dysonSolClass_eq
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 r : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hr : r ∈ Set.Icc (0 : ℝ) T)
    (ψ : Lp ℝ 2 (vlasovMeasure f 0)) :
    ⟪ψ, dysonSolClass hbase hα1 hαmax D φ ht0 r⟫_ℝ =
      ∫ z, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 r z
        ∂(vlasovMeasure f 0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hv := dysonSolClass_coeFn hbase hα1 hαmax D φ ht0 hr
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv] with z hz
  rw [hz]
  simp [mul_comm]

lemma inner_phiLp_eq
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (ψ : Lp ℝ 2 (vlasovMeasure f 0)) :
    ⟪ψ, φ.toLp t0⟫_ℝ =
      ∫ z, (ψ : Phase → ℝ) z * φ.toFun t0 z ∂(vlasovMeasure f 0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hcoe := φ.ae_eq_toLp t0 ht0
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with z hz
  rw [hz]
  simp [mul_comm]

/-- The `L²` backward Volterra equation for the Dyson class. -/
lemma dysonSolLp_integral_eq
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t0) :
    dysonSolClass hbase hα1 hαmax D φ ht0 s =
      φ.toLp t0 -
        ∫ r in s..t0,
          ((D.Tfam r)†) (dysonSolClass hbase hα1 hαmax D φ ht0 r)
          ∂(volume : Measure ℝ) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  let v : ℝ → Lp ℝ 2 μ := dysonSolClass hbase hα1 hαmax D φ ht0
  have hvcont : ContinuousOn v (Set.Icc (0 : ℝ) T) := by
    simpa [v, μ] using continuousOn_dysonSolClass
      (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0
  have hsub_prof : Set.Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun r hr => mem_profileTimeInterval_of_mem_processTimeInterval hr
  have hTcont : ContinuousOn (fun r : ℝ => (D.Tfam r)†) (Set.Icc (0 : ℝ) T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (D.T_continuous.mono hsub_prof)
  have hOpcont : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (v r))
      (Set.Icc (0 : ℝ) T) := hTcont.clm_apply hvcont
  have hsub : Set.Icc s t0 ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc hs.1 ht0.2
  have hint : IntervalIntegrable (fun r : ℝ => ((D.Tfam r)†) (v r))
      volume s t0 :=
    (hOpcont.mono hsub).intervalIntegrable_of_Icc hst
  apply ext_inner_left ℝ
  intro ψ
  have hscalar := dysonSol_scalar_mul_integral_eq
    (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
    (D := D) (φ := φ) ht0 hs hst ψ
  have hinner_gen : ∀ r ∈ Set.Icc (0 : ℝ) T,
      ⟪ψ, ((D.Tfam r)†) (v r)⟫_ℝ =
        ∫ z, (ψ : Phase → ℝ) z *
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
          ∂μ := by
    intro r hr
    have hgL : MemLp (fun y : Phase => dysonSol α f D.Φ φ t0 r y) 2 μ := by
      simpa [μ] using memLp_dysonSol
        (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) ht0 hr
    have hvcoef : (v r : Phase → ℝ) =ᵐ[μ]
        fun y : Phase => dysonSol α f D.Φ φ t0 r y := by
      simpa [v, μ] using dysonSolClass_coeFn
        (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) ht0 hr
    have hinner_eq : ∫ z, ((D.Tfam r ψ : Lp ℝ 2 μ) : Phase → ℝ) z *
          (v r : Phase → ℝ) z ∂μ =
        ∫ z, (ψ : Phase → ℝ) z *
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
          ∂μ := by
      have hpair := inner_genAct_eq (hbase := hbase) (hα1 := hα1)
        (hαmax := hαmax) (D := D)
        (t := r) (ht := hsub_prof hr) (g := fun y : Phase =>
          dysonSol α f D.Φ φ t0 r y) (hgL := hgL) (ψ := ψ)
      calc ∫ z, ((D.Tfam r ψ : Lp ℝ 2 μ) : Phase → ℝ) z *
            (v r : Phase → ℝ) z ∂μ
          = ∫ z, ((D.Tfam r ψ : Lp ℝ 2 μ) : Phase → ℝ) z *
              (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [hvcoef] with z hz
              rw [hz]
        _ = ∫ z, (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z *
              ((D.Tfam r ψ : Lp ℝ 2 μ) : Phase → ℝ) z ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun z => ?_)
              ring
        _ = ∫ z, (ψ : Phase → ℝ) z *
              genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
              ∂μ := hpair.symm
    calc ⟪ψ, ((D.Tfam r)†) (v r)⟫_ℝ
        = ⟪D.Tfam r ψ, v r⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_right (D.Tfam r) ψ (v r)
      _ = ∫ z, ((D.Tfam r ψ : Lp ℝ 2 μ) : Phase → ℝ) z *
            (v r : Phase → ℝ) z ∂μ := by
          rw [L2.inner_def]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp [mul_comm]
      _ = _ := hinner_eq
  have hcomm : ⟪ψ, (∫ r in s..t0, ((D.Tfam r)†) (v r))⟫_ℝ =
      ∫ r in s..t0, ⟪ψ, ((D.Tfam r)†) (v r)⟫_ℝ := by
    have hc := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ ψ)
      (μ := (volume : Measure ℝ)) (a := s) (b := t0)
      (f := fun r : ℝ => ((D.Tfam r)†) (v r)) hint
    simpa using hc.symm
  have hv_s : (v s : Lp ℝ 2 μ) = dysonSolClass hbase hα1 hαmax D φ ht0 s := rfl
  calc ⟪ψ, dysonSolClass hbase hα1 hαmax D φ ht0 s⟫_ℝ
      = ⟪ψ, v s⟫_ℝ := rfl
    _ = ∫ z, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 s z ∂μ := by
        simpa [v, μ] using inner_dysonSolClass_eq
          (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
          (D := D) (φ := φ) ht0 hs ψ
    _ = (∫ z, (ψ : Phase → ℝ) z * φ.toFun t0 z ∂μ) -
          ∫ r in s..t0,
            ∫ z, (ψ : Phase → ℝ) z *
              genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
              ∂μ := hscalar
    _ = ⟪ψ, φ.toLp t0⟫_ℝ -
          ∫ r in s..t0,
            ∫ z, (ψ : Phase → ℝ) z *
              genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
              ∂μ := by
        have hphi := inner_phiLp_eq (hbase := hbase) (hα1 := hα1)
          (hαmax := hαmax) (D := D) (φ := φ) ht0 ψ
        simpa [μ] using congrArg (fun x : ℝ => x -
          ∫ r in s..t0,
            ∫ z, (ψ : Phase → ℝ) z *
              genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
              ∂μ) hphi.symm
    _ = ⟪ψ, φ.toLp t0⟫_ℝ -
          ∫ r in s..t0, ⟪ψ, ((D.Tfam r)†) (v r)⟫_ℝ := by
        congr 1
        refine intervalIntegral.integral_congr ?_
        intro r hr
        have hrI : r ∈ Set.Icc (0 : ℝ) T := by
          have hsubI : Set.uIcc s t0 ⊆ Set.Icc (0 : ℝ) T := by
            rw [Set.uIcc_of_le hst]
            exact hsub
          exact hsubI hr
        exact (hinner_gen r hrI).symm
    _ = ⟪ψ, φ.toLp t0⟫_ℝ -
          ⟪ψ, ∫ r in s..t0, ((D.Tfam r)†) (v r)⟫_ℝ := by rw [hcomm]
    _ = ⟪ψ, φ.toLp t0 -
          ∫ r in s..t0, ((D.Tfam r)†) (v r)⟫_ℝ := by
        rw [inner_sub_right]
    _ = ⟪ψ, φ.toLp t0 -
          ∫ r in s..t0,
            ((D.Tfam r)†) (dysonSolClass hbase hα1 hαmax D φ ht0 r)⟫_ℝ := rfl


/-- Base-point derivative of the adjoint propagator action:
`∂_s ((U_{t,s})† φ) = (T_s)† ((U_{t,s})† φ)`. -/
lemma hasDerivWithinAt_Ufam_adjoint_second
    (hbase : BaseProfile α T f) (D : LinearisedData α T f)
    (φLp : Lp ℝ 2 (vlasovMeasure f 0))
    {t0 s0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T)
    (hs0 : s0 ∈ profileTimeInterval T) :
    HasDerivWithinAt
      (fun r : ℝ => ((D.Ufam t0 r)†) φLp)
      (((D.Tfam s0)†) (((D.Ufam t0 s0)†) φLp))
      (profileTimeInterval T) s0 := by
  have abbreviate : True := trivial
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  have hJ : (0 : ℝ) < T + 1 := by linarith [hbase.hT]
  let Tt : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun r => D.Tfam (Set.projIcc 0 (T + 1) hab r)
  have hV := RieszChaos.Proofs.rb_isLinearisedPropagator_pr
    (a := (0 : ℝ)) (b := T + 1) hab
    (K := pulledBackKernel α f D.Φ) (T := D.Tfam)
    D.propagator.represents (by simpa [profileTimeInterval] using D.T_continuous)
  have hidEq := IsLinearisedPropagator.unique (a := (0 : ℝ)) (b := T + 1)
    (K := pulledBackKernel α f D.Φ) (T := D.Tfam)
    D.propagator hV (by simpa [profileTimeInterval] using D.T_continuous)
  have hid : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      D.Ufam r u = pr_U Tt r u := by
    intro r hr u hu
    exact hidEq u hu r hr
  have hTt_cont : Continuous Tt := by
    have hproj : Continuous fun x : ℝ => (Set.projIcc 0 (T + 1) hab x : ℝ) :=
      continuous_subtypeVal.comp continuous_projIcc
    exact D.T_continuous.comp_continuous hproj (fun x =>
      (Set.projIcc 0 (T + 1) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
    (by simpa [profileTimeInterval] using D.T_continuous)
  have hTb : ∀ r : ℝ, ‖Tt r‖ ≤ C := fun r =>
    hC _ (Set.projIcc 0 (T + 1) hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (T := Tt) (L := T + 1)
    hTt_cont hTb hC0
  have hUb : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖D.Ufam r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid r hr u hu]
    apply hK0
    have hrI : r ∈ Set.Icc (0 : ℝ) (T + 1) := hr
    have huI : u ∈ Set.Icc (0 : ℝ) (T + 1) := hu
    exact abs_sub_le_iff.2
      ⟨by linarith [huI.1, hrI.2], by linarith [hrI.1, huI.2]⟩
  have hTs : Tt s0 = D.Tfam s0 := by
    show D.Tfam ((Set.projIcc 0 (T + 1) hab s0 : Set.Icc (0 : ℝ) (T + 1)) : ℝ) =
      D.Tfam s0
    rw [Set.projIcc_of_mem hab hs0]
  have hd1 : HasDerivAt (fun r : ℝ => pr_U Tt r t0)
      (-(D.Tfam s0 * D.Ufam s0 t0)) s0 := by
    have h := pr_W_hasDerivAt hTt_cont hTb t0 s0
    change HasDerivAt (fun r : ℝ => pr_U Tt r t0)
      (-(Tt s0 * pr_U Tt s0 t0)) s0 at h
    rw [hTs, ← hid s0 hs0 t0 ht0] at h
    exact h
  have hGd : HasDerivWithinAt (fun r : ℝ => D.Ufam r t0)
      (-(D.Tfam s0 * D.Ufam s0 t0)) (profileTimeInterval T) s0 :=
    hd1.hasDerivWithinAt.congr (fun r hr => hid r hr t0 ht0) (hid s0 hs0 t0 ht0)
  have hGH : D.Ufam s0 t0 * D.Ufam t0 s0 = 1 := by
    have hc := D.propagator.composition s0 hs0 t0 ht0 s0 hs0
    rw [D.propagator.identity s0 hs0] at hc
    simpa [ContinuousLinearMap.mul_def] using hc
  have hHG : ∀ r ∈ profileTimeInterval T,
      D.Ufam t0 r * D.Ufam r t0 = 1 := by
    intro r hr
    have hc := D.propagator.composition t0 ht0 r hr t0 ht0
    rw [D.propagator.identity t0 ht0] at hc
    simpa [ContinuousLinearMap.mul_def] using hc
  have hHb : ∀ r ∈ profileTimeInterval T, ‖D.Ufam t0 r‖ ≤ K0 :=
    fun r hr => hUb t0 ht0 r hr
  have hHd_raw := rb_inv_hasDerivWithinAt
    (I := profileTimeInterval T) (G := fun r : ℝ => D.Ufam r t0)
    (H := fun r : ℝ => D.Ufam t0 r) (g := -(D.Tfam s0 * D.Ufam s0 t0))
    hGd hGH hHG hHb
  have hderiv_alg : -(D.Ufam t0 s0 *
        (-(D.Tfam s0 * D.Ufam s0 t0)) * D.Ufam t0 s0) =
      D.Ufam t0 s0 * D.Tfam s0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : D.Ufam s0 t0 (D.Ufam t0 s0 x) = x := by
      have h := congrArg (fun f : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
          Lp ℝ 2 (vlasovMeasure f 0) => f x) hGH
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx]
  have hHd : HasDerivWithinAt (fun r : ℝ => D.Ufam t0 r)
      (D.Ufam t0 s0 * D.Tfam s0) (profileTimeInterval T) s0 := by
    rw [← hderiv_alg]
    exact hHd_raw
  have hAd := rb_adjoint_hasDerivWithinAt hHd
  have hconst : HasDerivWithinAt (fun _ : ℝ => φLp) (0 : Lp ℝ 2 (vlasovMeasure f 0))
      (profileTimeInterval T) s0 :=
    hasDerivWithinAt_const s0 (profileTimeInterval T) φLp
  have hphi := hAd.clm_apply hconst
  have hderiv_eq : (((D.Ufam t0 s0 * D.Tfam s0)†) φLp) =
      ((D.Tfam s0)†) (((D.Ufam t0 s0)†) φLp) := by
    simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  simpa [hderiv_eq] using hphi


lemma Ufam_adjoint_backward_integral_eq
    (hbase : BaseProfile α T f) (D : LinearisedData α T f)
    (φLp : Lp ℝ 2 (vlasovMeasure f 0))
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t0) :
    ((D.Ufam t0 s)†) φLp =
      φLp - ∫ r in s..t0,
        ((D.Tfam r)†) (((D.Ufam t0 r)†) φLp) ∂(volume : Measure ℝ) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have ht0_prof : t0 ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval ht0
  let w : ℝ → Lp ℝ 2 (vlasovMeasure f 0) :=
    fun r => ((D.Ufam t0 r)†) φLp
  let w' : ℝ → Lp ℝ 2 (vlasovMeasure f 0) :=
    fun r => ((D.Tfam r)†) (w r)
  have hwd : ∀ r ∈ profileTimeInterval T,
      HasDerivWithinAt w (w' r) (profileTimeInterval T) r := by
    intro r hr
    simpa [w, w'] using
      hasDerivWithinAt_Ufam_adjoint_second
        (hbase := hbase) (D := D) (φLp := φLp) ht0_prof hr
  have hwcont_prof : ContinuousOn w (profileTimeInterval T) :=
    fun r hr => (hwd r hr).continuousWithinAt
  have hTcont : ContinuousOn (fun r : ℝ => (D.Tfam r)†) (profileTimeInterval T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn D.T_continuous
  have hw'cont : ContinuousOn w' (profileTimeInterval T) := by
    have h := hTcont.clm_apply hwcont_prof
    simpa [w'] using h
  have hsub_prof : Set.Icc s t0 ⊆ profileTimeInterval T := by
    intro r hr
    exact ⟨le_trans hs.1 hr.1, by
      have hrt : r ≤ T := le_trans hr.2 ht0.2
      linarith [hbase.hT]⟩
  have hwcont : ContinuousOn w (Set.Icc s t0) := hwcont_prof.mono hsub_prof
  have hint : IntervalIntegrable w' volume s t0 :=
    (hw'cont.mono hsub_prof).intervalIntegrable_of_Icc hst
  have hderiv : ∀ x ∈ Set.Ioo s t0, HasDerivAt w (w' x) x := by
    intro x hx
    have hx_prof : x ∈ profileTimeInterval T := by
      have hrx : x ∈ Set.Icc s t0 := Set.Ioo_subset_Icc_self hx
      exact hsub_prof hrx
    have hx0 : (0 : ℝ) < x := lt_of_le_of_lt hs.1 hx.1
    have hxT : x < T + 1 := by
      linarith [hx.2, ht0.2, hbase.hT]
    have hmem_nhds : profileTimeInterval T ∈ nhds x := by
      have : Set.Icc (0 : ℝ) (T + 1) ∈ nhds x := Icc_mem_nhds hx0 hxT
      simpa [profileTimeInterval] using this
    exact (hwd x hx_prof).hasDerivAt hmem_nhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hwcont hderiv hint
  have hwt0 : w t0 = φLp := by
    show ((D.Ufam t0 t0)†) φLp = φLp
    rw [D.propagator.identity t0 ht0_prof]
    simp
  calc ((D.Ufam t0 s)†) φLp = w s := rfl
    _ = w t0 - (w t0 - w s) := by abel
    _ = w t0 - ∫ r in s..t0, w' r := by rw [hFTC]
    _ = φLp - ∫ r in s..t0, w' r := by rw [hwt0]
    _ = φLp - ∫ r in s..t0,
          ((D.Tfam r)†) (((D.Ufam t0 r)†) φLp) := rfl


/-- Uniqueness for the backward `L²` Volterra equation: the backward Dyson
class agrees with the adjoint propagator action. -/
lemma dysonSolClass_eq_Ufam_adjoint
    (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, s ≤ t0 →
      dysonSolClass hbase hα1 hαmax D φ ht0 s =
        ((D.Ufam t0 s)†) (φ.toLp t0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  let v : ℝ → Lp ℝ 2 μ := dysonSolClass hbase hα1 hαmax D φ ht0
  let w : ℝ → Lp ℝ 2 μ := fun r => ((D.Ufam t0 r)†) (φ.toLp t0)
  have hIcc_sub_prof : Set.Icc (0 : ℝ) T ⊆ profileTimeInterval T :=
    fun r hr => mem_profileTimeInterval_of_mem_processTimeInterval hr
  have ht0_prof : t0 ∈ profileTimeInterval T := hIcc_sub_prof ht0
  have hvcont : ContinuousOn v (Set.Icc (0 : ℝ) T) := by
    simpa [v, μ] using continuousOn_dysonSolClass
      (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0
  have hwcont_prof : ContinuousOn w (profileTimeInterval T) := by
    intro r hr
    exact (hasDerivWithinAt_Ufam_adjoint_second
      (hbase := hbase) (D := D) (φLp := φ.toLp t0) ht0_prof hr).continuousWithinAt
  have hwcont : ContinuousOn w (Set.Icc (0 : ℝ) T) :=
    hwcont_prof.mono hIcc_sub_prof
  -- uniform operator-norm bound for the adjoint generator on `[0,T]`
  have hTcont : ContinuousOn (fun r : ℝ => (D.Tfam r)†) (Set.Icc (0 : ℝ) T) :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (D.T_continuous.mono hIcc_sub_prof)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTcont
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖(D.Tfam r)†‖ ≤ M := by
    intro r hr
    exact (hC r hr).trans (le_max_left _ _)
  have hδcont : ContinuousOn (fun r : ℝ => v r - w r) (Set.Icc (0 : ℝ) T) :=
    hvcont.sub hwcont
  -- the difference satisfies the homogeneous backward integral equation
  have hδ_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, s ≤ t0 →
      (v s - w s : Lp ℝ 2 μ) =
        -∫ r in s..t0,
          ((D.Tfam r)†) (v r - w r) ∂(volume : Measure ℝ) := by
    intro s hs hst
    have hv_eq := dysonSolLp_integral_eq
      (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0 hs hst
    have hw_eq := Ufam_adjoint_backward_integral_eq
      (hbase := hbase) (D := D) (φLp := φ.toLp t0) ht0 hs hst
    have hsub : Set.Icc s t0 ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc hs.1 ht0.2
    have hintv : IntervalIntegrable
        (fun r : ℝ => ((D.Tfam r)†) (v r)) volume s t0 := by
      have hOp : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (v r))
          (Set.Icc (0 : ℝ) T) :=
        hTcont.clm_apply hvcont
      exact (hOp.mono hsub).intervalIntegrable_of_Icc hst
    have hintw : IntervalIntegrable
        (fun r : ℝ => ((D.Tfam r)†) (w r)) volume s t0 := by
      have hOp : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (w r))
          (Set.Icc (0 : ℝ) T) :=
        hTcont.clm_apply hwcont
      exact (hOp.mono hsub).intervalIntegrable_of_Icc hst
    have hmapint : ∫ r in s..t0, ((D.Tfam r)†) (v r - w r) =
        ∫ r in s..t0, (((D.Tfam r)†) (v r) - ((D.Tfam r)†) (w r)) := by
      refine intervalIntegral.integral_congr ?_
      intro r hr
      exact map_sub ((D.Tfam r)†) (v r) (w r)
    have hdiffint := intervalIntegral.integral_sub hintv hintw
    have hv_eq' : v s = ((φ.toLp t0) -
        ∫ r in s..t0, ((D.Tfam r)†) (v r)) := by
      simpa [v] using hv_eq
    have hw_eq' : w s = ((φ.toLp t0) -
        ∫ r in s..t0, ((D.Tfam r)†) (w r)) := by
      simpa [w] using hw_eq
    calc (v s - w s : Lp ℝ 2 μ)
        = (((φ.toLp t0) - ∫ r in s..t0, ((D.Tfam r)†) (v r)) -
            ((φ.toLp t0) - ∫ r in s..t0, ((D.Tfam r)†) (w r))) := by
          rw [hv_eq', hw_eq']
      _ = (∫ r in s..t0, ((D.Tfam r)†) (w r)) -
            (∫ r in s..t0, ((D.Tfam r)†) (v r)) := by abel
      _ = -∫ r in s..t0,
            (((D.Tfam r)†) (v r) - ((D.Tfam r)†) (w r)) := by
          rw [hdiffint]; abel
      _ = -∫ r in s..t0, ((D.Tfam r)†) (v r - w r) := by rw [hmapint.symm]
  -- norm inequality
  have hnormineq : ∀ s ∈ Set.Icc (0 : ℝ) T, s ≤ t0 →
      ‖v s - w s‖ ≤ M * ∫ r in s..t0, ‖v r - w r‖ := by
    intro s hs hst
    have hδeq := hδ_eq s hs hst
    have hsub : Set.Icc s t0 ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc hs.1 ht0.2
    have hnormcont : ContinuousOn (fun r : ℝ => ‖v r - w r‖)
        (Set.Icc (0 : ℝ) T) := continuous_norm.comp_continuousOn hδcont
    have hnormint : ContinuousOn (fun r : ℝ => ‖((D.Tfam r)†) (v r - w r)‖)
        (Set.Icc s t0) := by
      have hOp : ContinuousOn (fun r : ℝ => ((D.Tfam r)†) (v r - w r))
          (Set.Icc (0 : ℝ) T) := hTcont.clm_apply hδcont
      exact continuous_norm.comp_continuousOn (hOp.mono hsub)
    have hint1 : IntervalIntegrable
        (fun r : ℝ => ‖((D.Tfam r)†) (v r - w r)‖) volume s t0 :=
      hnormint.intervalIntegrable_of_Icc hst
    have hint2 : IntervalIntegrable (fun r : ℝ => M * ‖v r - w r‖)
        volume s t0 :=
      ((hnormcont.mono hsub).intervalIntegrable_of_Icc hst).const_mul M
    calc ‖v s - w s‖
        = ‖∫ r in s..t0, ((D.Tfam r)†) (v r - w r)‖ := by
          rw [hδeq, norm_neg]
      _ ≤ ∫ r in s..t0, ‖((D.Tfam r)†) (v r - w r)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ ∫ r in s..t0, M * ‖v r - w r‖ := by
          refine intervalIntegral.integral_mono_on hst hint1 hint2 ?_
          intro r hr
          have hrI : r ∈ Set.Icc (0 : ℝ) T := hsub hr
          calc ‖((D.Tfam r)†) (v r - w r)‖
              ≤ ‖(D.Tfam r)†‖ * ‖v r - w r‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * ‖v r - w r‖ :=
                mul_le_mul_of_nonneg_right (hM r hrI) (norm_nonneg _)
      _ = M * ∫ r in s..t0, ‖v r - w r‖ := by
          rw [intervalIntegral.integral_const_mul]
  -- reverse time and apply scalar Grönwall
  let h : ℝ → ℝ := fun u => ‖v (t0 - u) - w (t0 - u)‖
  have hhcont : ContinuousOn h (Set.Icc (0 : ℝ) t0) := by
    have hmap : ContinuousOn (fun u : ℝ => t0 - u) (Set.Icc (0 : ℝ) t0) :=
      (continuous_const.sub continuous_id).continuousOn
    refine ContinuousOn.comp
      (f := fun u : ℝ => t0 - u)
      (s := Set.Icc (0 : ℝ) t0)
      (t := Set.Icc (0 : ℝ) T)
      (g := fun r : ℝ => ‖v r - w r‖)
      (continuous_norm.comp_continuousOn hδcont) hmap ?_
    intro u hu
    exact ⟨by linarith [hu.2, ht0.1], by linarith [hu.1, ht0.2]⟩
  have hhnonneg : ∀ u ∈ Set.Icc (0 : ℝ) t0, 0 ≤ h u :=
    fun u _ => norm_nonneg _
  have hhbound : ∀ u ∈ Set.Icc (0 : ℝ) t0,
      h u ≤ 0 + M * ∫ r in (0 : ℝ)..u, h r := by
    intro u hu
    have hs : t0 - u ∈ Set.Icc (0 : ℝ) T :=
      ⟨by linarith [hu.2, ht0.1], by linarith [hu.1, ht0.2]⟩
    have hst : t0 - u ≤ t0 := by linarith [hu.1]
    have hline := hnormineq (t0 - u) hs hst
    have htrans : ∫ r in (0 : ℝ)..u, h r =
        ∫ r in (t0 - u)..t0, ‖v r - w r‖ := by
      have hcv := intervalIntegral.integral_comp_sub_left
        (f := fun r : ℝ => ‖v r - w r‖) (d := t0) (a := (0 : ℝ)) (b := u)
      simpa [h] using hcv
    rw [htrans]
    simpa using hline
  have hgron := hsvolterra_integral_gronwall_bound
    (a := (0 : ℝ)) (b := t0) (A := 0) (K := M) ht0.1 hM0 hhcont hhnonneg hhbound
  have hhzero : ∀ u ∈ Set.Icc (0 : ℝ) t0, h u = 0 := by
    intro u hu
    have hle := hgron u hu
    have hnn := hhnonneg u hu
    have : (0 : ℝ) * Real.exp (M * (u - 0)) = 0 := by ring
    rw [this] at hle
    exact le_antisymm hle hnn
  intro s hs hst
  have hu : t0 - s ∈ Set.Icc (0 : ℝ) t0 :=
    ⟨by linarith [hst], by linarith [hs.1]⟩
  have hzero := hhzero (t0 - s) hu
  have hsub_eq : t0 - (t0 - s) = s := by ring
  have : v s - w s = 0 := by
    have hnorm : ‖v s - w s‖ = 0 := by
      simpa [h, hsub_eq] using hzero
    exact norm_eq_zero.mp hnorm
  exact sub_eq_zero.mp this


/-- Existence of the adjoint representative (proof of the frozen node). -/
theorem exists_adjointRepresentative_proof
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (_hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    Nonempty (AdjointRepresentative D φ) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  let ψ : ℝ → Phase → ℝ := fun t z =>
    if ht : t ∈ processTimeInterval T then dysonRep α f D.Φ φ t z else 0
  have hrep : AdjointRepresentative D φ := by
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have hcont := dysonRep_continuous (hbase := hbase) (hα1 := hα1)
        (hαmax := hαmax) (hframe := D.frame) (φ := φ)
      refine hcont.congr (fun p hp => ?_)
      change ψ p.1 p.2 = dysonRep α f D.Φ φ p.1 p.2
      dsimp [ψ]
      rw [ite_eq_left (show p.1 ∈ processTimeInterval T from hp.1)]
    · obtain ⟨C, hC0, hC⟩ := dysonRep_bound (hbase := hbase) (hα1 := hα1)
        (hαmax := hαmax) (hframe := D.frame) (φ := φ)
      refine ⟨C, hC0, fun t ht z => ?_⟩
      change |ψ t z| ≤ C
      have htI : t ∈ Set.Icc (0 : ℝ) T := ht
      simp only [ψ, dite_eq_left htI]
      exact hC t htI z
    · intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) T := ht
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hbase.hT.le⟩
      have hEq := dysonSolClass_eq_Ufam_adjoint
        (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) htI 0 h0I htI.1
      have hcoef := dysonSolClass_coeFn
        (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) htI h0I
      have hfun : (fun z : Phase => ψ t z) =
          fun z : Phase => dysonSol α f D.Φ φ t 0 z := by
        funext z
        have hval : ψ t z = dysonRep α f D.Φ φ t z := by
          simp only [ψ, dite_eq_left htI]
        rw [hval, dysonRep_eq_dysonSol_zero]
      change (fun z : Phase => ψ t z) =ᵐ[vlasovMeasure f 0]
        (adjointTestClass D φ t : Phase → ℝ)
      rw [hfun]
      have hclass_eq : (dysonSolClass hbase hα1 hαmax D φ htI 0 : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
          ((((D.Ufam t 0)†) (φ.toLp t) : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) := by
        rw [hEq]
      have htrans := hcoef.symm.trans hclass_eq
      simpa [adjointTestClass, U_t] using htrans
  exact ⟨hrep⟩

end RieszChaos.ProofsB
