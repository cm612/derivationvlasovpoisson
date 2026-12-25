module

public import RieszChaos.ProofsB.FlatDyson
public import RieszChaos.ProofsB.AdjointRep

/-!
# Flat-profile adjoint representative

Flat-profile proof of `exists_adjointRepresentative_flat`: the backward Dyson
solution is bounded and jointly continuous by `FlatDyson`, and its `L²`
identification with `U_t^* φ_t` uses the flat `f_t ψ_t = ∇_v f_t` estimates
together with `fc_linKernel_prod_integrable`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.I1

open RieszChaos
open RieszChaos.Proofs
open RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma flat_linKernel_prod_integrable_bdd (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {ψLp : Lp ℝ 2 (vlasovMeasure f 0)}
    {g : Phase → ℝ} (hgcont : Continuous g) {A : ℝ} (hA0 : 0 ≤ A)
    (hgA : ∀ z : Phase, |g z| ≤ A) :
    Integrable (fun p : Phase × Phase =>
      linearisedKernel α f t p.1 p.2 *
        g (Φ 0 t p.1) * (ψLp : Phase → ℝ) (Φ 0 t p.2))
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
  have hbase := fc_linKernel_prod_integrable hf hα hframe ht ψLp
  have hΦcont : Continuous (fun p : Phase × Phase => Φ 0 t p.1) := by
    have hb : ContinuousOn (fun q : ℝ × Phase => Φ 0 q.1 q.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      hframe.characteristics.contDiffOn_backward.continuousOn
    have hmap : Continuous (fun p : Phase × Phase => (t, p.1)) :=
      continuous_const.prodMk continuous_fst
    exact hb.comp_continuous hmap (fun p => ⟨ht, Set.mem_univ _⟩)
  have hgcomp : Continuous (fun p : Phase × Phase => g (Φ 0 t p.1)) :=
    hgcont.comp hΦcont
  have hmul := hbase.bdd_mul (c := A) hgcomp.aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hgA (Φ 0 t p.1))
  refine hmul.congr (ae_of_all _ fun p => ?_)
  ring

lemma flat_inner_genAct_eq (hf : FlatProfile α T f)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {g : Phase → ℝ} (hgcont : Continuous g) {A : ℝ} (hA0 : 0 ≤ A)
    (hgA : ∀ z : Phase, |g z| ≤ A)
    (ψLp : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∫ z, (ψLp : Phase → ℝ) z * genAct α f D.Φ t g z
        ∂(vlasovMeasure f 0) =
      ∫ z, g z * ((D.Tfam t ψLp : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z
        ∂(vlasovMeasure f 0) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hf
  haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
    D.frame.isProbabilityMeasure_vlasovMeasure inferInstance ht
  let μ0 : Measure Phase := vlasovMeasure f 0
  let μt : Measure Phase := vlasovMeasure f t
  -- physical product integrability
  have hphys : Integrable (fun p : Phase × Phase =>
      linearisedKernel α f t p.1 p.2 *
        g (D.Φ 0 t p.1) * (ψLp : Phase → ℝ) (D.Φ 0 t p.2))
      (μt.prod μt) :=
    flat_linKernel_prod_integrable_bdd hf hα D.frame ht hgcont hA0 hgA
  -- pull back along Φ_{t,0} × Φ_{t,0}
  let Fphys : Phase × Phase → ℝ := fun p : Phase × Phase =>
    linearisedKernel α f t p.1 p.2 *
      g (D.Φ 0 t p.1) * (ψLp : Phase → ℝ) (D.Φ 0 t p.2)
  have hmp : MeasurePreserving
      (Prod.map (D.Φ t 0) (D.Φ t 0)) (μ0.prod μ0) (μt.prod μt) :=
    (D.frame.pushes_measure t ht).prod (D.frame.pushes_measure t ht)
  have hphys' : Integrable Fphys (μt.prod μt) := hphys
  have hpull : Integrable (Fphys ∘ Prod.map (D.Φ t 0) (D.Φ t 0))
      (μ0.prod μ0) :=
    (hmp.integrable_comp hphys'.aestronglyMeasurable).2 hphys'
  have hzero0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hf.hT]⟩
  have hinv : ∀ a : Phase, D.Φ 0 t (D.Φ t 0 a) = a := fun a =>
    D.frame.characteristics.inverse hzero0 ht a
  have hpull_eq : (Fphys ∘ Prod.map (D.Φ t 0) (D.Φ t 0)) =
      fun p : Phase × Phase =>
        pulledBackKernel α f D.Φ t p.1 p.2 * g p.1 * (ψLp : Phase → ℝ) p.2 := by
    funext p
    change Fphys (D.Φ t 0 p.1, D.Φ t 0 p.2) =
      pulledBackKernel α f D.Φ t p.1 p.2 * g p.1 * (ψLp : Phase → ℝ) p.2
    dsimp [Fphys]
    rw [hinv p.1, hinv p.2]
    rfl
  let F : Phase → Phase → ℝ := fun z' z =>
    pulledBackKernel α f D.Φ t z' z * g z' * (ψLp : Phase → ℝ) z
  have hFint : Integrable (Function.uncurry F) (μ0.prod μ0) := by
    rw [show Function.uncurry F = Fphys ∘ Prod.map (D.Φ t 0) (D.Φ t 0) from hpull_eq.symm]
    exact hpull
  -- left-hand side as the double integral
  have hLHS : ∫ z, (ψLp : Phase → ℝ) z * genAct α f D.Φ t g z ∂μ0 =
      ∫ z, ∫ z', F z' z ∂μ0 ∂μ0 := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change (ψLp : Phase → ℝ) z * genAct α f D.Φ t g z =
      ∫ z', F z' z ∂μ0
    rw [genAct_eq_transposed D.frame ht g z]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    dsimp [F, transposedKernel]
    ring
  -- right-hand side as the same double integral
  have hTrep := D.propagator.represents t ht
  have hRHS : ∫ z, g z * ((D.Tfam t ψLp : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z ∂μ0 =
      ∫ z', ∫ z, F z' z ∂μ0 ∂μ0 := by
    have hcongr : (fun z : Phase =>
        g z * ((D.Tfam t ψLp : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) =ᵐ[μ0]
        fun z => g z * ∫ z', pulledBackKernel α f D.Φ t z z' *
          (ψLp : Phase → ℝ) z' ∂μ0 := by
      filter_upwards [hTrep ψLp] with z hz
      rw [hz]
    rw [integral_congr_ae hcongr]
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    change g z' * ∫ z, pulledBackKernel α f D.Φ t z' z *
      (ψLp : Phase → ℝ) z ∂μ0 = ∫ z, F z' z ∂μ0
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp [F]
    ring
  rw [hLHS, hRHS]
  exact (integral_integral_swap (f := F) hFint).symm

lemma flat_continuousOn_genAct_dysonSol_fixed
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ContinuousOn (fun p : ℝ × Phase =>
      genAct α f D.Φ p.1 (fun y : Phase => dysonSol α f D.Φ φ t0 p.1 y) p.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
  have hT0 : 0 ≤ T := hf.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hC⟩ :=
    flat_dysonSol_bound (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  let G : Unit → ℝ → Phase → ℝ := fun _ r y => dysonSol α f D.Φ φ t0 r y
  have hGcont : ContinuousOn (fun q : Unit × ℝ × Phase =>
      G q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
    have hsol := flat_dysonSol_continuous (hf := hf) (hα1 := hα1)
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
  have hres := flat_genAct_param_continuous_Icc (P := Unit) (S := Set.univ)
    (g := G) (A := C) hf hα D.frame hT0 hC0 hGcont hGbd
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
lemma flat_genAct_dysonSol_bound
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      ‖genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z‖ ≤ B := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hC⟩ :=
    flat_dysonSol_bound (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  obtain ⟨M, hM0, hM⟩ := flat_genAct_bound_uniform (α := α) (T := T) (f := f)
    (Φ := D.Φ) hf hα D.frame
  refine ⟨M * C, mul_nonneg hM0 hC0, fun r hr z => ?_⟩
  have hprof : r ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval hr
  have hg : ∀ y : Phase, |dysonSol α f D.Φ φ t0 r y| ≤ C :=
    fun y => hC t0 ht0 r hr y
  have hgen := hM (fun y : Phase => dysonSol α f D.Φ φ t0 r y) C hC0 hg r hprof z
  simpa using hgen

/-- `dysonSol(t₀,s,·)` lies in `L²(μ)` for `t₀,s ∈ [0,T]`. -/
lemma flat_memLp_dysonSol
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    MemLp (fun z : Phase => dysonSol α f D.Φ φ t0 s z) 2
      (vlasovMeasure f 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hf
  have hcont : Continuous (fun z : Phase => dysonSol α f D.Φ φ t0 s z) := by
    have hsol := flat_dysonSol_continuous (hf := hf) (hα1 := hα1)
      (hαmax := hαmax) (hframe := D.frame) (φ := φ)
    have hmap : Continuous (fun z : Phase => (t0, s, z)) := by
      have h2 : Continuous (fun z : Phase => z) := continuous_id
      exact continuous_const.prodMk (continuous_const.prodMk h2)
    exact hsol.comp_continuous hmap (fun z => ⟨ht0, hs, Set.mem_univ _⟩)
  obtain ⟨C, hC0, hC⟩ :=
    flat_dysonSol_bound (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs]
  exact hC t0 ht0 s hs z


/-- The `L²` class of `dysonSol(t₀,r,·)`, extended by zero off `[0,T]`. -/
noncomputable def flat_dysonSolClass
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) (r : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) :=
  if hr : r ∈ Set.Icc (0 : ℝ) T then
    (flat_memLp_dysonSol hf hα1 hαmax D φ ht0 hr).toLp
      (fun z : Phase => dysonSol α f D.Φ φ t0 r z)
  else 0

/-- Joint continuity in `(t₀,s,z)` of the oriented integral of the generator
family along the backward Dyson solution. -/
lemma flat_continuousOn_genAct_dysonSol_integral
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    ContinuousOn (fun q : ℝ × ℝ × Phase =>
      ∫ r in q.1..q.2.1,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ q.1 r y) q.2.2
        ∂(volume : Measure ℝ))
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  have hT0 : 0 ≤ T := hf.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hC⟩ :=
    flat_dysonSol_bound (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  let G : ℝ → ℝ → Phase → ℝ := fun t0 r y => dysonSol α f D.Φ φ t0 r y
  have hGcont : ContinuousOn (fun q : ℝ × ℝ × Phase => G q.1 q.2.1 q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) :=
    flat_dysonSol_continuous (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  have hGbd : ∀ p ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ z : Phase, |G p t z| ≤ C := by
    intro p hp t ht z
    exact hC p hp t ht z
  have hHcont : ContinuousOn (fun q : ℝ × ℝ × Phase =>
      genAct α f D.Φ q.2.1 (G q.1 q.2.1) q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
    have hres := flat_genAct_param_continuous_Icc (P := ℝ) (S := Set.Icc (0 : ℝ) T)
      (g := G) (A := C) hf hα D.frame hT0 hC0 hGcont hGbd
    simpa [G] using hres
  simpa [G] using
    (continuousOn_intervalIntegral_param (T := T) hT0 hHcont)

/-- Continuity in the phase variable of the fixed-time scalar integral. -/
lemma flat_continuous_genAct_dysonSol_integral_fixed
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Continuous (fun z : Phase =>
      ∫ r in s..t0,
        genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
        ∂(volume : Measure ℝ)) := by
  have hjoint := flat_continuousOn_genAct_dysonSol_integral
    (hf := hf) (hα1 := hα1) (hαmax := hαmax) (D := D) (φ := φ)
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
lemma flat_dysonSol_scalar_mul_integral_eq
    (hf : FlatProfile α T f) (hα1 : 1 < α)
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
    flat_genAct_dysonSol_bound (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (D := D) (φ := φ) ht0
  have hJcont : Continuous J := by
    simpa [J, F] using flat_continuous_genAct_dysonSol_integral_fixed
      (hf := hf) (hα1 := hα1) (hαmax := hαmax) (D := D) (φ := φ) ht0 hs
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
    (flat_continuousOn_genAct_dysonSol_fixed
      (hf := hf) (hα1 := hα1) (hαmax := hαmax)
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
        flat_dysonSol_integral_eq (hf := hf) (hα1 := hα1)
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



/-- The backward Dyson classes form a continuous family in `r ∈ [0,T]`. -/
lemma flat_continuousOn_dysonSolClass
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T) :
    ContinuousOn (flat_dysonSolClass hf hα1 hαmax D φ ht0)
      (Set.Icc (0 : ℝ) T) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      dysonSol α f D.Φ φ t0 p.1 p.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
    have hsol := flat_dysonSol_continuous (hf := hf) (hα1 := hα1)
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
    flat_dysonSol_bound (hf := hf) (hα1 := hα1) (hαmax := hαmax)
      (hframe := D.frame) (φ := φ)
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      |dysonSol α f D.Φ φ t0 r z| ≤ C :=
    fun r hr z => hC t0 ht0 r hr z
  have hmem : ∀ r ∈ Set.Icc (0 : ℝ) T, MemLp
      (fun z : Phase => dysonSol α f D.Φ φ t0 r z) 2 (vlasovMeasure f 0) :=
    fun r hr => flat_memLp_dysonSol
      (hf := hf) (hα1 := hα1) (hαmax := hαmax) (D := D) (φ := φ) ht0 hr
  have hres := continuousOn_toLp_of_joint_continuous (μ := vlasovMeasure f 0)
    (T := T) hcont hbound hmem
  refine hres.congr (fun r hr => ?_)
  dsimp only
  unfold flat_dysonSolClass
  rw [dite_eq_left hr]


lemma flat_dysonSolClass_coeFn
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 r : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hr : r ∈ Set.Icc (0 : ℝ) T) :
    (flat_dysonSolClass hf hα1 hαmax D φ ht0 r : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
      fun z : Phase => dysonSol α f D.Φ φ t0 r z := by
  unfold flat_dysonSolClass
  rw [dite_eq_left hr]
  exact (flat_memLp_dysonSol hf hα1 hαmax D φ ht0 hr).coeFn_toLp

lemma flat_inner_dysonSolClass_eq
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 r : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hr : r ∈ Set.Icc (0 : ℝ) T)
    (ψ : Lp ℝ 2 (vlasovMeasure f 0)) :
    ⟪ψ, flat_dysonSolClass hf hα1 hαmax D φ ht0 r⟫_ℝ =
      ∫ z, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 r z
        ∂(vlasovMeasure f 0) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hv := flat_dysonSolClass_coeFn hf hα1 hαmax D φ ht0 hr
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv] with z hz
  rw [hz]
  simp [mul_comm]

lemma flat_inner_phiLp_eq
    (hf : FlatProfile α T f) (hα1 : 1 < α)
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
lemma flat_dysonSolLp_integral_eq
    (hf : FlatProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t0) :
    flat_dysonSolClass hf hα1 hαmax D φ ht0 s =
      φ.toLp t0 -
        ∫ r in s..t0,
          ((D.Tfam r)†) (flat_dysonSolClass hf hα1 hαmax D φ ht0 r)
          ∂(volume : Measure ℝ) := by
  haveI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let μ : Measure Phase := vlasovMeasure f 0
  let v : ℝ → Lp ℝ 2 μ := flat_dysonSolClass hf hα1 hαmax D φ ht0
  have hvcont : ContinuousOn v (Set.Icc (0 : ℝ) T) := by
    simpa [v, μ] using flat_continuousOn_dysonSolClass
      (hf := hf) (hα1 := hα1) (hαmax := hαmax)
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
  obtain ⟨Bd, hBd0, hBd⟩ := flat_dysonSol_bound (hf := hf) (hα1 := hα1)
    (hαmax := hαmax) (hframe := D.frame) (φ := φ)
  apply ext_inner_left ℝ
  intro ψ
  have hscalar := flat_dysonSol_scalar_mul_integral_eq
    (hf := hf) (hα1 := hα1) (hαmax := hαmax)
    (D := D) (φ := φ) ht0 hs hst ψ
  have hinner_gen : ∀ r ∈ Set.Icc (0 : ℝ) T,
      ⟪ψ, ((D.Tfam r)†) (v r)⟫_ℝ =
        ∫ z, (ψ : Phase → ℝ) z *
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
          ∂μ := by
    intro r hr
    have hgL : MemLp (fun y : Phase => dysonSol α f D.Φ φ t0 r y) 2 μ := by
      simpa [μ] using flat_memLp_dysonSol
        (hf := hf) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) ht0 hr
    have hvcoef : (v r : Phase → ℝ) =ᵐ[μ]
        fun y : Phase => dysonSol α f D.Φ φ t0 r y := by
      simpa [v, μ] using flat_dysonSolClass_coeFn
        (hf := hf) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) ht0 hr
    have hinner_eq : ∫ z, ((D.Tfam r ψ : Lp ℝ 2 μ) : Phase → ℝ) z *
          (v r : Phase → ℝ) z ∂μ =
        ∫ z, (ψ : Phase → ℝ) z *
          genAct α f D.Φ r (fun y : Phase => dysonSol α f D.Φ φ t0 r y) z
          ∂μ := by
      have hgcont : Continuous (fun y : Phase => dysonSol α f D.Φ φ t0 r y) := by
        have hsol := flat_dysonSol_continuous (hf := hf) (hα1 := hα1)
          (hαmax := hαmax) (hframe := D.frame) (φ := φ)
        have hmap : Continuous (fun y : Phase => (t0, r, y)) := by fun_prop
        exact hsol.comp_continuous hmap (fun y => ⟨ht0, hr, Set.mem_univ _⟩)
      have hgA : ∀ y : Phase, |dysonSol α f D.Φ φ t0 r y| ≤ Bd :=
        fun y => hBd t0 ht0 r hr y
      have hpair := flat_inner_genAct_eq (hf := hf) (hα1 := hα1)
        (hαmax := hαmax) (D := D)
        (t := r) (ht := hsub_prof hr) (g := fun y : Phase =>
          dysonSol α f D.Φ φ t0 r y) hgcont hBd0 hgA ψ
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
  have hv_s : (v s : Lp ℝ 2 μ) = flat_dysonSolClass hf hα1 hαmax D φ ht0 s := rfl
  calc ⟪ψ, flat_dysonSolClass hf hα1 hαmax D φ ht0 s⟫_ℝ
      = ⟪ψ, v s⟫_ℝ := rfl
    _ = ∫ z, (ψ : Phase → ℝ) z * dysonSol α f D.Φ φ t0 s z ∂μ := by
        simpa [v, μ] using flat_inner_dysonSolClass_eq
          (hf := hf) (hα1 := hα1) (hαmax := hαmax)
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
        have hphi := flat_inner_phiLp_eq (hf := hf) (hα1 := hα1)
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
            ((D.Tfam r)†) (flat_dysonSolClass hf hα1 hαmax D φ ht0 r)⟫_ℝ := rfl


/-- Base-point derivative of the adjoint propagator action:
`∂_s ((U_{t,s})† φ) = (T_s)† ((U_{t,s})† φ)`. -/
lemma flat_hasDerivWithinAt_Ufam_adjoint_second
    (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (φLp : Lp ℝ 2 (vlasovMeasure f 0))
    {t0 s0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T)
    (hs0 : s0 ∈ profileTimeInterval T) :
    HasDerivWithinAt
      (fun r : ℝ => ((D.Ufam t0 r)†) φLp)
      (((D.Tfam s0)†) (((D.Ufam t0 s0)†) φLp))
      (profileTimeInterval T) s0 := by
  have abbreviate : True := trivial
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hf.hT]
  have hJ : (0 : ℝ) < T + 1 := by linarith [hf.hT]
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


lemma flat_Ufam_adjoint_backward_integral_eq
    (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (φLp : Lp ℝ 2 (vlasovMeasure f 0))
    {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t0) :
    ((D.Ufam t0 s)†) φLp =
      φLp - ∫ r in s..t0,
        ((D.Tfam r)†) (((D.Ufam t0 r)†) φLp) ∂(volume : Measure ℝ) := by
  have hT0 : 0 ≤ T := hf.hT.le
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
      flat_hasDerivWithinAt_Ufam_adjoint_second
        (hf := hf) (D := D) (φLp := φLp) ht0_prof hr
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
      linarith [hf.hT]⟩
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
      linarith [hx.2, ht0.2, hf.hT]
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



end RieszChaos.I1
