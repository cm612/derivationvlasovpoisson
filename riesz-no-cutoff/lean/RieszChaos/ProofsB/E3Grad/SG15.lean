module

public import RieszChaos.ProofsB.E3Grad.SG14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma intervalIntegrable_of_aestronglyMeasurable_bound {g : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hC0 : 0 ≤ C)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc a b)))
    (hbdd : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc a b)), |g t| ≤ C) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hvol : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  rw [hvol] at hmeas hbdd
  refine Integrable.of_bound hmeas C ?_
  filter_upwards [hbdd] with t ht
  simpa [Real.norm_eq_abs] using ht

lemma compKernel_hasFDerivAt_family
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    {DK DQ : ℝ}
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    (u : ℝ) (z z' : Phase) :
    HasFDerivAt (fun w : Phase => compKernel μ K Q u w z')
      (fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z) z := by
  have hKDex : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ D :=
    ⟨DK, le_trans (norm_nonneg _) (hKD u (z, z')), hKD u⟩
  have hQDex : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ D :=
    ⟨DQ, le_trans (norm_nonneg _) (hQD u (z, z')), hQD u⟩
  have hfirst := compKernel_hasFDerivAt_first (μ := μ) hCK0 hCQ0 (hKdiff u) (hKb u)
    (hQdiff u) (hQb u) hKDex hQDex z z'
  have hcompfun : (fun z0 : Phase =>
      compKernel μ (fun _ => K u) (fun _ => Q u) 0 z0 z') =
      fun z0 : Phase => compKernel μ K Q u z0 z' := by
    funext z0
    rfl
  rw [hcompfun] at hfirst
  have hder : compDerivExpr μ (fun _ => K u) (fun _ => Q u) 0 z z' =
      compDerivExpr μ K Q u z z' := rfl
  have hfd : fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z =
      compDerivExpr μ K Q u z z' := by
    rw [hfirst.fderiv, hder]
  rw [hfd]
  exact hfirst

lemma compKernel_fderiv_eq_compDerivExpr
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    (u : ℝ) (z z' : Phase) :
    fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z =
      compDerivExpr μ K Q u z z' := by
  have hKDex : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ D :=
    ⟨DK, le_trans (norm_nonneg _) (hKD u (z, z')), hKD u⟩
  have hQDex : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ D :=
    ⟨DQ, le_trans (norm_nonneg _) (hQD u (z, z')), hQD u⟩
  have hfirst := compKernel_hasFDerivAt_first (μ := μ) hCK0 hCQ0 (hKdiff u) (hKb u)
    (hQdiff u) (hQb u) hKDex hQDex z z'
  have hcompfun : (fun z0 : Phase =>
      compKernel μ (fun _ => K u) (fun _ => Q u) 0 z0 z') =
      fun z0 : Phase => compKernel μ K Q u z0 z' := by
    funext z0
    rfl
  rw [hcompfun] at hfirst
  have hder : compDerivExpr μ (fun _ => K u) (fun _ => Q u) 0 z z' =
      compDerivExpr μ K Q u z z' := rfl
  rw [hfirst.fderiv, hder]

set_option maxHeartbeats 790000 in
lemma gradNormKernel_timeIntegrated_comp_eq_integral
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hDK0 : 0 ≤ DK) (hDQ0 : 0 ≤ DQ)
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    {a0 b0 : ℝ} (hab : a0 ≤ b0) :
    StronglyMeasurable (fun p : Phase × Phase =>
      fderiv ℝ (fun w : Phase =>
        timeIntegratedKernel (compKernel μ K Q) a0 b0 w p.2) p.1) := by
  have hDstrong : StronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      compDerivExpr μ K Q q.1 q.2.1 q.2.2) :=
    compDerivExpr_stronglyMeasurable (μ := μ) hKcont hQcont
  -- derivative formula for the time-integrated kernel
  have hcompcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      compKernel μ K Q q.1 q.2.1 q.2.2) :=
    compKernel_continuous (μ := μ) hKcont hQcont hCK0 hCQ0 hKb hQb
  have hcont_slice : ∀ z' : Phase, Continuous (fun p : ℝ × Phase =>
      compKernel μ K Q p.1 p.2 z') := by
    intro z'
    have hmap : Continuous (fun p : ℝ × Phase =>
        ((p.1, (p.2, z')) : ℝ × (Phase × Phase))) := by
      have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
      have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
      exact h1.prodMk (h2.prodMk continuous_const)
    exact hcompcont.comp hmap
  have hderiv_all : ∀ u ∈ Set.uIcc a0 b0, ∀ z z' : Phase,
      HasFDerivAt (fun w : Phase => compKernel μ K Q u w z')
        (fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z) z :=
    fun u _ z z' => compKernel_hasFDerivAt_family (μ := μ) hCK0 hCQ0
      hKdiff hQdiff hKb hQb hKD hQD u z z'
  have hbdd_all : ∃ C : ℝ, ∀ u ∈ Set.uIcc a0 b0, ∀ z z' : Phase,
      ‖fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z‖ ≤ C := by
    refine ⟨CQ * DK + CK * DQ, fun u _ z z' => ?_⟩
    rw [compKernel_fderiv_eq_compDerivExpr (μ := μ) hCK0 hCQ0
      hKdiff hQdiff hKb hQb hKD hQD u z z']
    exact compDerivExpr_norm_le (μ := μ) hCK0 hCQ0 hDK0 hDQ0
      hKdiff hQdiff hKb hQb hKD hQD u z z'
  have hderivInt : ∀ z z' : Phase,
      fderiv ℝ (fun w : Phase =>
        timeIntegratedKernel (compKernel μ K Q) a0 b0 w z') z =
      ∫ u in a0..b0,
        fderiv ℝ (fun w : Phase => compKernel μ K Q u w z') z := by
    intro z z'
    obtain ⟨C, hC⟩ := hbdd_all
    have hC0 : 0 ≤ C := by
      have hmem : a0 ∈ Set.uIcc a0 b0 := by
        rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩
      exact le_trans (norm_nonneg _) (hC a0 hmem z z')
    have hhas := hasFDerivAt_intervalIntegral_z'
      (h := fun u w => compKernel μ K Q u w z') (t₀ := a0) (t := b0)
      (z := z) (C := C) (hcont_slice z')
      (fun u hu w => by
        have hu' : u ∈ Set.uIcc a0 b0 := hu
        exact (hderiv_all u hu' w z'))
      (fun u hu w => by
        have hu' : u ∈ Set.uIcc a0 b0 := hu
        exact hC u hu' w z')
    have hfun : (fun w : Phase => timeIntegratedKernel (compKernel μ K Q) a0 b0 w z') =
        fun w : Phase => ∫ u in a0..b0, compKernel μ K Q u w z' := rfl
    rw [hfun, hhas.fderiv]
  -- measurability of the derivative expression via parameter integral
  let F : (Phase × Phase) × ℝ → (Phase →L[ℝ] ℝ) := fun r =>
    compDerivExpr μ K Q r.2 r.1.1 r.1.2
  have hFmeas : StronglyMeasurable F := by
    have hcomp := hDstrong.comp_measurable
      (g := fun r : (Phase × Phase) × ℝ => (r.2, r.1))
      (by
        have h1 : Measurable (fun r : (Phase × Phase) × ℝ => r.2) := measurable_snd
        have h2 : Measurable (fun r : (Phase × Phase) × ℝ => r.1) := measurable_fst
        exact h1.prodMk h2)
    convert hcomp using 1
    funext r
    rfl
  set ν : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hν
  have hIntSM : StronglyMeasurable (fun p : Phase × Phase =>
      ∫ u : ℝ, compDerivExpr μ K Q u p.1 p.2 ∂ν) := by
    have h := hFmeas.integral_prod_right' (ν := ν)
    convert h using 1
  -- rewrite interval integral as ν integral and identify with fderiv
  have hfinite : SFinite ν := inferInstance
  have hEq : (fun p : Phase × Phase =>
      fderiv ℝ (fun w : Phase =>
        timeIntegratedKernel (compKernel μ K Q) a0 b0 w p.2) p.1) =
      fun p : Phase × Phase => ∫ u : ℝ, compDerivExpr μ K Q u p.1 p.2 ∂ν := by
    funext p
    rw [hderivInt p.1 p.2]
    have hνeq : ν = volume.restrict (Set.Ioc a0 b0) := by
      rw [hν, Set.uIoc_of_le hab]
    rw [intervalIntegral.integral_of_le hab, hνeq]
    refine integral_congr_ae (μ := volume.restrict (Set.Ioc a0 b0)) ?_
    filter_upwards with u
    exact compKernel_fderiv_eq_compDerivExpr (μ := μ) hCK0 hCQ0
      hKdiff hQdiff hKb hQb hKD hQD u p.1 p.2
  rw [hEq]
  exact hIntSM
