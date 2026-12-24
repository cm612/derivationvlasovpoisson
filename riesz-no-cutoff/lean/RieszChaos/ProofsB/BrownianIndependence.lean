module

public import RieszChaos.Soft.GaussianApproxDefs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Finite-dimensional independence for the Brownian pair of Theorem 19

This module supplies the finite-dimensional independence layer used in
`Soft/GaussianApprox.lean`:

* `softIndependentBrownian_of_indepFun`: independence of the full processes
  implies the finite-set restriction formulation `softIndependentBrownian`;
* `softIndependentBrownian_of_isGaussian_covariance_zero`: two jointly
  Gaussian processes with zero cross-covariance are finitely independent;
* `softIndependentBrownian_prod`: processes living on two factors of a
  product probability space are finitely independent;
* `softGaussianLimit_fdd_law` and `softGaussianLimit_fdd_eq`: the finite
  dimensional laws of any `SoftGaussianLimit` are explicit product Gaussian
  laws (from the Brownian projective family) and therefore do not depend on
  the model.
-/

@[expose] public section

set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Generic finite-dimensional independence -/

/-- Independence of two processes as maps into the product space
`ℝ≥0 → ℝ` implies the finite-set restriction form used by
`SoftGaussianLimit`. -/
lemma softIndependentBrownian_of_indepFun {Ω : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (h : IndepFun (fun ω (t : ℝ≥0) => X t ω) (fun ω (t : ℝ≥0) => Y t ω) μ) :
    softIndependentBrownian X Y μ := by
  intro I J
  have hIJ := h.comp (Finset.measurable_restrict (X := fun _ : ℝ≥0 => ℝ) I)
    (Finset.measurable_restrict (X := fun _ : ℝ≥0 => ℝ) J)
  exact hIJ

/-- Two jointly Gaussian processes with zero pairwise covariance are
finitely independent. -/
lemma softIndependentBrownian_of_isGaussian_covariance_zero {Ω : Type}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsGaussianProcess (Sum.elim X Y) μ)
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) μ)
    (hY : ∀ t : ℝ≥0, AEMeasurable (Y t) μ)
    (hcov : ∀ s t : ℝ≥0, cov[X s, Y t; μ] = 0) :
    softIndependentBrownian X Y μ :=
  softIndependentBrownian_of_indepFun
    (ProbabilityTheory.IsGaussianProcess.indepFun_of_covariance_eq_zero hXY hX hY hcov)

/-- On a product probability space, a process depending only on the first
factor and a process depending only on the second factor are finitely
independent. -/
lemma softIndependentBrownian_prod {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ}
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) μ₁)
    (hY : ∀ t : ℝ≥0, AEMeasurable (Y t) μ₂) :
    softIndependentBrownian
      (fun (t : ℝ≥0) (ω : Ω₁ × Ω₂) => X t ω.1)
      (fun (t : ℝ≥0) (ω : Ω₁ × Ω₂) => Y t ω.2)
      (μ₁.prod μ₂) := by
  intro I J
  have hX' : AEMeasurable (fun ω : Ω₁ => I.restrict (fun t : ℝ≥0 => X t ω)) μ₁ := by
    rw [aemeasurable_pi_iff]
    intro i
    exact hX i.1
  have hY' : AEMeasurable (fun ω : Ω₂ => J.restrict (fun t : ℝ≥0 => Y t ω)) μ₂ := by
    rw [aemeasurable_pi_iff]
    intro j
    exact hY j.1
  have hind := indepFun_prod₀ hX' hY'
  simpa [Finset.restrict] using hind

/-- Product-space version for two pre-Brownian motions. -/
lemma softIndependentBrownian_prod_of_isPreBrownianReal {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsPreBrownianReal B₁ μ₁) (hB₂ : IsPreBrownianReal B₂ μ₂) :
    softIndependentBrownian
      (fun (t : ℝ≥0) (ω : Ω₁ × Ω₂) => B₁ t ω.1)
      (fun (t : ℝ≥0) (ω : Ω₁ × Ω₂) => B₂ t ω.2)
      (μ₁.prod μ₂) :=
  softIndependentBrownian_prod (fun t => hB₁.aemeasurable t) (fun t => hB₂.aemeasurable t)

/-- Product-space version for two Brownian motions. -/
lemma softIndependentBrownian_prod_of_isBrownianReal {Ω₁ Ω₂ : Type}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₁ : IsBrownianReal B₁ μ₁) (hB₂ : IsBrownianReal B₂ μ₂) :
    softIndependentBrownian
      (fun (t : ℝ≥0) (ω : Ω₁ × Ω₂) => B₁ t ω.1)
      (fun (t : ℝ≥0) (ω : Ω₁ × Ω₂) => B₂ t ω.2)
      (μ₁.prod μ₂) :=
  softIndependentBrownian_prod_of_isPreBrownianReal hB₁.toIsPreBrownianReal
    hB₂.toIsPreBrownianReal

/-- A finite family of time samples of two finitely independent processes is
independent. -/
lemma indepFun_finset_time_comp {Ω : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (h : softIndependentBrownian X Y μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι → ℝ≥0) (r : κ → ℝ≥0) :
    IndepFun (fun ω (i : ι) => X (s i) ω) (fun ω (j : κ) => Y (r j) ω) μ := by
  classical
  let I : Finset ℝ≥0 := Finset.univ.image s
  let J : Finset ℝ≥0 := Finset.univ.image r
  have hIJ := h I J
  let φ : (↥I → ℝ) → (ι → ℝ) := fun x i =>
    x ⟨s i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let ψ : (↥J → ℝ) → (κ → ℝ) := fun y j =>
    y ⟨r j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hφ : Measurable φ := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply _
  have hψ : Measurable ψ := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply _
  have hcomp := hIJ.comp hφ hψ
  convert hcomp using 2 <;>
    simp [φ, ψ, Finset.restrict]

/-! ## Time-changed Brownian finite-dimensional laws -/

/-- Pullback of a finite Brownian sample along a map of time indices. -/
noncomputable def brownianTimePullback {ι : Type*} [Fintype ι] (s : ι → ℝ≥0)
    (x : (↥(Finset.univ.image s) → ℝ)) : ι → ℝ :=
  fun i => x ⟨s i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

lemma measurable_brownianTimePullback {ι : Type*} [Fintype ι] (s : ι → ℝ≥0) :
    Measurable (brownianTimePullback s) := by
  classical
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply _

/-- The law of a finite family of time samples of a pre-Brownian motion. -/
lemma hasLaw_brownian_time_comp {Ω : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {ι : Type*} [Fintype ι] (s : ι → ℝ≥0) :
    HasLaw (fun ω (i : ι) => B (s i) ω)
      ((ProbabilityTheory.BrownianReal.projectiveFamily (Finset.univ.image s)).map
        (brownianTimePullback s)) μ := by
  classical
  have hbase : HasLaw (fun ω => (Finset.univ.image s).restrict (fun t => B t ω))
      (ProbabilityTheory.BrownianReal.projectiveFamily (Finset.univ.image s)) μ :=
    hB.hasLaw (Finset.univ.image s)
  have hcomp := (hasLaw_map (X := brownianTimePullback s)
      (measurable_brownianTimePullback s).aemeasurable).comp hbase
  convert hcomp using 2
  funext i
  rfl


/-- The joint finite-dimensional law of two independent pre-Brownian processes
on the same probability space: product of the time-changed projective
Brownian laws. -/
theorem hasLaw_preBrownian_pair_prod {Ω : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B Bt : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBt : IsPreBrownianReal Bt μ)
    (hind : softIndependentBrownian B Bt μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι → ℝ≥0) (r : κ → ℝ≥0) :
    HasLaw (fun ω => ((fun i : ι => B (s i) ω), (fun j : κ => Bt (r j) ω)))
      (((ProbabilityTheory.BrownianReal.projectiveFamily (Finset.univ.image s)).map
          (brownianTimePullback s)).prod
        ((ProbabilityTheory.BrownianReal.projectiveFamily (Finset.univ.image r)).map
          (brownianTimePullback r))) μ := by
  classical
  have hX : HasLaw (fun ω (i : ι) => B (s i) ω)
      ((ProbabilityTheory.BrownianReal.projectiveFamily (Finset.univ.image s)).map
        (brownianTimePullback s)) μ :=
    hasLaw_brownian_time_comp hB s
  have hY : HasLaw (fun ω (j : κ) => Bt (r j) ω)
      ((ProbabilityTheory.BrownianReal.projectiveFamily (Finset.univ.image r)).map
        (brownianTimePullback r)) μ :=
    hasLaw_brownian_time_comp hBt r
  have hind' := indepFun_finset_time_comp hind s r
  exact (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hind'


/-! ## Finite-dimensional laws of a `SoftGaussianLimit` -/

/-- Pullback of the projective Brownian family along the time map of a
finset of times. -/
noncomputable def brownianTimePullbackFinset {α : Type*} (I : Finset α) (s : α → ℝ≥0) :
    (↥(I.image s) → ℝ) → (↥I → ℝ) :=
  fun x i => x ⟨s i.1, Finset.mem_image_of_mem s i.2⟩

lemma measurable_brownianTimePullbackFinset {α : Type*} (I : Finset α) (s : α → ℝ≥0) :
    Measurable (brownianTimePullbackFinset I s) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply _

/-- The finite-dimensional law of a pre-Brownian motion sampled along a
map `s` on a finset of indices. -/
lemma hasLaw_brownian_time_comp_finset {Ω : Type} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {α : Type*} (I : Finset α) (s : α → ℝ≥0) :
    HasLaw (fun ω (i : ↥I) => B (s i.1) ω)
      ((ProbabilityTheory.BrownianReal.projectiveFamily (I.image s)).map
        (brownianTimePullbackFinset I s)) μ := by
  have hbase := hB.hasLaw (I.image s)
  have hcomp := (hasLaw_map (X := brownianTimePullbackFinset I s)
    (measurable_brownianTimePullbackFinset I s).aemeasurable).comp hbase
  convert hcomp using 2
  funext i
  rfl

/-- The finite-dimensional law of `t ↦ B (2 β t)` on a finite set of times. -/
noncomputable def softFirstTimeLaw {T : ℝ} (β : ℝ → ℝ)
    (I : Finset (softTimeInterval T)) : Measure (I → ℝ) :=
  (ProbabilityTheory.BrownianReal.projectiveFamily
    (I.image (fun t : softTimeInterval T => Real.toNNReal (2 * β t.1)))).map
    (brownianTimePullbackFinset I
      (fun t : softTimeInterval T => Real.toNNReal (2 * β t.1)))

/-- The finite-dimensional law of `u ↦ B̃ (2 κ u)` before adding the drift. -/
noncomputable def softSecondBaseTimeLaw {M : ℝ} (κ : ℝ)
    (J : Finset (softTimeInterval M)) : Measure (J → ℝ) :=
  (ProbabilityTheory.BrownianReal.projectiveFamily
    (J.image (fun u : softTimeInterval M => Real.toNNReal (2 * κ * u.1)))).map
    (brownianTimePullbackFinset J
      (fun u : softTimeInterval M => Real.toNNReal (2 * κ * u.1)))

/-- The deterministic drift `u ↦ κ u` on a finite set of times. -/
noncomputable def softSecondShift {M : ℝ} (κ : ℝ)
    (J : Finset (softTimeInterval M)) : (J → ℝ) → (J → ℝ) :=
  fun y j => κ * j.1.1 + y j

lemma measurable_softSecondShift {M : ℝ} (κ : ℝ)
    (J : Finset (softTimeInterval M)) :
    Measurable (softSecondShift κ J) := by
  rw [measurable_pi_iff]
  intro j
  exact measurable_const.add (measurable_pi_apply j)

/-- The finite-dimensional law of `u ↦ κ u + B̃ (2 κ u)` on a finite set of
times. -/
noncomputable def softSecondTimeLaw {M : ℝ} (κ : ℝ)
    (J : Finset (softTimeInterval M)) : Measure (J → ℝ) :=
  (softSecondBaseTimeLaw κ J).map (softSecondShift κ J)

/-- The finite-dimensional evaluation of the pair of continuous paths of a
`SoftGaussianLimit`. -/
noncomputable def softFddEval {T M : ℝ}
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) → (I → ℝ) × (J → ℝ) :=
  fun p => (I.restrict (fun t : softTimeInterval T => p.1 t),
            J.restrict (fun u : softTimeInterval M => p.2 u))

lemma measurable_softFddEval {T M : ℝ}
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    Measurable (softFddEval I J) := by
  have h1 : Measurable (fun p : C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) =>
      I.restrict (fun t : softTimeInterval T => p.1 t)) := by
    rw [measurable_pi_iff]
    intro i
    exact (ContinuousMap.measurable_eval i.1).comp measurable_fst
  have h2 : Measurable (fun p : C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) =>
      J.restrict (fun u : softTimeInterval M => p.2 u)) := by
    rw [measurable_pi_iff]
    intro j
    exact (ContinuousMap.measurable_eval j.1).comp measurable_snd
  exact h1.prodMk h2

/-- The same evaluation directly on the underlying probability space of a
`SoftGaussianLimit`. -/
noncomputable def softGaussianLimitFdd {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    L.Ω → (I → ℝ) × (J → ℝ) :=
  fun ω => (I.restrict (fun t : softTimeInterval T => L.pathFirst ω t),
            J.restrict (fun u : softTimeInterval M => L.pathSecond ω u))

/-- The finite-dimensional law of the first path of a `SoftGaussianLimit` on
a finite set of times. -/
theorem softGaussianLimit_pathFirst_hasLaw {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) :
    letI : MeasurableSpace L.Ω := L.mΩ
    HasLaw (fun (ω : L.Ω) (i : ↥I) => L.pathFirst ω i.1)
      (softFirstTimeLaw β I) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  let s : softTimeInterval T → ℝ≥0 := fun t => Real.toNNReal (2 * β t.1)
  have hX₁ : HasLaw (fun (ω : L.Ω) (i : ↥I) => L.B (s i.1) ω)
      (softFirstTimeLaw β I) L.μ :=
    hasLaw_brownian_time_comp_finset L.brownian_B.toIsPreBrownianReal I s
  have hae : (fun (ω : L.Ω) (i : ↥I) => L.B (s i.1) ω) =ᵐ[L.μ]
      (fun (ω : L.Ω) (i : ↥I) => L.pathFirst ω i.1) := by
    filter_upwards [L.ae_pathFirst] with ω h
    funext i
    exact (h i).symm
  exact hX₁.congr hae.symm

/-- The finite-dimensional law of the second path of a `SoftGaussianLimit` on
a finite set of times. -/
theorem softGaussianLimit_pathSecond_hasLaw {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M)
    (J : Finset (softTimeInterval M)) :
    letI : MeasurableSpace L.Ω := L.mΩ
    HasLaw (fun (ω : L.Ω) (j : ↥J) => L.pathSecond ω j.1)
      (softSecondTimeLaw κ J) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  let r : softTimeInterval M → ℝ≥0 := fun u => Real.toNNReal (2 * κ * u.1)
  let X₂base : L.Ω → (↥J → ℝ) := fun ω (j : ↥J) => L.Btilde (r j.1) ω
  let X₂ : L.Ω → (↥J → ℝ) := fun ω => softSecondShift κ J (X₂base ω)
  have hX₂base : HasLaw X₂base (softSecondBaseTimeLaw κ J) L.μ :=
    hasLaw_brownian_time_comp_finset L.brownian_Btilde.toIsPreBrownianReal J r
  have hshift : HasLaw (softSecondShift κ J)
      ((softSecondBaseTimeLaw κ J).map (softSecondShift κ J))
      (softSecondBaseTimeLaw κ J) :=
    hasLaw_map (measurable_softSecondShift κ J).aemeasurable
  have hX₂ : HasLaw X₂ (softSecondTimeLaw κ J) L.μ := hshift.comp hX₂base
  have hae : X₂ =ᵐ[L.μ] (fun (ω : L.Ω) (j : ↥J) => L.pathSecond ω j.1) := by
    filter_upwards [L.ae_pathSecond] with ω h
    funext j
    simpa only [X₂, X₂base, softSecondShift, r] using (h j).symm
  exact hX₂.congr hae.symm

/-- **Finite-dimensional independence of the two continuous paths of a
`SoftGaussianLimit`.**  For every finite set of times in `[0,T]` and `[0,M]`,
the restrictions of `pathFirst` and `pathSecond` are independent. -/
theorem softGaussianLimit_path_indepFun {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    letI : MeasurableSpace L.Ω := L.mΩ
    IndepFun (fun (ω : L.Ω) (i : ↥I) => L.pathFirst ω i.1)
      (fun (ω : L.Ω) (j : ↥J) => L.pathSecond ω j.1) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  let s : softTimeInterval T → ℝ≥0 := fun t => Real.toNNReal (2 * β t.1)
  let r : softTimeInterval M → ℝ≥0 := fun u => Real.toNNReal (2 * κ * u.1)
  let X₁ : L.Ω → (↥I → ℝ) := fun ω (i : ↥I) => L.B (s i.1) ω
  let X₂base : L.Ω → (↥J → ℝ) := fun ω (j : ↥J) => L.Btilde (r j.1) ω
  let X₂ : L.Ω → (↥J → ℝ) := fun ω => softSecondShift κ J (X₂base ω)
  have hind : IndepFun X₁ X₂ L.μ := by
    have hbase := indepFun_finset_time_comp (h := L.independent)
      (ι := ↥I) (κ := ↥J) (fun i => s i.1) (fun j => r j.1)
    have hshift_ind := hbase.comp (φ := id) (ψ := softSecondShift κ J)
      measurable_id (measurable_softSecondShift κ J)
    simpa [X₁, X₂, X₂base, Function.comp_def] using hshift_ind
  have hae₁ : X₁ =ᵐ[L.μ] (fun (ω : L.Ω) (i : ↥I) => L.pathFirst ω i.1) := by
    filter_upwards [L.ae_pathFirst] with ω h
    funext i
    exact (h i).symm
  have hae₂ : X₂ =ᵐ[L.μ] (fun (ω : L.Ω) (j : ↥J) => L.pathSecond ω j.1) := by
    filter_upwards [L.ae_pathSecond] with ω h
    funext j
    simpa only [X₂, X₂base, softSecondShift, r] using (h j).symm
  exact hind.congr hae₁ hae₂

/-- **Finite-dimensional law of a Gaussian limit model.**  For every finite
set of times in `[0,T]` and `[0,M]`, the pair of time-changed paths has the
product law of the time-changed Brownian projective family. -/
theorem softGaussianLimit_fdd_law {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    letI : MeasurableSpace L.Ω := L.mΩ
    HasLaw (softGaussianLimitFdd L I J)
      ((softFirstTimeLaw β I).prod (softSecondTimeLaw κ J)) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  have hX₁ := softGaussianLimit_pathFirst_hasLaw L I
  have hX₂ := softGaussianLimit_pathSecond_hasLaw L J
  have hind := softGaussianLimit_path_indepFun L I J
  exact (indepFun_iff_hasLaw_prodMk_prod hX₁ hX₂).mp hind

/-- The law of the pair of continuous paths of a `SoftGaussianLimit` has the
explicit product finite-dimensional laws. -/
theorem softGaussianLaw_fdd {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    (softGaussianLaw L).map (softFddEval I J) =
      (softFirstTimeLaw β I).prod (softSecondTimeLaw κ J) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  have hmap : (L.μ.map (fun ω => (L.pathFirst ω, L.pathSecond ω))).map (softFddEval I J) =
      L.μ.map (softGaussianLimitFdd L I J) := by
    rw [Measure.map_map (measurable_softFddEval I J) L.measurable_pair]
    rfl
  have hlaw : softGaussianLaw L =
      L.μ.map (fun ω => (L.pathFirst ω, L.pathSecond ω)) := rfl
  rw [hlaw, hmap]
  exact (softGaussianLimit_fdd_law L I J).map_eq

/-- The finite-dimensional laws of any two `SoftGaussianLimit` models agree. -/
theorem softGaussianLimit_fdd_eq {β : ℝ → ℝ} {κ T M : ℝ}
    (L₁ L₂ : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    (softGaussianLaw L₁).map (softFddEval I J) =
      (softGaussianLaw L₂).map (softFddEval I J) := by
  rw [softGaussianLaw_fdd L₁, softGaussianLaw_fdd L₂]

/-- The finite-dimensional laws of the underlying pair coordinates of any
two `SoftGaussianLimit` models agree. -/
theorem softGaussianLimit_fdd_map_eq {β : ℝ → ℝ} {κ T M : ℝ}
    (L₁ L₂ : SoftGaussianLimit β κ T M)
    (I : Finset (softTimeInterval T)) (J : Finset (softTimeInterval M)) :
    letI : MeasurableSpace L₁.Ω := L₁.mΩ
    letI : MeasurableSpace L₂.Ω := L₂.mΩ
    L₁.μ.map (softGaussianLimitFdd L₁ I J) =
      L₂.μ.map (softGaussianLimitFdd L₂ I J) := by
  letI : MeasurableSpace L₁.Ω := L₁.mΩ
  letI : MeasurableSpace L₂.Ω := L₂.mΩ
  have h1 := (softGaussianLimit_fdd_law L₁ I J).map_eq
  have h2 := (softGaussianLimit_fdd_law L₂ I J).map_eq
  exact h1.trans h2.symm

end RieszChaos.ProofsB
