module

public import RieszChaos.Infra.TraceLog
public import RieszChaos.Infra.Isonormal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Second Gaussian chaos `I₂(A)` for Hilbert--Schmidt operators

This module implements the centred Gaussian quadratic form `I₂(A)` of
`Coulomb-subcritical-rev1.tex`, TeX 184–188 (inside the passage TeX 181–194):
for a symmetric Hilbert--Schmidt operator `A` with spectral resolution `res`
(an eigenbasis `b` and real eigenvalues `λ`), and an isonormal Gaussian field
`W : H → Ω → ℝ` on a real Hilbert space `H` over a probability space `(Ω, μ)`,

`I₂(A) = ∑ j λ j (W(e_j)² - 1)`,

with convergence in `L²(μ)`.

## Main definitions

* `partialSecondChaos res W F`: the finite spectral partial sum
  `∑ i ∈ F, λ i (W (b i)² - 1)` for `F : Finset res.ι` (TeX 184–188).
* `IsSecondChaosLimit res W μ I`: the predicate that `I ∈ L²(μ)` and the finite
  partial sums converge to `I` in `L²(μ)`, expressed by
  `Tendsto (fun F => eLpNorm (I - partialSecondChaos res W F) 2 μ) atTop (𝓝 0)`
  on finite subsets ordered by inclusion (TeX 184–188).
* `secondChaos res W μ`: the chosen limit of the second chaos along `res`, with
  the total fallback `0` when no `L²(μ)` limit exists; it is characterised by
  `isSecondChaosLimit_secondChaos` and `isSecondChaosLimit_secondChaos_iff`
  whenever a limit exists (TeX 184–188).

The definitions do not assume that `W` is isonormal; explicit integrability
hypotheses on `W` (`IsSecondChaosL4`, and measurability hypotheses in the
lemmas below) make every finite partial sum `L²(μ)`. The isonormal hypothesis
(the canonical `IsonormalProcess` of `RieszChaos.Infra.Isonormal`) belongs to the
separate existence theorem `exists_secondChaosLimit`.

## Open proof nodes (`sorry`)

* `exists_secondChaosLimit`: existence of an `L²(μ)` limit of the finite
  spectral partial sums under an isonormal Gaussian field `W` (TeX 184–188).
* `isSecondChaosLimit_eq_ae_of_resolution`: independence of the `L²(μ)` limit
  from the chosen spectral resolution/eigenbasis of `A` (TeX 184–188).

No other declaration in this module uses `sorry`; zero-resolution/zero-limit
lemmas, uniqueness of the `L²` limit and all finite-sum measurability/MemLp
lemmas are proved with standard axioms only.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace NNReal ENNReal

namespace RieszChaos

universe u v

section Basic

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type v}

/-- The `i`-th summand `λ i * (W (b i)² - 1)` of the second Gaussian chaos
along a spectral resolution `res` and a field `W : H → Ω → ℝ`.
(TeX 184–188.) -/
noncomputable def secondChaosTerm {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (i : res.ι) : Ω → ℝ :=
  fun ω => res.lam i * ((W (res.b i) ω) ^ 2 - 1)

/-- The finite spectral partial sum
`∑ i ∈ F, λ i * (W (b i)² - 1)` of the second Gaussian chaos `I₂(A)` along a
spectral resolution `res`, for a finite set `F : Finset res.ι`.
(TeX 184–188.) -/
noncomputable def partialSecondChaos {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (F : Finset res.ι) : Ω → ℝ :=
  fun ω => ∑ i ∈ F, res.lam i * ((W (res.b i) ω) ^ 2 - 1)

/-- The value of a finite second-chaos partial sum at a configuration `ω`.
(TeX 184–188.) -/
@[simp]
theorem partialSecondChaos_apply {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (F : Finset res.ι) (ω : Ω) :
    partialSecondChaos res W F ω =
      ∑ i ∈ F, res.lam i * ((W (res.b i) ω) ^ 2 - 1) := rfl

/-- The value of a second-chaos summand at a configuration `ω`.
(TeX 184–188.) -/
@[simp]
theorem secondChaosTerm_apply {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (i : res.ι) (ω : Ω) :
    secondChaosTerm res W i ω = res.lam i * ((W (res.b i) ω) ^ 2 - 1) := rfl

/-- The finite spectral partial sum is the finite sum of its summands.
(TeX 184–188.) -/
theorem partialSecondChaos_eq_sum {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (F : Finset res.ι) :
    partialSecondChaos res W F = ∑ i ∈ F, secondChaosTerm res W i := by
  ext ω
  simp [partialSecondChaos, secondChaosTerm]

/-- The empty spectral partial sum vanishes. (TeX 184–188.) -/
@[simp]
theorem partialSecondChaos_empty {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) :
    partialSecondChaos res W ∅ = 0 := by
  ext ω
  simp [partialSecondChaos]

/-- Adding one index adds the corresponding second-chaos summand.
(TeX 184–188.) -/
theorem partialSecondChaos_insert {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    [DecidableEq res.ι] (W : H → Ω → ℝ) (i : res.ι) (F : Finset res.ι) (hi : i ∉ F) :
    partialSecondChaos res W (insert i F) =
      secondChaosTerm res W i + partialSecondChaos res W F := by
  ext ω
  simp [partialSecondChaos, secondChaosTerm, Finset.sum_insert hi]

/-- If all eigenvalues of the resolution vanish, every finite spectral partial
sum vanishes identically. (TeX 184–188.) -/
theorem partialSecondChaos_eq_zero_of_lam_eq_zero {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ}
    (hlam : ∀ i : res.ι, res.lam i = 0) (F : Finset res.ι) :
    partialSecondChaos res W F = 0 := by
  ext ω
  simp [partialSecondChaos, hlam]

/-- Every finite spectral partial sum for the canonical zero resolution of the
zero operator vanishes identically. (TeX 184–188.) -/
theorem partialSecondChaos_hasSpectralResolution_zero [CompleteSpace H]
    (W : H → Ω → ℝ) (F : Finset (hasSpectralResolution_zero (E := H)).ι) :
    partialSecondChaos (hasSpectralResolution_zero (E := H)) W F = 0 :=
  partialSecondChaos_eq_zero_of_lam_eq_zero _
    (by intro i; rfl) F

variable [MeasurableSpace Ω]

/-- `I` is an `L²(μ)` limit of the finite spectral partial sums of the second
Gaussian chaos `I₂(A)` along the resolution `res`: `I ∈ L²(μ)` and
`eLpNorm (I - partialSecondChaos res W F) 2 μ → 0` along `Finset res.ι`
ordered by inclusion. This is strong `L²(μ)` convergence in the `eLpNorm`
seminorm, not convergence in distribution. (TeX 184–188.) -/
def IsSecondChaosLimit {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (μ : Measure Ω) (I : Ω → ℝ) : Prop :=
  MemLp I 2 μ ∧
    Tendsto (fun F : Finset res.ι =>
      eLpNorm (I - partialSecondChaos res W F) 2 μ) atTop (𝓝 0)

/-- Explicit `L⁴(μ)` integrability hypothesis on the field `W` along a
resolution `res`: each coordinate `W (b i)` lies in `L⁴(μ)`. Under a finite
measure `μ`, this makes every quadratic summand
`λ i (W (b i)² - 1)` and every finite partial sum lie in `L²(μ)`; it is not
hidden in the definitions. (TeX 184–188.) -/
def IsSecondChaosL4 {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ i : res.ι, MemLp (W (res.b i)) 4 μ

/-- The zero field satisfies `IsSecondChaosL4`, so this integrability
predicate is non-vacuous (TeX 184–188). -/
theorem exists_isSecondChaosL4 {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (μ : Measure Ω) : ∃ W : H → Ω → ℝ, IsSecondChaosL4 res W μ :=
  ⟨fun _ _ => 0, fun _ => MemLp.zero⟩

/-- The `i`-th second-chaos summand is measurable when `W (b i)` is.
(TeX 184–188.) -/
theorem measurable_secondChaosTerm {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} (i : res.ι) (hWi : Measurable (W (res.b i))) :
    Measurable (secondChaosTerm res W i) := by
  unfold secondChaosTerm
  exact measurable_const.mul ((hWi.pow_const 2).sub measurable_const)

/-- The `i`-th second-chaos summand is almost everywhere strongly measurable
when `W (b i)` is. (TeX 184–188.) -/
theorem aestronglyMeasurable_secondChaosTerm {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    (i : res.ι) (hWi : AEStronglyMeasurable (W (res.b i)) μ) :
    AEStronglyMeasurable (secondChaosTerm res W i) μ := by
  unfold secondChaosTerm
  exact aestronglyMeasurable_const.mul
    ((hWi.pow 2).sub aestronglyMeasurable_const)

/-- Under `MemLp (W (b i)) 4 μ` and a finite measure `μ`, the `i`-th summand
`λ i (W (b i)² - 1)` lies in `L²(μ)`. (TeX 184–188.) -/
theorem memLp_secondChaosTerm {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (i : res.ι)
    (hWi : MemLp (W (res.b i)) 4 μ) :
    MemLp (secondChaosTerm res W i) 2 μ := by
  have hpow : MemLp (fun ω => (W (res.b i) ω) ^ 2) 2 μ := by
    have h := hWi.norm_rpow_div (p := 4) (q := 2) (by simp) (by simp)
    have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
      have hcoe : ((4 / 2 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞) / 2 :=
        ENNReal.coe_div (p := (4 : ℝ≥0)) (r := (2 : ℝ≥0)) (by norm_num)
      rw [← hcoe]
      norm_num
    rw [hdiv] at h
    simpa [Real.norm_eq_abs, sq_abs, Real.rpow_two] using h
  have hsub : MemLp (fun ω => (W (res.b i) ω) ^ 2 - 1) 2 μ :=
    hpow.sub (memLp_const (1 : ℝ))
  have hscaled : MemLp (fun ω => res.lam i * ((W (res.b i) ω) ^ 2 - 1)) 2 μ :=
    hsub.const_mul (res.lam i)
  exact hscaled

/-- Every finite spectral partial sum is almost everywhere strongly measurable
when all coordinates `W (b i)` are. (TeX 184–188.) -/
theorem aestronglyMeasurable_partialSecondChaos {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    (hW : ∀ i : res.ι, AEStronglyMeasurable (W (res.b i)) μ)
    (F : Finset res.ι) :
    AEStronglyMeasurable (partialSecondChaos res W F) μ := by
  have h : AEStronglyMeasurable (fun ω => ∑ i ∈ F, secondChaosTerm res W i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum F
      (fun i _ => aestronglyMeasurable_secondChaosTerm res i (hW i))
  exact h

/-- Every finite spectral partial sum is measurable when all coordinates
`W (b i)` are. (TeX 184–188.) -/
theorem measurable_partialSecondChaos {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ}
    (hW : ∀ i : res.ι, Measurable (W (res.b i)))
    (F : Finset res.ι) :
    Measurable (partialSecondChaos res W F) := by
  have h : Measurable (fun ω => ∑ i ∈ F, secondChaosTerm res W i ω) :=
    Finset.measurable_fun_sum F (fun i _ => measurable_secondChaosTerm res i (hW i))
  exact h

/-- Under the explicit hypothesis `IsSecondChaosL4 res W μ` and a finite measure
`μ`, every finite spectral partial sum lies in `L²(μ)`. (TeX 184–188.) -/
theorem memLp_partialSecondChaos {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hW : IsSecondChaosL4 res W μ) (F : Finset res.ι) :
    MemLp (partialSecondChaos res W F) 2 μ := by
  have h : MemLp (fun ω => ∑ i ∈ F, secondChaosTerm res W i ω) 2 μ :=
    memLp_finsetSum F (fun i _ => memLp_secondChaosTerm res i (hW i))
  exact h

/-- The `L²(μ)` limit of the finite second-chaos partial sums is unique up to
`μ`-almost-everywhere equality. (TeX 184–188.) -/
theorem isSecondChaosLimit_eq_ae {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} {μ : Measure Ω} {I J : Ω → ℝ}
    (hI : IsSecondChaosLimit res W μ I) (hJ : IsSecondChaosLimit res W μ J) :
    I =ᵐ[μ] J := by
  have hle : ∀ F : Finset res.ι,
      eLpNorm (I - J) 2 μ ≤
        eLpNorm (I - partialSecondChaos res W F) 2 μ +
          eLpNorm (J - partialSecondChaos res W F) 2 μ := by
    intro F
    have hdecomp : I - J =
        (I - partialSecondChaos res W F) +
          (partialSecondChaos res W F - J) := by
      ext ω
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    calc
      eLpNorm (I - J) 2 μ =
          eLpNorm ((I - partialSecondChaos res W F) +
            (partialSecondChaos res W F - J)) 2 μ := by rw [hdecomp]
      _ ≤ eLpNorm (I - partialSecondChaos res W F) 2 μ +
            eLpNorm (partialSecondChaos res W F - J) 2 μ :=
          eLpNorm_add_le (by norm_num)
      _ = eLpNorm (I - partialSecondChaos res W F) 2 μ +
            eLpNorm (J - partialSecondChaos res W F) 2 μ := by
          rw [eLpNorm_sub_comm (partialSecondChaos res W F) J 2 μ]
  have hsum : Tendsto (fun F : Finset res.ι =>
      eLpNorm (I - partialSecondChaos res W F) 2 μ +
        eLpNorm (J - partialSecondChaos res W F) 2 μ) atTop (𝓝 0) := by
    have h := hI.2.add hJ.2
    simpa using h
  have hzero_le : eLpNorm (I - J) 2 μ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hle
  have hzero : eLpNorm (I - J) 2 μ = 0 :=
    le_antisymm hzero_le zero_le
  have hae : I - J =ᵐ[μ] (0 : Ω → ℝ) :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hzero
  exact hae.mono fun ω hω => sub_eq_zero.mp hω

/-- The zero resolution (all eigenvalues equal to zero) has zero finite partial
sums, so zero is an `L²(μ)` limit. (TeX 184–188.) -/
theorem isSecondChaosLimit_zero_of_lam_eq_zero {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    (hlam : ∀ i : res.ι, res.lam i = 0) :
    IsSecondChaosLimit res W μ (0 : Ω → ℝ) := by
  refine ⟨MemLp.zero, ?_⟩
  have hzero : (fun F : Finset res.ι =>
      eLpNorm ((0 : Ω → ℝ) - partialSecondChaos res W F) 2 μ) =
      fun _ => (0 : ℝ≥0∞) := by
    funext F
    rw [partialSecondChaos_eq_zero_of_lam_eq_zero res hlam F]
    simp
  rw [hzero]
  exact tendsto_const_nhds

/-- The canonical zero resolution of the zero operator in `TraceLog` has zero
second-chaos limit. (TeX 184–188.) -/
theorem isSecondChaosLimit_zero_of_hasSpectralResolution_zero [CompleteSpace H]
    {W : H → Ω → ℝ} {μ : Measure Ω} :
    IsSecondChaosLimit (hasSpectralResolution_zero (E := H)) W μ (0 : Ω → ℝ) := by
  apply isSecondChaosLimit_zero_of_lam_eq_zero
  intro i
  rfl

/-- If the resolution has only zero eigenvalues, the only `L²(μ)` limit of the
second-chaos partial sums is the zero class. (TeX 184–188.) -/
theorem isSecondChaosLimit_eq_zero_ae_of_lam_eq_zero {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω} {I : Ω → ℝ}
    (hlam : ∀ i : res.ι, res.lam i = 0) (hI : IsSecondChaosLimit res W μ I) :
    I =ᵐ[μ] (0 : Ω → ℝ) :=
  isSecondChaosLimit_eq_ae res hI (isSecondChaosLimit_zero_of_lam_eq_zero res hlam)

/-- Each coordinate `W a` of an isonormal process has a Gaussian law, derived
from the finite joint law in `IsonormalProcess.joint_law` for the one-point
family. (TeX 184–188.) -/
lemma IsonormalProcess.hasGaussianLaw_coord {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (a : H) :
    ProbabilityTheory.HasGaussianLaw (W a) μ := by
  let a1 : Fin 1 → H := fun _ => a
  let φ : Ω → EuclideanSpace ℝ (Fin 1) :=
    fun ω => WithLp.toLp 2 (fun i : Fin 1 => W (a1 i) ω)
  have hφ : Measurable φ := hW.measurable_joint a1
  have hlaw : μ.map φ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun i j : Fin 1 => ⟪a1 i, a1 j⟫_ℝ) := hW.joint_law a1
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hGφ : ProbabilityTheory.IsGaussian (μ.map φ) := by
    rw [hlaw]
    exact ProbabilityTheory.isGaussian_multivariateGaussian
  have hL : Measurable L := by fun_prop
  have hGL : ProbabilityTheory.IsGaussian ((μ.map φ).map L) :=
    isGaussian_map_of_measurable hL
  have hfun : (W a) = L ∘ φ := by
    ext ω
    simp [L, φ, a1]
  have hmap : μ.map (W a) = (μ.map φ).map L := by
    rw [hfun]
    exact (Measure.map_map hL hφ).symm
  have hG : ProbabilityTheory.IsGaussian (μ.map (W a)) := by
    rw [hmap]
    exact hGL
  exact ⟨(hW.measurable_coord a).aemeasurable, hG⟩

/-- Every coordinate of an isonormal process lies in `L⁴(μ)`, derived from its
finite joint law and the Gaussian moments of the coordinate projection.
(TeX 184–188.) -/
lemma IsonormalProcess.memLp_coord {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (a : H) :
    MemLp (W a) 4 μ := by
  let a1 : Fin 1 → H := fun _ => a
  let φ : Ω → EuclideanSpace ℝ (Fin 1) :=
    fun ω => WithLp.toLp 2 (fun i : Fin 1 => W (a1 i) ω)
  have hφ : Measurable φ := hW.measurable_joint a1
  have hlaw : μ.map φ =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.of fun i j : Fin 1 => ⟪a1 i, a1 j⟫_ℝ) := hW.joint_law a1
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hmemL : MemLp L 4 (μ.map φ) := by
    rw [hlaw]
    exact ProbabilityTheory.IsGaussian.memLp_dual _ L 4 (by simp)
  have hmem : MemLp (L ∘ φ) 4 μ :=
    (memLp_map_measure_iff hmemL.aestronglyMeasurable hφ.aemeasurable).1 hmemL
  have hfun : (fun ω => L (φ ω)) = W a := by
    ext ω
    simp [L, φ, a1]
  simpa [Function.comp_def, hfun] using hmem

/-- An isonormal process satisfies the explicit `L⁴(μ)` hypothesis
`IsSecondChaosL4` along every spectral resolution. (TeX 184–188.) -/
theorem isSecondChaosL4_of_isonormal {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) :
    IsSecondChaosL4 res W μ :=
  fun i => hW.memLp_coord (res.b i)

/-- Every finite partial sum of the second chaos is measurable under an
isonormal process. (TeX 184–188.) -/
theorem measurable_partialSecondChaos_of_isonormal {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (F : Finset res.ι) :
    Measurable (partialSecondChaos res W F) :=
  measurable_partialSecondChaos res (fun i => hW.measurable_coord (res.b i)) F

/-- Every finite partial sum of the second chaos lies in `L²(μ)` under an
isonormal process on a probability space. (TeX 184–188.) -/
theorem memLp_partialSecondChaos_of_isonormal {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (F : Finset res.ι) :
    MemLp (partialSecondChaos res W F) 2 μ :=
  memLp_partialSecondChaos res (isSecondChaosL4_of_isonormal res hW) F

/-- **Open node (existence of the second-chaos `L²` limit).** Let `A` be a
symmetric Hilbert--Schmidt operator with spectral resolution `res` on a real
Hilbert space `H`, and let `W` be an isonormal Gaussian field on `H` over a
probability space `(Ω, μ)`. Then the finite spectral partial sums
`∑ i ∈ F, λ i (W (b i)² - 1)` converge in `L²(μ)` to some `I ∈ L²(μ)`, i.e.
`IsSecondChaosLimit res W μ I`. This is the `L²` convergence assertion of
TeX 184–188; its proof is an open Phase-2 node. (TeX 184–188.) -/
theorem exists_secondChaosLimit [CompleteSpace H] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) :
    ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I := by
  sorry

/-- The chosen value `I₂(A)` of the second Gaussian chaos along a spectral
resolution `res`: if an `L²(μ)` limit `I` of the finite partial sums exists,
`secondChaos res W μ` is such a limit, chosen classically; otherwise it is the
total fallback `0 : Ω → ℝ`. Under an isonormal field `W`, the existence
theorem `exists_secondChaosLimit` ensures that the fallback is not reached and
that `secondChaos res W μ` satisfies `IsSecondChaosLimit res W μ`.
(TeX 184–188.) -/
noncomputable def secondChaos {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (μ : Measure Ω) : Ω → ℝ := by
  classical
  exact if h : ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I then Classical.choose h else 0

/-- When an `L²(μ)` limit exists, the chosen `secondChaos res W μ` is an
`L²(μ)` limit: `IsSecondChaosLimit res W μ (secondChaos res W μ)`.
(TeX 184–188.) -/
theorem isSecondChaosLimit_secondChaos {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} {μ : Measure Ω}
    (h : ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I) :
    IsSecondChaosLimit res W μ (secondChaos res W μ) := by
  classical
  rw [secondChaos, dite_eq_left h]
  exact Classical.choose_spec h

/-- `secondChaos res W μ` is an `L²(μ)` limit exactly when some `L²(μ)` limit
exists; outside the existence locus it is the zero fallback.
(TeX 184–188.) -/
theorem isSecondChaosLimit_secondChaos_iff {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω} :
    IsSecondChaosLimit res W μ (secondChaos res W μ) ↔
      ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I := by
  constructor
  · intro h
    exact ⟨secondChaos res W μ, h⟩
  · exact isSecondChaosLimit_secondChaos res

/-- Outside the existence locus, the chosen `secondChaos res W μ` is the total
fallback `0 : Ω → ℝ`. (TeX 184–188.) -/
theorem secondChaos_eq_zero_of_not_exists {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    (h : ¬ ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I) :
    secondChaos res W μ = 0 := by
  classical
  rw [secondChaos]
  exact dite_eq_right h

/-- Under an isonormal field `W`, the chosen `secondChaos res W μ` is an
`L²(μ)` limit. (TeX 184–188.) -/
theorem isSecondChaosLimit_secondChaos_of_isonormal [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) :
    IsSecondChaosLimit res W μ (secondChaos res W μ) :=
  isSecondChaosLimit_secondChaos res (exists_secondChaosLimit res hW)

/-- Any `IsSecondChaosLimit` limit is `μ`-almost everywhere equal to the chosen
`secondChaos res W μ`. (TeX 184–188.) -/
theorem secondChaos_eq_ae_of_isSecondChaosLimit {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω} {I : Ω → ℝ}
    (hI : IsSecondChaosLimit res W μ I) :
    secondChaos res W μ =ᵐ[μ] I :=
  isSecondChaosLimit_eq_ae res
    (isSecondChaosLimit_secondChaos res ⟨I, hI⟩) hI

/-- **Open node (resolution independence).** If `res₁` and `res₂` are two
spectral resolutions of the same bounded operator `A` and `W` is isonormal,
then any two `L²(μ)` limits of the second-chaos finite partial sums along
`res₁` and `res₂` agree `μ`-almost everywhere. This is the eigenbasis
independence of `I₂(A) = ∑ j λ j (W(e_j)² - 1)` in TeX 184–188; left open in
Phase 2. (TeX 184–188.) -/
theorem isSecondChaosLimit_eq_ae_of_resolution [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : H →L[ℝ] H}
    (res₁ res₂ : HasSpectralResolution A)
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {I J : Ω → ℝ}
    (hI : IsSecondChaosLimit res₁ W μ I) (hJ : IsSecondChaosLimit res₂ W μ J) :
    I =ᵐ[μ] J := by
  sorry

/-- The chosen `secondChaos` values along two spectral resolutions of the same
operator agree `μ`-almost everywhere under an isonormal field; proved from the
open resolution-independence and existence nodes. (TeX 184–188.) -/
theorem secondChaos_eq_ae_of_resolution [CompleteSpace H] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : H →L[ℝ] H} (res₁ res₂ : HasSpectralResolution A)
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) :
    secondChaos res₁ W μ =ᵐ[μ] secondChaos res₂ W μ :=
  isSecondChaosLimit_eq_ae_of_resolution res₁ res₂ hW
    (isSecondChaosLimit_secondChaos_of_isonormal res₁ hW)
    (isSecondChaosLimit_secondChaos_of_isonormal res₂ hW)

/-- For a resolution with all eigenvalues zero, the chosen `secondChaos` is
`μ`-almost everywhere zero. (TeX 184–188.) -/
theorem secondChaos_eq_zero_ae_of_lam_eq_zero {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    (hlam : ∀ i : res.ι, res.lam i = 0) :
    secondChaos res W μ =ᵐ[μ] (0 : Ω → ℝ) :=
  secondChaos_eq_ae_of_isSecondChaosLimit res
    (isSecondChaosLimit_zero_of_lam_eq_zero res hlam)

/-- If zero is an `L²(μ)` limit of the finite second-chaos partial sums, the
chosen `secondChaos` is `μ`-almost everywhere zero. (TeX 184–188.) -/
theorem secondChaos_eq_zero_ae_of_isSecondChaosLimit_zero {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) {W : H → Ω → ℝ} {μ : Measure Ω}
    (h0 : IsSecondChaosLimit res W μ (0 : Ω → ℝ)) :
    secondChaos res W μ =ᵐ[μ] (0 : Ω → ℝ) :=
  secondChaos_eq_ae_of_isSecondChaosLimit res h0

/-- For the canonical zero resolution of the zero operator, the chosen
`secondChaos` is `μ`-almost everywhere zero. (TeX 184–188.) -/
theorem secondChaos_hasSpectralResolution_zero_eq_zero_ae [CompleteSpace H]
    {W : H → Ω → ℝ} {μ : Measure Ω} :
    secondChaos (hasSpectralResolution_zero (E := H)) W μ =ᵐ[μ] (0 : Ω → ℝ) :=
  secondChaos_eq_zero_ae_of_lam_eq_zero _
    (by intro i; rfl)

end Basic

end RieszChaos
