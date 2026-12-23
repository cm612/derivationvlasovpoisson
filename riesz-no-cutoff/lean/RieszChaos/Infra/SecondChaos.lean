module

public import RieszChaos.Infra.TraceLog
public import RieszChaos.Infra.Isonormal
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration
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

## Proof status

* `exists_secondChaosLimit`: existence of an `L²(μ)` limit of the finite
  spectral partial sums under an isonormal Gaussian field `W` (TeX 184–188),
  proved via pairwise orthogonality of the spectral summands in `L²(μ)` and
  completeness of `L²(μ)`.
* `isSecondChaosLimit_eq_ae_of_resolution`: independence of the `L²(μ)` limit
  from the chosen spectral resolution/eigenbasis of `A` (TeX 184–188), proved
  by comparing spectral blocks on common eigenspaces, changing orthonormal
  bases there, and truncating at `|λ| ≥ 1/(n+1)`.

All declarations in this module are proved with standard axioms only.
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

section ResolutionAux

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}

lemma finite_lam_eq_of_ne_zero (res : HasSpectralResolution A) {c : ℝ} (hc : c ≠ 0) :
    {i : res.ι | res.lam i = c}.Finite := by
  have hpos : 0 < c ^ 2 := by simpa [sq_abs] using pow_pos (abs_pos.mpr hc) 2
  have ht := res.summable_sq.tendsto_cofinite_zero
  have hev : ∀ᶠ i in cofinite, (res.lam i) ^ 2 < c ^ 2 :=
    ht.eventually (Iio_mem_nhds hpos)
  have hfin : ({i : res.ι | (res.lam i) ^ 2 < c ^ 2}ᶜ).Finite :=
    Filter.mem_cofinite.mp hev
  refine hfin.subset ?_
  intro i hi
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [show res.lam i = c from hi]

lemma finite_lam_abs_ge (res : HasSpectralResolution A) {ε : ℝ} (hε : 0 < ε) :
    {i : res.ι | ε ≤ |res.lam i|}.Finite := by
  have hpos : 0 < ε ^ 2 := pow_pos hε 2
  have ht := res.summable_sq.tendsto_cofinite_zero
  have hev : ∀ᶠ i in cofinite, (res.lam i) ^ 2 < ε ^ 2 :=
    ht.eventually (Iio_mem_nhds hpos)
  have hfin : ({i : res.ι | (res.lam i) ^ 2 < ε ^ 2}ᶜ).Finite :=
    Filter.mem_cofinite.mp hev
  refine hfin.subset ?_
  intro i hi
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hi' : ε ≤ |res.lam i| := hi
  have hmul : ε ^ 2 ≤ |res.lam i| ^ 2 := by
    nlinarith [abs_nonneg (res.lam i), hε, hi']
  simpa [sq_abs] using hmul

lemma coeff_eq_eigen_zero (res : HasSpectralResolution A) {x : H} {c : ℝ}
    (hx : A x = c • x) (k : res.ι) :
    (res.lam k - c) * ⟪res.b k, x⟫_ℝ = 0 := by
  classical
  let coeff : res.ι → ℝ := fun i => ⟪res.b i, x⟫_ℝ
  have hrepr : HasSum (fun i => coeff i • res.b i) x := by
    simpa [coeff, HilbertBasis.repr_apply_apply] using res.b.hasSum_repr x
  have hAx : HasSum (fun i => A (coeff i • res.b i)) (A x) := hrepr.mapL A
  have hinner := hAx.mapL (innerSL ℝ (res.b k))
  have hcoef : (fun i : res.ι => innerSL ℝ (res.b k) (A (coeff i • res.b i)))
      = fun i => if i = k then res.lam k * coeff k else 0 := by
    funext i
    by_cases hik : i = k
    · subst i
      have hself : ⟪res.b k, res.b k⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, res.b.orthonormal.norm_eq_one k]
        norm_num
      simp [coeff, res.eigen, innerSL_apply_apply, res.b.orthonormal.norm_eq_one k]
      ring
    · have hki : k ≠ i := fun h => hik h.symm
      simp [coeff, res.eigen, innerSL_apply_apply, hik,
        res.b.orthonormal.inner_eq_zero hki]
  rw [hcoef] at hinner
  have hval := (hasSum_ite_eq k (res.lam k * coeff k)).unique hinner
  rw [innerSL_apply_apply] at hval
  have hright : ⟪res.b k, A x⟫_ℝ = c * ⟪res.b k, x⟫_ℝ := by
    rw [hx, inner_smul_right]
  rw [hright] at hval
  have hval' : res.lam k * ⟪res.b k, x⟫_ℝ = c * ⟪res.b k, x⟫_ℝ := by
    simpa [coeff] using hval
  rw [sub_mul, hval', sub_self]

end ResolutionAux

section CoordinateLinearity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type v} [MeasurableSpace Ω]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}

lemma memLp_two_coord (hW : IsonormalProcess μ W) (a : H) :
    MemLp (W a) 2 μ :=
  (hW.memLp_coord a).mono_exponent (by norm_num)

lemma integral_coord_mul_coord (hW : IsonormalProcess μ W) (a b : H) :
    ∫ ω, W a ω * W b ω ∂μ = ⟪a, b⟫_ℝ := by
  have ha := memLp_two_coord hW a
  have hb := memLp_two_coord hW b
  have hcov := hW.covariance_coord a b
  rw [covariance_eq_sub ha hb, hW.integral_coord a, hW.integral_coord b] at hcov
  simpa using hcov

noncomputable def coordLp (hW : IsonormalProcess μ W) (a : H) : Lp ℝ 2 μ :=
  (memLp_two_coord hW a).toLp (W a)

lemma coeFn_coordLp (hW : IsonormalProcess μ W) (a : H) :
    (coordLp hW a : Ω → ℝ) =ᵐ[μ] W a :=
  (memLp_two_coord hW a).coeFn_toLp

lemma coordLp_inner (hW : IsonormalProcess μ W) (a b : H) :
    ⟪coordLp hW a, coordLp hW b⟫_ℝ = ⟪a, b⟫_ℝ := by
  rw [L2.inner_def]
  have hae : (fun ω => ⟪(coordLp hW a : Ω → ℝ) ω, (coordLp hW b : Ω → ℝ) ω⟫_ℝ)
      =ᵐ[μ] fun ω => W a ω * W b ω := by
    filter_upwards [coeFn_coordLp hW a, coeFn_coordLp hW b] with ω ha hb
    rw [ha, hb, RCLike.inner_apply]
    simp [mul_comm]
  rw [integral_congr_ae hae]
  exact integral_coord_mul_coord hW a b

omit [IsProbabilityMeasure μ] in
lemma memLp_toLp_finset_sum_apply
    {ι : Type*} {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (s : Finset ι) :
    (memLp_finsetSum s (fun i _ => hf i)).toLp (fun ω => ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.toLp_zero _
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simp only [Finset.sum_insert ha]
      rw [← ih]
      change ((hf a).add (memLp_finsetSum s (fun i _ => hf i))).toLp
        (f a + fun ω => ∑ i ∈ s, f i ω) =
        (hf a).toLp (f a) + (memLp_finsetSum s (fun i _ => hf i)).toLp
          (fun ω => ∑ i ∈ s, f i ω)
      rw [MemLp.toLp_add]

lemma coord_eq_finset_sum_ae (hW : IsonormalProcess μ W)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → H) :
    W (∑ i ∈ s, c i • v i) =ᵐ[μ]
      fun ω => ∑ i ∈ s, c i * W (v i) ω := by
  classical
  let x : H := ∑ i ∈ s, c i • v i
  let f : ι → Ω → ℝ := fun i ω => c i * W (v i) ω
  have hvi : ∀ i, MemLp (W (v i)) 2 μ := fun i => memLp_two_coord hW (v i)
  have hfi : ∀ i, MemLp (f i) 2 μ := fun i => (hvi i).const_mul (c i)
  let g : Ω → ℝ := fun ω => ∑ i ∈ s, f i ω
  have hg : MemLp g 2 μ := memLp_finsetSum s (fun i _ => hfi i)
  let T : H → Lp ℝ 2 μ := fun a => coordLp hW a
  let u : Lp ℝ 2 μ := T x
  let V : Lp ℝ 2 μ := ∑ i ∈ s, c i • T (v i)
  have hann : ∀ a : H, ⟪u - V, T a⟫_ℝ = 0 := by
    intro a
    have hu : ⟪u, T a⟫_ℝ = ⟪x, a⟫_ℝ := coordLp_inner hW x a
    have hV : ⟪V, T a⟫_ℝ = ∑ i ∈ s, c i * ⟪v i, a⟫_ℝ := by
      dsimp [V]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_left, coordLp_inner]
    have hVx : (∑ i ∈ s, c i * ⟪v i, a⟫_ℝ) = ⟪x, a⟫_ℝ := by
      dsimp [x]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_left]
    rw [inner_sub_left, hu, hV, hVx, sub_self]
  have huV : u = V := by
    have hself : ⟪u - V, u - V⟫_ℝ = 0 := by
      have h1 : ⟪u - V, u⟫_ℝ = 0 := by
        dsimp [u]
        exact hann x
      have h2 : ⟪u - V, V⟫_ℝ = 0 := by
        dsimp [V]
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [inner_smul_right, hann (v i), mul_zero]
      rw [inner_sub_right, h1, h2, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  have hsingle : ∀ i ∈ s, (hfi i).toLp (f i) = c i • T (v i) := by
    intro i hi
    have h' : (hfi i).toLp (f i) =
        ((hvi i).const_smul (c i)).toLp (c i • W (v i)) := by
      exact MemLp.toLp_congr (hfi i) ((hvi i).const_smul (c i))
        (Eventually.of_forall fun ω => rfl)
    rw [h', MemLp.toLp_const_smul]
    rfl
  have htoLp_g : hg.toLp g = V := by
    have h := memLp_toLp_finset_sum_apply hfi s
    -- h : toLp sum f = ∑ toLp f_i
    have h2 : (∑ i ∈ s, (hfi i).toLp (f i)) = V := by
      dsimp [V]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact hsingle i hi
    rw [h2] at h
    simpa [g, f] using h
  have hEq : u = hg.toLp g := by rw [htoLp_g, huV]
  have hcoe : (u : Ω → ℝ) =ᵐ[μ] (hg.toLp g : Ω → ℝ) := by rw [hEq]
  have hUw : (u : Ω → ℝ) =ᵐ[μ] W x := by
    dsimp [u, T]
    exact coeFn_coordLp hW x
  have hgw : (hg.toLp g : Ω → ℝ) =ᵐ[μ] g := hg.coeFn_toLp
  exact hUw.symm.trans (hcoe.trans hgw)

end CoordinateLinearity


section FiniteOrthonormalBasisChange

lemma sum_sq_eq_of_row_ortho {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (O : ι → κ → ℝ) (X : ι → ℝ)
    (hrow : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ t, O i j * O k j = if i = k then 1 else 0) :
    ∑ j ∈ t, (∑ i ∈ s, O i j * X i) ^ 2 = ∑ i ∈ s, (X i) ^ 2 := by
  calc
    ∑ j ∈ t, (∑ i ∈ s, O i j * X i) ^ 2
        = ∑ j ∈ t, ∑ i ∈ s, ∑ k ∈ s, (O i j * O k j) * (X i * X k) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
          ring
    _ = ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ s, (O i j * O k j) * (X i * X k) := by
          rw [Finset.sum_comm]
    _ = ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ t, (O i j * O k j) * (X i * X k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_comm]
    _ = ∑ i ∈ s, ∑ k ∈ s, (if i = k then 1 else 0) * (X i * X k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_mul, hrow i hi k hk]
    _ = ∑ i ∈ s, (X i) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hterm : ∑ k ∈ s, (if i = k then (1 : ℝ) else 0) * (X i * X k) = X i * X i := by
            have : (fun k => (if i = k then (1 : ℝ) else 0) * (X i * X k))
                = fun k => if k = i then X i * X k else 0 := by
              funext k
              by_cases hik : i = k
              · simp [hik]
              · have hki : k ≠ i := fun h => hik h.symm
                simp [hik, hki]
            rw [this, Finset.sum_ite_eq' s i (fun k => X i * X k)]
            simp [hi]
          rw [hterm]
          ring

lemma sum_sq_sub_one_coord_eq_of_basis_change
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type v} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W)
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (b : ι → H) (c : κ → H)
    (hbo : ∀ i ∈ s, ∀ k ∈ s, ⟪b i, b k⟫_ℝ = if i = k then 1 else 0)
    (hco : ∀ j ∈ t, ∀ k ∈ t, ⟪c j, c k⟫_ℝ = if j = k then 1 else 0)
    (hexp_c : ∀ j ∈ t, c j = ∑ i ∈ s, ⟪b i, c j⟫_ℝ • b i)
    (hexp_b : ∀ i ∈ s, b i = ∑ j ∈ t, ⟪c j, b i⟫_ℝ • c j) :
    (fun ω => ∑ j ∈ t, ((W (c j) ω) ^ 2 - 1)) =ᵐ[μ]
      fun ω => ∑ i ∈ s, ((W (b i) ω) ^ 2 - 1) := by
  classical
  let O : ι → κ → ℝ := fun i j => ⟪b i, c j⟫_ℝ
  -- Column dot products from the expansion of c in b.
  have hcol : ∀ j ∈ t, ∀ k ∈ t, ∑ i ∈ s, O i j * O i k = if j = k then 1 else 0 := by
    intro j hj k hk
    have hexp := hexp_c j hj
    calc
      ∑ i ∈ s, O i j * O i k
          = ∑ i ∈ s, O i j * ⟪b i, c k⟫_ℝ := rfl
      _ = ⟪∑ i ∈ s, O i j • b i, c k⟫_ℝ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [real_inner_smul_left]
      _ = ⟪c j, c k⟫_ℝ := by rw [← hexp]
      _ = if j = k then 1 else 0 := hco j hj k hk
  -- Row dot products from the expansion of b in c.
  have hrow : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ t, O i j * O k j = if i = k then 1 else 0 := by
    intro i hi k hk
    have hexp := hexp_b i hi
    calc
      ∑ j ∈ t, O i j * O k j
          = ∑ j ∈ t, ⟪c j, b i⟫_ℝ * ⟪c j, b k⟫_ℝ := by
            refine Finset.sum_congr rfl fun j hj => ?_
            dsimp [O]
            rw [real_inner_comm (b i) (c j), real_inner_comm (b k) (c j)]
      _ = ⟪∑ j ∈ t, ⟪c j, b i⟫_ℝ • c j, b k⟫_ℝ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [real_inner_smul_left]
      _ = ⟪b i, b k⟫_ℝ := by rw [← hexp]
      _ = if i = k then 1 else 0 := hbo i hi k hk
  -- Equal cardinalities of the two finite bases.
  have hcardR : (s.card : ℝ) = (t.card : ℝ) := by
    calc
      (s.card : ℝ) = ∑ i ∈ s, (1 : ℝ) := by simp
      _ = ∑ i ∈ s, ∑ j ∈ t, O i j * O i j := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have h := hrow i hi i hi
            simpa using h.symm
      _ = ∑ j ∈ t, ∑ i ∈ s, O i j * O i j := by rw [Finset.sum_comm]
      _ = ∑ j ∈ t, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have h := hcol j hj j hj
            simpa using h
      _ = (t.card : ℝ) := by simp
  have hcard : s.card = t.card := by exact_mod_cast hcardR
  -- Almost-everywhere linearity of coordinates along the basis expansion.
  have hlin : ∀ᵐ ω ∂μ, ∀ j ∈ t, W (c j) ω = ∑ i ∈ s, O i j * W (b i) ω := by
    rw [Finset.eventually_all]
    intro j hj
    have h := coord_eq_finset_sum_ae hW s (fun i => O i j) b
    have hcj := hexp_c j hj
    -- Rewrite c j as the finite linear combination on the left.
    have h' : W (c j) =ᵐ[μ] fun ω => ∑ i ∈ s, O i j * W (b i) ω := by
      rw [hcj]
      exact h
    exact h'
  have hsum_sq : (fun ω => ∑ j ∈ t, (W (c j) ω) ^ 2) =ᵐ[μ]
      fun ω => ∑ i ∈ s, (W (b i) ω) ^ 2 := by
    filter_upwards [hlin] with ω hω
    have halg := sum_sq_eq_of_row_ortho s t O (fun i => W (b i) ω) hrow
    calc
      ∑ j ∈ t, (W (c j) ω) ^ 2
          = ∑ j ∈ t, (∑ i ∈ s, O i j * W (b i) ω) ^ 2 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [hω j hj]
      _ = ∑ i ∈ s, (W (b i) ω) ^ 2 := halg
  filter_upwards [hsum_sq] with ω hω
  calc
    ∑ j ∈ t, ((W (c j) ω) ^ 2 - 1)
        = ∑ j ∈ t, (W (c j) ω) ^ 2 - ∑ _j ∈ t, (1 : ℝ) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ j ∈ t, (W (c j) ω) ^ 2 - (t.card : ℝ) := by simp
    _ = ∑ i ∈ s, (W (b i) ω) ^ 2 - (s.card : ℝ) := by rw [hω, ← hcardR]
    _ = ∑ i ∈ s, (W (b i) ω) ^ 2 - ∑ _i ∈ s, (1 : ℝ) := by simp
    _ = ∑ i ∈ s, ((W (b i) ω) ^ 2 - 1) := by
          rw [Finset.sum_sub_distrib]

end FiniteOrthonormalBasisChange


section ResolutionBlocks

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}

noncomputable def eigenIndexFinset (res : HasSpectralResolution A) (c : ℝ) (hc : c ≠ 0) :
    Finset res.ι :=
  (finite_lam_eq_of_ne_zero res hc).toFinset

@[simp] lemma mem_eigenIndexFinset (res : HasSpectralResolution A) (c : ℝ) (hc : c ≠ 0)
    {i : res.ι} :
    i ∈ eigenIndexFinset res c hc ↔ res.lam i = c := by
  classical
  simp [eigenIndexFinset]

lemma eigenvector_eq_sum_eigenIndexFinset
    (res₁ res₂ : HasSpectralResolution A) {c : ℝ} (hc : c ≠ 0)
    {j : res₂.ι} (hj : res₂.lam j = c) :
    res₂.b j = ∑ i ∈ eigenIndexFinset res₁ c hc,
      ⟪res₁.b i, res₂.b j⟫_ℝ • res₁.b i := by
  classical
  let x : H := res₂.b j
  have hx : A x = c • x := by
    dsimp [x]
    rw [res₂.eigen j, hj]
  let s : Finset res₁.ι := eigenIndexFinset res₁ c hc
  have hzero : ∀ i ∉ s, res₁.b.repr x i • res₁.b i = 0 := by
    intro i hi
    have hne : res₁.lam i ≠ c := by
      intro he
      exact hi ((mem_eigenIndexFinset res₁ c hc).2 he)
    have hprod := coeff_eq_eigen_zero res₁ hx i
    have hci : ⟪res₁.b i, x⟫_ℝ = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact h
    rw [res₁.b.repr_apply_apply x i, hci, zero_smul]
  have htsum : ∑' i, res₁.b.repr x i • res₁.b i = x :=
    (res₁.b.hasSum_repr x).tsum_eq
  rw [tsum_eq_sum (s := s) hzero] at htsum
  have htsum' : ∑ i ∈ s, res₁.b.repr x i • res₁.b i = res₂.b j := by
    simpa [x] using htsum
  calc
    res₂.b j = ∑ i ∈ s, res₁.b.repr x i • res₁.b i := htsum'.symm
    _ = ∑ i ∈ s, ⟪res₁.b i, res₂.b j⟫_ℝ • res₁.b i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [res₁.b.repr_apply_apply]

lemma eigenBlock_eq_ae
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    (res₁ res₂ : HasSpectralResolution A) {c : ℝ} (hc : c ≠ 0) :
    (fun ω => ∑ j ∈ eigenIndexFinset res₂ c hc, ((W (res₂.b j) ω) ^ 2 - 1))
      =ᵐ[μ]
    fun ω => ∑ i ∈ eigenIndexFinset res₁ c hc, ((W (res₁.b i) ω) ^ 2 - 1) := by
  classical
  let s : Finset res₁.ι := eigenIndexFinset res₁ c hc
  let t : Finset res₂.ι := eigenIndexFinset res₂ c hc
  refine sum_sq_sub_one_coord_eq_of_basis_change
    (H := H) (W := W) hW s t res₁.b res₂.b ?_ ?_ ?_ ?_
  · intro i hi k hk
    simpa using (orthonormal_iff_ite.mp res₁.b.orthonormal i k)
  · intro j hj k hk
    simpa using (orthonormal_iff_ite.mp res₂.b.orthonormal j k)
  · intro j hj
    exact eigenvector_eq_sum_eigenIndexFinset res₁ res₂ hc
      ((mem_eigenIndexFinset res₂ c hc).1 hj)
  · intro i hi
    exact eigenvector_eq_sum_eigenIndexFinset res₂ res₁ hc
      ((mem_eigenIndexFinset res₁ c hc).1 hi)

end ResolutionBlocks


section ThresholdsAndBlocks

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}

noncomputable def eigenBlock (res : HasSpectralResolution A) (c : ℝ) : Finset res.ι :=
  if hc : c = 0 then ∅ else eigenIndexFinset res c hc

lemma mem_eigenBlock (res : HasSpectralResolution A) (c : ℝ) (i : res.ι) :
    i ∈ eigenBlock res c ↔ res.lam i = c ∧ c ≠ 0 := by
  classical
  by_cases hc : c = 0
  · simp [eigenBlock, hc]
  · simp [eigenBlock, hc, mem_eigenIndexFinset]

lemma eigenIndexFinset_nonempty_iff
    (res₁ res₂ : HasSpectralResolution A) {c : ℝ} (hc : c ≠ 0) :
    (eigenIndexFinset res₁ c hc).Nonempty ↔ (eigenIndexFinset res₂ c hc).Nonempty := by
  classical
  constructor
  · rintro ⟨i, hi⟩
    have hlam : res₁.lam i = c := (mem_eigenIndexFinset res₁ c hc).1 hi
    have hexp := eigenvector_eq_sum_eigenIndexFinset res₂ res₁ hc hlam
    by_contra hne
    have hempty : eigenIndexFinset res₂ c hc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hexp
    have hzero : res₁.b i = 0 := by simpa using hexp
    have hnorm := res₁.b.orthonormal.norm_eq_one i
    rw [hzero] at hnorm
    norm_num at hnorm
  · rintro ⟨j, hj⟩
    have hlam : res₂.lam j = c := (mem_eigenIndexFinset res₂ c hc).1 hj
    have hexp := eigenvector_eq_sum_eigenIndexFinset res₁ res₂ hc hlam
    by_contra hne
    have hempty : eigenIndexFinset res₁ c hc = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty] at hexp
    have hzero : res₂.b j = 0 := by simpa using hexp
    have hnorm := res₂.b.orthonormal.norm_eq_one j
    rw [hzero] at hnorm
    norm_num at hnorm

noncomputable def thresholdFinset (res : HasSpectralResolution A) (n : ℕ) : Finset res.ι :=
  (finite_lam_abs_ge res (show (0 : ℝ) < (1 : ℝ) / (n + 1) by positivity)).toFinset

@[simp] lemma mem_thresholdFinset (res : HasSpectralResolution A) (n : ℕ) (i : res.ι) :
    i ∈ thresholdFinset res n ↔ (1 : ℝ) / (n + 1) ≤ |res.lam i| := by
  classical
  simp [thresholdFinset]

lemma thresholdFinset_subset_nonzero (res : HasSpectralResolution A) (n : ℕ) :
    ∀ i ∈ thresholdFinset res n, res.lam i ≠ 0 := by
  intro i hi hzero
  have hle := (mem_thresholdFinset res n i).1 hi
  rw [hzero, abs_zero] at hle
  have hpos : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
  linarith

lemma eigenBlock_eq_ae_zero_or (res₁ res₂ : HasSpectralResolution A) (c : ℝ)
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) :
    (fun ω => ∑ j ∈ eigenBlock res₂ c, ((W (res₂.b j) ω) ^ 2 - 1))
      =ᵐ[μ]
    fun ω => ∑ i ∈ eigenBlock res₁ c, ((W (res₁.b i) ω) ^ 2 - 1) := by
  classical
  by_cases hc : c = 0
  · simp [eigenBlock, hc]
  · have h := eigenBlock_eq_ae (H := H) (A := A) hW res₁ res₂ hc
    simpa [eigenBlock, hc] using h


noncomputable def lamRange (res : HasSpectralResolution A) (n : ℕ) : Finset ℝ :=
  (thresholdFinset res n).image res.lam

lemma threshold_eq_biUnion_eigenBlock (res : HasSpectralResolution A) [DecidableEq res.ι] (n : ℕ) :
    thresholdFinset res n = (lamRange res n).biUnion (fun c => eigenBlock res c) := by
  classical
  ext i
  constructor
  · intro hi
    have hmem : res.lam i ∈ lamRange res n :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    have hne : res.lam i ≠ 0 := thresholdFinset_subset_nonzero res n i hi
    have hblock : i ∈ eigenBlock res (res.lam i) :=
      (mem_eigenBlock res (res.lam i) i).2 ⟨rfl, hne⟩
    exact Finset.mem_biUnion.mpr ⟨res.lam i, hmem, hblock⟩
  · intro hi
    rcases Finset.mem_biUnion.mp hi with ⟨c, hcRange, hiblock⟩
    have hlam : res.lam i = c := ((mem_eigenBlock res c i).1 hiblock).1
    rcases Finset.mem_image.mp hcRange with ⟨k, hk, hkc⟩
    have hle : (1 : ℝ) / (n + 1) ≤ |c| := by
      have h := (mem_thresholdFinset res n k).1 hk
      simpa [hkc] using h
    rw [mem_thresholdFinset, hlam]
    exact hle

lemma pairwiseDisjoint_eigenBlock (res : HasSpectralResolution A) [DecidableEq res.ι] (n : ℕ) :
    Set.PairwiseDisjoint (lamRange res n : Set ℝ) (fun c => eigenBlock res c) := by
  classical
  intro c hc d hd hcd
  change Disjoint (eigenBlock res c) (eigenBlock res d)
  rw [Finset.disjoint_left]
  intro i hi_c hi_d
  have h1 : res.lam i = c := ((mem_eigenBlock res c i).1 hi_c).1
  have h2 : res.lam i = d := ((mem_eigenBlock res d i).1 hi_d).1
  exact hcd (h1.symm.trans h2)

omit [MeasurableSpace Ω] in
lemma partialSecondChaos_threshold_apply (res : HasSpectralResolution A) (n : ℕ)
    (W : H → Ω → ℝ) (ω : Ω) :
    partialSecondChaos res W (thresholdFinset res n) ω =
      ∑ c ∈ lamRange res n,
        c * (∑ i ∈ eigenBlock res c, ((W (res.b i) ω) ^ 2 - 1)) := by
  classical
  have hunion := threshold_eq_biUnion_eigenBlock res n
  have hdisj := pairwiseDisjoint_eigenBlock res n
  calc
    partialSecondChaos res W (thresholdFinset res n) ω
        = ∑ i ∈ thresholdFinset res n,
            res.lam i * ((W (res.b i) ω) ^ 2 - 1) := rfl
    _ = ∑ i ∈ (lamRange res n).biUnion (fun c => eigenBlock res c),
            res.lam i * ((W (res.b i) ω) ^ 2 - 1) := by rw [hunion]
    _ = ∑ c ∈ lamRange res n,
          ∑ i ∈ eigenBlock res c, res.lam i * ((W (res.b i) ω) ^ 2 - 1) := by
          rw [Finset.sum_biUnion hdisj]
    _ = ∑ c ∈ lamRange res n,
          c * (∑ i ∈ eigenBlock res c, ((W (res.b i) ω) ^ 2 - 1)) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hlam : res.lam i = c := ((mem_eigenBlock res c i).1 hi).1
          rw [hlam]

lemma lamRange_eq_of_resolution (res₁ res₂ : HasSpectralResolution A) (n : ℕ) :
    lamRange res₁ n = lamRange res₂ n := by
  classical
  ext c
  constructor
  · intro hc
    rcases Finset.mem_image.mp hc with ⟨i, hi, hilam⟩
    have hcne : c ≠ 0 := by
      rw [← hilam]
      exact thresholdFinset_subset_nonzero res₁ n i hi
    have hne₁ : (eigenIndexFinset res₁ c hcne).Nonempty :=
      ⟨i, by rw [mem_eigenIndexFinset]; exact hilam⟩
    rcases (eigenIndexFinset_nonempty_iff res₁ res₂ hcne).1 hne₁ with ⟨j, hj⟩
    have hjlam : res₂.lam j = c := (mem_eigenIndexFinset res₂ c hcne).1 hj
    have hmem₂ : j ∈ thresholdFinset res₂ n := by
      rw [mem_thresholdFinset, hjlam]
      have hle := (mem_thresholdFinset res₁ n i).1 hi
      simpa [hilam] using hle
    exact Finset.mem_image.mpr ⟨j, hmem₂, hjlam⟩
  · intro hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, hjlam⟩
    have hcne : c ≠ 0 := by
      rw [← hjlam]
      exact thresholdFinset_subset_nonzero res₂ n j hj
    have hne₂ : (eigenIndexFinset res₂ c hcne).Nonempty :=
      ⟨j, by rw [mem_eigenIndexFinset]; exact hjlam⟩
    rcases (eigenIndexFinset_nonempty_iff res₂ res₁ hcne).1 hne₂ with ⟨i, hi⟩
    have hilam : res₁.lam i = c := (mem_eigenIndexFinset res₁ c hcne).1 hi
    have hmem₁ : i ∈ thresholdFinset res₁ n := by
      rw [mem_thresholdFinset, hilam]
      have hle := (mem_thresholdFinset res₂ n j).1 hj
      simpa [hjlam] using hle
    exact Finset.mem_image.mpr ⟨i, hmem₁, hilam⟩

lemma partialSecondChaos_threshold_eq_ae
    {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    (res₁ res₂ : HasSpectralResolution A) (n : ℕ) :
    partialSecondChaos res₂ W (thresholdFinset res₂ n)
      =ᵐ[μ] partialSecondChaos res₁ W (thresholdFinset res₁ n) := by
  classical
  have hall : ∀ᵐ ω ∂μ, ∀ c ∈ lamRange res₁ n,
      (∑ j ∈ eigenBlock res₂ c, ((W (res₂.b j) ω) ^ 2 - 1)) =
      (∑ i ∈ eigenBlock res₁ c, ((W (res₁.b i) ω) ^ 2 - 1)) := by
    rw [Finset.eventually_all]
    intro c hc
    exact eigenBlock_eq_ae_zero_or res₁ res₂ c hW
  filter_upwards [hall] with ω hω
  rw [partialSecondChaos_threshold_apply res₂ n W ω,
      partialSecondChaos_threshold_apply res₁ n W ω]
  rw [← lamRange_eq_of_resolution res₁ res₂ n]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [hω c hc]


end ThresholdsAndBlocks


section ThresholdConvergence

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {A : H →L[ℝ] H}
variable {Ω : Type v} [MeasurableSpace Ω]
variable {μ : Measure Ω} {W : H → Ω → ℝ}

lemma tendsto_eLpNorm_partial_threshold
    (res : HasSpectralResolution A) {I : Ω → ℝ}
    (hconv : Tendsto (fun F : Finset res.ι =>
      eLpNorm (I - partialSecondChaos res W F) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      eLpNorm (I - partialSecondChaos res W (thresholdFinset res n)) 2 μ)
      atTop (𝓝 0) := by
  classical
  rw [tendsto_order]
  constructor
  · intro a ha
    exact False.elim (not_lt_of_ge (zero_le (a := a)) ha)
  · intro ε hε
    have hevF : ∀ᶠ F : Finset res.ι in atTop,
        eLpNorm (I - partialSecondChaos res W F) 2 μ < ε :=
      hconv.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_atTop] at hevF
    obtain ⟨G, hG⟩ := hevF
    let G0 : Finset res.ι := G.filter (fun i => res.lam i ≠ 0)
    have hsub_ev : ∀ᶠ n : ℕ in atTop, G0 ⊆ thresholdFinset res n := by
      have hpred : ∀ᶠ n : ℕ in atTop,
          ∀ i ∈ G0, i ∈ thresholdFinset res n := by
        rw [Finset.eventually_all]
        intro i hi
        have hne : res.lam i ≠ 0 := (Finset.mem_filter.1 hi).2
        have habs : 0 < |res.lam i| := abs_pos.mpr hne
        have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < |res.lam i| :=
          ht.eventually (Iio_mem_nhds habs)
        filter_upwards [hev] with n hn
        exact (mem_thresholdFinset res n i).2 (le_of_lt hn)
      simpa [Finset.subset_iff] using hpred
    filter_upwards [hsub_ev] with n hn
    let F : Finset res.ι := thresholdFinset res n ∪ G
    have hGF : G ≤ F := Finset.subset_union_right
    have hbound := hG F hGF
    have hsum_eq : partialSecondChaos res W F =
        partialSecondChaos res W (thresholdFinset res n) := by
      ext ω
      rw [partialSecondChaos_apply, partialSecondChaos_apply]
      have hsumS : (∑ i ∈ thresholdFinset res n,
            res.lam i * ((W (res.b i) ω) ^ 2 - 1)) =
          ∑ i ∈ F, res.lam i * ((W (res.b i) ω) ^ 2 - 1) := by
        refine Finset.sum_subset (s₁ := thresholdFinset res n) (s₂ := F)
          Finset.subset_union_left ?_
        intro i hiF hiS
        have hiG : i ∈ G := by
          have hiU : i ∈ thresholdFinset res n ∪ G := hiF
          rcases Finset.mem_union.1 hiU with h | h
          · exact absurd h hiS
          · exact h
        have hlam0 : res.lam i = 0 := by
          by_contra hne
          have hiG0 : i ∈ G0 := Finset.mem_filter.2 ⟨hiG, hne⟩
          exact hiS (hn hiG0)
        simp [hlam0]
      exact hsumS.symm
    simpa [hsum_eq] using hbound

end ThresholdConvergence

section ExistenceAux

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Gaussian pair moments for an isonormal process -/

lemma integral_sq_coord {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {a : H}
    (ha : ‖a‖ = 1) : ∫ ω, (W a ω)^2 ∂μ = 1 := by
  have hX2 : MemLp (W a) 2 μ := (hW.memLp_coord a).mono_exponent (by norm_num)
  have hcov := hW.covariance_coord a a
  rw [covariance_eq_sub hX2 hX2] at hcov
  have hint := hW.integral_coord a
  rw [hint, mul_zero, sub_zero] at hcov
  have hinner : ⟪a, a⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, ha]; norm_num
  rw [hinner] at hcov
  simpa [pow_two] using hcov

lemma integral_sq_sub_one {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {a : H}
    (ha : ‖a‖ = 1) : ∫ ω, ((W a ω)^2 - 1) ∂μ = 0 := by
  have hX2 : MemLp (W a) 2 μ := (hW.memLp_coord a).mono_exponent (by norm_num)
  have hsq : Integrable (fun ω => (W a ω)^2) μ := MemLp.integrable_sq hX2
  have hconst : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  rw [integral_sub hsq hconst, integral_sq_coord hW ha, integral_const, probReal_univ]
  norm_num

lemma hasGaussianLaw_pair {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) (a b : H) :
    HasGaussianLaw (fun ω => (W a ω, W b ω)) μ := by
  let a2 : Fin 2 → H := fun i => if i = 0 then a else b
  let φ : Ω → EuclideanSpace ℝ (Fin 2) :=
    fun ω => WithLp.toLp 2 (fun i : Fin 2 => W (a2 i) ω)
  have hφ : Measurable φ := hW.measurable_joint a2
  have hG : IsGaussian (μ.map φ) := by
    rw [hW.joint_law a2]
    exact ProbabilityTheory.isGaussian_multivariateGaussian
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hfun : (fun ω => (W a ω, W b ω)) = fun ω => e (φ ω) := by
    funext ω
    apply Prod.ext
    · simp [e, φ, a2]
    · simp [e, φ, a2]
  have hmeas : AEMeasurable (fun ω => (W a ω, W b ω)) μ := by
    exact (hW.measurable_coord a).prod (hW.measurable_coord b) |>.aemeasurable
  refine ⟨hmeas, ?_⟩
  rw [hfun]
  change IsGaussian (μ.map (e ∘ φ))
  rw [← Measure.map_map e.continuous.measurable hφ]
  have hG' : IsGaussian (μ.map φ) := hG
  exact isGaussian_map_of_measurable (μ := μ.map φ)
    (L := (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) e.continuous.measurable

lemma indepFun_coord {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {a b : H}
    (hab : ⟪a, b⟫_ℝ = 0) : IndepFun (W a) (W b) μ := by
  have hpair := hasGaussianLaw_pair hW a b
  have hcov : cov[W a, W b; μ] = 0 := by
    rw [hW.covariance_coord a b, hab]
  exact hpair.indepFun_of_covariance_eq_zero hcov

lemma integral_pair_sq_sub_one {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {a b : H}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    ∫ ω, ((W a ω)^2 - 1) * ((W b ω)^2 - 1) ∂μ = 0 := by
  have hind := indepFun_coord hW hab
  have hInt := ProbabilityTheory.IndepFun.integral_fun_comp_mul_comp (μ := μ) hind
    (f := fun x : ℝ => x^2 - 1) (g := fun y : ℝ => y^2 - 1)
    (hW.measurable_coord a).aemeasurable (hW.measurable_coord b).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2 - 1) (μ.map (W a)))
    (by fun_prop : AEStronglyMeasurable (fun y : ℝ => y^2 - 1) (μ.map (W b)))
  simpa [Function.comp_def, integral_sq_sub_one hW ha, integral_sq_sub_one hW hb] using hInt

/-! ### The common diagonal constant -/

noncomputable def unitSecondChaosNormSq : ℝ :=
  ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)

lemma unitSecondChaosNormSq_nonneg : 0 ≤ unitSecondChaosNormSq := by
  unfold unitSecondChaosNormSq
  exact integral_nonneg (f := fun x : ℝ => (x ^ 2 - 1) ^ 2) (fun x => by positivity)

lemma map_coord_eq_gaussianReal {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {a : H}
    (ha : ‖a‖ = 1) : μ.map (W a) = gaussianReal 0 1 := by
  have hlaw := (hW.hasGaussianLaw_coord a).map_eq_gaussianReal
  have hmean : μ[W a] = 0 := hW.integral_coord a
  have hvar : Var[W a; μ] = 1 := by
    rw [← covariance_self (hW.measurable_coord a).aemeasurable]
    rw [hW.covariance_coord a a, real_inner_self_eq_norm_sq, ha]
    norm_num
  rw [hmean, hvar] at hlaw
  simpa using hlaw

lemma integral_sq_sub_one_sq {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {a : H}
    (ha : ‖a‖ = 1) :
    ∫ ω, ((W a ω)^2 - 1)^2 ∂μ = unitSecondChaosNormSq := by
  unfold unitSecondChaosNormSq
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x ^ 2 - 1) ^ 2) (μ.map (W a)) := by fun_prop
  rw [← integral_map (hW.measurable_coord a).aemeasurable hmeas]
  rw [map_coord_eq_gaussianReal hW ha]

/-! ### Auxiliary Hilbert-space and Lp-sum lemmas -/

lemma norm_sum_sq_eq_sum_norm_sq_of_orthogonal
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ι → E} (h : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have horth : ⟪v a, ∑ i ∈ s, v i⟫_ℝ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero ?_
        intro i hi
        exact h a i (fun hai => ha (hai ▸ hi))
      calc
        ‖v a + ∑ i ∈ s, v i‖ ^ 2 = ‖v a‖ ^ 2 + ‖∑ i ∈ s, v i‖ ^ 2 := by
          simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
        _ = ‖v a‖ ^ 2 + ∑ i ∈ s, ‖v i‖ ^ 2 := by rw [ih]

lemma memLp_toLp_finset_sum
    {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
    {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ) (s : Finset ι) :
    (memLp_finsetSum s (fun i _ => hf i)).toLp (fun a => ∑ i ∈ s, f i a) =
      ∑ i ∈ s, (hf i).toLp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.toLp_zero _
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simp only [Finset.sum_insert ha]
      rw [← ih]
      change ((hf a).add (memLp_finsetSum s (fun i _ => hf i))).toLp
        (f a + fun a' => ∑ i ∈ s, f i a') =
        (hf a).toLp (f a) + (memLp_finsetSum s (fun i _ => hf i)).toLp (fun a' => ∑ i ∈ s, f i a')
      rw [MemLp.toLp_add]

end ExistenceAux

/-- **Existence of the second-chaos `L²` limit.** Let `A` be a
symmetric Hilbert--Schmidt operator with spectral resolution `res` on a real
Hilbert space `H`, and let `W` be an isonormal Gaussian field on `H` over a
probability space `(Ω, μ)`. Then the finite spectral partial sums
`∑ i ∈ F, λ i (W (b i)² - 1)` converge in `L²(μ)` to some `I ∈ L²(μ)`, i.e.
`IsSecondChaosLimit res W μ I`. This is the `L²` convergence assertion of
TeX 184–188. (TeX 184–188.) -/
theorem exists_secondChaosLimit [CompleteSpace H] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) :
    ∃ I : Ω → ℝ, IsSecondChaosLimit res W μ I := by

  classical
  let C : ℝ := unitSecondChaosNormSq
  have hC_nonneg : 0 ≤ C := unitSecondChaosNormSq_nonneg
  have hterm : ∀ i : res.ι, MemLp (secondChaosTerm res W i) 2 μ :=
    fun i => memLp_secondChaosTerm res i (isSecondChaosL4_of_isonormal res hW i)
  let u : res.ι → Lp ℝ 2 μ := fun i => (hterm i).toLp (secondChaosTerm res W i)
  -- Pairwise orthogonality of the Lp terms.
  have hu_orth : ∀ i j : res.ι, i ≠ j → ⟪u i, u j⟫_ℝ = 0 := by
    intro i j hij
    rw [L2.inner_def]
    have hinner_ae : (fun ω => ⟪u i ω, u j ω⟫_ℝ) =ᵐ[μ]
        fun ω => u i ω * u j ω := by
      apply Eventually.of_forall
      intro ω
      change ⟪u i ω, u j ω⟫_ℝ = u i ω * u j ω
      rw [RCLike.inner_apply]
      simp [mul_comm]
    rw [integral_congr_ae hinner_ae]
    have hae : (fun ω => u i ω * u j ω) =ᵐ[μ]
        fun ω => secondChaosTerm res W i ω * secondChaosTerm res W j ω :=
      ((hterm i).coeFn_toLp).mul ((hterm j).coeFn_toLp)
    rw [integral_congr_ae hae]
    have hni : ‖res.b i‖ = 1 := res.b.orthonormal.norm_eq_one i
    have hnj : ‖res.b j‖ = 1 := res.b.orthonormal.norm_eq_one j
    have horth : ⟪res.b i, res.b j⟫_ℝ = 0 := res.b.orthonormal.inner_eq_zero hij
    have hpair := integral_pair_sq_sub_one hW hni hnj horth
    calc
      ∫ ω, secondChaosTerm res W i ω * secondChaosTerm res W j ω ∂μ
          = ∫ ω, (res.lam i * res.lam j) *
              (((W (res.b i) ω)^2 - 1) * ((W (res.b j) ω)^2 - 1)) ∂μ := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro ω
            simp only [secondChaosTerm]
            ring
      _ = (res.lam i * res.lam j) *
            ∫ ω, ((W (res.b i) ω)^2 - 1) * ((W (res.b j) ω)^2 - 1) ∂μ := by
            rw [integral_const_mul]
      _ = 0 := by rw [hpair, mul_zero]
  -- Individual squared norms.
  have hu_norm_sq : ∀ i : res.ι, ‖u i‖ ^ 2 = C * (res.lam i) ^ 2 := by
    intro i
    have hinner : ‖u i‖ ^ 2 = ∫ ω, (secondChaosTerm res W i ω) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq]
      rw [L2.inner_def]
      have hae : (fun ω => ⟪u i ω, u i ω⟫_ℝ) =ᵐ[μ]
          fun ω => (secondChaosTerm res W i ω) ^ 2 := by
        filter_upwards [(hterm i).coeFn_toLp] with ω hω
        dsimp only [u]
        rw [RCLike.inner_apply]
        simp only [hω]
        rw [sq]
        simp
      rw [integral_congr_ae hae]
    rw [hinner]
    have hni : ‖res.b i‖ = 1 := res.b.orthonormal.norm_eq_one i
    calc
      ∫ ω, (secondChaosTerm res W i ω) ^ 2 ∂μ
          = ∫ ω, (res.lam i) ^ 2 * (((W (res.b i) ω)^2 - 1)^2) ∂μ := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro ω
            simp only [secondChaosTerm]
            ring
      _ = (res.lam i) ^ 2 *
            ∫ ω, ((W (res.b i) ω)^2 - 1)^2 ∂μ := by
            rw [integral_const_mul]
      _ = (res.lam i) ^ 2 * C := by
            rw [integral_sq_sub_one_sq hW hni]
      _ = C * (res.lam i) ^ 2 := by ring
  -- Cauchy sequence of finite partial sums in L².
  have hcauchy : CauchySeq (fun F : Finset res.ι => ∑ i ∈ F, u i) := by
    rw [cauchySeq_finset_iff_vanishing_norm]
    intro ε hε
    have hCp1 : 0 < C + 1 := by linarith
    have hδ : 0 < ε ^ 2 / (C + 1) := by positivity
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.1 res.summable_sq)
      (ε ^ 2 / (C + 1)) hδ
    refine ⟨s, fun t ht => ?_⟩
    have hsum_norm : ‖∑ i ∈ t, u i‖ ^ 2 = ∑ i ∈ t, ‖u i‖ ^ 2 :=
      norm_sum_sq_eq_sum_norm_sq_of_orthogonal hu_orth t
    have hsum_rw : ∑ i ∈ t, ‖u i‖ ^ 2 = C * ∑ i ∈ t, (res.lam i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hu_norm_sq i
    have ht_nonneg : 0 ≤ ∑ i ∈ t, (res.lam i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (res.lam i))
    have htas : ‖∑ i ∈ t, (res.lam i) ^ 2‖ < ε ^ 2 / (C + 1) := hs t ht
    have ht_lt : ∑ i ∈ t, (res.lam i) ^ 2 < ε ^ 2 / (C + 1) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg ht_nonneg] using htas
    have hnorm_sq_lt : ‖∑ i ∈ t, u i‖ ^ 2 < ε ^ 2 := by
      rw [hsum_norm, hsum_rw]
      have h1 : C * ∑ i ∈ t, (res.lam i) ^ 2 ≤ (C + 1) * ∑ i ∈ t, (res.lam i) ^ 2 := by
        nlinarith [ht_nonneg]
      have h2 : (C + 1) * ∑ i ∈ t, (res.lam i) ^ 2 < (C + 1) * (ε ^ 2 / (C + 1)) := by
        exact mul_lt_mul_of_pos_left ht_lt hCp1
      have h3 : (C + 1) * (ε ^ 2 / (C + 1)) = ε ^ 2 := by
        field_simp [ne_of_gt hCp1]
      linarith
    have hnorm_nonneg : 0 ≤ ‖∑ i ∈ t, u i‖ := norm_nonneg _
    nlinarith
  -- Completeness of L² gives the limit.
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  let I : Ω → ℝ := ⇑L
  have hI_mem : MemLp I 2 μ := Lp.memLp L
  refine ⟨I, hI_mem, ?_⟩
  have hpartial : ∀ F : Finset res.ι, MemLp (partialSecondChaos res W F) 2 μ :=
    fun F => memLp_partialSecondChaos_of_isonormal res hW F
  have htoLp : ∀ F : Finset res.ι,
      (hpartial F).toLp (partialSecondChaos res W F) = ∑ i ∈ F, u i := by
    intro F
    have h1 : (hpartial F).toLp (partialSecondChaos res W F) =
        (memLp_finsetSum F (fun i _ => hterm i)).toLp
          (fun ω => ∑ i ∈ F, secondChaosTerm res W i ω) := by
      apply MemLp.toLp_congr
      rw [partialSecondChaos_eq_sum]
      exact Eventually.of_forall fun ω => by simp [Finset.sum_apply]
    rw [h1]
    exact memLp_toLp_finset_sum hterm F
  have hL' : Tendsto (fun F : Finset res.ι =>
      (hpartial F).toLp (partialSecondChaos res W F)) atTop (𝓝 L) := by
    refine Tendsto.congr' ?_ hL
    filter_upwards with F
    exact (htoLp F).symm
  have hL'' : Tendsto (fun F : Finset res.ι =>
      (hpartial F).toLp (partialSecondChaos res W F)) atTop (𝓝 (hI_mem.toLp I)) := by
    have : hI_mem.toLp I = L := Lp.toLp_coeFn L hI_mem
    simpa [this] using hL'
  have heLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun F : Finset res.ι => partialSecondChaos res W F) hpartial I hI_mem).1 hL''
  simpa [eLpNorm_sub_comm] using heLp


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

/-- **Resolution independence.** If `res₁` and `res₂` are two
spectral resolutions of the same bounded operator `A` and `W` is isonormal,
then any two `L²(μ)` limits of the second-chaos finite partial sums along
`res₁` and `res₂` agree `μ`-almost everywhere. This is the eigenbasis
independence of `I₂(A) = ∑ j λ j (W(e_j)² - 1)` in TeX 184–188. (TeX 184–188.) -/
theorem isSecondChaosLimit_eq_ae_of_resolution [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : H →L[ℝ] H}
    (res₁ res₂ : HasSpectralResolution A)
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W) {I J : Ω → ℝ}
    (hI : IsSecondChaosLimit res₁ W μ I) (hJ : IsSecondChaosLimit res₂ W μ J) :
    I =ᵐ[μ] J := by

  classical
  let S₁ : ℕ → Ω → ℝ := fun n =>
    partialSecondChaos res₁ W (thresholdFinset res₁ n)
  let S₂ : ℕ → Ω → ℝ := fun n =>
    partialSecondChaos res₂ W (thresholdFinset res₂ n)
  have hIseq : Tendsto (fun n => eLpNorm (I - S₁ n) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_partial_threshold res₁ hI.2
  have hJseq : Tendsto (fun n => eLpNorm (J - S₂ n) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_partial_threshold res₂ hJ.2
  have hmid : ∀ n : ℕ, eLpNorm (S₁ n - S₂ n) 2 μ = 0 := by
    intro n
    have hae : S₂ n =ᵐ[μ] S₁ n :=
      partialSecondChaos_threshold_eq_ae hW res₁ res₂ n
    have hsub : (S₁ n - S₂ n) =ᵐ[μ] (0 : Ω → ℝ) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 hsub
  have hle : ∀ n : ℕ,
      eLpNorm (I - J) 2 μ ≤
        eLpNorm (I - S₁ n) 2 μ + eLpNorm (J - S₂ n) 2 μ := by
    intro n
    have hdecomp : I - J = ((I - S₁ n) + (S₁ n - S₂ n)) + (S₂ n - J) := by
      ext ω
      simp only [Pi.sub_apply, Pi.add_apply]
      abel
    calc
      eLpNorm (I - J) 2 μ
          = eLpNorm (((I - S₁ n) + (S₁ n - S₂ n)) + (S₂ n - J)) 2 μ := by
              rw [hdecomp]
      _ ≤ eLpNorm ((I - S₁ n) + (S₁ n - S₂ n)) 2 μ +
            eLpNorm (S₂ n - J) 2 μ :=
          eLpNorm_add_le (p := 2) (by norm_num)
      _ ≤ (eLpNorm (I - S₁ n) 2 μ + eLpNorm (S₁ n - S₂ n) 2 μ) +
            eLpNorm (S₂ n - J) 2 μ := by
          have h2 : eLpNorm ((I - S₁ n) + (S₁ n - S₂ n)) 2 μ ≤
              eLpNorm (I - S₁ n) 2 μ + eLpNorm (S₁ n - S₂ n) 2 μ :=
            eLpNorm_add_le (p := 2) (by norm_num)
          exact add_le_add h2 le_rfl
      _ = eLpNorm (I - S₁ n) 2 μ + eLpNorm (J - S₂ n) 2 μ := by
          rw [hmid n, add_zero, eLpNorm_sub_comm (S₂ n) J]
  have hsum : Tendsto (fun n : ℕ =>
      eLpNorm (I - S₁ n) 2 μ + eLpNorm (J - S₂ n) 2 μ) atTop (𝓝 0) := by
    simpa using hIseq.add hJseq
  have hzero_le : eLpNorm (I - J) 2 μ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum hle
  have hzero : eLpNorm (I - J) 2 μ = 0 :=
    le_antisymm hzero_le (zero_le (a := eLpNorm (I - J) 2 μ))
  have hae : I - J =ᵐ[μ] (0 : Ω → ℝ) :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hzero
  exact hae.mono fun ω hω => sub_eq_zero.mp hω

/-- The chosen `secondChaos` values along two spectral resolutions of the same
operator agree `μ`-almost everywhere under an isonormal field; proved from the
resolution-independence and existence theorems. (TeX 184–188.) -/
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
