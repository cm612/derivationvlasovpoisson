module

public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.ParticleFlow
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology

namespace RieszChaos

/-! ## Parameter space, boxes and uniform parameter measure (TeX 2518, 2530) -/

/-- The parameter space `ℝ^ℓ`, with its Euclidean metric. -/
abbrev ParameterSpace (ell : ℕ) : Type := EuclideanSpace ℝ (Fin ell)

/-- The original parameter box `η ∈ [-a,a]^ℓ` (TeX 2518). -/
def parameterBox (a : ℝ) (ell : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i : Fin ell, |η i| ≤ a}

/-- The doubled parameter box `η ∈ [-2a,2a]^ℓ` on which the spectral and
derivative assumptions of `lem:posterior` are imposed (TeX 2530–2536). -/
def doubledParameterBox (a : ℝ) (ell : ℕ) : Set (ParameterSpace ell) :=
  {η | ∀ i : Fin ell, |η i| ≤ 2 * a}

lemma zero_mem_parameterBox {a : ℝ} (ha : 0 ≤ a) {ell : ℕ} :
    (0 : ParameterSpace ell) ∈ parameterBox a ell := by
  intro i
  simp [ha]

lemma zero_mem_doubledParameterBox {a : ℝ} (ha : 0 ≤ a) {ell : ℕ} :
    (0 : ParameterSpace ell) ∈ doubledParameterBox a ell := by
  intro i
  simp
  linarith

lemma parameterBox_subset_doubledParameterBox {a : ℝ} (ha : 0 ≤ a) {ell : ℕ} :
    parameterBox a ell ⊆ doubledParameterBox a ell := by
  intro η hη i
  have hi := hη i
  have h2 : a ≤ 2 * a := by linarith
  exact hi.trans h2

lemma measurableSet_doubledParameterBox (a : ℝ) (ell : ℕ) :
    MeasurableSet (doubledParameterBox a ell) := by
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin ell => Set.Icc (-(2 * a)) (2 * a)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcont : Measurable (fun η : ParameterSpace ell => η.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin ell => ℝ)).measurable
  convert hcont hpi using 1
  ext η
  simp [doubledParameterBox, abs_le, Pi.le_def, forall_and]

def JointMeasurableOnDoubledBox {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) : Prop :=
  Measurable (fun p : (doubledParameterBox a ell) × Phase =>
    g (p.1 : ParameterSpace ell) p.2)


/-- Uniform probability measure on one interval `[-a,a]`.  For `a > 0`
this is Lebesgue measure on `[-a,a]` divided by `2a` (TeX 2537, “uniform
`η` on the box”).  The cases `a = 0` and `a < 0` are total conventions
outside the paper's hypothesis `a ≥ N^{-1/100} > 0`. -/
noncomputable def uniformIntervalMeasure (a : ℝ) : Measure ℝ :=
  if 0 < a then
    (ENNReal.ofReal (2 * a))⁻¹ • volume.restrict (Set.Icc (-a) a)
  else if a = 0 then Measure.dirac 0
  else 0

lemma isProbabilityMeasure_uniformIntervalMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformIntervalMeasure a) := by
  classical
  unfold uniformIntervalMeasure
  rw [if_pos ha]
  constructor
  rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, show a - -a = 2 * a by ring]
  have hpos : 0 < 2 * a := by positivity
  have hne : ENNReal.ofReal (2 * a) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have htop : ENNReal.ofReal (2 * a) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [smul_eq_mul, ENNReal.inv_mul_cancel hne htop]

/-- Uniform probability measure on the box `[-a,a]^ℓ`, viewed on the
Euclidean parameter space.  It is the `ℓ`-fold product of
`uniformIntervalMeasure a`, pushed through `WithLp.toLp 2`. -/
noncomputable def uniformParameterMeasure (a : ℝ) (ell : ℕ) :
    Measure (ParameterSpace ell) :=
  (Measure.pi (fun _ : Fin ell => uniformIntervalMeasure a)).map (WithLp.toLp 2)

lemma isProbabilityMeasure_uniformParameterMeasure {a : ℝ} {ell : ℕ} (ha : 0 < a) :
    IsProbabilityMeasure (uniformParameterMeasure a ell) := by
  haveI : IsProbabilityMeasure (uniformIntervalMeasure a) :=
    isProbabilityMeasure_uniformIntervalMeasure ha
  unfold uniformParameterMeasure
  infer_instance


lemma uniformIntervalMeasure_Icc {a : ℝ} (ha : 0 < a) :
    uniformIntervalMeasure a (Set.Icc (-a) a) = 1 := by
  unfold uniformIntervalMeasure
  rw [if_pos ha]
  rw [smul_apply, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc, show a - -a = 2 * a by ring]
  have hne : ENNReal.ofReal (2 * a) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have htop : ENNReal.ofReal (2 * a) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [smul_eq_mul, ENNReal.inv_mul_cancel hne htop]

lemma measurableSet_parameterBox (a : ℝ) (ell : ℕ) :
    MeasurableSet (parameterBox a ell) := by
  have hpi : MeasurableSet (Set.univ.pi fun _ : Fin ell => Set.Icc (-a) a) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcont : Measurable (fun η : ParameterSpace ell => η.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin ell => ℝ)).measurable
  convert hcont hpi using 1
  ext η
  simp [parameterBox, abs_le, Pi.le_def, forall_and]

lemma uniformParameterMeasure_parameterBox {a : ℝ} {ell : ℕ} (ha : 0 < a) :
    uniformParameterMeasure a ell (parameterBox a ell) = 1 := by
  unfold uniformParameterMeasure
  have hmeasMap : Measurable (WithLp.toLp 2 : (Fin ell → ℝ) → ParameterSpace ell) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin ell => ℝ)).measurable
  rw [Measure.map_apply hmeasMap (measurableSet_parameterBox a ell)]
  have hpre : (WithLp.toLp 2 : (Fin ell → ℝ) → ParameterSpace ell) ⁻¹'
      parameterBox a ell = Set.univ.pi (fun _ : Fin ell => Set.Icc (-a) a) := by
    ext x
    simp [parameterBox, abs_le, Pi.le_def, forall_and]
  haveI : IsProbabilityMeasure (uniformIntervalMeasure a) :=
    isProbabilityMeasure_uniformIntervalMeasure ha
  haveI : ∀ _ : Fin ell, SigmaFinite (uniformIntervalMeasure a) :=
    fun _ => inferInstance
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_eq_one fun i _ => ?_
  exact uniformIntervalMeasure_Icc ha

lemma ae_mem_parameterBox {a : ℝ} {ell : ℕ} (ha : 0 < a) :
    ∀ᵐ η ∂(uniformParameterMeasure a ell), η ∈ parameterBox a ell := by
  haveI : IsProbabilityMeasure (uniformParameterMeasure a ell) :=
    isProbabilityMeasure_uniformParameterMeasure ha
  rw [ae_iff]
  exact (MeasureTheory.prob_compl_eq_zero_iff (μ := uniformParameterMeasure a ell)
    (measurableSet_parameterBox a ell)).mpr (uniformParameterMeasure_parameterBox ha)

/-! ## Affinity of measures (TeX 2521–2522) -/

/-- The affinity `𝒜(μ,ν) = ∫ √((dμ/dλ)(dν/dλ)) dλ`, with common dominating
measure `λ = μ + ν` (TeX 2522).  This is total for all measures; under finite
measures `rnDeriv` is finite `λ`-a.e., and for probabilities it lies in
`[0,1]`. -/
noncomputable def measureAffinity {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.sqrt
    ((μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal)) ∂(μ + ν)

lemma measureAffinity_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    measureAffinity μ ν = measureAffinity ν μ := by
  unfold measureAffinity
  rw [add_comm μ ν]
  congr 1
  funext x
  rw [mul_comm]

lemma measureAffinity_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ measureAffinity μ ν := by
  unfold measureAffinity
  positivity


lemma measureAffinity_eq_rpow_lintegral {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    measureAffinity μ ν =
      ∫⁻ x, (μ.rnDeriv (μ + ν) x) ^ ((1 : ℝ) / 2) *
        (ν.rnDeriv (μ + ν) x) ^ ((1 : ℝ) / 2) ∂(μ + ν) := by
  unfold measureAffinity
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top μ (μ + ν),
    Measure.rnDeriv_lt_top ν (μ + ν)] with x hμ hν
  have hμ' : μ.rnDeriv (μ + ν) x ≠ ⊤ := hμ.ne
  have hν' : ν.rnDeriv (μ + ν) x ≠ ⊤ := hν.ne
  have hμ0 : 0 ≤ (μ.rnDeriv (μ + ν) x).toReal := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν.rnDeriv (μ + ν) x).toReal := ENNReal.toReal_nonneg
  conv_rhs => rw [← ENNReal.ofReal_toReal hμ', ← ENNReal.ofReal_toReal hν']
  rw [ENNReal.ofReal_rpow_of_nonneg hμ0 (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg hν0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hμ0 _)]
  congr 1
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hμ0]

lemma measureAffinity_le_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    measureAffinity μ ν ≤ 1 := by
  rw [measureAffinity_eq_rpow_lintegral]
  let lam : Measure α := μ + ν
  have hμac : μ ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνac : ν ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hholder := ENNReal.lintegral_mul_norm_pow_le
    (μ := lam) (f := fun x => μ.rnDeriv lam x) (g := fun x => ν.rnDeriv lam x)
    (Measure.measurable_rnDeriv μ lam).aemeasurable
    (Measure.measurable_rnDeriv ν lam).aemeasurable
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  have hμint : ∫⁻ x, μ.rnDeriv lam x ∂lam = 1 := by
    rw [Measure.lintegral_rnDeriv hμac]
    exact measure_univ
  have hνint : ∫⁻ x, ν.rnDeriv lam x ∂lam = 1 := by
    rw [Measure.lintegral_rnDeriv hνac]
    exact measure_univ
  calc
    ∫⁻ x, (μ.rnDeriv lam x) ^ ((1 : ℝ) / 2) *
        (ν.rnDeriv lam x) ^ ((1 : ℝ) / 2) ∂lam
        ≤ (∫⁻ x, μ.rnDeriv lam x ∂lam) ^ ((1 : ℝ) / 2) *
            (∫⁻ x, ν.rnDeriv lam x ∂lam) ^ ((1 : ℝ) / 2) := hholder
    _ = 1 := by rw [hμint, hνint]; simp

/-! ## Matrices, Loewner order, positive part and Hilbert–Schmidt norm -/

/-- Quadratic form `vᵀ A v` on `ℝ^ℓ`. -/
noncomputable def matrixQuad {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ)
    (v : EuclideanSpace ℝ (Fin ell)) : ℝ :=
  ∑ i : Fin ell, v i * ∑ j : Fin ell, A i j * v j

/-- Loewner order `A ≤ B` on real `ℓ × ℓ` matrices, expressed by quadratic
forms. -/
def matrixLoewnerLE {ell : ℕ} (A B : Matrix (Fin ell) (Fin ell) ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin ell), matrixQuad A v ≤ matrixQuad B v

/-- Squared Hilbert–Schmidt (Frobenius) norm of a real matrix. -/
noncomputable def matrixHSSq {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) : ℝ :=
  ∑ i : Fin ell, ∑ j : Fin ell, (A i j) ^ 2

lemma matrixHSSq_nonneg {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) :
    0 ≤ matrixHSSq A := by
  unfold matrixHSSq
  positivity

/-- Positive part `A₊` of a real matrix, via continuous functional calculus
(TeX 2579–2581). -/
noncomputable def matrixPositivePart {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) :
    Matrix (Fin ell) (Fin ell) ℝ :=
  A⁺

lemma matrixHSSq_positivePart_nonneg {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) :
    0 ≤ matrixHSSq (matrixPositivePart A) :=
  matrixHSSq_nonneg _


lemma matrixQuad_zero {ell : ℕ} (v : EuclideanSpace ℝ (Fin ell)) :
    matrixQuad (0 : Matrix (Fin ell) (Fin ell) ℝ) v = 0 := by
  simp [matrixQuad]

lemma matrixQuad_eq_dotProduct {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ)
    (v : EuclideanSpace ℝ (Fin ell)) :
    matrixQuad A v = v.ofLp ⬝ᵥ A.mulVec v.ofLp := by
  simp [matrixQuad, dotProduct, Matrix.mulVec, Finset.mul_sum]

lemma matrixPositivePart_nonneg {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) :
    matrixLoewnerLE 0 (matrixPositivePart A) := by
  intro v
  rw [matrixQuad_zero, matrixQuad_eq_dotProduct]
  have hle : (0 : Matrix (Fin ell) (Fin ell) ℝ) ≤ matrixPositivePart A :=
    CFC.posPart_nonneg A
  have hps : (matrixPositivePart A).PosSemidef := by
    have h := (Matrix.le_iff.mp hle)
    simpa using h
  have hnonneg := hps.dotProduct_mulVec_nonneg v.ofLp
  simpa using hnonneg

/-- The uniform spectral sandwich `c I ≤ H ≤ C I` on `ℝ^ℓ`, expressed via
`matrixLoewnerLE`. -/
def matrixSpectralBounds {ell : ℕ} (c C : ℝ)
    (H : Matrix (Fin ell) (Fin ell) ℝ) : Prop :=
  matrixLoewnerLE (c • 1) H ∧ matrixLoewnerLE H (C • 1)

lemma matrixQuad_smul_one {ell : ℕ} (c : ℝ)
    (v : EuclideanSpace ℝ (Fin ell)) :
    matrixQuad (c • (1 : Matrix (Fin ell) (Fin ell) ℝ)) v =
      c * ∑ i : Fin ell, (v i) ^ 2 := by
  simp [matrixQuad, Matrix.smul_apply, Matrix.one_apply,
    Finset.mul_sum, mul_left_comm]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma matrixSpectralBounds_pos {ell : ℕ} {c C : ℝ} {H : Matrix (Fin ell) (Fin ell) ℝ}
    (hc : 0 < c) (hH : matrixSpectralBounds c C H)
    {v : EuclideanSpace ℝ (Fin ell)} (hv : v ≠ 0) :
    0 < matrixQuad H v := by
  have hlow := hH.1 v
  rw [matrixQuad_smul_one] at hlow
  have hnorm : 0 < ‖v‖ ^ 2 := by
    rw [sq_pos_iff]
    exact norm_ne_zero_iff.mpr hv
  have hsum : 0 < ∑ i : Fin ell, (v i) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact hnorm
  have : 0 < c * ∑ i : Fin ell, (v i) ^ 2 := mul_pos hc hsum
  linarith

/-! ## Parameter derivatives and Fisher information (TeX 2518–2536) -/

/-- The `iterated` partial derivative `∂_{i₁}…∂_{i_j} log g` at parameter
`η` and phase point `z`, evaluated within the doubled box. -/
noncomputable def paramPartialDeriv {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (j : ℕ)
    (η : ParameterSpace ell) (z : Phase) (indices : Fin j → Fin ell) : ℝ :=
  iteratedFDerivWithin ℝ j (fun ξ : ParameterSpace ell => Real.log (g ξ z))
    (doubledParameterBox a ell) η
    (fun k : Fin j => EuclideanSpace.single (indices k) (1 : ℝ))

/-- Equation `eq:param-der` for one density family `g = g^η` (TeX 2532–2536):
the logarithm of `g` is `C³` in `η` on the doubled box, and all coordinate
partial derivatives of orders `j = 1,2,3` are bounded by
`C_* m^{9j}` uniformly in `η ∈ [-2a,2a]^ℓ` and `z`. -/
noncomputable def paramLogDerivativeBound {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (m : ℕ) (Cstar : ℝ) : Prop :=
  (∀ z : Phase,
      ContDiffOn ℝ 3 (fun η : ParameterSpace ell => Real.log (g η z))
        (doubledParameterBox a ell)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ indices : Fin j → Fin ell,
      ∀ η ∈ doubledParameterBox a ell, ∀ z : Phase,
        |paramPartialDeriv g a j η z indices| ≤ Cstar * (m : ℝ) ^ (9 * j)

/-- The parameter score `∇_η log g^η(z)` (as a vector in `ℝ^ℓ`), evaluated
within the doubled box. -/
noncomputable def fisherScore {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (η : ParameterSpace ell) (z : Phase) : Fin ell → ℝ :=
  fun i : Fin ell =>
    fderivWithin ℝ (fun ξ : ParameterSpace ell => Real.log (g ξ z))
      (doubledParameterBox a ell) η (EuclideanSpace.single i (1 : ℝ))

/-- The Fisher information matrix
`H(g) = ∫ (∇_η log g)(∇_η log g)ᵀ g dz` of TeX 2519–2521. -/
noncomputable def fisherMatrix {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ)
    (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fun i j : Fin ell =>
    ∫ z : Phase, fisherScore g a η z i * fisherScore g a η z j * g η z

/-- A pair of parameter-dependent density families `f₀` and `q_t`; the
`q_t` family is allowed to depend on `N` because Section 7 uses both
`q_t = f_t` and `q_t = (1-N⁻¹)f_t + N⁻¹W` (TeX 2485–2488). -/
structure ParameterizedLaw (ell : ℕ) where
  /-- Initial parameter family `f₀^η`. -/
  f0 : ParameterSpace ell → Phase → ℝ
  /-- Time-`t` reference family `q_t^{N,η}`. -/
  qt : ℕ → ℝ → ParameterSpace ell → Phase → ℝ


/-- The thermal reference density `W(z) = 6 π^{-3} ⟨z⟩^{-8}` of TeX 2487.
It is traced here because `q_t` denotes either `f_t` or
`(1-N^{-1}) f_t + N^{-1} W`; the B15 estimate is stated for an arbitrary
`ParameterizedLaw.qt`, so both choices are immediate instances. -/
noncomputable def thermalWeightDensity (z : Phase) : ℝ :=
  6 * Real.pi ^ (-(3 : ℝ)) * (japaneseBracket z) ^ (-(8 : ℝ))

/-- The two choices of `q_t` at TeX 2485–2488.  `choice = true` is `f_t`;
`choice = false` is `(1-N^{-1}) f_t + N^{-1} W`.  The value at `N = 0` is a
total convention outside the source's scale hypotheses (where `N ≥ 2`). -/
noncomputable def referenceDensityChoice (choice : Bool) (N : ℕ)
    (f : Phase → ℝ) (z : Phase) : ℝ :=
  if choice then f z
  else (1 - (N : ℝ)⁻¹) * f z + (N : ℝ)⁻¹ * thermalWeightDensity z

@[simp] lemma referenceDensityChoice_true (N : ℕ) (f : Phase → ℝ) (z : Phase) :
    referenceDensityChoice true N f z = f z := by
  simp [referenceDensityChoice]

lemma referenceDensityChoice_false (N : ℕ) (f : Phase → ℝ) (z : Phase) :
    referenceDensityChoice false N f z =
      (1 - (N : ℝ)⁻¹) * f z + (N : ℝ)⁻¹ * thermalWeightDensity z := by
  simp [referenceDensityChoice]

lemma thermalWeightDensity_pos (z : Phase) : 0 < thermalWeightDensity z := by
  unfold thermalWeightDensity
  have hpi : 0 < Real.pi ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
  have hbr : 0 < (japaneseBracket z) ^ (-(8 : ℝ)) :=
    Real.rpow_pos_of_pos (japaneseBracket_pos z) _
  positivity

/-- `H₀(η) = H(f₀^η)`; the dependence on `η` is explicit. -/
noncomputable def fisherInitial {ell : ℕ} (D : ParameterizedLaw ell) (a : ℝ)
    (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fisherMatrix D.f0 a η

/-- `H_t(η) = H(q_t^η)`; the dependence on `η` and on `N` (for the second
choice of `q_t`) is explicit. -/
noncomputable def fisherTime {ell : ℕ} (D : ParameterizedLaw ell) (a : ℝ)
    (N : ℕ) (t : ℝ) (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fisherMatrix (D.qt N t) a η

/-- Integrability of all entries of the Fisher matrix of `g` on the doubled
box. -/
noncomputable def fisherEntryIntegrable {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) : Prop :=
  ∀ η ∈ doubledParameterBox a ell, ∀ i j : Fin ell,
    Integrable (fun z : Phase =>
      fisherScore g a η z i * fisherScore g a η z j * g η z)

/-- A positive probability density on phase space (in the sense used at TeX
2518: a “one-particle density”): positivity makes `log g` genuine, and
integrability plus total mass one defines the probability law. -/
structure IsPositiveProbabilityDensity (g : Phase → ℝ) : Prop where
  positive : ∀ z : Phase, 0 < g z
  integrable : Integrable g
  integral_eq_one : ∫ z : Phase, g z = 1

lemma isProbabilityMeasure_oneParticleMeasure_of_density
    {g : Phase → ℝ} (hg : IsPositiveProbabilityDensity g) :
    IsProbabilityMeasure (oneParticleMeasure g) :=
  isProbabilityMeasure_oneParticleMeasure hg.integrable
    (fun z => (hg.positive z).le) hg.integral_eq_one


lemma fisherMatrix_transpose {ell : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a : ℝ) (η : ParameterSpace ell) :
    (fisherMatrix g a η).transpose = fisherMatrix g a η := by
  ext i j
  simp only [Matrix.transpose_apply, fisherMatrix]
  congr 1
  funext z
  ring

lemma fisherInitial_transpose {ell : ℕ} (D : ParameterizedLaw ell) (a : ℝ)
    (η : ParameterSpace ell) :
    (fisherInitial D a η).transpose = fisherInitial D a η :=
  fisherMatrix_transpose D.f0 a η

lemma fisherTime_transpose {ell : ℕ} (D : ParameterizedLaw ell) (a : ℝ)
    (N : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    (fisherTime D a N t η).transpose = fisherTime D a N t η :=
  fisherMatrix_transpose (D.qt N t) a η

lemma matrixLoewnerLE_refl {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ) :
    matrixLoewnerLE A A :=
  fun _ => le_rfl

lemma matrixLoewnerLE_trans {ell : ℕ} {A B C : Matrix (Fin ell) (Fin ell) ℝ}
    (hAB : matrixLoewnerLE A B) (hBC : matrixLoewnerLE B C) :
    matrixLoewnerLE A C :=
  fun v => (hAB v).trans (hBC v)

/-- Uniform spectral bounds `cI ≤ H₀(η), H_t(η) ≤ CI` for every parameter
`η` in the doubled box (TeX 2530–2531). -/
noncomputable def FisherSpectralBounds {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (c C : ℝ) : Prop :=
  ∀ η ∈ doubledParameterBox a ell,
    matrixSpectralBounds c C (fisherInitial D a η) ∧
    matrixSpectralBounds c C (fisherTime D a N t η)

/-- Positive-density, restricted joint parameter-phase measurability on the
doubled box and Fisher-integrability assumptions for `f₀` and `q_t`.
These are the measure-theoretic well-definedness conditions behind `H(g)`
in TeX 2520 and behind averaging over the parameter `η` in TeX 2537. -/
noncomputable def PosteriorDensityAssumptions {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) : Prop :=
  (∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.f0 η)) ∧
  (∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.qt N t η)) ∧
  JointMeasurableOnDoubledBox D.f0 a ∧
  JointMeasurableOnDoubledBox (D.qt N t) a ∧
  fisherEntryIntegrable D.f0 a ∧
  fisherEntryIntegrable (D.qt N t) a

/-- Equation `eq:param-der` simultaneously for `g = f₀` and `g = q_t`. -/
noncomputable def PosteriorDerivativeBounds {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (m : ℕ) (Cstar : ℝ) : Prop :=
  paramLogDerivativeBound D.f0 a m Cstar ∧
  paramLogDerivativeBound (D.qt N t) a m Cstar

/-! ## `F_t^{(k)}`, `Q_t^{(k)}`, averaged affinity and the infimum -/

/-- `p := k/N` of TeX 2537.  At `N = 0` Lean's total division gives `0`;
the scale assumptions of `lem:posterior` force `N ≥ 2`, so the source
fraction is genuine. -/
noncomputable def posteriorP (N k : ℕ) : ℝ :=
  (k : ℝ) / (N : ℝ)

/-- The first-`k` marginal `F_t^{(k)}(η)` of `F_t = (S_t)_# G₀` (TeX 2485)
with `G₀ = f₀^{⊗N}`.  It uses `marginalLaw` from
`RieszChaos.Setting.Measures`. -/
noncomputable def posteriorF {ell : ℕ} {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (η : ParameterSpace ell) : Measure (Config k) :=
  marginalLaw S (D.f0 η) t k hk

/-- The product law `Q_t^{(k)}(η) = (q_t^η)^{⊗k}` (TeX 2485–2488), for
either choice of `q_t`. -/
noncomputable def posteriorQ {ell : ℕ} (D : ParameterizedLaw ell) (N k : ℕ)
    (t : ℝ) (η : ParameterSpace ell) : Measure (Config k) :=
  productMeasure (oneParticleMeasure (D.qt N t η)) k

/-- Affinity `𝒜(F_t^{(k)}(η), Q_t^{(k)}(η))` at parameter `η`. -/
noncomputable def posteriorPointwiseAffinity {ell : ℕ} {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (η : ParameterSpace ell) : ℝ≥0∞ :=
  measureAffinity (posteriorF hk S D t η) (posteriorQ D N k t η)

/-- Uniform average `E_η 𝒜(F_t^{(k)}(η), Q_t^{(k)}(η))` over
`η ∈ [-a,a]^ℓ` (TeX 2537–2540). -/
noncomputable def posteriorAveragedAffinity {ell : ℕ} {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (a t : ℝ) : ℝ≥0∞ :=
  ∫⁻ η : ParameterSpace ell,
    posteriorPointwiseAffinity hk S D t η ∂(uniformParameterMeasure a ell)

/-- Matrix `pH_t(η) - H₀(η)` appearing in `eq:post`. -/
noncomputable def posteriorMatrixDifference {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    Matrix (Fin ell) (Fin ell) ℝ :=
  posteriorP N k • fisherTime D a N t η - fisherInitial D a η

/-- Squared Hilbert–Schmidt norm of the positive part
`‖(pH_t(η)-H₀(η))₊‖_HS²`. -/
noncomputable def posteriorPositivePartHSSq {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace ell) : ℝ :=
  matrixHSSq (matrixPositivePart (posteriorMatrixDifference D a N k t η))

/-- Full squared Hilbert–Schmidt norm `‖H_t(η)-H₀(η)‖_HS²`, used in the
`k=N` assertion (TeX 2544). -/
noncomputable def posteriorFullHSSq {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (η : ParameterSpace ell) : ℝ :=
  matrixHSSq (fisherTime D a N t η - fisherInitial D a η)

/-- Infimum of a real function over the doubled box. -/
noncomputable def infOverDoubledBox (ell : ℕ) (a : ℝ)
    (f : ParameterSpace ell → ℝ) : ℝ :=
  sInf (f '' doubledParameterBox a ell)

/-- The infimum `inf_η ‖(pH_t(η)-H₀(η))₊‖_HS²` on the doubled box. -/
noncomputable def posteriorInfExponent {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  infOverDoubledBox ell a (fun η => posteriorPositivePartHSSq D a N k t η)

/-- The full infimum `inf_η ‖H_t(η)-H₀(η)‖_HS²` for `k=N`. -/
noncomputable def posteriorFullInfExponent {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  infOverDoubledBox ell a (fun η => posteriorFullHSSq D a N t η)



/-! ## Gaussian precision laws and comparison interfaces (TeX 2558–2581) -/

/-- The centred Gaussian law on `ℝ^ℓ` with precision matrix `B`, i.e.
covariance `B⁻¹`.  This is the Gaussian density with precision matrix `B`
used in TeX 2558–2565. -/
noncomputable def gaussianWithPrecision {ell : ℕ}
    (B : Matrix (Fin ell) (Fin ell) ℝ) : Measure (ParameterSpace ell) :=
  ProbabilityTheory.multivariateGaussian 0 B⁻¹

/-- A translate mixture of the centred Gaussian with precision `B₀`
(TeX 2571–2577): a probability measure obtained by integrating translates of
that Gaussian against an arbitrary mixing probability law. -/
def IsTranslateMixture {ell : ℕ} (B₀ : Matrix (Fin ell) (Fin ell) ℝ)
    (μ : Measure (ParameterSpace ell)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∃ ν : Measure (ParameterSpace ell), IsProbabilityMeasure ν ∧
      μ = Measure.bind ν (fun c : ParameterSpace ell =>
        (gaussianWithPrecision B₀).map (fun x : ParameterSpace ell => x + c))

/-- Interface for the single-Gaussian affinity estimate of TeX 2560–2567:
for fixed `c,C > 0` there is `c' > 0`, depending only on `c,C`, such that
two centred Gaussians with precision matrices in `[cI,CI]` have affinity at
most `exp(-c' ‖B₁-B₀‖_HS²)`. -/
def SingleGaussianAffinityBound (c C c' : ℝ) : Prop :=
  ∀ (ell : ℕ) (B₀ B₁ : Matrix (Fin ell) (Fin ell) ℝ),
    B₀.transpose = B₀ → B₁.transpose = B₁ →
    matrixSpectralBounds c C B₀ → matrixSpectralBounds c C B₁ →
    measureAffinity (gaussianWithPrecision B₀) (gaussianWithPrecision B₁) ≤
      ENNReal.ofReal (Real.exp (-c' * matrixHSSq (B₁ - B₀)))

/-- Interface for the Gaussian-mixture comparison of TeX 2568–2581: the
affinity of any translate mixture of the `B₀`-Gaussian with the `B₁`-Gaussian
is bounded by `exp(-c' ‖(B₁-B₀)₊‖_HS²)`. -/
def GaussianMixtureAffinityBound (c C c' : ℝ) : Prop :=
  ∀ (ell : ℕ) (B₀ B₁ : Matrix (Fin ell) (Fin ell) ℝ),
    B₀.transpose = B₀ → B₁.transpose = B₁ →
    matrixSpectralBounds c C B₀ → matrixSpectralBounds c C B₁ →
    ∀ μ : Measure (ParameterSpace ell),
      IsTranslateMixture B₀ μ →
      measureAffinity μ (gaussianWithPrecision B₁) ≤
        ENNReal.ofReal
          (Real.exp (-c' * matrixHSSq (matrixPositivePart (B₁ - B₀))))

/-! ## Good points and the Hoeffding interface (TeX 2583–2597) -/

/-- Coordinate Hessian matrix `D² l` of a function on parameter space,
computed within the parameter region `s` on which the derivatives are known. -/
noncomputable def likelihoodHessianWithin {ell : ℕ}
    (s : Set (ParameterSpace ell)) (l : ParameterSpace ell → ℝ)
    (η : ParameterSpace ell) : Matrix (Fin ell) (Fin ell) ℝ :=
  fun i j : Fin ell =>
    iteratedFDerivWithin ℝ 2 l s η
      (fun k : Fin 2 => EuclideanSpace.single (if k = 0 then i else j) (1 : ℝ))

/-- The good-point predicate of TeX 2584–2586 on a parameter region `s`:
`|∇l(η)| + ‖D²l(η) + N B‖_op ≤ N^{0.51}`, with the derivatives understood
within `s` (so no global extension beyond the doubled box is assumed). -/
noncomputable def IsGoodPointOn {ell : ℕ} (s : Set (ParameterSpace ell))
    (l : ParameterSpace ell → ℝ) (B : Matrix (Fin ell) (Fin ell) ℝ)
    (N : ℕ) (η : ParameterSpace ell) : Prop :=
  ‖fderivWithin ℝ l s η‖ + ‖likelihoodHessianWithin s l η + (N : ℝ) • B‖ ≤
    (N : ℝ) ^ ((51 : ℝ) / 100)

/-- Log density `log P₀` of TeX 2551 as a function of the parameter `η`:
`P₀(η; X) = G₀(S_{-t} X) = jointDensity S f₀^η t X`. -/
noncomputable def posteriorP0Log {ell N : ℕ}
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (X : Config N) (η : ParameterSpace ell) : ℝ :=
  Real.log (jointDensity S (D.f0 η) t X)

/-- Log density `log P₁` of TeX 2551 as a function of the parameter `η`:
`P₁(η; Y) = q_t^{⊗k}(Y)`. -/
noncomputable def posteriorP1Log {ell : ℕ}
    (D : ParameterizedLaw ell) (N k : ℕ) (t : ℝ)
    (Y : Config k) (η : ParameterSpace ell) : ℝ :=
  Real.log (productDensity (D.qt N t η) Y)

/-- Good point for `P₀` with frozen precision `B₀ = H₀(η)` (TeX 2584–2586). -/
noncomputable def goodPointP0 {ell N : ℕ}
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (a t : ℝ) (X : Config N) (η : ParameterSpace ell) : Prop :=
  IsGoodPointOn (doubledParameterBox a ell)
    (posteriorP0Log S D t X) (fisherInitial D a η) N η

/-- Good point for `P₁` with frozen precision `B₁ = p H_t(η)` and
`N B₁ = N p H_t` (TeX 2554 and 2584–2586). -/
noncomputable def goodPointP1 {ell : ℕ}
    (D : ParameterizedLaw ell) (a : ℝ) (N k : ℕ) (t : ℝ)
    (Y : Config k) (η : ParameterSpace ell) : Prop :=
  IsGoodPointOn (doubledParameterBox a ell)
    (posteriorP1Log D N k t Y)
    (posteriorP N k • fisherTime D a N t η) N η


end RieszChaos
