module

public import RieszChaos.Proofs.CubeQuadratic
public import RieszChaos.Proofs.GoodPoints
public import RieszChaos.Proofs.GaussianPrecisionAffinity
public import RieszChaos.Information.PosteriorDefs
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

/-!
# Comparison of the information matrices (`lem:posterior`)

Formalisation of `Coulomb-subcritical-rev1.tex`, TeX 2518–2545 and the
supporting comparison argument TeX 2547–2629 (with the Section 7 definitions
at TeX 2483–2490).  The module exposes:

* the parameter box `[-a,a]^ℓ` and its double `[-2a,2a]^ℓ`, the uniform
  probability measure on the original box, Fisher information matrices
  `H(f₀)` and `H(q_t)` as functions of the parameter `η`, and affinity of
  probability measures;
* the posterior matrix `p H_t(η) - H₀(η)`, its positive part (continuous
  functional calculus on matrices), its Hilbert–Schmidt squared norm and its
  infimum over the doubled box;
* the two choices of the finite-`k` observations `F_t^{(k)}` and `Q_t^{(k)}`
  from `RieszChaos.Setting.Measures` and their averaged affinity;
* the explicit quantifier order of `lem:posterior`, with `c'` selected before
  `C_*` (it depends only on `c,C`), and a uniform `o(1)` sequence selected
  before the data `S,D`, dimensions and times;
* support interfaces for the single-Gaussian and Gaussian-mixture affinity
  comparison, good points, the Hoeffding failure estimate and the local
  quadratic/cube approximation;
* a verified bridge from shear densities to the averaged affinity:
  `posteriorQ_eq_withDensity`, `posteriorF_eq_withDensity`,
  `firstKMarginal_volume_withDensity`, `measureAffinity_withDensity`,
  `posteriorPointwiseAffinity_aemeasurable`, and
  `posteriorAveragedAffinity_toReal_eq_integral`.  Joint measurability is
  assumed only on the doubled box (`JointMeasurableOnDoubledBox`), never
  globally.

## Proof status

The definitions, the density/marginal/affinity bridges, the a.e.
measurability of the pointwise affinity map, and the elementary/degeneracy
lemmas in this file are complete and use only the standard axioms.  Declarations whose docstring
contains `OPEN PROOF NODE` retain `sorry` deliberately: these are the
analytic comparison statements of B15 and its proof components.  No
van-der-Vaart approximation is assumed as a hypothesis of the headline; the
local Gaussian approximation is represented by separate support nodes.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology

namespace RieszChaos
/-- **OPEN PROOF NODE** (TeX 2560–2567): single-Gaussian affinity estimate. -/
theorem single_gaussian_affinity_bound :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧ SingleGaussianAffinityBound c C c' :=
  Proofs.single_gaussian_affinity_bound_proof

/-- **OPEN PROOF NODE** (TeX 2568–2581): translate-mixture affinity estimate. -/
theorem gaussian_mixture_affinity_bound :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧ GaussianMixtureAffinityBound c C c' :=
  Proofs.gaussian_mixture_affinity_bound_proof

/-- (TeX 2588–2595): Hoeffding estimate for the good
points of `P₀` under its own law `F_t`.  The constants `C_h,c_h > 0` are
chosen before all dimensions, scales, data and parameters. -/
theorem hoeffding_goodPoint_P0 :
    ∀ (c C Cstar : ℝ), 0 < c → 0 < C → 0 < Cstar →
      ∃ (C_h c_h : ℝ), 0 < C_h ∧ 0 < c_h ∧
        ∀ (N m ell : ℕ) (a t : ℝ) (D : ParameterizedLaw ell)
          (S : ℝ → Config N → Config N) (η : ParameterSpace ell),
          2 ≤ m →
          (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
          (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
          (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
          0 < t →
          η ∈ doubledParameterBox a ell →
          FisherSpectralBounds D a N t c C →
          PosteriorDensityAssumptions D a N t →
          PosteriorDerivativeBounds D a N t m Cstar →
          IsRieszParticleFlow 2 S →
          particleLaw S (D.f0 η) t
              {X : Config N | ¬ goodPointP0 S D a t X η} ≤
            ENNReal.ofReal
              (C_h * (ell : ℝ) ^ 2 *
                Real.exp (-c_h * (N : ℝ) ^ ((1 : ℝ) / 50) /
                  (m : ℝ) ^ 48)) :=
  Proofs.hoeffding_goodPoint_P0_proof

/-- (TeX 2588–2595): Hoeffding estimate for the good
points of `P₁` under its own law `Q_t^{(k)}`. -/
theorem hoeffding_goodPoint_P1 :
    ∀ (c C Cstar : ℝ), 0 < c → 0 < C → 0 < Cstar →
      ∃ (C_h c_h : ℝ), 0 < C_h ∧ 0 < c_h ∧
        ∀ (N m ell k : ℕ) (a t : ℝ) (D : ParameterizedLaw ell)
          (η : ParameterSpace ell),
          2 ≤ m →
          (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
          (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
          (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
          0 < t →
          k ≤ N →
          (1 / 2 : ℝ) ≤ posteriorP N k →
          η ∈ doubledParameterBox a ell →
          FisherSpectralBounds D a N t c C →
          PosteriorDensityAssumptions D a N t →
          PosteriorDerivativeBounds D a N t m Cstar →
          posteriorQ D N k t η
              {Y : Config k | ¬ goodPointP1 D a N k t Y η} ≤
            ENNReal.ofReal
              (C_h * (ell : ℝ) ^ 2 *
                Real.exp (-c_h * (N : ℝ) ^ ((1 : ℝ) / 50) /
                  (m : ℝ) ^ 48)) :=
  Proofs.hoeffding_goodPoint_P1_proof

/-! ## Local quadratic/cube approximation (TeX 2599–2617) -/

/-- Coordinate cube of radius `d` in the maximum norm. -/
def coordinateCube {ell : ℕ} (center : ParameterSpace ell) (d : ℝ) :
    Set (ParameterSpace ell) :=
  {η | ∀ i : Fin ell, |η i - center i| ≤ d}

/-- The cube radius `d = N^{-0.45}` of TeX 2599. -/
noncomputable def posteriorCubeRadius (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(9 : ℝ) / 20)

/-- The trimmed width `b = N^{-0.48}` of TeX 2600–2601. -/
noncomputable def posteriorTrimWidth (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(12 : ℝ) / 25)

/-- A function is a quadratic with centre `center`, linear part `lin` and
Hessian `-N B`. -/
def IsQuadraticWithPrecision {ell : ℕ}
    (Q : ParameterSpace ell → ℝ) (center : ParameterSpace ell)
    (B : Matrix (Fin ell) (Fin ell) ℝ) (N : ℕ) : Prop :=
  ∃ (a₀ : ℝ) (lin : ParameterSpace ell →L[ℝ] ℝ),
    Q = fun η : ParameterSpace ell =>
      a₀ + lin (η - center) - ((N : ℝ) / 2) * matrixQuad B (η - center)

/-- (TeX 2599–2617) Local quadratic approximation on a
cube from a good point and the `N`-scaled third-derivative bound.  The
good-point matrix `B'` is compared to the centre matrix `B`; the conclusion
also locates the quadratic maximizer within the error scale used by TeX.  This
needs the spectral lower bound `c ≤ B` (TeX 2496–2500), and `C_q` depends on `c`. -/
theorem local_quadratic_cube_approximation :
    ∀ (c Cstar : ℝ), 0 < c → 0 < Cstar →
      ∃ C_q : ℝ, 0 < C_q ∧
        ∀ (N m ell : ℕ) (l : ParameterSpace ell → ℝ)
          (B B' : Matrix (Fin ell) (Fin ell) ℝ)
          (center x_good : ParameterSpace ell),
          B.PosDef →
          matrixLoewnerLE (c • 1) B →
          2 ≤ m →
          (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
          ContDiffOn ℝ 3 l (coordinateCube center (posteriorCubeRadius N)) →
          x_good ∈ coordinateCube center
            (posteriorCubeRadius N - posteriorTrimWidth N) →
          IsGoodPointOn (coordinateCube center (posteriorCubeRadius N)) l B' N x_good →
          ‖B' - B‖ ≤ Cstar * (m : ℝ) ^ 27 * (ell : ℝ) ^ 2 * posteriorCubeRadius N →
          (∀ η ∈ coordinateCube center (posteriorCubeRadius N),
              ∀ i j k : Fin ell,
                |iteratedFDerivWithin ℝ 3 l
                    (coordinateCube center (posteriorCubeRadius N)) η
                    (fun r : Fin 3 =>
                      EuclideanSpace.single
                        (if r = 0 then i else if r = 1 then j else k) (1 : ℝ))| ≤
                  Cstar * (N : ℝ) * (m : ℝ) ^ 27) →
          ∃ (Q : ParameterSpace ell → ℝ) (x_max : ParameterSpace ell),
            IsQuadraticWithPrecision Q center B N ∧
            x_max ∈ coordinateCube center (posteriorCubeRadius N) ∧
            (∀ η ∈ coordinateCube center (posteriorCubeRadius N), Q η ≤ Q x_max) ∧
            (∀ η ∈ coordinateCube center (posteriorCubeRadius N),
              |l η - Q η| ≤
                C_q *
                  ((N : ℝ) ^ ((51 : ℝ) / 100) +
                    (N : ℝ) * (m : ℝ) ^ 27 * (ell : ℝ) ^ 2 *
                      posteriorCubeRadius N) *
                  (ell : ℝ) * (posteriorCubeRadius N) ^ 2) ∧
            ‖x_max - x_good‖ ≤
              C_q *
                ((N : ℝ) ^ (-(49 : ℝ) / 100) +
                  (((N : ℝ) ^ ((51 : ℝ) / 100) +
                    (N : ℝ) * (m : ℝ) ^ 27 * (ell : ℝ) ^ 2 *
                      posteriorCubeRadius N) *
                    Real.sqrt (ell : ℝ) * posteriorCubeRadius N / (N : ℝ))) := by
  intro c Cstar hc hC
  obtain ⟨Cq, hCq, H⟩ := Proofs.local_quadratic_cube_approximation_proof c Cstar hc hC
  have hquad : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A v) = matrixQuad A v := by
    intro n A v
    simp only [matrixQuad, PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨Cq, hCq, fun N m ell l B B' center g _ hB hm hmN hl hg hgood hBB h3 => ?_⟩
  have hB' : ∀ u : EuclideanSpace ℝ (Fin ell), c * ‖u‖ ^ 2 ≤
      inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin ell) B u) := by
    intro u
    rw [hquad]
    refine le_trans (le_of_eq ?_) (hB u)
    rw [← hquad, map_smul, map_one]
    simp [real_inner_smul_right]
  obtain ⟨Q, x, ⟨a₀, L₀, hQ⟩, hx, hmax, happ, hdist⟩ :=
    H N m ell l B B' center g hB' hm hmN hl hg hgood hBB h3
  refine ⟨Q, x, ⟨a₀, L₀, ?_⟩, hx, hmax, happ, hdist⟩
  rw [hQ]
  funext y
  rw [hquad]

/-! ## The averaged-affinity estimate `eq:post` (TeX 2528–2545) -/

/-- **OPEN PROOF NODE — B15 headline** (`lem:posterior`, TeX 2528–2545).

The quantifier order is explicit:

* `c,C > 0` are fixed first;
* `c' > 0` depends only on `c,C` and is chosen before `C_*`;
* `C_* > 0` is fixed next;
* the uniform little-`o(1)` sequence `ρ : ℕ → ℝ` is chosen before all
  dimensions, scales, data, flows, parameters and times;
* `2 ≤ m ≤ N^{1/10000}`, `ℓ ≤ C m^6`, `a ≥ N^{-1/100}`, `t > 0`,
  `p = k/N ≥ 1/2` and `k ≤ N`;
* spectral bounds and `eq:param-der` hold on the doubled box, together with
  positivity, total mass one and Fisher integrability;
* `S` is the Coulomb particle flow (`IsRieszParticleFlow 2 S`).

The conclusion is `eq:post`, with the infimum over the doubled box, and the
stronger `k=N` form without positive part.  No Gaussian approximation or
Hoeffding assertion is assumed as a hypothesis here; those are the separate
support nodes above. -/
theorem lemma_posterior :
    ∀ (c C : ℝ), 0 < c → 0 < C →
      ∃ c' : ℝ, 0 < c' ∧
        ∀ Cstar : ℝ, 0 < Cstar →
          ∃ ρ : ℕ → ℝ,
            (∀ N : ℕ, 0 ≤ ρ N) ∧
            Tendsto ρ atTop (𝓝 0) ∧
            ∀ (N m ell k : ℕ) (a t : ℝ)
              (D : ParameterizedLaw ell)
              (S : ℝ → Config N → Config N) (hk : k ≤ N),
              2 ≤ m →
              (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
              (ell : ℝ) ≤ C * (m : ℝ) ^ 6 →
              (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a →
              0 < t →
              (1 / 2 : ℝ) ≤ posteriorP N k →
              FisherSpectralBounds D a N t c C →
              PosteriorDerivativeBounds D a N t m Cstar →
              PosteriorDensityAssumptions D a N t →
              IsRieszParticleFlow 2 S →
              posteriorAveragedAffinity hk S D a t ≤
                ENNReal.ofReal
                  ((1 + ρ N) *
                    Real.exp (-c' * posteriorInfExponent D a N k t)) ∧
              (k = N →
                posteriorAveragedAffinity hk S D a t ≤
                  ENNReal.ofReal
                    ((1 + ρ N) *
                      Real.exp (-c' * posteriorFullInfExponent D a N t))) := by
  sorry

/-! ## Elementary probability and degeneracy checks -/

lemma isProbabilityMeasure_posteriorF {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell} {t : ℝ}
    {η : ParameterSpace ell}
    (hg : IsProbabilityMeasure (oneParticleMeasure (D.f0 η))) :
    IsProbabilityMeasure (posteriorF hk S D t η) := by
  unfold posteriorF
  have hG : IsProbabilityMeasure (initialProductLaw (D.f0 η) N) :=
    isProbabilityMeasure_initialProductLaw hg
  have hF : IsProbabilityMeasure (particleLaw S (D.f0 η) t) :=
    isProbabilityMeasure_particleLaw hG S t
  exact isProbabilityMeasure_firstKMarginal (μ := particleLaw S (D.f0 η) t) k hk

lemma isProbabilityMeasure_posteriorQ {ell N k : ℕ}
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hg : IsProbabilityMeasure (oneParticleMeasure (D.qt N t η))) :
    IsProbabilityMeasure (posteriorQ D N k t η) := by
  have := hg
  unfold posteriorQ productMeasure
  infer_instance

/-- The scale hypothesis `2 ≤ m ≤ N^{1/10000}` excludes `N = 0,1`. -/
lemma two_le_N_of_scale {m N : ℕ} (hm : 2 ≤ m)
    (hscale : (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000)) : 2 ≤ N := by
  by_contra h
  have hle : N ≤ 1 := by omega
  interval_cases N
  · norm_num at hscale
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  · norm_num at hscale
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

lemma N_pos_of_scale {m N : ℕ} (hm : 2 ≤ m)
    (hscale : (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000)) : 0 < N := by
  have h := two_le_N_of_scale hm hscale
  omega

/-- Under the scale hypothesis, `k = 0` cannot satisfy `p = k/N ≥ 1/2`. -/
lemma not_half_le_posteriorP_zero (N : ℕ) :
    ¬ (1 / 2 : ℝ) ≤ posteriorP N 0 := by
  unfold posteriorP
  simp

/-- At `k = N > 0`, `p = k/N` equals one. -/
lemma posteriorP_self {N : ℕ} (hN : (N : ℝ) ≠ 0) :
    posteriorP N N = 1 := by
  unfold posteriorP
  field_simp

lemma posteriorP_self_of_pos {N : ℕ} (hN : 0 < N) :
    posteriorP N N = 1 := by
  apply posteriorP_self
  exact_mod_cast (Nat.ne_of_gt hN)

lemma posteriorPositivePartHSSq_nonneg {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    0 ≤ posteriorPositivePartHSSq D a N k t η :=
  matrixHSSq_positivePart_nonneg _

lemma posteriorFullHSSq_nonneg {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    0 ≤ posteriorFullHSSq D a N t η :=
  matrixHSSq_nonneg _

lemma posteriorInfExponent_nonneg {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (ha : 0 ≤ a) :
    0 ≤ posteriorInfExponent D a N k t := by
  unfold posteriorInfExponent infOverDoubledBox
  apply le_csInf
  · exact Set.image_nonempty.mpr ⟨0, zero_mem_doubledParameterBox ha⟩
  · rintro y ⟨η, _hη, rfl⟩
    exact posteriorPositivePartHSSq_nonneg D a N k t η

lemma posteriorFullInfExponent_nonneg {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) (ha : 0 ≤ a) :
    0 ≤ posteriorFullInfExponent D a N t := by
  unfold posteriorFullInfExponent infOverDoubledBox
  apply le_csInf
  · exact Set.image_nonempty.mpr ⟨0, zero_mem_doubledParameterBox ha⟩
  · rintro y ⟨η, _hη, rfl⟩
    exact posteriorFullHSSq_nonneg D a N t η


lemma posteriorMatrixDifference_transpose {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace ell) :
    (posteriorMatrixDifference D a N k t η).transpose =
      posteriorMatrixDifference D a N k t η := by
  unfold posteriorMatrixDifference
  simp only [Matrix.transpose_sub, Matrix.transpose_smul,
    fisherTime_transpose, fisherInitial_transpose]

lemma posteriorInfExponent_le {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N k : ℕ) (t : ℝ) {η : ParameterSpace ell}
    (hη : η ∈ doubledParameterBox a ell) :
    posteriorInfExponent D a N k t ≤
      posteriorPositivePartHSSq D a N k t η := by
  unfold posteriorInfExponent infOverDoubledBox
  apply csInf_le
  · exact ⟨0, by
      rintro y ⟨ξ, _hξ, rfl⟩
      exact posteriorPositivePartHSSq_nonneg D a N k t ξ⟩
  · exact ⟨η, hη, rfl⟩

lemma posteriorFullInfExponent_le {ell : ℕ} (D : ParameterizedLaw ell)
    (a : ℝ) (N : ℕ) (t : ℝ) {η : ParameterSpace ell}
    (hη : η ∈ doubledParameterBox a ell) :
    posteriorFullInfExponent D a N t ≤ posteriorFullHSSq D a N t η := by
  unfold posteriorFullInfExponent infOverDoubledBox
  apply csInf_le
  · exact ⟨0, by
      rintro y ⟨ξ, _hξ, rfl⟩
      exact posteriorFullHSSq_nonneg D a N t ξ⟩
  · exact ⟨η, hη, rfl⟩

lemma a_pos_of_scale {m N : ℕ} {a : ℝ} (hm : 2 ≤ m)
    (hscale : (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000))
    (ha : (N : ℝ) ^ (-(1 : ℝ) / 100) ≤ a) : 0 < a := by
  have hN : 0 < N := N_pos_of_scale hm hscale
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow : 0 < (N : ℝ) ^ (-(1 : ℝ) / 100) :=
    Real.rpow_pos_of_pos hNpos _
  linarith

lemma posteriorP_two_one : posteriorP 2 1 = (1 : ℝ) / 2 := by
  norm_num [posteriorP]


lemma posteriorAveragedAffinity_le_one {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell}
    {a t : ℝ} (ha : 0 < a)
    (hD : PosteriorDensityAssumptions D a N t) :
    posteriorAveragedAffinity hk S D a t ≤ 1 := by
  haveI hu : IsProbabilityMeasure (uniformParameterMeasure a ell) :=
    isProbabilityMeasure_uniformParameterMeasure ha
  have hae : ∀ᵐ η ∂(uniformParameterMeasure a ell), η ∈ parameterBox a ell :=
    ae_mem_parameterBox ha
  obtain ⟨hf0dens, hqtdens, _hm0, _hmt, _hfi0, _hfit⟩ := hD
  unfold posteriorAveragedAffinity
  have hmono : ∀ᵐ η ∂(uniformParameterMeasure a ell),
      posteriorPointwiseAffinity hk S D t η ≤ 1 := by
    filter_upwards [hae] with η hη
    have hη2 : η ∈ doubledParameterBox a ell :=
      parameterBox_subset_doubledParameterBox ha.le hη
    have hf0 : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
      isProbabilityMeasure_oneParticleMeasure_of_density (hf0dens η hη2)
    have hqt : IsProbabilityMeasure (oneParticleMeasure (D.qt N t η)) :=
      isProbabilityMeasure_oneParticleMeasure_of_density (hqtdens η hη2)
    have hF : IsProbabilityMeasure (posteriorF hk S D t η) :=
      isProbabilityMeasure_posteriorF hf0
    have hQ : IsProbabilityMeasure (posteriorQ D N k t η) :=
      isProbabilityMeasure_posteriorQ hqt
    exact measureAffinity_le_one
  calc
    ∫⁻ η, posteriorPointwiseAffinity hk S D t η ∂(uniformParameterMeasure a ell)
        ≤ ∫⁻ _η, (1 : ℝ≥0∞) ∂(uniformParameterMeasure a ell) :=
          lintegral_mono_ae hmono
    _ = 1 := by
      rw [lintegral_one]
      exact measure_univ


lemma doubledParameterBox_univ_of_ell_zero (a : ℝ) :
    doubledParameterBox a 0 = (Set.univ : Set (ParameterSpace 0)) := by
  ext η
  simp [doubledParameterBox]

lemma matrixHSSq_of_ell_zero (A : Matrix (Fin 0) (Fin 0) ℝ) :
    matrixHSSq A = 0 := by
  simp [matrixHSSq]

lemma posteriorPositivePartHSSq_of_ell_zero (D : ParameterizedLaw 0)
    (a : ℝ) (N k : ℕ) (t : ℝ) (η : ParameterSpace 0) :
    posteriorPositivePartHSSq D a N k t η = 0 := by
  simp [posteriorPositivePartHSSq, matrixHSSq]

lemma posteriorInfExponent_of_ell_zero (D : ParameterizedLaw 0)
    (a : ℝ) (N k : ℕ) (t : ℝ) :
    posteriorInfExponent D a N k t = 0 := by
  unfold posteriorInfExponent infOverDoubledBox
  have himg : (fun η : ParameterSpace 0 =>
      posteriorPositivePartHSSq D a N k t η) ''
        doubledParameterBox a 0 = {0} := by
    ext x
    constructor
    · rintro ⟨η, _hη, rfl⟩
      simp [posteriorPositivePartHSSq_of_ell_zero]
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      refine ⟨0, ?_, ?_⟩
      · rw [doubledParameterBox_univ_of_ell_zero]
        simp
      · simp [posteriorPositivePartHSSq_of_ell_zero]
  rw [himg, csInf_singleton]

lemma posteriorFullHSSq_of_ell_zero (D : ParameterizedLaw 0)
    (a : ℝ) (N : ℕ) (t : ℝ) (η : ParameterSpace 0) :
    posteriorFullHSSq D a N t η = 0 := by
  simp [posteriorFullHSSq, matrixHSSq]

lemma posteriorFullInfExponent_of_ell_zero (D : ParameterizedLaw 0)
    (a : ℝ) (N : ℕ) (t : ℝ) :
    posteriorFullInfExponent D a N t = 0 := by
  unfold posteriorFullInfExponent infOverDoubledBox
  have himg : (fun η : ParameterSpace 0 => posteriorFullHSSq D a N t η) ''
        doubledParameterBox a 0 = {0} := by
    ext x
    constructor
    · rintro ⟨η, _hη, rfl⟩
      simp [posteriorFullHSSq_of_ell_zero]
    · intro hx
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      refine ⟨0, ?_, ?_⟩
      · rw [doubledParameterBox_univ_of_ell_zero]
        simp
      · simp [posteriorFullHSSq_of_ell_zero]
  rw [himg, csInf_singleton]


lemma posteriorMeasurableSetCollisionSet (N : ℕ) : MeasurableSet (collisionSet N) := by
  have hset : collisionSet N =
      ⋃ i : Fin N, ⋃ j : {j : Fin N // i ≠ j},
        {Z : Config N | configPosition Z i = configPosition Z j} := by
    ext Z
    simp only [collisionSet, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, j, hij, hpos⟩
      exact ⟨i, ⟨j, hij⟩, hpos⟩
    · rintro ⟨i, ⟨j, hij⟩, hpos⟩
      exact ⟨i, j, hij, hpos⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  have hc1 : Continuous (fun Z : Config N => configPosition Z i) := by
    unfold configPosition position
    exact continuous_fst.comp (continuous_apply i)
  have hc2 : Continuous (fun Z : Config N => configPosition Z j.1) := by
    unfold configPosition position
    exact continuous_fst.comp (continuous_apply j.1)
  exact (isClosed_eq hc1 hc2).measurableSet

noncomputable def collisionFreeFlowModification {N : ℕ}
    (S : ℝ → Config N → Config N) (t : ℝ) (Z : Config N) : Config N := by
  classical
  exact if Z ∈ collisionSet N then Z else S t Z

lemma collisionFreeFlowModification_agree {N : ℕ} (S : ℝ → Config N → Config N) (t : ℝ)
    {Z : Config N} (hZ : Z ∉ collisionSet N) :
    collisionFreeFlowModification S t Z = S t Z := by
  classical
  simp [collisionFreeFlowModification, hZ]

lemma measurable_collisionFreeFlowModification {N : ℕ}
    (S : ℝ → Config N → Config N) (t : ℝ) (hS : Measurable (S t)) :
    Measurable (collisionFreeFlowModification S t) := by
  classical
  unfold collisionFreeFlowModification
  exact Measurable.ite (posteriorMeasurableSetCollisionSet N)
    (measurable_id : Measurable (fun Z : Config N => Z)) hS

-- Better order maybe piecewise first then S
#check Measurable.piecewise

lemma collisionFreeFlowModification_of_mem {N : ℕ}
    (S : ℝ → Config N → Config N) (t : ℝ) {Z : Config N} (hZ : Z ∈ collisionSet N) :
    collisionFreeFlowModification S t Z = Z := by
  classical
  simp [collisionFreeFlowModification, hZ]

lemma preserves_collisionFree_collisionFreeFlowModification {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (t : ℝ) {Z : Config N} (hZ : IsCollisionFree Z) :
    IsCollisionFree (collisionFreeFlowModification S t Z) := by
  have hnot : Z ∉ collisionSet N := (isCollisionFree_iff_not_mem_collisionSet Z).mp hZ
  rw [collisionFreeFlowModification_agree S t hnot]
  exact hS.preserves_collisionFree t Z hZ

lemma collisionFreeFlowModification_left_inverse {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ) (Z : Config N) :
    collisionFreeFlowModification S (-t) (collisionFreeFlowModification S t Z) = Z := by
  classical
  by_cases hZ : Z ∈ collisionSet N
  · simp [collisionFreeFlowModification, hZ]
  · have hcf : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    rw [collisionFreeFlowModification_agree S t hZ]
    have hcf' : IsCollisionFree (S t Z) := hS.preserves_collisionFree t Z hcf
    have hnot' : S t Z ∉ collisionSet N := (isCollisionFree_iff_not_mem_collisionSet (S t Z)).mp hcf'
    rw [collisionFreeFlowModification_agree S (-t) hnot']
    exact hS.flow_neg_apply t (Z := Z) hcf

lemma collisionFreeFlowModification_right_inverse {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ) (Z : Config N) :
    collisionFreeFlowModification S t (collisionFreeFlowModification S (-t) Z) = Z := by
  classical
  by_cases hZ : Z ∈ collisionSet N
  · simp [collisionFreeFlowModification, hZ]
  · have hcf : IsCollisionFree Z := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    rw [collisionFreeFlowModification_agree S (-t) hZ]
    have hcf' : IsCollisionFree (S (-t) Z) := hS.preserves_collisionFree (-t) Z hcf
    have hnot' : S (-t) Z ∉ collisionSet N :=
      (isCollisionFree_iff_not_mem_collisionSet (S (-t) Z)).mp hcf'
    rw [collisionFreeFlowModification_agree S t hnot']
    have h := hS.flow_add t (-t) Z hcf
    have hsum : t + (-t) = 0 := by ring
    rw [hsum, hS.zero Z] at h
    exact h.symm

lemma measurePreserving_collisionFreeFlowModification {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (t : ℝ) :
    MeasurePreserving (collisionFreeFlowModification S t) volume volume := by
  have hmeas : Measurable (collisionFreeFlowModification S t) :=
    measurable_collisionFreeFlowModification S t (hS.measurable t)
  have hae : S t =ᵐ[volume] collisionFreeFlowModification S t := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ (volume_collisionSet_eq_zero N)
    intro Z hZ
    by_contra hnot
    have heq := collisionFreeFlowModification_agree S t hnot
    exact hZ heq.symm
  refine ⟨hmeas, ?_⟩
  rw [← Measure.map_congr hae]
  exact hS.volume_preserving_global t |>.map_eq

lemma collisionFreeFlowModification_isRieszParticleFlow {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) :
    IsRieszParticleFlow α (collisionFreeFlowModification S) where
  zero := by
    intro Z
    by_cases hZ : Z ∈ collisionSet N <;> simp [collisionFreeFlowModification, hZ, hS.zero]
  measurable := by
    intro t
    exact measurable_collisionFreeFlowModification S t (hS.measurable t)
  deriv := by
    intro t Z hZ
    have hnot : Z ∉ collisionSet N := (isCollisionFree_iff_not_mem_collisionSet Z).mp hZ
    have hmod : ∀ s : ℝ, collisionFreeFlowModification S s Z = S s Z := by
      intro s
      exact collisionFreeFlowModification_agree S s hnot
    have hfun : (fun s : ℝ => collisionFreeFlowModification S s Z) = fun s => S s Z := by
      funext s; exact hmod s
    rw [hfun, hmod t]
    exact hS.deriv t Z hZ
  preserves_collisionFree := by
    intro t Z hZ
    exact preserves_collisionFree_collisionFreeFlowModification hS t hZ
  flow_add := by
    intro s t Z hZ
    have hnot : Z ∉ collisionSet N := (isCollisionFree_iff_not_mem_collisionSet Z).mp hZ
    rw [collisionFreeFlowModification_agree S (s + t) hnot]
    rw [collisionFreeFlowModification_agree S t hnot]
    have hst : IsCollisionFree (S t Z) := hS.preserves_collisionFree t Z hZ
    have hnot_t : S t Z ∉ collisionSet N := (isCollisionFree_iff_not_mem_collisionSet (S t Z)).mp hst
    rw [collisionFreeFlowModification_agree S s hnot_t]
    exact hS.flow_add s t Z hZ
  volume_preserving := by
    intro t
    simpa [restrict_collisionSet_compl_eq_volume N] using
      measurePreserving_collisionFreeFlowModification hS t

lemma particleLaw_eq_collisionFreeFlowModification {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {fin : Phase → ℝ} (hfin : Measurable fin) (t : ℝ) :
    particleLaw S fin t = particleLaw (collisionFreeFlowModification S) fin t := by
  have hzero : initialProductLaw fin N (collisionSet N) = 0 := by
    rw [initialProductLaw_eq_withDensity hfin]
    exact withDensity_absolutelyContinuous volume _ (volume_collisionSet_eq_zero N)
  have hae : S t =ᵐ[initialProductLaw fin N] collisionFreeFlowModification S t := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hzero
    intro Z hZ
    by_contra hnot
    have heq := collisionFreeFlowModification_agree S t hnot
    exact hZ heq.symm
  unfold particleLaw pushforwardLaw
  rw [Measure.map_congr hae]

lemma posterior_particleLaw_eq_withDensity_jointDensity_of_flow {N : ℕ} {α : ℝ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {fin : Phase → ℝ} (hfin : Measurable fin) (hnn : ∀ z, 0 ≤ fin z) (t : ℝ) :
    particleLaw S fin t =
      (volume : Measure (Config N)).withDensity
        (fun Z : Config N =>
          ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) fin t Z)) := by
  let S' : ℝ → Config N → Config N := collisionFreeFlowModification S
  have hS' : IsRieszParticleFlow α S' :=
    collisionFreeFlowModification_isRieszParticleFlow hS
  have hleft : ∀ Z : Config N, S' (-t) (S' t Z) = Z :=
    fun Z => collisionFreeFlowModification_left_inverse hS t Z
  have hright : ∀ Z : Config N, S' t (S' (-t) Z) = Z :=
    fun Z => collisionFreeFlowModification_right_inverse hS t Z
  have hSinvmeas : Measurable (S' (-t)) := hS'.measurable (-t)
  have hvol : MeasurePreserving (S' t) volume volume := hS'.volume_preserving_global t
  rw [particleLaw_eq_collisionFreeFlowModification hS hfin t]
  exact particleLaw_eq_withDensity_jointDensity S' hfin hnn t hleft hright hSinvmeas hvol

noncomputable def configSplitIndexEquiv {N k : ℕ} (hk : k ≤ N) :
    Fin k ⊕ Fin (N - k) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

noncomputable def configSplitEquiv {N k : ℕ} (hk : k ≤ N) :
    Config N ≃ᵐ Config k × Config (N - k) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) (configSplitIndexEquiv hk)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (N - k) => Phase))

lemma volume_measurePreserving_configSplitEquiv {N k : ℕ} (hk : k ≤ N) :
    MeasurePreserving (configSplitEquiv hk) (volume : Measure (Config N))
      ((volume : Measure (Config k)).prod (volume : Measure (Config (N - k)))) := by
  let e1 : ((Fin k ⊕ Fin (N - k)) → Phase) ≃ᵐ Config N :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) (configSplitIndexEquiv hk)
  have h1 : MeasurePreserving e1
      (volume : Measure ((Fin k ⊕ Fin (N - k)) → Phase))
      (volume : Measure (Config N)) := by
    simpa [e1, volume] using
      (measurePreserving_piCongrLeft (fun _ : Fin N => (volume : Measure Phase))
        (configSplitIndexEquiv hk))
  have h1s : MeasurePreserving e1.symm (volume : Measure (Config N))
      (volume : Measure ((Fin k ⊕ Fin (N - k)) → Phase)) :=
    MeasurePreserving.symm e1 h1
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (N - k) => Phase))
      (volume : Measure ((Fin k ⊕ Fin (N - k)) → Phase))
      ((volume : Measure (Config k)).prod (volume : Measure (Config (N - k)))) := by
    exact measurePreserving_sumPiEquivProdPi
      (fun _ : Fin k ⊕ Fin (N - k) => (volume : Measure Phase))
  have hcomp := h2.comp h1s
  simpa [configSplitEquiv, e1, MeasurableEquiv.coe_trans, Function.comp_def] using hcomp

lemma configSplitEquiv_fst {N k : ℕ} (hk : k ≤ N) (Z : Config N) :
    (configSplitEquiv hk Z).1 = fun i : Fin k => Z (Fin.castLE hk i) := by
  funext i
  simp only [configSplitEquiv, configSplitIndexEquiv, MeasurableEquiv.piCongrLeft,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, finSumFinEquiv,
    MeasurableEquiv.trans_apply, LinearEquiv.trans_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumPiEquivProdPi, Equiv.sumCongr,
    Equiv.coe_fn_mk]
  apply congrArg Z
  apply Fin.ext
  simp [Fin.castLE]

lemma map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map e = ν.withDensity (fun y : Y => g (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  have hmeas_f : Measurable (fun y : Y => g (e.symm y)) := hg.comp e.symm.measurable
  have hcomp := he.setLIntegral_comp_preimage (g := e) hs hmeas_f
  simpa [e.symm_apply_apply] using hcomp

lemma prod_withDensity_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    ((μ.prod ν).withDensity g).map Prod.fst =
      μ.withDensity (fun x : α => ∫⁻ y : β, g (x, y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by
    ext p; simp]
  rw [setLIntegral_prod g (hg.aemeasurable)]
  simp

lemma firstKMarginal_volume_withDensity {N k : ℕ} (hk : k ≤ N)
    {g : Config N → ℝ≥0∞} (hg : Measurable g) :
    firstKMarginal ((volume : Measure (Config N)).withDensity g) k hk =
      (volume : Measure (Config k)).withDensity
        (fun Y : Config k =>
          ∫⁻ W : Config (N - k), g ((configSplitEquiv hk).symm (Y, W)) ∂volume) := by
  let e := configSplitEquiv hk
  let proj : Config N → Config k := fun Z i => Z (Fin.castLE hk i)
  have hproj : proj = Prod.fst ∘ (e : Config N → Config k × Config (N - k)) := by
    funext Z i
    exact congrFun (configSplitEquiv_fst hk Z).symm i
  unfold firstKMarginal
  change ((volume : Measure (Config N)).withDensity g).map proj = _
  rw [hproj, ← Measure.map_map measurable_fst e.measurable]
  rw [map_withDensity_equiv e (volume_measurePreserving_configSplitEquiv hk)
    (hg := hg)]
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  haveI : SigmaFinite (volume : Measure (Config (N - k))) :=
    sigmaFinite_volume_config (N - k)
  simpa [Function.comp_def, e] using
    (prod_withDensity_fst (volume : Measure (Config k)) (volume : Measure (Config (N - k)))
      (hg := hg.comp e.symm.measurable))

lemma withDensity_div_sum_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ⊤) (hg_top : ∀ᵐ x ∂μ, g x ≠ ⊤) :
    μ.withDensity f = (μ.withDensity (f + g)).withDensity (fun x => f x / (f x + g x)) := by
  have hfg : Measurable (fun x => f x + g x) := hf.add hg
  have hdiv : Measurable (fun x => f x / (f x + g x)) := hf.div hfg
  change μ.withDensity f =
    (μ.withDensity (fun x => f x + g x)).withDensity (fun x => f x / (f x + g x))
  rw [← withDensity_mul μ (f := fun x => f x + g x)
    (g := fun x => f x / (f x + g x)) hfg hdiv]
  apply withDensity_congr_ae
  filter_upwards [hf_top, hg_top] with x hfx hgx
  have hsum_ne_top : f x + g x ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfx, hgx⟩
  by_cases hsum0 : f x + g x = 0
  · have hf0 : f x = 0 := by
      have hle : f x ≤ f x + g x := le_add_right le_rfl
      rw [hsum0] at hle
      exact le_antisymm hle (zero_le (a := f x))
    simp [Pi.mul_apply, hsum0, hf0]
  · change f x = (f x + g x) * (f x / (f x + g x))
    exact (ENNReal.mul_div_cancel hsum0 hsum_ne_top).symm

lemma rnDeriv_withDensity_sum_left {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ⊤) (hg_top : ∀ᵐ x ∂μ, g x ≠ ⊤) :
    (μ.withDensity f).rnDeriv (μ.withDensity f + μ.withDensity g) =ᵐ[μ.withDensity f + μ.withDensity g]
      fun x => f x / (f x + g x) := by
  have hfg : Measurable (fun x => f x + g x) := hf.add hg
  have hdiv : Measurable (fun x => f x / (f x + g x)) := hf.div hfg
  have hsum_top : ∀ᵐ x ∂μ, f x + g x ≠ ⊤ := by
    filter_upwards [hf_top, hg_top] with x hfx hgx
    exact ENNReal.add_ne_top.mpr ⟨hfx, hgx⟩
  haveI : SigmaFinite (μ.withDensity (fun x => f x + g x)) :=
    SigmaFinite.withDensity_of_ne_top hsum_top
  have hsum_meas : μ.withDensity f + μ.withDensity g =
      μ.withDensity (fun x => f x + g x) := by
    have hfun : (fun x => f x + g x) = f + g := rfl
    rw [hfun]
    exact (withDensity_add_left (μ := μ) hf g).symm
  rw [hsum_meas]
  have hfeq : μ.withDensity f =
      (μ.withDensity (fun x => f x + g x)).withDensity (fun x => f x / (f x + g x)) :=
    withDensity_div_sum_left μ hf hg hf_top hg_top
  rw [hfeq]
  exact Measure.rnDeriv_withDensity (μ.withDensity (fun x => f x + g x)) hdiv

lemma sum_mul_affinity_div {f g : ℝ≥0∞} (hf : f ≠ ⊤) (hg : g ≠ ⊤) :
    (f + g) * ENNReal.ofReal
        (Real.sqrt (((f / (f + g)).toReal) * ((g / (f + g)).toReal))) =
      ENNReal.ofReal (Real.sqrt (f.toReal * g.toReal)) := by
  by_cases hf0 : f = 0
  · subst f
    simp
  by_cases hg0 : g = 0
  · subst g
    simp
  have hsum_ne_top : f + g ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hf, hg⟩
  have hsum_ne_zero : f + g ≠ 0 := by
    intro hsum
    have hle : f ≤ f + g := le_add_right le_rfl
    rw [hsum] at hle
    exact hf0 (le_antisymm hle (zero_le (a := f)))
  have hf0R : 0 ≤ f.toReal := ENNReal.toReal_nonneg
  have hg0R : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have hsumR_pos : 0 < (f + g).toReal := ENNReal.toReal_pos hsum_ne_zero hsum_ne_top
  have hsumR : (f + g).toReal = f.toReal + g.toReal := ENNReal.toReal_add hf hg
  have hdivf : (f / (f + g)).toReal = f.toReal / (f + g).toReal := ENNReal.toReal_div _ _
  have hdivg : (g / (f + g)).toReal = g.toReal / (f + g).toReal := ENNReal.toReal_div _ _
  have hsum_eq : f + g = ENNReal.ofReal (f.toReal + g.toReal) := by
    rw [← hsumR, ENNReal.ofReal_toReal hsum_ne_top]
  rw [hdivf, hdivg, hsumR, hsum_eq]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ f.toReal + g.toReal)]
  congr 1
  have hsum_pos : 0 < f.toReal + g.toReal := by rwa [← hsumR]
  rw [show (f.toReal / (f.toReal + g.toReal)) * (g.toReal / (f.toReal + g.toReal))
      = (f.toReal * g.toReal) / ((f.toReal + g.toReal) ^ 2) by
        field_simp [hsum_pos.ne']]
  rw [Real.sqrt_div (mul_nonneg hf0R hg0R) ((f.toReal + g.toReal) ^ 2)]
  have hsqrt_sq : Real.sqrt ((f.toReal + g.toReal) ^ 2) = f.toReal + g.toReal := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hsum_pos]
  rw [hsqrt_sq]
  field_simp [hsum_pos.ne']

set_option maxHeartbeats 800000 in
lemma measureAffinity_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ⊤) (hg_top : ∀ᵐ x ∂μ, g x ≠ ⊤) :
    measureAffinity (μ.withDensity f) (μ.withDensity g) =
      ∫⁻ x, ENNReal.ofReal (Real.sqrt ((f x).toReal * (g x).toReal)) ∂μ := by
  let s : α → ℝ≥0∞ := fun x => f x + g x
  have hs_meas : Measurable s := hf.add hg
  have hs_top : ∀ᵐ x ∂μ, s x ≠ ⊤ := by
    filter_upwards [hf_top, hg_top] with x hfx hgx
    exact ENNReal.add_ne_top.mpr ⟨hfx, hgx⟩
  haveI : SigmaFinite (μ.withDensity s) := SigmaFinite.withDensity_of_ne_top hs_top
  have hfun : (fun x => f x + g x) = f + g := rfl
  have hlam : (μ.withDensity f) + (μ.withDensity g) = μ.withDensity s := by
    change μ.withDensity f + μ.withDensity g =
      μ.withDensity (fun x => f x + g x)
    rw [hfun]
    exact (withDensity_add_left (μ := μ) hf g).symm
  have hlam_g : (μ.withDensity g) + (μ.withDensity f) = μ.withDensity s := by
    simpa [add_comm] using hlam
  have hrn_f := rnDeriv_withDensity_sum_left μ hf hg hf_top hg_top
  have hrn_g := rnDeriv_withDensity_sum_left μ hg hf hg_top hf_top
  rw [hlam] at hrn_f
  rw [hlam_g] at hrn_g
  have hrn_g' : (μ.withDensity g).rnDeriv (μ.withDensity s) =ᵐ[μ.withDensity s]
      fun x => g x / s x := by
    simpa [s, add_comm] using hrn_g
  unfold measureAffinity
  rw [hlam]
  let Φ : α → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.sqrt (((f x / s x).toReal) * ((g x / s x).toReal)))
  have hir : ∫⁻ x, ENNReal.ofReal (Real.sqrt
        (((μ.withDensity f).rnDeriv (μ.withDensity s) x).toReal *
         ((μ.withDensity g).rnDeriv (μ.withDensity s) x).toReal)) ∂(μ.withDensity s) =
      ∫⁻ x, Φ x ∂(μ.withDensity s) := by
    apply lintegral_congr_ae
    filter_upwards [hrn_f, hrn_g'] with x hfx hgx
    rw [hfx, hgx]
  rw [hir]
  have hdivf : Measurable (fun x => f x / s x) := hf.div hs_meas
  have hdivg : Measurable (fun x => g x / s x) := hg.div hs_meas
  have hprod : Measurable (fun x => ((f x / s x).toReal) * ((g x / s x).toReal)) :=
    (hdivf.ennreal_toReal).mul (hdivg.ennreal_toReal)
  have hsqrt : Measurable (fun x => Real.sqrt (((f x / s x).toReal) * ((g x / s x).toReal))) :=
    Real.continuous_sqrt.measurable.comp hprod
  have hΦ : Measurable Φ := Measurable.ennreal_ofReal hsqrt
  rw [lintegral_withDensity_eq_lintegral_mul μ hs_meas hΦ]
  apply lintegral_congr_ae
  filter_upwards [hf_top, hg_top] with x hfx hgx
  simpa [Φ, s] using sum_mul_affinity_div (f := f x) (g := g x) hfx hgx

lemma measurable_section_of_jointMeasurableOnDoubledBox {ell : ℕ}
    {g : ParameterSpace ell → Phase → ℝ} {a : ℝ}
    (hg : JointMeasurableOnDoubledBox g a) {η : ParameterSpace ell}
    (hη : η ∈ doubledParameterBox a ell) :
    Measurable (g η) := by
  have hmap : Measurable (fun z : Phase =>
      ((⟨η, hη⟩ : doubledParameterBox a ell), z)) :=
    measurable_const.prodMk measurable_id
  exact hg.comp hmap

noncomputable def posteriorFullDensity {ell N : ℕ}
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (η : ParameterSpace ell) (Z : Config N) : ℝ≥0∞ :=
  ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z)

noncomputable def posteriorFDensity {ell N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (D : ParameterizedLaw ell)
    (t : ℝ) (η : ParameterSpace ell) (Y : Config k) : ℝ≥0∞ :=
  ∫⁻ W : Config (N - k),
    posteriorFullDensity S D t η ((configSplitEquiv hk).symm (Y, W)) ∂volume

noncomputable def posteriorQDensity {ell : ℕ} (D : ParameterizedLaw ell) (N k : ℕ)
    (t : ℝ) (η : ParameterSpace ell) (Y : Config k) : ℝ≥0∞ :=
  ∏ i : Fin k, ENNReal.ofReal (D.qt N t η (Y i))

lemma posteriorFullDensity_measurable_on_box {ell N : ℕ} {a : ℝ}
    {D : ParameterizedLaw ell} {S : ℝ → Config N → Config N} {t : ℝ}
    (hS : IsRieszParticleFlow 2 S)
    (hf0 : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : (doubledParameterBox a ell) × Config N =>
      posteriorFullDensity S D t (p.1 : ParameterSpace ell) p.2) := by
  have hmod : Measurable (collisionFreeFlowModification S (-t)) :=
    measurable_collisionFreeFlowModification S (-t) (hS.measurable (-t))
  have hprod : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
      jointDensity (collisionFreeFlowModification S) (D.f0 (p.1 : ParameterSpace ell)) t p.2) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    have hcoord : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
        ((collisionFreeFlowModification S (-t)) p.2) i) :=
      (measurable_pi_apply i).comp (hmod.comp measurable_snd)
    have hpair : Measurable (fun p : (doubledParameterBox a ell) × Config N =>
        (p.1, ((collisionFreeFlowModification S (-t)) p.2) i)) :=
      measurable_fst.prodMk hcoord
    exact (hf0.comp hpair)
  simpa [posteriorFullDensity, jointDensity] using hprod.ennreal_ofReal

lemma posteriorFDensity_measurable_on_box {ell N k : ℕ} {a : ℝ} (hk : k ≤ N)
    {D : ParameterizedLaw ell} {S : ℝ → Config N → Config N} {t : ℝ}
    (hS : IsRieszParticleFlow 2 S)
    (hf0 : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : (doubledParameterBox a ell) × Config k =>
      posteriorFDensity hk S D t (p.1 : ParameterSpace ell) p.2) := by
  haveI : SigmaFinite (volume : Measure (Config (N - k))) := sigmaFinite_volume_config (N - k)
  have hfull := posteriorFullDensity_measurable_on_box (a := a) (t := t) hS hf0
  let e := configSplitEquiv hk
  have hmap : Measurable (fun p : ((doubledParameterBox a ell) × Config k) × Config (N - k) =>
      (p.1.1, e.symm (p.1.2, p.2))) := by
    refine measurable_fst.fst.prodMk ?_
    exact e.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hcomp : Measurable (fun p : ((doubledParameterBox a ell) × Config k) × Config (N - k) =>
      posteriorFullDensity S D t ((p.1.1 : ParameterSpace ell)) (e.symm (p.1.2, p.2))) :=
    hfull.comp hmap
  have hint := Measurable.lintegral_prod_right' (ν := (volume : Measure (Config (N - k)))) hcomp
  simpa [posteriorFDensity, e] using hint

lemma posteriorQDensity_measurable_on_box {ell : ℕ} {a : ℝ}
    {D : ParameterizedLaw ell} {N k : ℕ} {t : ℝ}
    (hqt : JointMeasurableOnDoubledBox (D.qt N t) a) :
    Measurable (fun p : (doubledParameterBox a ell) × Config k =>
      posteriorQDensity D N k t (p.1 : ParameterSpace ell) p.2) := by
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  have hcoord : Measurable (fun p : (doubledParameterBox a ell) × Config k =>
      (p.2 : Config k) i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hpair : Measurable (fun p : (doubledParameterBox a ell) × Config k =>
      (p.1, (p.2 : Config k) i)) := measurable_fst.prodMk hcoord
  exact (hqt.comp hpair).ennreal_ofReal

lemma measurable_posteriorFullDensity_fixed {ell N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hfin : Measurable (D.f0 η)) :
    Measurable (posteriorFullDensity S D t η) := by
  have hmod : Measurable (collisionFreeFlowModification S (-t)) :=
    measurable_collisionFreeFlowModification S (-t) (hS.measurable (-t))
  have hprod : Measurable (fun Z : Config N =>
      jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z) := by
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact hfin.comp ((measurable_pi_apply i).comp (hmod.comp measurable_id))
  change Measurable (fun Z : Config N =>
    ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z))
  exact hprod.ennreal_ofReal

lemma posteriorQ_eq_withDensity {ell : ℕ} {D : ParameterizedLaw ell} {N k : ℕ}
    {t : ℝ} {η : ParameterSpace ell} (hmeas : Measurable (D.qt N t η)) :
    posteriorQ D N k t η =
      (volume : Measure (Config k)).withDensity (posteriorQDensity D N k t η) := by
  unfold posteriorQ posteriorQDensity
  exact productMeasure_eq_withDensity (N := k) hmeas

lemma posteriorF_eq_withDensity {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hpos : ∀ z : Phase, 0 ≤ D.f0 η z)
    (hmeas : Measurable (D.f0 η)) :
    posteriorF hk S D t η =
      (volume : Measure (Config k)).withDensity (posteriorFDensity hk S D t η) := by
  have hfull_meas : Measurable (posteriorFullDensity S D t η) :=
    measurable_posteriorFullDensity_fixed hS hmeas
  have hfull_eq : (fun Z : Config N =>
      ENNReal.ofReal (jointDensity (collisionFreeFlowModification S) (D.f0 η) t Z)) =
      posteriorFullDensity S D t η := rfl
  unfold posteriorF marginalLaw
  rw [posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hmeas hpos t, hfull_eq]
  exact firstKMarginal_volume_withDensity hk hfull_meas

lemma posteriorQDensity_ne_top {ell : ℕ} {D : ParameterizedLaw ell} {N k : ℕ}
    {t : ℝ} {η : ParameterSpace ell} (Y : Config k) :
    posteriorQDensity D N k t η Y ≠ ⊤ := by
  unfold posteriorQDensity
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

lemma measurable_posteriorFDensity_fixed {ell N k : ℕ} (hk : k ≤ N)
    {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell} {t : ℝ}
    {η : ParameterSpace ell}
    (hfull : Measurable (posteriorFullDensity S D t η)) :
    Measurable (posteriorFDensity hk S D t η) := by
  haveI : SigmaFinite (volume : Measure (Config (N - k))) := sigmaFinite_volume_config (N - k)
  let e := configSplitEquiv hk
  have hmap : Measurable (fun p : Config k × Config (N - k) => e.symm p) :=
    e.symm.measurable
  have hcomp : Measurable (fun p : Config k × Config (N - k) =>
      posteriorFullDensity S D t η (e.symm p)) := hfull.comp hmap
  have hint := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Config (N - k)))) hcomp
  change Measurable (fun Y : Config k =>
    ∫⁻ W : Config (N - k), posteriorFullDensity S D t η
      ((configSplitEquiv hk).symm (Y, W)) ∂volume)
  exact hint

lemma measurable_posteriorQDensity_fixed {ell : ℕ} {D : ParameterizedLaw ell} {N k : ℕ}
    {t : ℝ} {η : ParameterSpace ell} (hqt : Measurable (D.qt N t η)) :
    Measurable (posteriorQDensity D N k t η) := by
  unfold posteriorQDensity
  exact Finset.measurable_prod Finset.univ fun i _ =>
    ENNReal.measurable_ofReal.comp (hqt.comp (measurable_pi_apply i))

lemma posteriorFDensity_ae_ne_top {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hmeas : Measurable (D.f0 η)) :
    ∀ᵐ Y : Config k ∂(volume : Measure (Config k)),
      posteriorFDensity hk S D t η Y ≠ ⊤ := by
  have hfull_meas : Measurable (posteriorFullDensity S D t η) :=
    measurable_posteriorFullDensity_fixed hS hmeas
  have hFmeas : Measurable (posteriorFDensity hk S D t η) :=
    measurable_posteriorFDensity_fixed hk hfull_meas
  have hFdens : posteriorF hk S D t η =
      (volume : Measure (Config k)).withDensity (posteriorFDensity hk S D t η) :=
    posteriorF_eq_withDensity (hk := hk) hS (fun z => (hf0dens.positive z).le) hmeas
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hf0dens
  haveI : IsProbabilityMeasure (posteriorF hk S D t η) :=
    isProbabilityMeasure_posteriorF (by infer_instance)
  have hInt_ne_top : ∫⁻ Y : Config k, posteriorFDensity hk S D t η Y ∂volume ≠ ⊤ := by
    have hwd := withDensity_apply (μ := (volume : Measure (Config k)))
      (posteriorFDensity hk S D t η) MeasurableSet.univ
    rw [setLIntegral_univ] at hwd
    rw [← hwd, ← hFdens, measure_univ]
    exact ENNReal.one_ne_top
  filter_upwards [ae_lt_top hFmeas hInt_ne_top] with Y hY
  exact hY.ne

lemma posteriorPointwiseAffinity_eq_densityIntegral {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {t : ℝ} {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hqtdens : IsPositiveProbabilityDensity (D.qt N t η))
    (hf0meas : Measurable (D.f0 η)) (hqtmeas : Measurable (D.qt N t η)) :
    posteriorPointwiseAffinity hk S D t η =
      ∫⁻ Y : Config k, ENNReal.ofReal (Real.sqrt
        ((posteriorFDensity hk S D t η Y).toReal *
         (posteriorQDensity D N k t η Y).toReal)) ∂(volume : Measure (Config k)) := by
  have hF_eq := posteriorF_eq_withDensity (hk := hk) (t := t) hS (fun z => (hf0dens.positive z).le) hf0meas
  have hQ_eq := posteriorQ_eq_withDensity (D := D) (N := N) (k := k) (t := t) (η := η) hqtmeas
  have hfull_meas : Measurable (posteriorFullDensity S D t η) :=
    measurable_posteriorFullDensity_fixed hS hf0meas
  have hFmeas : Measurable (posteriorFDensity hk S D t η) :=
    measurable_posteriorFDensity_fixed hk hfull_meas
  have hQmeas : Measurable (posteriorQDensity D N k t η) :=
    measurable_posteriorQDensity_fixed hqtmeas
  have hFtop := posteriorFDensity_ae_ne_top (hk := hk) (t := t) hS hf0dens hf0meas
  have hQtop : ∀ᵐ Y : Config k ∂(volume : Measure (Config k)),
      posteriorQDensity D N k t η Y ≠ ⊤ :=
    Eventually.of_forall fun Y => posteriorQDensity_ne_top Y
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  unfold posteriorPointwiseAffinity
  rw [hF_eq, hQ_eq]
  exact measureAffinity_withDensity (volume : Measure (Config k)) hFmeas hQmeas hFtop hQtop

noncomputable def toDoubledSubtype (a : ℝ) (ell : ℕ) (ha : 0 ≤ a)
    (η : ParameterSpace ell) : doubledParameterBox a ell := by
  classical
  exact if hη : η ∈ doubledParameterBox a ell then ⟨η, hη⟩
    else ⟨0, zero_mem_doubledParameterBox ha⟩

lemma measurable_toDoubledSubtype (a : ℝ) (ell : ℕ) (ha : 0 ≤ a) :
    Measurable (toDoubledSubtype a ell ha) := by
  classical
  unfold toDoubledSubtype
  exact Measurable.dite
    (s := doubledParameterBox a ell)
    (f := fun x : doubledParameterBox a ell => x)
    measurable_id
    (g := fun _ : {η : ParameterSpace ell // η ∉ doubledParameterBox a ell} =>
      (⟨0, zero_mem_doubledParameterBox ha⟩ : doubledParameterBox a ell))
    measurable_const
    (measurableSet_doubledParameterBox a ell)

lemma toDoubledSubtype_coe_of_mem (a : ℝ) (ell : ℕ) (ha : 0 ≤ a)
    {η : ParameterSpace ell} (hη : η ∈ doubledParameterBox a ell) :
    (toDoubledSubtype a ell ha η : ParameterSpace ell) = η := by
  classical
  simp [toDoubledSubtype, hη]

noncomputable def doubledSubtypeVal (a : ℝ) (ell : ℕ) (ha : 0 ≤ a)
    (η : ParameterSpace ell) : ParameterSpace ell :=
  (toDoubledSubtype a ell ha η : ParameterSpace ell)

lemma measurable_doubledSubtypeVal (a : ℝ) (ell : ℕ) (ha : 0 ≤ a) :
    Measurable (doubledSubtypeVal a ell ha) :=
  measurable_subtypeVal.comp (measurable_toDoubledSubtype a ell ha)

lemma doubledSubtypeVal_of_mem (a : ℝ) (ell : ℕ) (ha : 0 ≤ a)
    {η : ParameterSpace ell} (hη : η ∈ doubledParameterBox a ell) :
    doubledSubtypeVal a ell ha η = η :=
  toDoubledSubtype_coe_of_mem a ell ha hη

lemma posteriorFDensity_measurable_global {ell N k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hk : k ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {t : ℝ}
    (hf0 : JointMeasurableOnDoubledBox D.f0 a) :
    Measurable (fun p : ParameterSpace ell × Config k =>
      posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
        ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2) := by
  have hF_on : Measurable (fun q : doubledParameterBox a ell × Config k =>
      posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
        (q.1 : ParameterSpace ell) q.2) :=
    posteriorFDensity_measurable_on_box (ell := ell) (N := N) (k := k) (a := a) (t := t) hk hS hf0
  have hmap : Measurable (fun p : ParameterSpace ell × Config k =>
      (toDoubledSubtype a ell ha p.1, p.2)) :=
    ((measurable_toDoubledSubtype a ell ha).comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def] using hF_on.comp hmap

lemma posteriorQDensity_measurable_global {ell : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {D : ParameterizedLaw ell} {N k : ℕ} {t : ℝ}
    (hqt : JointMeasurableOnDoubledBox (D.qt N t) a) :
    Measurable (fun p : ParameterSpace ell × Config k =>
      posteriorQDensity (ell := ell) D N k t
        ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2) := by
  have hQ_on : Measurable (fun q : doubledParameterBox a ell × Config k =>
      posteriorQDensity (ell := ell) D N k t
        (q.1 : ParameterSpace ell) q.2) :=
    posteriorQDensity_measurable_on_box (ell := ell) (a := a) (N := N) (k := k) (t := t) hqt
  have hmap : Measurable (fun p : ParameterSpace ell × Config k =>
      (toDoubledSubtype a ell ha p.1, p.2)) :=
    ((measurable_toDoubledSubtype a ell ha).comp measurable_fst).prodMk measurable_snd
  simpa only [Function.comp_def] using hQ_on.comp hmap

lemma posteriorAffinityDensityIntegrand_measurable_global {ell N k : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hk : k ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {D : ParameterizedLaw ell} {t : ℝ}
    (hf0 : JointMeasurableOnDoubledBox D.f0 a)
    (hqt : JointMeasurableOnDoubledBox (D.qt N t) a) :
    Measurable (fun p : ParameterSpace ell × Config k =>
      ENNReal.ofReal (Real.sqrt
        ((posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
            ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2).toReal *
         (posteriorQDensity (ell := ell) D N k t
            ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2).toReal))) := by
  have hF := posteriorFDensity_measurable_global (a := a) (t := t) ha hk hS hf0
  have hQ := posteriorQDensity_measurable_global (a := a) ha (N := N) (k := k) (t := t) hqt
  have hprod : Measurable (fun p : ParameterSpace ell × Config k =>
      (posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
          ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2).toReal *
        (posteriorQDensity (ell := ell) D N k t
          ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2).toReal) :=
    hF.ennreal_toReal.mul hQ.ennreal_toReal
  have hsqrt : Measurable (fun p : ParameterSpace ell × Config k =>
      Real.sqrt
        ((posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
            ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2).toReal *
         (posteriorQDensity (ell := ell) D N k t
            ((toDoubledSubtype a ell ha p.1 : doubledParameterBox a ell) : ParameterSpace ell) p.2).toReal)) :=
    Real.continuous_sqrt.measurable.comp hprod
  exact Measurable.ennreal_ofReal hsqrt

set_option maxHeartbeats 800000 in
lemma posteriorPointwiseAffinity_aemeasurable {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {a t : ℝ} (ha : 0 < a)
    (hf0dens : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.f0 η))
    (hqtdens : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.qt N t η))
    (hf0joint : JointMeasurableOnDoubledBox D.f0 a)
    (hqtjoint : JointMeasurableOnDoubledBox (D.qt N t) a) :
    AEMeasurable (fun η : ParameterSpace ell => posteriorPointwiseAffinity hk S D t η)
      (uniformParameterMeasure a ell) := by
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  have hΦ_meas : Measurable (fun p : ParameterSpace ell × Config k =>
      ENNReal.ofReal (Real.sqrt
        ((posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
            ((toDoubledSubtype a ell ha.le p.1 : doubledParameterBox a ell) :
              ParameterSpace ell) p.2).toReal *
         (posteriorQDensity (ell := ell) D N k t
            ((toDoubledSubtype a ell ha.le p.1 : doubledParameterBox a ell) :
              ParameterSpace ell) p.2).toReal))) :=
    posteriorAffinityDensityIntegrand_measurable_global (a := a) ha.le hk hS hf0joint hqtjoint
  have hInt_meas : Measurable (fun η : ParameterSpace ell =>
      ∫⁻ Y : Config k, ENNReal.ofReal (Real.sqrt
        ((posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
            ((toDoubledSubtype a ell ha.le η : doubledParameterBox a ell) :
              ParameterSpace ell) Y).toReal *
         (posteriorQDensity (ell := ell) D N k t
            ((toDoubledSubtype a ell ha.le η : doubledParameterBox a ell) :
              ParameterSpace ell) Y).toReal)) ∂(volume : Measure (Config k))) :=
    Measurable.lintegral_prod_right' (ν := (volume : Measure (Config k))) hΦ_meas
  have hEq : (fun η : ParameterSpace ell => posteriorPointwiseAffinity hk S D t η)
      =ᵐ[uniformParameterMeasure a ell]
      (fun η : ParameterSpace ell =>
        ∫⁻ Y : Config k, ENNReal.ofReal (Real.sqrt
          ((posteriorFDensity (ell := ell) (N := N) (k := k) hk S D t
              ((toDoubledSubtype a ell ha.le η : doubledParameterBox a ell) :
                ParameterSpace ell) Y).toReal *
           (posteriorQDensity (ell := ell) D N k t
              ((toDoubledSubtype a ell ha.le η : doubledParameterBox a ell) :
                ParameterSpace ell) Y).toReal)) ∂(volume : Measure (Config k))) := by
    filter_upwards [ae_mem_parameterBox (ell := ell) ha] with η hη
    have hη2 : η ∈ doubledParameterBox a ell :=
      parameterBox_subset_doubledParameterBox ha.le hη
    have hf0sec : Measurable (D.f0 η) :=
      measurable_section_of_jointMeasurableOnDoubledBox hf0joint hη2
    have hqtsec : Measurable (D.qt N t η) :=
      measurable_section_of_jointMeasurableOnDoubledBox hqtjoint hη2
    rw [posteriorPointwiseAffinity_eq_densityIntegral (hk := hk) hS
      (hf0dens η hη2) (hqtdens η hη2) hf0sec hqtsec]
    simp only [toDoubledSubtype_coe_of_mem a ell ha.le hη2]
  exact hInt_meas.aemeasurable.congr hEq.symm

lemma posteriorPointwiseAffinity_le_one {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} {D : ParameterizedLaw ell} {t : ℝ}
    {η : ParameterSpace ell}
    (hf0dens : IsPositiveProbabilityDensity (D.f0 η))
    (hqtdens : IsPositiveProbabilityDensity (D.qt N t η)) :
    posteriorPointwiseAffinity hk S D t η ≤ 1 := by
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.f0 η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hf0dens
  haveI : IsProbabilityMeasure (oneParticleMeasure (D.qt N t η)) :=
    isProbabilityMeasure_oneParticleMeasure_of_density hqtdens
  haveI : IsProbabilityMeasure (posteriorF hk S D t η) :=
    isProbabilityMeasure_posteriorF (by infer_instance)
  haveI : IsProbabilityMeasure (posteriorQ D N k t η) :=
    isProbabilityMeasure_posteriorQ (by infer_instance)
  exact measureAffinity_le_one

lemma posteriorAveragedAffinity_eq_ofReal_integral_toReal {ell N k : ℕ} {hk : k ≤ N}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {D : ParameterizedLaw ell} {a t : ℝ} (ha : 0 < a)
    (hf0dens : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.f0 η))
    (hqtdens : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (D.qt N t η))
    (hf0joint : JointMeasurableOnDoubledBox D.f0 a)
    (hqtjoint : JointMeasurableOnDoubledBox (D.qt N t) a) :
    posteriorAveragedAffinity hk S D a t =
      ENNReal.ofReal
        (∫ η : ParameterSpace ell,
          (posteriorPointwiseAffinity hk S D t η).toReal
            ∂(uniformParameterMeasure a ell)) := by
  haveI hu : IsProbabilityMeasure (uniformParameterMeasure a ell) :=
    isProbabilityMeasure_uniformParameterMeasure ha
  have hAEM : AEMeasurable (fun η : ParameterSpace ell => posteriorPointwiseAffinity hk S D t η)
      (uniformParameterMeasure a ell) :=
    posteriorPointwiseAffinity_aemeasurable (hk := hk) hS ha hf0dens hqtdens hf0joint hqtjoint
  have hbound_ae : ∀ᵐ η ∂(uniformParameterMeasure a ell),
      posteriorPointwiseAffinity hk S D t η ≤ 1 := by
    filter_upwards [ae_mem_parameterBox (ell := ell) ha] with η hη
    have hη2 : η ∈ doubledParameterBox a ell :=
      parameterBox_subset_doubledParameterBox ha.le hη
    exact posteriorPointwiseAffinity_le_one (hk := hk) (hf0dens η hη2) (hqtdens η hη2)
  have hmeas_real : AEMeasurable
      (fun η : ParameterSpace ell => (posteriorPointwiseAffinity hk S D t η).toReal)
      (uniformParameterMeasure a ell) :=
    ENNReal.measurable_toReal.comp_aemeasurable hAEM
  have hreal_bound : ∀ᵐ η ∂(uniformParameterMeasure a ell),
      ‖(posteriorPointwiseAffinity hk S D t η).toReal‖ ≤ (1 : ℝ) := by
    filter_upwards [hbound_ae] with η hη
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top hη
  have hint : Integrable
      (fun η : ParameterSpace ell => (posteriorPointwiseAffinity hk S D t η).toReal)
      (uniformParameterMeasure a ell) :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas_real.aestronglyMeasurable hreal_bound
  have hnonneg : (0 : ParameterSpace ell → ℝ) ≤ᵐ[uniformParameterMeasure a ell]
      fun η => (posteriorPointwiseAffinity hk S D t η).toReal :=
    Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  unfold posteriorAveragedAffinity
  apply lintegral_congr_ae
  filter_upwards [hbound_ae] with η hη
  exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hη)).symm



/-- A.e.-measurability of the pointwise affinity map under the full
`PosteriorDensityAssumptions` bundle.  This is the conclusion used to
interpret `posteriorAveragedAffinity` as the `E_η` expectation of
`eq:post`; only restricted joint measurability on the doubled box is used. -/
lemma posteriorPointwiseAffinity_aemeasurable_of_densityAssumptions
    {ell N k : ℕ} {hk : k ≤ N} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {D : ParameterizedLaw ell} {a t : ℝ}
    (ha : 0 < a) (hD : PosteriorDensityAssumptions D a N t) :
    AEMeasurable (fun η : ParameterSpace ell => posteriorPointwiseAffinity hk S D t η)
      (uniformParameterMeasure a ell) := by
  obtain ⟨hf0dens, hqtdens, hf0joint, hqtjoint, _hfi0, _hfit⟩ := hD
  exact posteriorPointwiseAffinity_aemeasurable (hk := hk) hS ha
    hf0dens hqtdens hf0joint hqtjoint

/-- Certification of the averaged affinity as a genuine real expectation:
`posteriorAveragedAffinity` is the `ENNReal.ofReal` of the Bochner integral
of `toReal` of the (a.e. measurable, bounded) pointwise affinity. -/
lemma posteriorAveragedAffinity_eq_ofReal_integral_toReal_of_assumptions
    {ell N k : ℕ} {hk : k ≤ N} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {D : ParameterizedLaw ell} {a t : ℝ}
    (ha : 0 < a) (hD : PosteriorDensityAssumptions D a N t) :
    posteriorAveragedAffinity hk S D a t =
      ENNReal.ofReal
        (∫ η : ParameterSpace ell,
          (posteriorPointwiseAffinity hk S D t η).toReal
            ∂(uniformParameterMeasure a ell)) := by
  obtain ⟨hf0dens, hqtdens, hf0joint, hqtjoint, _hfi0, _hfit⟩ := hD
  exact posteriorAveragedAffinity_eq_ofReal_integral_toReal (hk := hk) hS ha
    hf0dens hqtdens hf0joint hqtjoint

/-- Real-valued form of the expectation certification. -/
lemma posteriorAveragedAffinity_toReal_eq_integral
    {ell N k : ℕ} {hk : k ≤ N} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {D : ParameterizedLaw ell} {a t : ℝ}
    (ha : 0 < a) (hD : PosteriorDensityAssumptions D a N t) :
    (posteriorAveragedAffinity hk S D a t).toReal =
      ∫ η : ParameterSpace ell,
        (posteriorPointwiseAffinity hk S D t η).toReal
          ∂(uniformParameterMeasure a ell) := by
  rw [posteriorAveragedAffinity_eq_ofReal_integral_toReal_of_assumptions
    (hk := hk) hS ha hD]
  exact ENNReal.toReal_ofReal
    (integral_nonneg fun _η => ENNReal.toReal_nonneg)

end RieszChaos
