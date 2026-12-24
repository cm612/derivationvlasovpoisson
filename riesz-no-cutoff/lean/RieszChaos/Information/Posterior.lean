module

public import RieszChaos.Proofs.PosteriorHeadline
public import RieszChaos.Proofs.CubeQuadratic
public import RieszChaos.Proofs.GoodPoints
public import RieszChaos.Proofs.GaussianPrecisionAffinity
public import RieszChaos.Information.PosteriorDefs
public import RieszChaos.Information.PosteriorMeasure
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
                      Real.exp (-c' * posteriorFullInfExponent D a N t))) :=
  Proofs.lemma_posterior_proof

end RieszChaos
