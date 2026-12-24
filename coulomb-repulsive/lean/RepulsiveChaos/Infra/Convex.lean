module
public import RepulsiveChaos.Infra.Convex.Defs
public import RepulsiveChaos.Infra.Convex.FiniteDim
public import RepulsiveChaos.Infra.Convex.DensitySupport
public import RepulsiveChaos.Infra.Convex.ProxExpansion
public import RepulsiveChaos.Infra.Convex.ProxTaylor
public import RepulsiveChaos.Infra.Convex.SlopeVolume
public import RepulsiveChaos.Infra.Convex.Widths
public import RepulsiveChaos.Infra.Convex.DensityHessian
public import RepulsiveChaos.Infra.Convex.SmoothApprox
public import RepulsiveChaos.Infra.Convex.DeterminantIntegrability
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # X1–X5: finite-site transport and determinant pressure.
The definitions are in `Infra/Convex/Defs.lean`, the proofs in `Infra/Convex/*.lean`. A statement with `sorry` is an open
proof node, not an assumption of Part D.
-/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- X1: subgradients of finite convex Lip1 functions. -/
theorem supportSlopes_compact {d : ℕ} {φ : Space d → ℝ}
    (hφ : ConvexLip φ) (x : Space d) :
    (supportSlopes φ x).Nonempty ∧ IsCompact (supportSlopes φ x) ∧
      supportSlopes φ x ⊆ Metric.closedBall 0 1 :=
  ConvexProof.supportSlopes_compact hφ x

/-- X1: allocation of atomic masses by a finite-site convex potential.
Repeated sites are allowed (merge their weights); no optimal-transport assumption. -/
theorem atomic_support_volume {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hm : ∑ i, a i = 1) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧
      ∀ i, ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) ≤
        volume (supportSlopes φ (z i)) :=
  ConvexProof.atomic_support_volume hd hn z a ha hm

/-- X2: compact subgradient image and closed graph under local uniform convergence. -/
theorem slopeImage_compact {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    {S : Set (Space d)} (hS : IsCompact S) :
    IsCompact (slopeImage φ S) :=
  ConvexProof.slopeImage_compact hφ hS

/-- X2: approximate a density by atoms using X1 and pass to local uniform limits.
Exact lower mass bound on every closed ball, no transport theorem assumed. -/
theorem density_support_volume {d : ℕ} (hd : 1 ≤ d) (g : Space d → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g volume)
    (hgb : ∃ B : ℝ, ∀ x, g x ≤ B) (hgc : HasCompactSupport g)
    (hm : 0 < ∫ x, g x) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧ ∀ x r, 0 < r →
      volume (Metric.closedBall (0 : Space d) 1) *
        ENNReal.ofReal ((∫ y in Metric.ball x r, g y) / (∫ y, g y)) ≤
      volume (slopeImage φ (Metric.closedBall x r)) :=
  ConvexProof.density_support_volume hd g hg hg0 hgi hgb hgc hm

/-- X3: proximal map exists uniquely and is 1-Lipschitz. -/
theorem prox_exists {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∃ P : Space d → Space d, LipschitzWith 1 P ∧
      ∀ y, y - P y ∈ supportSlopes φ (P y) ∧
        ∀ x, y-x ∈ supportSlopes φ x → x = P y :=
  ConvexProof.prox_exists φ hφ

/-- X3: at almost every x all nearby subgradients admit the same first order approximation,
not merely a default fderiv at nondifferentiable points. -/
theorem subgradient_ae_expansion {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
        supportSlopes φ x = {ξ} ∧ SelfAdjointNonneg L ∧
        (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
          ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
        ∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
          |φ y-φ x-inner ℝ ξ (y-x)-(1/2:ℝ)*inner ℝ (L (y-x)) (y-x)| ≤
            ε * ‖y-x‖^2 :=
  ConvexProof.subgradient_ae_expansion φ hφ

/-- X3: local volume upper bound, including singular Hessian; expansion supplied by X3. -/
theorem slopeImage_volume_bound {d : ℕ} (φ : Space d → ℝ) (x ξ : Space d)
    (L : Space d →L[ℝ] Space d) (hL : SelfAdjointNonneg L)
    (hexp : ∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
      ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) :
    ∀ ε > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      volume (slopeImage φ (Metric.closedBall x r)) ≤
        ENNReal.ofReal (|LinearMap.det L.toLinearMap| + ε) *
          volume (Metric.closedBall (0 : Space d) r) :=
  ConvexProof.slopeImage_volume_bound φ x ξ L hL hexp

/-- X4: smooth convex approximants; a.e. Hessian limit from X3's expansion. -/
theorem smooth_hessian_approx {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) :
    ∃ φn : ℕ → Space d → ℝ, (∀ n, AdmissibleTest (φn n)) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)),
        ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
          SelfAdjointNonneg L ∧
          (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
            ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
          Tendsto (fun n => hessianMatrix (φn n) x) atTop (𝓝 (mapMatrix L)) :=
  ConvexProof.smooth_hessian_approx φ hφ

/-- X4: determinant-integrability with no assumed determinant finiteness.
PSD action bound is the intermediate input from projected stress (D8);
X1–X3 are proved independently, not assumptions here. -/
theorem determinant_integrability (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ M : Space (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      (∀ i j, Measurable (fun z => M z i j)) →
      (∀ i j, Integrable (fun z => M z i j) volume) →
      (∀ z, PSD (M z)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ φ, AdmissibleTest φ →
        (∫ z, pairTrace (M z) (hessianMatrix φ z)) ≤ B) →
      (∫⁻ z, ENNReal.ofReal ((Matrix.det (M z)) ^ (1 / (d : ℝ)))) ≤
        ENNReal.ofReal (C * B^(1+1/(d:ℝ))) :=
  ConvexProof.determinant_integrability d hd

/-- X5: superadditivity in dimension d+1. -/
theorem determinant_superadditive {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hM : PSD M) (hA : PSD A) :
    M.det^(1/(d:ℝ)) + A.det^(1/(d:ℝ)) ≤ (M+A).det^(1/(d:ℝ)) :=
  determinant_superadditive_proof hd M A hM hA

/-- X5: determinant Schur complement identity, including explicit positive m. -/
theorem cube_det_identity {d m : ℕ} (hm : 1 ≤ m) (V : Fin m → Space d)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.det
      ((∑ i, outerMatrix (spaceTimeVector 1 (V i))) +
        Matrix.of (fun (i j : Fin (d+1)) => Fin.cases (0 : ℝ) (fun a =>
          Fin.cases (0 : ℝ) (fun b => S a b) j) i)) =
    (m : ℝ) * Matrix.det
      ((m : ℝ)⁻¹ • (∑ i, ∑ j ∈ Finset.Ioi i, outerMatrix (V i-V j)) + S) :=
  cube_det_identity_proof hm V S

/-- X5: the mixed two-dimensional minors sum in three dimensions. -/
theorem mixed_plane_minors (A S : Matrix (Fin 3) (Fin 3) ℝ) (hA : PSD A) (hS : PSD S) :
    (∑ i : Fin 3, ∑ j ∈ Finset.Ioi i,
      (A i i * S j j + S i i * A j j - A i j*S j i-S i j*A j i)) =
      (∑ i, A i i) * (∑ j, S j j) - pairTrace A S :=
  mixed_plane_minors_proof A S hA hS

/-- X5: weighted cross terms controlled by stress mixture. -/
theorem transverse_tensor_bound {m : ℕ} (v n : Fin m → Space 3)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, ‖n i‖ = 1) :
    let A := ∑ i, outerMatrix (v i)
    let S := ∑ i, a i • outerMatrix (n i)
    (∑ i, Real.sqrt (a i) * ‖v i - (inner ℝ (v i) (n i)) • n i‖) ≤
      Real.sqrt 6 * Real.sqrt ((∑ i, A i i)*(∑ j, S j j)-pairTrace A S) :=
  transverse_tensor_bound_proof v n a ha hn

/-- X5: determinant times volume bounded by widths along the rows. -/
theorem determinant_widths {d : ℕ} (K : Set (Space d)) (hK : IsCompact K)
    (_hK' : K.Nonempty) (y : Fin d → Space d) :
    ENNReal.ofReal |Matrix.det (fun i j => y i j : Matrix (Fin d) (Fin d) ℝ)| *
      volume K ≤ ENNReal.ofReal (∏ i, width K (y i)) :=
  ConvexProof.determinant_widths K hK _hK' y

/-- X5: rank-one projection difference has the sine operator norm. -/
theorem rankOne_sine (v w : Space 3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∀ u : Space 3, ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖ ≤
      sineAngle v w * ‖u‖) ∧
    (∃ u : Space 3, ‖u‖ = 1 ∧
      ‖(inner ℝ v u) • v - (inner ℝ w u) • w‖ = sineAngle v w) :=
  rankOne_sine_proof v w hv hw

/-- X5: uniform translation of a physical cube grid puts a small cluster in one cube. -/
theorem grid_translation_mass (R : ℝ) (hR : 0 < R) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin m → Space 3)
    (hdiam : ∀ i j, ‖x i - x j‖ ≤ R/4) :
    volume {y : Space 3 | (∀ i, 0 ≤ y i ∧ y i < R) ∧
      ∀ i j, cubeIndex R y (x i) = cubeIndex R y (x j)} ≥
      ENNReal.ofReal (R^3/4) :=
  grid_translation_mass_proof R hR m hm x hdiam

/-- X1: coercivity modulo adding constants, hence a minimizer. -/
theorem atomicDual_minimizer {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hm : ∑ i, a i = 1) :
    ∃ b : Fin n → ℝ, ∀ b', atomicDual z a b ≤ atomicDual z a b' :=
  ConvexProof.atomicDual_minimizer hd hn z a ha hm

/-- X1: variation at a minimizer; distinct sites ensure null ties.
atomicDual_minimizer supplies b. -/
theorem winningCell_mass {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (z : Fin n → Space d) (hz : Function.Injective z) (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hm : ∑ i, a i = 1)
    (hb : ∀ b', atomicDual z a b ≤ atomicDual z a b') :
    ∀ i, volume (winningCell z b i) =
      ENNReal.ofReal (a i) * volume (Metric.closedBall (0 : Space d) 1) :=
  ConvexProof.winningCell_mass hd hn z hz a b ha hm hb

/-- X2: compact slope-image upper semicontinuity under local uniform convergence. -/
theorem slopeImage_limit {d : ℕ} (φn : ℕ → Space d → ℝ) (φ : Space d → ℝ)
    (hn : ∀ n, ConvexLip (φn n)) (hφ : ConvexLip φ)
    (hlim : ∀ R : ℝ, TendstoUniformlyOn φn φ atTop (Metric.closedBall 0 R))
    (S : Set (Space d)) (hS : IsCompact S) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ slopeImage (φn n) S,
      ∃ ζ ∈ slopeImage φ S, ‖ξ-ζ‖ ≤ ε :=
  ConvexProof.slopeImage_limit φn φ hn hφ hlim S hS

/-- X3: bad proximal images null; prox_exists supplies P. -/
theorem proximal_regular_ae {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (P : Space d → Space d) (hP : LipschitzWith 1 P)
    (hprox : ∀ y, y-P y ∈ supportSlopes φ (P y) ∧
      ∀ x, y-x ∈ supportSlopes φ x → x = P y) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ ξ : Space d,
      supportSlopes φ x = {ξ} ∧ DifferentiableAt ℝ P (x+ξ) ∧
      LinearMap.det (fderiv ℝ P (x+ξ)).toLinearMap ≠ 0 :=
  ConvexProof.proximal_regular_ae φ hφ P hP hprox

/-- X3/X4: density-support lower bound (X2/density_support_volume) plus X3
gives the required determinant of the actual a.e. Hessian. -/
theorem density_hessian_lower {d : ℕ} (hd : 1 ≤ d) (g : Space d → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgint : Integrable g volume)
    (hgb : ∃ B : ℝ, ∀ x, g x ≤ B) (hm : 0 < ∫ x, g x)
    (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (hmass : ∀ x r, 0 < r →
      volume (Metric.closedBall (0 : Space d) 1) *
        ENNReal.ofReal ((∫ y in Metric.ball x r, g y)/(∫ y, g y)) ≤
        volume (slopeImage φ (Metric.closedBall x r))) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
      SelfAdjointNonneg L ∧
      (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
        ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
      (volume (Metric.closedBall (0 : Space d) 1)).toReal * g x / (∫ y, g y) ≤
        LinearMap.det L.toLinearMap :=
  ConvexProof.density_hessian_lower hd g hg hg0 hgint hgb hm φ hφ hmass

/-- X4/X5: PSD trace arithmetic-geometric mean. -/
theorem trace_det_amgm {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin d) (Fin d) ℝ) (hM : PSD M) (hA : PSD A) :
    (d : ℝ) * (M.det * A.det) ^ (1/(d:ℝ)) ≤ pairTrace M A :=
  trace_det_amgm_proof hd M A hM hA

end RepulsiveChaos
