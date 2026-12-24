module
public import ThermalChaos.Infra.Smooth.LowerAssembly
public import ThermalChaos.Infra.Torus.SplitIdentity
public import ThermalChaos.Infra.Torus.MollifierAssembly
public import ThermalChaos.Infra.Torus.BoundsAssembly
public import ThermalChaos.Setting.GeometryProofs
public import ThermalChaos.Infra.Torus.Green
public import ThermalChaos.Infra.GreenDefs
public import ThermalChaos.Setting.Law
public import ThermalChaos.Setting.Equilibrium
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- K1: canonical wrapping is genuine and measurable. Distance is the
minimum over integer translates; phase laws remain on canonical representatives. -/
theorem geometry_facts :
    MeasurableSet cell ∧ (volume : Measure Pos) cell = 1 ∧
    (∀ x, wrapVec x ∈ cell ∧ x-wrapVec x ∈ lattice) ∧
    (∀ x ∈ cell, wrapVec x=x) ∧
    (∀ x k : Pos, k ∈ lattice → wrapVec (x+k)=wrapVec x) ∧
    (∀ g, Measurable (wrap g) ∧ Measurable (project g) ∧
      ∀ z : Phase g, project g (lift g z)=z) ∧
    (∀ x y, distance .torus x y =
      sInf {r | ∃ k ∈ lattice, r=‖x-y+k‖}) ∧
    (∀ g x y, 0 ≤ distance g x y ∧ distance g x y ≤ ‖x-y‖ ∧
      (distance g x y = 0 ↔ x-y ∈ singularSet g)) ∧
    (∀ g, Continuous (fun p : Pos × Pos => distance g p.1 p.2)) ∧
    (∀ g x y z, distance g x z ≤ distance g x y + distance g y z) ∧
    (∀ g x y, distance g x y = distance g y x) ∧
    (∀ g x y, distance g (wrap g x).val (wrap g y).val = distance g x y) ∧
    (∀ g, MeasurableEmbedding (Subtype.val : Position g → Pos)) :=
  GreenProofs.geometry_facts_proof

/-- K1: existence and uniqueness including the distributional Poisson equation.
Proven by generic periodic Green construction from Part C W2, copied with
provenance after approval; not a hypothesis of the headline. -/
theorem torusGreen_exists_unique : ∃! G, TorusGreenSpec G :=
  GreenProofs.gb_torusGreen_exists_unique

/-- K1: the chosen actual function satisfies the spec; evenness from uniqueness. -/
theorem torusGreen_facts :
    TorusGreenSpec torusGreen ∧ (∀ x, torusGreen (-x) = torusGreen x) :=
  GreenProofs.gb_torusGreen_facts

/-- K1: distributional equation gives the pointwise Laplacian off the lattice. -/
theorem torusGreen_poisson_off (x : Pos) (hx : x ∉ lattice) :
    laplacian torusGreen x = 4*Real.pi :=
  GreenProofs.gb_torusGreen_poisson_off x hx

/-- K1: uniform near/far kernel bounds for both geometries, with periodic distance. -/
theorem green_bounds (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧
      Measurable (green g) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (green g) (singularSet g)ᶜ ∧
      (∀ x, green g (-x) = green g x) ∧
      (∀ x ∉ singularSet g,
        -C ≤ green g x ∧ |green g x| ≤ C*(1+(distance g x 0)⁻¹) ∧
        ‖gradient (green g) x‖ ≤ C*(1+(distance g x 0)^(-2 : ℝ)) ∧
        ‖fderiv ℝ (gradient (green g)) x‖ ≤ C*(1+(distance g x 0)^(-3 : ℝ))) ∧
      (∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧ ∀ ρ, probabilityDensity g M ρ →
        ∀ x : Position g, Integrable (fun y => green g (x.val-y.val)) (mu g ρ) ∧
          Integrable (fun y => (green g (x.val-y.val))^2) (mu g ρ) ∧
          (∫ y, |green g (x.val-y.val)| ∂mu g ρ) ≤ B ∧
          (∫ y, (green g (x.val-y.val))^2 ∂mu g ρ) ≤ B) :=
  GreenProofs.green_bounds_proof g hg

/-- K2: radial probability bump and Newton's spherical-mean calculation. -/
theorem mollifier_facts (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (eta a) ∧ ContDiff ℝ (⊤ : ℕ∞) (nu a) ∧
    (∀ x, 0 ≤ eta a x ∧ 0 ≤ nu a x) ∧
    (∀ x y, ‖x‖=‖y‖ → eta a x=eta a y ∧ nu a x=nu a y) ∧
    (∀ x, a ≤ ‖x‖ → eta a x=0) ∧
    (∀ x, 2*a ≤ ‖x‖ → nu a x=0) ∧
    Integrable (eta a) volume ∧ Integrable (nu a) volume ∧
    (∫ x, eta a x)=1 ∧ (∫ x, nu a x)=1 ∧
    (∀ x, 0 ≤ euclidH a x ∧ euclidH a x ≤ invRadius x ∧
      (2*a ≤ ‖x‖ → euclidH a x=0)) :=
  GreenProofs.mollifier_facts_proof a ha

/-- K2: actual split, up to a constant, on nonsingular arguments; all product-law
rows below are finite despite the physical point singularity. -/
theorem green_split (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      (∀ x, smoothGreen g a (-x) = smoothGreen g a x ∧
        shortGreen g a (-x) = shortGreen g a x) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a :=
  GreenProofs.green_split_proof g hg Cρ hC

/-- K3: positivity for the signed empirical-minus-law measure, written as the
actual finite expansion. No positive-definiteness assumption. -/
theorem smooth_positive_form (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (X : Fin N → Position g) :
    0 ≤ ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val))
      (X i) (X j) :=
  GreenProofs.smooth_positive_form_full g hg Cρ hC ρ hρ a ha ha' N X

/-- K3: diagonal subtraction after positive form, uniform in all arrays. -/
theorem smooth_B_lower (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
        ∀ X : Fin N → Position g,
          -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X :=
  GreenProofs.smooth_B_lower_proof g hg Cρ hC

end ThermalChaos
