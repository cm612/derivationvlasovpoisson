module
public import ThermalChaos.Setting.Law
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
    (∀ g, MeasurableEmbedding (Subtype.val : Position g → Pos)) := by
  sorry

/-- K1: existence and uniqueness including the distributional Poisson equation.
Proven by generic periodic Green construction from Part C W2, copied with
provenance after approval; not a hypothesis of the headline. -/
theorem torusGreen_exists_unique : ∃! G, TorusGreenSpec G := by
  sorry

/-- K1: the chosen actual function satisfies the spec; evenness from uniqueness. -/
theorem torusGreen_facts :
    TorusGreenSpec torusGreen ∧ (∀ x, torusGreen (-x) = torusGreen x) := by
  sorry

/-- K1: distributional equation gives the pointwise Laplacian off the lattice. -/
theorem torusGreen_poisson_off (x : Pos) (hx : x ∉ lattice) :
    laplacian torusGreen x = 4*Real.pi := by
  sorry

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
          (∫ y, (green g (x.val-y.val))^2 ∂mu g ρ) ≤ B) := by
  sorry

noncomputable def bump (x : Pos) : ℝ :=
   if ‖x‖ < 1 then Real.exp (-(1-‖x‖^2)⁻¹) else 0

noncomputable def eta (a : ℝ) (x : Pos) : ℝ :=
  bump (a⁻¹ • x) / (a^3 * (∫ y, bump y))

noncomputable def nu (a : ℝ) (x : Pos) : ℝ :=
  ∫ y, eta a (x-y) * eta a y

noncomputable def smoothGreen (g : Geometry) (a : ℝ) (x : Pos) : ℝ :=
  ∫ y, green g (x-y) * nu a y

noncomputable def euclidH (a : ℝ) (x : Pos) : ℝ :=
  if x = 0 then 0 else invRadius x - smoothGreen (.trap 1) a x

noncomputable def intVec (k : Fin 3 → ℤ) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))

noncomputable def shortGreen (g : Geometry) (a : ℝ) (x : Pos) : ℝ :=
  match g with
  | .trap _ => euclidH a x
  | .torus => ∑' k : Fin 3 → ℤ, euclidH a (x+intVec k)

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
      (2*a ≤ ‖x‖ → euclidH a x=0)) := by
  sorry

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
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a := by
  sorry

/-- K3: positivity for the signed empirical-minus-law measure, written as the
actual finite expansion. No positive-definiteness assumption. -/
theorem smooth_positive_form (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (X : Fin N → Position g) :
    0 ≤ ∑ i, ∑ j, centered (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val))
      (X i) (X j) := by
  sorry

/-- K3: diagonal subtraction after positive form, uniform in all arrays. -/
theorem smooth_B_lower (g : Geometry) (hg : ValidGeometry g)
    (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
        ∀ X : Fin N → Position g,
          -C/a ≤ Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val-y.val)) N X := by
  sorry

end ThermalChaos
