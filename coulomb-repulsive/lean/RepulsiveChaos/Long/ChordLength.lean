module
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.AffineGreenProof

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

noncomputable def dirichletGreen (x y : ℝ) : ℝ :=
  (1+min x y)*(1-max x y)/2

/-- G5a: interpolation on subinterval of [-1,1] with weighted acceleration.
The triangle bound is the elementary Dirichlet kernel comparison. -/
theorem affine_green_error (X : ℝ → Pos) (hX : ContDiff ℝ 2 X)
    (b d δ : ℝ) (hb : -1 ≤ b) (hbd : b < d) (hd : d ≤ 1) (hδ : 0 ≤ δ)
    (hint : (∫ y in Icc b d, (1-|y|)*‖deriv (deriv X) y‖) ≤ δ) :
    ∀ t ∈ Icc b d,
      ‖X t-chord ((t-b)/(d-b)) (X d) (X b)‖ ≤ δ := by
  intro t ht
  exact affine_green_bound X hX b d δ hb hbd hd hint t ht

/-- G5b: inverse second derivative with positive potential of small weighted
mass. Neumann series uses the explicit Green kernel, not an assumed solution. -/
theorem green_neumann (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1:ℝ) 1))
    (hpos : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ f y)
    (hsmall : (∫ y in Icc (-1:ℝ) 1, (1-|y|)*f y) ≤ 1/2) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ g (-1)=1 ∧ g 1=1 ∧
      (∀ y ∈ Icc (-1:ℝ) 1, 1 ≤ g y ∧ g y ≤ 2 ∧
        g y=1+(∫ z in Icc (-1:ℝ) 1, dirichletGreen y z*f z*g z)) ∧
      ∀ y ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) y=f y*g y := by
  sorry

noncomputable def nearRanks {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i l : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card

/-- G5c: exact radial lower bound from all-label forces and rank of closer
selected neighbors (the anchor's own force is included). The derivative exists
on the interior because the full dynamics has continuous force. -/
theorem radial_repulsion_lower (sigma : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma=sigma → StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ H s τ, speedScale p H → s ∈ Icc 0 p.T → τ ∈ Ioo 0 (H*s) →
    ∀ i l, i ≠ l → scaledR a H τ i l ≤ 1/4 →
      deriv (deriv (fun u => scaledR a H u i l)) τ ≥
        c*ell p H*(nearRanks a H τ i l:ℝ)*(scaledR a H τ i l)^(1-p.sigma) -
        C*ell p H*prefixFullM p a full H s τ i*scaledR a H τ i l := by
  sorry

/-- G5d: convex shell traversal. High-curvature set is arbitrary measurable;
monotone derivative gives the bound for both large and small derivative parts. -/
theorem convex_shell_time (sigma c : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ℝ → ℝ) (b d R a : ℝ),
      b < d → 0 < R → 0 < a → ContDiff ℝ 2 u → ConvexOn ℝ (Icc b d) u →
      ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo b d →
      (∀ z ∈ S, R/2 < u z ∧ u z ≤ R ∧ c*a*R^(1-sigma) ≤ deriv (deriv u) z) →
      volume S ≤ ENNReal.ofReal (C*R^(sigma/2)/Real.sqrt a) := by
  sorry

/-- G5e: exact change of variable removing the negative zeroth-order term.
The derivative of z is g^(-2) and u(z(y))=r(y)/g(y). Actual C² functions
on the open intervals; no differentiation defaults. -/
theorem radial_groundstate_transform (g r z u f : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r) (hz : ContDiff ℝ 2 z)
    (hu : ContDiff ℝ 2 u)
    (hpos : ∀ t ∈ Ioo (-1:ℝ) 1, 0 < g t)
    (hode : ∀ t ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) t=f t*g t)
    (hz' : ∀ t ∈ Ioo (-1:ℝ) 1, deriv z t=(g t)^(-2:ℝ))
    (hu' : ∀ t ∈ Ioo (-1:ℝ) 1, u (z t)=r t/g t) :
    ∀ t ∈ Ioo (-1:ℝ) 1,
      deriv (deriv u) (z t)=(g t)^3*(deriv (deriv r) t+f t*r t) := by
  sorry

end RepulsiveChaos
