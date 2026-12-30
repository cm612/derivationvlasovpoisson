module
public import RieszChaos.Information.FixedDefs
public import RieszChaos.Information.PosteriorDefs

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped BigOperators

/-- The unnormalised datum of eq:perturb, with the other blocks frozen.
Here B is the sum of those blocks; h is the family of bumps at the
one scale whose coordinates vary in the doubled parameter box. -/
noncomputable def w1PerturbWeight {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) (z : Phase) : ℝ :=
  Real.exp (-japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+
    ∑ i,η i*h i z)

noncomputable def w1PerturbDatum {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (η : ParameterSpace ell) (z : Phase) : ℝ :=
  w1PerturbWeight L B h η z / ∫ w,w1PerturbWeight L B h η w

/-- Uniform hypotheses on the frozen background and the active bumps.
The sum over i of the derivative norms has the same bound as
one bump, since their supports are disjoint. The amplitude bound
is the finite-regularity choice, and includes the smaller smooth choice.
The Bᵣ bound is independent of m, ell and the frozen parameters. -/
structure W1PerturbInput (M m ell : ℕ) (a : ℝ) (C : ℕ→ℝ)
    (B : Phase→ℝ) (h : Fin ell→Phase→ℝ) : Prop where
  M_ge : 6≤M
  m_ge : 2≤m
  a_pos : 0<a
  a_small : a≤(m:ℝ)^(-(M+25:ℝ))
  const_nonneg : ∀ r,0≤C r
  background_reg : ContDiff ℝ ((M+10:ℕ):ℕ∞) B
  bump_reg : ∀ i,ContDiff ℝ ((M+10:ℕ):ℕ∞) (h i)
  background_bound : ∀ r≤M+10,∀ z,‖iteratedFDeriv ℝ r B z‖≤C r
  bumps_bound : ∀ r≤M+10,∀ z,∑ i,‖iteratedFDeriv ℝ r (h i) z‖≤C r*(m:ℝ)^(3+r)

/-- The quantitative existence conclusion preceding (eq:param-der).
The constants are chosen before the active block and frozen values.
The time scale τ/L is the same for all parameters and frequencies.
The scores use the first velocity coordinate as in the manuscript. -/
def W1PerturbExistence (M : ℕ) (C : ℕ→ℝ) : Prop :=
  ∃ τ K : ℝ,0<τ ∧ 0<K ∧
    ∀ L : ℝ,1≤L→∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
    W1PerturbInput M m ell a C B h→
    ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ)
      (S : (N : ℕ)→ℝ→Config N→Config N),
      (∀ η∈doubledParameterBox a ell,IsFiniteFixedDatum M (τ/L)
        (w1PerturbDatum L B h η,f η,S)) ∧
      (∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval (τ/L),
        (∀ x : Pos,|spatialDensity (f η) t x|≤K ∧
          ‖rieszField 2 (f η) t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 (f η) t) x‖≤K*L) ∧
        (∀ z : Phase,‖velocityScore (f η) t z-
          (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) 1‖≤K*(1+τ*L)))

/-- The exact parameter-dependent family used by the posterior
argument. In particular the qt field is the actual fixedQ, not
a new density or a surrogate product law. -/
noncomputable def w1PerturbLaw {ell : ℕ} (L : ℝ) (B : Phase→ℝ)
    (h : Fin ell→Phase→ℝ) (f : ParameterSpace ell→ℝ→Phase→ℝ)
    (choice : FixedQChoice) : ParameterizedLaw ell :=
  ⟨w1PerturbDatum L B h,fun N t η=>fixedQ choice (f η) N t⟩

/-- Uniform mixed regularity and parameter derivative interface
for W2. In addition to the existence conclusion, eq:param-der
is literally the existing PosteriorDerivativeBounds for both
choices, all times and all populations. K_L is independent of
m, ell, N, and every frozen block. -/
def W1PerturbParameterRegularity (M : ℕ) (C : ℕ→ℝ) : Prop :=
  ∃ τ K : ℝ,0<τ ∧ 0<K ∧
    ∀ L : ℝ,1≤L→∃ K_L : ℝ,0<K_L ∧
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
    W1PerturbInput M m ell a C B h→
    ∃ (f : ParameterSpace ell→ℝ→Phase→ℝ)
      (S : (N : ℕ)→ℝ→Config N→Config N),
      (∀ η∈doubledParameterBox a ell,IsFiniteFixedDatum M (τ/L)
        (w1PerturbDatum L B h η,f η,S)) ∧
      (∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval (τ/L),
        (∀ x : Pos,|spatialDensity (f η) t x|≤K ∧
          ‖rieszField 2 (f η) t x‖≤K ∧
          ‖fderiv ℝ (rieszField 2 (f η) t) x‖≤K*L) ∧
        (∀ z : Phase,‖velocityScore (f η) t z-
          (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) 1‖≤K*(1+τ*L))) ∧
      ∀ (choice : FixedQChoice) (N : ℕ) (t : ℝ),1≤N→t∈fixedTimeInterval (τ/L)→
        PosteriorDerivativeBounds (w1PerturbLaw L B h f choice) a N t m K_L

end RieszChaos.ProofsB
