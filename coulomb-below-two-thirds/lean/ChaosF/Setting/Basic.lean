module

public import RepulsiveChaos.Setting.Law
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Part F: the setting `eq:core`, `eq:newton`, `eq:vp`, `eq:data` (gates F-S1, F-S2)

Source: `Coulomb-739.tex` L68-124 (core, Newton, VP, data) and L391-408 (the flow).  The types, the Coulomb kernel, the particle field, the self-field `E = K * rho`, the
logarithmic score, the padded window, the product laws and the marginals are those of Part A / Part D (imported, not
copied).  New here: the exponents `beta`, `eta`, the transition `zeta`, the profile `g`, the core force `K_eps`
(not Lipschitz at `0`: `g(r) ~ r^(1-sigma_*)`), and the class of data (smoothness `C^infty` as in the paper;
`ChaosData.toRepulsive` gives Part D's class `RepulsiveData`, which asks `C^4` only).

Conventions (all as in Part D): the force is `q * sum_{j != i} K_eps(X_i - X_j)` with `q = 1/N`; the only junk values are
`K_eps 0 = 0` (as in the paper) and `x^(-2)` etc. at `0`, which are never used; `N`-dependent quantities are meant for `N >= 2`
(the theorems say so).  Total variation is Mathlib's `tvDist`, the `L^1` distance: the paper's `TV` is `tvDist / 2`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

abbrev Pos := CoulombCutoff.Pos
abbrev Phase := CoulombCutoff.Phase
abbrev Config := CoulombCutoff.Config

export RepulsiveChaos (charge DistinctPositions E score paddedWindow productLaw marginal referenceDensity
  ReferenceFlow RepulsiveData)

/-! ## The parameters of `eq:core` -/

/-- `eta = 10^-6`, and `sigma_* := eta`. -/
noncomputable def eta : ℝ := 1 / 1000000

/-- `sigma_* := eta`. -/
noncomputable def sigmaStar : ℝ := eta

/-- `7/10 <= beta <= 739/1000`. -/
def BetaRange (β : ℝ) : Prop := 7 / 10 ≤ β ∧ β ≤ 739 / 1000

/-- `eps = N^(-beta)`. -/
noncomputable def coreRadius (β : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-β)

/-- `p = N^(100315 eta) = N^0.100315`. -/
noncomputable def likelihoodScale (N : ℕ) : ℝ := (N : ℝ) ^ (100315 * eta)

/-- The smooth non-increasing transition `zeta` on `[0,infty)`, values in `[0,1]`, equal to `1` on `[0,3/4]` and to `0` on
`[1,infty)`. -/
structure Cutoff (ζ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ ζ (Ici 0)
  antitone : AntitoneOn ζ (Ici 0)
  mem_Icc : ∀ r, 0 ≤ r → ζ r ∈ Icc (0 : ℝ) 1
  one_of_le : ∀ r, 0 ≤ r → r ≤ 3 / 4 → ζ r = 1
  zero_of_ge : ∀ r, 1 ≤ r → ζ r = 0

/-- `g(r) = zeta(r) r^(1-sigma_*) + (1-zeta(r)) r^(-2)` for `r > 0`. -/
noncomputable def coreProfile (ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ζ r * r ^ (1 - sigmaStar) + (1 - ζ r) * r ^ (-2 : ℝ)

/-- `K_eps(x) = eps^-2 g(|x|/eps) x/|x|` for `x != 0`, `K_eps(0) = 0`. -/
noncomputable def coreForce (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x)

/-! ## The Newton system `eq:newton` -/

/-- The force `F_i = q sum_{j != i} K_eps(X_i - X_j)` of `eq:newton`, `eps = N^-beta`, `q = 1/N`. -/
noncomputable def newtonForce (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : Config N) (i : Fin N) : Pos :=
  CoulombCutoff.particleForce (coreForce ζ (coreRadius β N)) Z i

/-- The vector field `(V_i, F_i)_i` of `eq:newton`. -/
noncomputable def newtonField (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : Config N) : Config N :=
  CoulombCutoff.particleField (coreForce ζ (coreRadius β N)) Z

/-- An everywhere collision-free entire solution of `eq:newton` from `Z`.  No existence assumption. -/
def IsEntireTrajectory {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, DistinctPositions (γ t)) ∧ ∀ t, HasDerivAt γ (newtonField ζ β (γ t)) t

/-- The set of initial data with an entire collision-free solution.  The paper (L394-408) shows it is conull and that the
solution there is unique (the force is locally Lipschitz away from coinciding positions), so the choice below is no choice. -/
def goodInitial {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) : Set (Config N) :=
  {Z | ∃ γ : ℝ → Config N, IsEntireTrajectory ζ β Z γ}

/-- The Newton flow `Z(0) ↦ Z(t)`, on the good set (unique there), the identity off it. -/
noncomputable def particleFlow {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (t : ℝ) (Z : Config N) : Config N :=
  by
    classical
    exact if h : Z ∈ goodInitial ζ β then (Classical.choose h) t else Z

/-! ## The datum `eq:vp`, `eq:data` -/

/-- `eq:vp` and `eq:data`, on a padded neighbourhood `(-pad, T+pad)` of `[0,T]`: `f` positive, smooth (`C^infty`), a probability
density, a solution of `eq:vp` with `E = K * rho` (`RepulsiveChaos.E`), `|D_z^j f| <= C exp(-c(|x|+|v|))` and
`|D_x^j E| + |D_z^j grad_v log f| <= C` for `0 <= j <= 3`. -/
structure ChaosData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad, Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))
  field_score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ + ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C

/-- Corollary `I:thermal` (L11717): the bounded score `-grad_v log f` is replaced by the bounded `A^b = -grad_v log f - gamma v`
(all the other conditions of `eq:data`, including the bound on `E`, are kept). -/
structure ThermalData (γ T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad, Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))
  field_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ ≤ C
  thermal_score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (fun w : Phase => score f t w - γ • w.2) z‖ ≤ C

/-- The class of Part F is contained in the class of Part D (`C^infty` implies `C^4`): Part D's theorems on the datum apply. -/
theorem ChaosData.toRepulsive {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (h : ChaosData T pad C c f) :
    RepulsiveData T pad C c f where
  T_pos := h.T_pos
  pad_pos := h.pad_pos
  C_pos := h.C_pos
  c_pos := h.c_pos
  smooth := h.smooth.of_le (by norm_cast)
  positive := h.positive
  probability := h.probability
  equation := h.equation
  density_derivatives := h.density_derivatives
  field_score_derivatives := h.field_score_derivatives

end ChaosF
