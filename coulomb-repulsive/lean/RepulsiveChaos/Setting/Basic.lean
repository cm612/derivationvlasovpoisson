module

public import CoulombCutoff.Setting.Densities
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! # Part D: common definitions (S1, S2, S3, F3)
The Coulomb cutoff is exactly eq:core, not Part A's Lipschitz cutoff.
All exponents below are real. Theorems that use the scales require positive N.
-/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set
open scoped ENNReal

abbrev Pos := CoulombCutoff.Pos
abbrev Phase := CoulombCutoff.Phase
abbrev Config := CoulombCutoff.Config

noncomputable def charge (N : ℕ) : ℝ := (N : ℝ)⁻¹
noncomputable def coreRadius (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-2 / 3 + δ)
noncomputable def logScale (N : ℕ) : ℝ := Real.log (2 * (N : ℝ))
noncomputable def likelihoodScale (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 6 - δ / 8)
noncomputable def spacingD (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 3 : ℝ)
noncomputable def radiusR (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 6 - δ / 4)
noncomputable def avgTau (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 6 + δ / 6)
noncomputable def scatterS (δ : ℝ) (N : ℕ) : ℝ := Real.sqrt (charge N / coreRadius δ N)
noncomputable def coreM (δ : ℝ) (N : ℕ) : ℝ := charge N / coreRadius δ N ^ 2
noncomputable def blockH (N : ℕ) : ℝ := Real.sqrt (spacingD N)
noncomputable def bumpW (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 12 - δ / 100)
noncomputable def localLambda (δ : ℝ) (N : ℕ) : ℝ := scatterS δ N ^ 2 / bumpW δ N ^ 2
noncomputable def localTime (δ : ℝ) (N : ℕ) : ℝ := blockH N * bumpW δ N / coreRadius δ N

noncomputable def coreForce (ε σ : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0
  else if ε ≤ ‖x‖ then CoulombCutoff.coulombKernel 1 x
  else (ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ)) • x

/-- Linear continuation below eta, agreeing with coreForce for |x| ≥ eta. -/
noncomputable def continuedForce (ε σ η : ℝ) (x : Pos) : Pos :=
  if ‖x‖ < η then (ε ^ (-3 : ℝ) * (η / ε) ^ (-σ)) • x
  else coreForce ε σ x

noncomputable def force (δ σ : ℝ) {N : ℕ} (Z : Config N) (i : Fin N) : Pos :=
  CoulombCutoff.particleForce (coreForce (coreRadius δ N) σ) Z i

noncomputable def field (δ σ : ℝ) {N : ℕ} (Z : Config N) : Config N :=
  CoulombCutoff.particleField (coreForce (coreRadius δ N) σ) Z

def DistinctPositions {N : ℕ} (Z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → (Z i).1 ≠ (Z j).1

/-- The actual uncut reference self-field (repulsive sign). -/
noncomputable def E (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  CoulombCutoff.selfField 1 f t x

noncomputable def score (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  -gradient (fun v : Pos => Real.log (f t (z.1,v))) z.2

def paddedWindow (T pad : ℝ) : Set ℝ := Ioo (-pad) (T + pad)

/-- The assumptions of eq:data, only on a padded neighbourhood of [0,T].
The ODE, integrability of fields, and transport of f are established separately.
The signs of the log gradient do not affect its derivative bounds. -/
structure RepulsiveData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth : ContDiffOn ℝ ⊤ (fun p : ℝ × Phase => f p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad,
    Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t,z)
      (1,(z.2,E f t z.1)) = 0
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ z (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))
  field_score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ z (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ + ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C

/-- Reference characteristic predicate, to be constructed by the padded-field ODE.
Only times inside the given neighbourhood are constrained. -/
structure ReferenceFlow (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : Prop where
  self : ∀ t ∈ paddedWindow T pad, ∀ z, φ t t z = z
  deriv : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad, ∀ z,
    HasDerivAt (fun u => φ u t z) ((φ s t z).2,E f s (φ s t z).1) s
  comp : ∀ r ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
    ∀ t ∈ paddedWindow T pad, ∀ z, φ r s (φ s t z) = φ r t z
  joint_continuous : ContinuousOn (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
    (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase)))

end RepulsiveChaos
