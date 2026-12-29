module

public import RieszChaos.ProofsB.VarSup.MixtureJets
public import RieszChaos.ProofsB.VarSup.LocalWindow
public import RieszChaos.ProofsB.VarSup.LocalPropagator
public import RieszChaos.ProofsB.VarSup.ScoreLine
public import RieszChaos.ProofsB.VarSup.ScoreGram

/-! # Short-time nonlinear profiles for a resampled parameter block -/

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- The constants controlling the encounter and the operator are common to
all scales. Higher derivative estimates here may depend on the profile. -/
structure VarSupPhysical (α κ L H E S c F : ℝ) (d : VarSupDirections)
    (f : ℝ → Phase → ℝ) : Prop where
  ctrl : VarSupLocal α κ L H E S f
  classical : IsClassicalVlasovOnInterval α κ f
  mass : ∀ t ∈ profileTimeInterval κ, (∫ z, f t z) = 1
  smooth : ∀ t ∈ profileTimeInterval κ, ContDiff ℝ 2 (f t)
  weighted : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval κ, ∀ z,
    ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ))
  frame : ∃ Φ, IsVlasovFrame α κ f Φ
  low : ∀ t ∈ profileTimeInterval κ, ∀ z, ‖z‖ ≤ 27 → c ≤ f t z
  high : ∀ z, f 0 z ≤ F
  osc : ∀ t ∈ profileTimeInterval κ, ∀ z : Phase,
    ‖d.L⁻¹ • velocityScore f t z - Real.cos (d.L * z.2 0) • d.e‖ ≤ d.θ / 4

/-- The wider box allows ordinary parameter derivatives even at the boundary
of the doubled posterior box. The initial score is the centred mesh bump. -/
structure VarSupActiveFamily (α κ L H E S c F D : ℝ) (d : VarSupDirections)
    (m : ℕ) (a : ℝ) (g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ) : Prop where
  phys : ∀ η ∈ doubledParameterBox (2*a) _, VarSupPhysical α κ L H E S c F d (g η)
  vel : ∀ t ∈ profileTimeInterval κ, ∀ z, ContinuousOn
    (fun η => velocityScore (g η) t z) (doubledParameterBox (2*a) _)
  jets : ∀ t ∈ profileTimeInterval κ, VarSupLogJets (fun η => g η t) (2*a) (D*(m:ℝ)^9)
  initial : ∀ η ∈ doubledParameterBox a _, ∀ i z,
    fisherScore (fun ξ => g ξ 0) a η z i = varSupBumpAt m (varSupSite m i) z -
      ∫ w, varSupBumpAt m (varSupSite m i) w * g η 0 w

variable {α κ L H E S c F : ℝ} {d : VarSupDirections} {f : ℝ → Phase → ℝ}

theorem VarSupPhysical.density (h : VarSupPhysical α κ L H E S c F d f)
    (t : ℝ) (ht : t ∈ profileTimeInterval κ) : IsPositiveProbabilityDensity (f t) :=
  ⟨h.ctrl.pos t ht,h.classical.integrable t ht,h.mass t ht⟩

theorem VarSupPhysical.propagator (h : VarSupPhysical α κ L H E S c F d f)
    (hα : 2 < α ∧ α < 3) : Nonempty (LinearisedPropagatorData α κ f) := by
  obtain ⟨Φ,hΦ⟩ := h.frame
  obtain ⟨C,hC,hD⟩ := h.weighted
  obtain ⟨D,_⟩ := varSup_local_propagator h.ctrl hα hΦ h.smooth hC hD
  exact ⟨D⟩

/-- Joint measurability follows from separate continuity, with no measurable
choice of a propagator over the parameter box. -/
theorem varSup_joint_of_jets {ell : ℕ} {g : ParameterSpace ell → Phase → ℝ}
    {a D : ℝ} (hj : VarSupLogJets g a D)
    (hp : ∀ η ∈ doubledParameterBox a ell, ∀ z, 0 < g η z)
    (hm : ∀ η ∈ doubledParameterBox a ell, Measurable (g η)) :
    JointMeasurableOnDoubledBox g a := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun η : doubledParameterBox a ell => g η)
  · intro z
    have hc := (continuousOn_iff_continuous_domRestrict.mp (hj z).1.continuousOn).rexp
    exact hc.congr (fun η => Real.exp_log (hp η η.property z))
  · exact fun η => hm η η.property

end RieszChaos.ProofsB
