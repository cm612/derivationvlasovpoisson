module

public import RieszChaos.ProofsB.SoftUniform.T1aTaylor
public import RieszChaos.Soft.Setup
public import RieszChaos.Setting.Linearised

/-! # The dynamics input of `theorem_soft`: the uniform data (prefix `sdy_`)

`SdyData C d T χ g Φ` collects what the regularised problem at scale `d` uses of a profile `g` with characteristics `Φ` on
`[0,T]`, with ONE constant `C`.  Every estimate below has the form
`∃ C', ∀ d T χ g Φ, SdyData C d T χ g Φ → ...`, so the uniformity in `N` and in the profile is automatic.
Design: `harness/PLAN-SOFT-DYN.md`. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The envelope `(max |x| d)^{-a}`. -/
noncomputable def sdyE (a d : ℝ) (x : Pos) : ℝ := (max ‖x‖ d) ^ (-a)

/-- The relative position at time `s` of the marks `z, z'` given at time `0`. -/
noncomputable def sdyX (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : Pos :=
  position (Φ s 0 z) - position (Φ s 0 z')

/-- The pulled back linearised kernel `T_s(z,z')` in the marks at time `0`. -/
noncomputable def sdyW (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z z' : Phase) : ℝ :=
  regularisedPulledBackKernel 2 χ d g Φ s z z'

/-- The symmetrised kernel `b_s(z,z') = T_s(z,z') + T_s(z',z)`. -/
noncomputable def sdyB (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z z' : Phase) : ℝ :=
  sdyW χ d g Φ s z z' + sdyW χ d g Φ s z' z

/-- All bounds of a regularised profile at scale `d` on `[0,T]`, with one constant. -/
structure SdyData (C d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  C_one : 1 ≤ C
  d_pos : 0 < d
  d_le : d ≤ 1
  T_pos : 0 < T
  T_small : 4 * C * T ≤ 1
  cutoff : SmoothCutoff χ
  ker : ∀ x : Pos, ‖regularisedKernel 2 χ d x‖ ≤ C * sdyE 2 d x
  ker_deriv : ∀ x : Pos, ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ C * sdyE 3 d x
  frame : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ d) T g Φ
  classical : IsClassicalVlasovWithKernelOnInterval (regularisedKernel 2 χ d) T g
  regularity : SoftRegularity T g
  pos : ∀ t ∈ softTimeInterval T, ∀ z : Phase, 0 < g t z
  prob : ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (vlasovMeasure g t)
  decay : ∀ j : ℕ, j ≤ 2 → ∀ t ∈ softTimeInterval T, ∀ z : Phase,
    japaneseBracket z ^ 14 * ‖iteratedFDeriv ℝ j (g t) z‖ ≤ C
  field : ∀ t ∈ softTimeInterval T, ∀ x : Pos, ‖regularisedRieszField 2 χ d g t x‖ ≤ C
  field_lip : ∀ t ∈ softTimeInterval T, ∀ x y : Pos,
    ‖regularisedRieszField 2 χ d g t x - regularisedRieszField 2 χ d g t y‖ ≤ C * ‖x - y‖
  score : ∀ t ∈ softTimeInterval T, ∀ z : Phase, ‖velocityScore g t z‖ ≤ C
  score_lip : ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
    ‖velocityScore g t z - velocityScore g t z'‖ ≤ C * dist z z'
  flow_lip : ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
    dist (Φ t s z) (Φ t s z') ≤ C * dist z z'
  /-- first order expansion of the relative position -/
  taylor : ∀ t ∈ softTimeInterval T, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
    ‖(position (Φ t s z) - position (Φ t s z')) - (position z - position z')
        - (t - s) • (velocity z - velocity z')‖ ≤ C * |t - s| ^ 2 * dist z z'

/-- Reversal of the velocity. -/
def sdyFlip (z : Phase) : Phase := (z.1, -z.2)

/-- The profile run backwards from the time `t₀`, with reversed velocities. -/
def sdyRevG (t₀ : ℝ) (g : ℝ → Phase → ℝ) : ℝ → Phase → ℝ := fun s z => g (t₀ - s) (sdyFlip z)

/-- The characteristics of `sdyRevG t₀ g`. -/
def sdyRevΦ (t₀ : ℝ) (Φ : ℝ → ℝ → Phase → Phase) : ℝ → ℝ → Phase → Phase :=
  fun t s z => sdyFlip (Φ (t₀ - t) (t₀ - s) (sdyFlip z))

end RieszChaos.ProofsB
