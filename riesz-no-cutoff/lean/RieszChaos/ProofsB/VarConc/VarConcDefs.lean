module

public import RieszChaos.Main.TheoremOverlap
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.TV
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Definitions for the concentration criterion (TeX 2234-2272)

Copies of the three definitions of `VarConcSkel.lean`, and the overlap hypothesis
`ConcOverlap` whose body is the conclusion of `theorem_overlap`. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace RieszChaos

/-- The empirical mean of a test function. -/
noncomputable def concMean {N : ℕ} (φ : Phase →ᵇ ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, φ (Z i)

/-- `w_λ(s,t)` of TeX 2240-2244: the infimum of the radii of the intervals which contain
the empirical mean with probability at least `1 - lam` under `(S_{t-s})_# G_s`. -/
noncomputable def concWidth {N : ℕ} (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ)
    (φ : Phase →ᵇ ℝ) (lam s t : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ,
    1 - lam ≤ (particleLaw S (f s) (t - s)).real {Z | |concMean φ Z - c| ≤ r}}

/-- The sufficient condition of TeX 2244-2249. -/
def ConcCondition (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ lam ∈ Ioo (0 : ℝ) (1 / 4), ∃ γ : ℝ, coulombOmega < γ ∧
    Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ γ) *
      ⨆ t ∈ Icc (0 : ℝ) T, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (concWidth (S N) f φ lam s t))
      atTop (𝓝 0)

/-- The text of the conclusion of `theorem_overlap` (TeX 225-233), used as an explicit
hypothesis in the helper files. -/
def ConcOverlap (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (S : ℝ → Config N → Config N),
      IsRieszParticleFlow 2 S →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N)
          ≤ C * (N : ℝ) ^ ε * overlapError N (t - s)

end RieszChaos
