module

public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationAssembly

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The prediction radius used at background update `t + 1`. -/
noncomputable def m7BackgroundStepLval (row : ScalesRow) (n t : ℕ) (N : ℕ) : ℝ :=
  if t + 1 = n then signBPrime row N else signB row N

/-- The boundary value at `u = 0` of one background update: Newton's
acceleration at the mark minus the predicted acceleration at offset zero. -/
noncomputable def m7BackgroundStepBoundary (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (N : ℕ) (i j k : Fin N) (lval : ℝ) (Z : Config N) : Pos :=
  newtonAccel α N Z k -
    (1 / (N : ℝ)) • ∑ p' ∈ (predictionIndexSet i j).erase k,
      predictionQ α χ row N lval
        (position (Z k - Z p')) (velocity (Z k - Z p'))

/-- The derivative forcing of one background update: the chain-rule
contribution through the previous background variations. -/
noncomputable def m7BackgroundStepDeriv (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N) (r : ℝ)
    (Z : Config N) : Pos :=
  (1 / (N : ℝ)) • ∑ p' ∈ (predictionIndexSet i j).erase k,
    fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N
        (m7BackgroundStepLval row n t N) q.1 q.2)
      (backgroundPath α χ row flow.Φ n s N i j t k r Z -
        backgroundPath α χ row flow.Φ n s N i j t p' r Z)
      (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
        backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z)

/-- The differentiation and continuity input for the background steps:
the successor variation is the boundary value plus the integral of the
derivative forcing, and the position variation is the integral of the
velocity variation. -/
structure M7BackgroundStepIdentity (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (Z : Config N) : Prop where
  continuous_variation : ∀ (t : ℕ) (k : Fin N), k ∈ predictionIndexSet i j →
    ContinuousOn (fun r : ℝ =>
      backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z)
      (Set.Icc (0 : ℝ) (signH row N))
  velocity_eq : ∀ (t : ℕ) (k : Fin N), k ∈ predictionIndexSet i j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
        m7BackgroundStepBoundary α χ row N i j k
            (m7BackgroundStepLval row n t N) Z +
          ∫ r in (0 : ℝ)..u,
            m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z
  position_eq : ∀ (t : ℕ) (k : Fin N), k ∈ predictionIndexSet i j →
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
        ∫ r in (0 : ℝ)..u,
          velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z)

/-- Actual relative position of two background iterates. -/
noncomputable def m7BgRelPos (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N) (r : ℝ)
    (Z : Config N) : Pos :=
  position (backgroundPath α χ row flow.Φ n s N i j t k r Z -
    backgroundPath α χ row flow.Φ n s N i j t p' r Z)

/-- Actual relative velocity of two background iterates. -/
noncomputable def m7BgRelVel (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N) (r : ℝ)
    (Z : Config N) : Pos :=
  velocity (backgroundPath α χ row flow.Φ n s N i j t k r Z -
    backgroundPath α χ row flow.Φ n s N i j t p' r Z)

/-- Independent relative position of two initial marks. -/
noncomputable def m7IndRelPos {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (k p' : Fin N) (r : ℝ) (Z : Config N) : Pos :=
  position (independentRel flow.Φ s r (Z k) (Z p'))

/-- Independent relative velocity of two initial marks. -/
noncomputable def m7IndRelVel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (s : ℝ) (N : ℕ) (k p' : Fin N) (r : ℝ) (Z : Config N) : Pos :=
  velocity (independentRel flow.Φ s r (Z k) (Z p'))

/-- The perturbed-comparison predicate for one pair at the radius of the
`t + 1` update: majorant comparability, the two radii comparisons, and the
position closeness to the independent relative path. -/
def M7BackgroundPairCompare (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N)
    (Z : Config N) : Prop :=
  let lval := m7BackgroundStepLval row n t N
  let H := signH row N
  (∀ r ∈ Set.Icc (0 : ℝ) H,
      predictionM row N lval (m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
          (m7BgRelVel α T f χ row flow n s N i j t k p' r Z) ≤
        9 * predictionM row N lval (m7IndRelPos flow s N k p' r Z)
              (m7IndRelVel flow s N k p' r Z)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) H,
      predictionRadius row N lval
          (m7BgRelVel α T f χ row flow n s N i j t k p' r Z) ≤
        (5 / 4 : ℝ) * predictionRadius row N lval (m7IndRelVel flow s N k p' r Z)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) H,
      (3 / 4 : ℝ) * predictionRadius row N lval (m7IndRelVel flow s N k p' r Z) ≤
        predictionRadius row N lval
          (m7BgRelVel α T f χ row flow n s N i j t k p' r Z)) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) H,
      ‖m7BgRelPos α T f χ row flow n s N i j t k p' r Z -
          m7IndRelPos flow s N k p' r Z‖ ≤
        predictionRadius row N lval (m7IndRelVel flow s N k p' r Z) / 4)

/-- The perturbed-comparison input for all pairs at all background updates. -/
def M7BackgroundStepComparison (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) (Z : Config N) : Prop :=
  ∀ (t : ℕ) (k p' : Fin N), k ∈ predictionIndexSet i j →
    p' ∈ (predictionIndexSet i j).erase k →
      M7BackgroundPairCompare α T f χ row flow n s N i j t k p' Z

end RieszChaos.ProofsB.S11Migrate.M7
