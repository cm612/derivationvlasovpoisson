module

public import CoulombCutoff.Infra.Flow.Shears
public import CoulombCutoff.Infra.Flow.Variation

/-!
# Lie--Trotter splitting for the Vlasov field

Infrastructure I2, node A.I2.2 (PLAN §3; time-dependent version, needed by A.I4.3). Approximates
the two-parameter flow of `(x, v) ↦ (v, G(t, x))` by compositions of the volume-preserving
shears of A.I2.1: one step from `t` to `t + h` is "stream for time `h`, then kick for time `h`
with the field frozen at time `t`". The splitting error is `o(h)` per step uniformly on compacts
(`G` continuous in `t`, Lipschitz in `x`), hence `o(1)` for `n` steps.
Also the inverse iterates (steps in reverse order with `-h`), converging to the backward flow, so
that Liouville (A.I2.3) can pass to the limit for the map and its inverse.

Main declarations: `trotterStep`, `trotterStepInv`, `trotterIter`, `trotterIterInv`,
`trotterIterInv_trotterIter`, `trotterIter_trotterIterInv`, `trotter_tendstoUniformlyOn`,
`trotterInv_tendstoUniformlyOn`.
-/

@[expose] public section

namespace CoulombCutoff

/-- One splitting step from time `t` with step `h`: stream, then kick (field frozen at `t`). -/
def trotterStep (G : ℝ → Pos → Pos) (t h : ℝ) : Phase → Phase := vShear h (G t) ∘ xShear h

/-- The inverse of `trotterStep`: undo the kick, then undo the streaming. -/
def trotterStepInv (G : ℝ → Pos → Pos) (t h : ℝ) : Phase → Phase :=
  xShear (-h) ∘ vShear (-h) (G t)

/-- `n` splitting steps of size `h` starting at time `t₀` (A.I2.2). -/
def trotterIter (G : ℝ → Pos → Pos) (t₀ h : ℝ) : ℕ → Phase → Phase
  | 0 => id
  | k + 1 => trotterStep G (t₀ + k * h) h ∘ trotterIter G t₀ h k

/-- The inverse of `trotterIter G t₀ h n` (steps in reverse order). -/
def trotterIterInv (G : ℝ → Pos → Pos) (t₀ h : ℝ) : ℕ → Phase → Phase
  | 0 => id
  | k + 1 => trotterIterInv G t₀ h k ∘ trotterStepInv G (t₀ + k * h) h

/-- A.I2.2: `trotterIterInv` is a left inverse of `trotterIter`. -/
theorem trotterIterInv_trotterIter (G : ℝ → Pos → Pos) (t₀ h : ℝ) (n : ℕ) (z : Phase) :
    trotterIterInv G t₀ h n (trotterIter G t₀ h n z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    have : trotterStepInv G (t₀ + k * h) h (trotterStep G (t₀ + k * h) h (trotterIter G t₀ h k z))
        = trotterIter G t₀ h k z := by
      simp [trotterStep, trotterStepInv, xShear, vShear]
    simp only [trotterIter, trotterIterInv, Function.comp_apply]
    rw [this]
    exact ih z

/-- A.I2.2: `trotterIterInv` is a right inverse of `trotterIter`. -/
theorem trotterIter_trotterIterInv (G : ℝ → Pos → Pos) (t₀ h : ℝ) (n : ℕ) (z : Phase) :
    trotterIter G t₀ h n (trotterIterInv G t₀ h n z) = z := by
  induction n generalizing z with
  | zero => rfl
  | succ k ih =>
    have : trotterStep G (t₀ + k * h) h (trotterStepInv G (t₀ + k * h) h z) = z := by
      have hx : z.1 + (-(h • z.2) + h • h • G (t₀ + ↑k * h) z.1) +
          (h • z.2 + -(h • h • G (t₀ + ↑k * h) z.1)) = z.1 := by abel
      simp [trotterStep, trotterStepInv, xShear, vShear, hx]
    simp only [trotterIter, trotterIterInv, Function.comp_apply]
    rw [ih]
    exact this

/-- A.I2.2 (I2, Lie--Trotter): `n+1` steps of size `T/(n+1)` converge, uniformly on bounded sets,
to the flow from `t₀` to `t₀ + T`. -/
theorem trotter_tendstoUniformlyOn {K : NNReal} {G : ℝ → Pos → Pos}
    (hcont : Continuous (fun p : ℝ × Pos => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ) (t₀ T R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : Phase) => trotterIter G t₀ (T / (n + 1)) (n + 1) z)
      (φ (t₀ + T) t₀) Filter.atTop (Metric.closedBall 0 R) := by
  sorry

/-- A.I2.2: the inverse iterates converge, uniformly on bounded sets, to the backward flow
`φ_{t₀, t₀+T}` (so that A.I2.3 applies to the maps and their inverses). -/
theorem trotterInv_tendstoUniformlyOn {K : NNReal} {G : ℝ → Pos → Pos}
    (hcont : Continuous (fun p : ℝ × Pos => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ) (t₀ T R : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (z : Phase) => trotterIterInv G t₀ (T / (n + 1)) (n + 1) z)
      (φ t₀ (t₀ + T)) Filter.atTop (Metric.closedBall 0 R) := by
  sorry

end CoulombCutoff
