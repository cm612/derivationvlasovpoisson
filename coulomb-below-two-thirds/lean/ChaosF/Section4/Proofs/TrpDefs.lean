module
public import ChaosF.Section4.StepDefs
public import ChaosF.Section4.Proofs.PriceExteriorUniformFinal
public import ChaosF.Gen.EnvVel

/-! # `triple_sum_test`: definitions (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

/-- The assumptions of `triple_sum_test` on the kernel. -/
structure TrpKernel (ε CK : ℝ) (K : Pos → Pos) : Prop where
  radial : ∃ g : ℝ → ℝ, ∀ x, K x = g ‖x‖ • x
  smooth : ContDiffOn ℝ 2 K {x | x ≠ 0}
  support : ∀ x, 2 < ‖x‖ → K x = 0
  deriv : ∀ x, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ CK * (if ‖x‖ ≤ ε then ε ^ (-3 : ℝ) * (ε / ‖x‖) ^ (1 + sigmaStar) else ‖x‖ ^ (-3 : ℝ))

/-- `r_* = ε N^{-10350 η}`. -/
noncomputable def trpRs (E : Env) (N : ℕ) : ℝ := E.ε N * powScale (-10350) N

/-- `g H` on the two characteristics, as a linear form in the displacement; the time is clamped to the step. -/
noncomputable def trpM {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool) (g : Phase → Phase → ℝ)
    (t : ℝ) (z z' : Phase) : Pos →L[ℝ] ℝ :=
  let τ := ro_cl (I.from' back) (I.to' back) t
  let x := I.path E back τ z
  let y := I.path E back τ z'
  (g z z' * (charge N * (1 - χ (‖x.1 - y.1‖ / trpRs E N)))) •
    (innerSL ℝ (score E.f τ x - score E.f τ y)).comp (fderiv ℝ K (x.1 - y.1))

/-- `trpM` with `E.s` (bridge for the general velocity field). -/
theorem trpM_eq_vel {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool) (g : Phase → Phase → ℝ)
    (t : ℝ) (z z' : Phase) : trpM I E χ K back g t z z' =
    (let τ := ro_cl (I.from' back) (I.to' back) t
     let x := I.path E back τ z
     let y := I.path E back τ z'
     (g z z' * (charge N * (1 - χ (‖x.1 - y.1‖ / trpRs E N)))) •
       (innerSL ℝ (E.s τ x - E.s τ y)).comp (fderiv ℝ K (x.1 - y.1))) := rfl

/-- The position component of the exterior impulse, cut at `d^♭`. -/
noncomputable def trpP {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (S : Finset (Fin N)) (Z : Config N)
    (t : ℝ) (i : Fin N) : Pos :=
  (impulseVec I.h (I.from' back) (ro_cl (I.from' back) (I.to' back) t) fun v => priceExtRow I E χ (Step.dFlat N) back S Z v i).1

/-- The time measure of a step. -/
noncomputable def trpNu {N : ℕ} (I : Step N) : Measure ℝ := volume.restrict (Ioc I.a I.b)

instance {N : ℕ} (I : Step N) : IsFiniteMeasure (trpNu I) := by
  unfold trpNu; infer_instance

end ChaosF.Proofs
