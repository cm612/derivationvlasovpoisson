module

public import ChaosF.Final.Proofs.TheSco3
public import RepulsiveChaos.Final.Example.ScoreBounds

/-! # Thermal score, S5: the assembly from S2 and S4

`tsc_assemble` (S5): `score f t - γ v = -toDual.symm ((tsc_R γ t ·) ∘ inr)` on the window (S2), so its `D^j`,
`j ≤ 3`, are bounded by S4 (`ex_comp_const_bound`, `ex_neg_riesz_bound` of Part D). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- S5 (assembly): the bounds of `score f_t - γ v` of order `≤ 3` on the padded window, from S2 and S4. -/
theorem tsc_assemble {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (γ : ℝ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ B : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (g w) + γ / 2 * ‖w.2‖ ^ 2) z‖ ≤ B) :
    ∃ C : ℝ, ∀ t ∈ paddedWindow 1 (1 / 2), ∀ (z : Phase) (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun w : Phase => score f t w - γ • w.2) z‖ ≤ C := by
  obtain ⟨hcd, C, hC⟩ := tsc_R_bound hS γ hg
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    simp [Prod.norm_def]
  have hdual : ∀ x : Pos, (InnerProductSpace.toDual ℝ Pos).symm (innerSL ℝ x) = x := fun x => by
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext y
    simp [InnerProductSpace.toDual_apply_apply]
  refine ⟨C, fun t ht z j hj => ?_⟩
  have key : (fun w : Phase => score f t w - γ • w.2) =
      fun w => -(InnerProductSpace.toDual ℝ Pos).symm ((tsc_R g f φ γ t w).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    funext w
    have ht' : -(1 / 2 : ℝ) < t ∧ t < 1 + 1 / 2 := ht
    have htI : t ∈ I2 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have h0 : (0 : ℝ) ∈ I2 := ⟨by norm_num, by norm_num⟩
    obtain ⟨Cφ, hMφ⟩ := (the_ladder hS 2 le_rfl).1
    have hψ : ContDiff ℝ 2 (φ 0 t) := ((hMφ t htI).2 0 h0).1
    have hψd : Differentiable ℝ (φ 0 t) := hψ.differentiable (by norm_num)
    have hgd : Differentiable ℝ g := hS.smooth.differentiable (by norm_num)
    have hfd : ∀ u, f t u = g (φ 0 t u) := fun u => the_f_eq hS t u
    have hinner : ∀ v : Pos, HasFDerivAt (fun v : Pos => (w.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
      fun v => (hasFDerivAt_const w.1 v).prodMk (hasFDerivAt_id v)
    have hLd : DifferentiableAt ℝ (fun v : Pos => Real.log (g (φ 0 t (w.1, v)))) w.2 := by
      have h1 : DifferentiableAt ℝ (fun v : Pos => φ 0 t (w.1, v)) w.2 :=
        DifferentiableAt.comp w.2 (hψd _) (hinner w.2).differentiableAt
      exact (DifferentiableAt.comp w.2 (hgd _) h1).log (hS.pos _).ne'
    have hHd : DifferentiableAt ℝ (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) w := by
      have h1 : DifferentiableAt ℝ (fun u : Phase => Real.log (g (φ 0 t u))) w :=
        (DifferentiableAt.comp w (hgd _) (hψd w)).log (hS.pos _).ne'
      have h2 : DifferentiableAt ℝ (fun u : Phase => γ / 2 * ‖u.2‖ ^ 2) w :=
        ((differentiable_snd.norm_sq ℝ).const_mul (γ / 2)) w
      have hf : (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) =
          fun u => Real.log (g (φ 0 t u)) + γ / 2 * ‖u.2‖ ^ 2 := funext fun u => by rw [hfd]
      rw [hf]
      exact h1.add h2
    have hH : fderiv ℝ (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) w = tsc_R g f φ γ t w :=
      tsc_hess hS γ ht w
    have hchain : HasFDerivAt (fun v : Pos => (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) (w.1, v))
        ((fderiv ℝ (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) w).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) w.2 :=
      HasFDerivAt.comp (g := fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2)
        (f := fun v : Pos => (w.1, v)) w.2 hHd.hasFDerivAt (hinner w.2)
    rw [hH] at hchain
    have hchain' : HasFDerivAt (fun v : Pos => Real.log (g (φ 0 t (w.1, v))) + γ / 2 * ‖v‖ ^ 2)
        ((tsc_R g f φ γ t w).comp (ContinuousLinearMap.inr ℝ Pos Pos)) w.2 := by
      have e : (fun v : Pos => Real.log (g (φ 0 t (w.1, v))) + γ / 2 * ‖v‖ ^ 2) =
          fun v : Pos => (fun u : Phase => Real.log (f t u) + γ / 2 * ‖u.2‖ ^ 2) (w.1, v) :=
        funext fun v => by simp only [hfd]
      rw [e]
      exact hchain
    have hQ : HasFDerivAt (fun v : Pos => γ / 2 * ‖v‖ ^ 2) (γ • innerSL ℝ w.2) w.2 := by
      have hq := (hasStrictFDerivAt_norm_sq w.2).hasFDerivAt.const_mul (γ / 2)
      have e2 : (γ / 2) • (2 • innerSL ℝ w.2) = γ • innerSL ℝ w.2 := by
        module
      rw [e2] at hq
      exact hq
    have hsum := hLd.hasFDerivAt.add hQ
    have hEq := hchain'.unique hsum
    have hA : fderiv ℝ (fun v : Pos => Real.log (f t (w.1, v))) w.2 =
        (tsc_R g f φ γ t w).comp (ContinuousLinearMap.inr ℝ Pos Pos) - γ • innerSL ℝ w.2 := by
      have e : (fun v : Pos => Real.log (f t (w.1, v))) = fun v : Pos => Real.log (g (φ 0 t (w.1, v))) := by
        funext v
        rw [hfd]
      rw [e, hEq, add_sub_cancel_right]
    have hsc : score f t w = -(InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun v : Pos => Real.log (f t (w.1, v))) w.2) := rfl
    rw [hsc, hA, map_sub, map_smul, hdual]
    abel
  rw [key, ex_neg_riesz_bound (fun w => (tsc_R g f φ γ t w).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z j]
  exact (ex_comp_const_bound (ContinuousLinearMap.inr ℝ Pos Pos) hinr (hcd t ht) z (B := C)
    (fun i hi => hC t ht z i hi)).2 j hj

end ChaosF.Proofs
