module

public import ChaosF.Final.Proofs.TheSco2
public import RepulsiveChaos.Final.Example.ScoreBounds

/-! # `tsc_R` bounds, part 1: the term `D(H ∘ φ_{0,t})` with `H = log g + γ|v|²/2`

`trb_dl_comp`: derivative bounds of `w ↦ Dℓ(ψ w)` (copy of `ex_dl_comp_bound` with a general `ℓ`).
`trb_A_bound`: `w ↦ D(ℓ ∘ φ_{0,t})(w)` is `C^3` with derivatives of order `≤ 3` bounded uniformly in `t ∈ I2`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Bound on the derivatives of `w ↦ Dℓ(ψ w)` up to order `3` (general `ℓ`, copy of `ex_dl_comp_bound`). -/
theorem trb_dl_comp {ℓ : Phase → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) {Kℓ K D : ℝ} {ψ : Phase → Phase}
    (hψ : ContDiff ℝ 4 ψ)
    (hCℓ : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j ℓ z‖ ≤ Kℓ)
    (hCψ : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j ψ z‖ ≤ K)
    (hD1 : 1 ≤ D) (hKD : K ≤ D) {i : ℕ} (hi : i ≤ 3) (z : Phase) :
    ‖iteratedFDeriv ℝ i (fun w : Phase => fderiv ℝ ℓ (ψ w)) z‖ ≤ (Nat.factorial i : ℝ) * Kℓ * D ^ i := by
  have hdℓ : ContDiff ℝ 4 (fderiv ℝ ℓ) := hℓ.fderiv_right (m := 4) (by simp)
  have hC : ∀ i' ≤ i, ‖iteratedFDeriv ℝ i' (fderiv ℝ ℓ) (ψ z)‖ ≤ Kℓ := fun i' hi' => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hCℓ (i' + 1) (by omega) (by omega) (ψ z)
  have hD : ∀ i' : ℕ, 1 ≤ i' → i' ≤ i → ‖iteratedFDeriv ℝ i' ψ z‖ ≤ D ^ i' := fun i' hi1 hi' =>
    (hCψ i' hi1 (by omega) z).trans (hKD.trans (le_self_pow₀ hD1 (by omega : i' ≠ 0)))
  exact norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fderiv ℝ ℓ) (f := ψ) (N := 4) hdℓ hψ
    (by exact_mod_cast (show i ≤ 4 by omega)) z hC hD

/-- The derivative of `ℓ ∘ φ` is the composition `Dℓ(φ w) ∘ Dφ(w)`. -/
theorem trb_fderiv_comp {ℓ : Phase → ℝ} {ψ : Phase → Phase} (hℓ : ContDiff ℝ 1 ℓ) (hψ : ContDiff ℝ 1 ψ) :
    (fun u => fderiv ℝ (fun u' => ℓ (ψ u')) u) =
      fun w => (fderiv ℝ ℓ (ψ w)).comp (fderiv ℝ ψ w) := by
  funext w
  have h1 : HasFDerivAt ℓ (fderiv ℝ ℓ (ψ w)) (ψ w) :=
    ((hℓ.differentiable (by norm_num)) (ψ w)).hasFDerivAt
  have h2 : HasFDerivAt ψ (fderiv ℝ ψ w) w :=
    ((hψ.differentiable (by norm_num)) w).hasFDerivAt
  exact (h1.comp w h2).fderiv

/-- (A) `w ↦ D(ℓ ∘ φ_{0,t})(w)` is `C^3`, its derivatives of order `≤ 3` bounded uniformly in `t ∈ I2`. -/
theorem trb_A_bound {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (γ : ℝ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ B : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (g w) + γ / 2 * ‖w.2‖ ^ 2) z‖ ≤ B) :
    ∃ C : ℝ, ∀ t ∈ I2, ContDiff ℝ 3 (fun w : Phase =>
        fderiv ℝ (fun u : Phase => (Real.log (g (φ 0 t u)) + γ / 2 * ‖(φ 0 t u).2‖ ^ 2)) w) ∧
      ∀ w : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun u : Phase =>
        fderiv ℝ (fun u' : Phase => (Real.log (g (φ 0 t u')) + γ / 2 * ‖(φ 0 t u').2‖ ^ 2)) u) w‖ ≤ C := by
  set ℓ : Phase → ℝ := fun w : Phase => Real.log (g w) + γ / 2 * ‖w.2‖ ^ 2 with hℓdef
  have hℓ : ContDiff ℝ ∞ ℓ := by
    have h1 : ContDiff ℝ ∞ (fun w : Phase => Real.log (g w)) :=
      hS.smooth.log (fun x => (hS.pos x).ne')
    have h2 : ContDiff ℝ ∞ (fun w : Phase => γ / 2 * ‖w.2‖ ^ 2) :=
      contDiff_const.mul (contDiff_snd.norm_sq ℝ)
    exact h1.add h2
  choose! B hB using hg
  set Kℓ : ℝ := |B 1| + |B 2| + |B 3| + |B 4| with hKℓ
  have hKℓ0 : 0 ≤ Kℓ := by positivity
  have hCℓ : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j ℓ z‖ ≤ Kℓ := by
    intro j hj1 hj4 z
    have hb : B j ≤ Kℓ := by
      interval_cases j <;> simp only [hKℓ] <;>
        linarith [abs_nonneg (B 1), abs_nonneg (B 2), abs_nonneg (B 3), abs_nonneg (B 4),
          le_abs_self (B 1), le_abs_self (B 2), le_abs_self (B 3), le_abs_self (B 4)]
    exact (hB j hj1 hj4 z).trans hb
  obtain ⟨M, hM⟩ := (the_ladder hS 4 (by norm_num)).1
  have h0 : (0 : ℝ) ∈ I2 := ⟨by norm_num, by norm_num⟩
  set D : ℝ := max (max M 0) 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := by linarith
  have hMD : M ≤ D := (le_max_left M 0).trans (le_max_left _ _)
  have hℓ1 : ContDiff ℝ 1 ℓ := hℓ.of_le (by simp)
  have hℓ3 : ContDiff ℝ 3 (fderiv ℝ ℓ) := hℓ.fderiv_right (m := 3) (by simp)
  have hpow : ∀ i ≤ 3, (Nat.factorial i : ℝ) * D ^ i ≤ 6 * D ^ 3 := by
    intro i hi
    have h1 : (Nat.factorial i : ℝ) ≤ 6 := by
      interval_cases i <;> norm_num [Nat.factorial]
    have hDi : D ^ i ≤ D ^ 3 := pow_le_pow_right₀ hD1 hi
    exact mul_le_mul h1 hDi (by positivity) (by norm_num)
  refine ⟨8 * (6 * Kℓ * D ^ 3 * D), fun t ht => ?_⟩
  have hφ4 : ContDiff ℝ 4 (φ 0 t) := by exact_mod_cast ((hM t ht).2 0 h0).1
  have hφK : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (φ 0 t) z‖ ≤ D :=
    fun j hj1 hj4 z => ((hM t ht).2 0 h0).2 j hj1 hj4 z |>.trans hMD
  have hφ1 : ContDiff ℝ 1 (φ 0 t) := hφ4.of_le (by norm_num)
  have hcomp : ContDiff ℝ 3 (fun w : Phase => fderiv ℝ ℓ (φ 0 t w)) :=
    hℓ3.comp (hφ4.of_le (by norm_num))
  have hdφ : ContDiff ℝ 3 (fun w : Phase => fderiv ℝ (φ 0 t) w) := hφ4.fderiv_right (m := 3) (by norm_num)
  have hA : ∀ x : Phase, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun w : Phase => fderiv ℝ ℓ (φ 0 t w)) x‖
      ≤ 6 * Kℓ * D ^ 3 := by
    intro x i hi
    refine (trb_dl_comp hℓ hφ4 hCℓ hφK hD1 le_rfl hi x).trans ?_
    calc (Nat.factorial i : ℝ) * Kℓ * D ^ i = ((Nat.factorial i : ℝ) * D ^ i) * Kℓ := by ring
      _ ≤ (6 * D ^ 3) * Kℓ := mul_le_mul_of_nonneg_right (hpow i hi) hKℓ0
      _ = 6 * Kℓ * D ^ 3 := by ring
  have hB' : ∀ x : Phase, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun w : Phase => fderiv ℝ (φ 0 t) w) x‖ ≤ D := by
    intro x i hi
    rw [norm_iteratedFDeriv_fderiv]
    exact hφK (i + 1) (by omega) (by omega) x
  have hfun := trb_fderiv_comp hℓ1 hφ1
  have hbd : ∀ w : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
      (fun u : Phase => fderiv ℝ (fun u' : Phase => ℓ (φ 0 t u')) u) w‖ ≤ 8 * (6 * Kℓ * D ^ 3 * D) := by
    intro w j hj
    rw [hfun]
    exact ex_comp_clm_bound (a := fun w => fderiv ℝ ℓ (φ 0 t w)) (b := fun w => fderiv ℝ (φ 0 t) w)
      hcomp hdφ (mul_nonneg (mul_nonneg (by norm_num) hKℓ0) (pow_nonneg hD0 3)) w (hA w) (hB' w) hj
  refine ⟨?_, fun w j hj => hbd w j hj⟩
  show ContDiff ℝ 3 (fun w : Phase => fderiv ℝ (fun u : Phase => ℓ (φ 0 t u)) w)
  rw [hfun]
  exact hcomp.clm_comp hdφ

end ChaosF.Proofs
