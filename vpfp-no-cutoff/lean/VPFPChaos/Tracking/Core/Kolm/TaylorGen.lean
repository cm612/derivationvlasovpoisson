module

public import VPFPChaos.Infra.Dynkin.Taylor

/-!
# Taylor estimates on a real normed space (for the one-step generator expansion)

For `g : E → ℝ` of class `C³` on a real normed space `E`, with a uniform bound `K` on the third
derivative, the second-order Taylor estimate holds with remainder `K/6 ‖Δ‖³`
(`trkCK_taylor2`).  The bilinear bound `trkCK_iter2_sub_le` controls the change of the second
derivative along the diagonal.  These are the one-particle versions of `taylor2` of
`Infra.Dynkin.Taylor`, with the same proofs.

Main declarations: `trkCK_iteratedDeriv_line`, `trkCK_taylor2`, `trkCK_iter2_sub_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`-th derivative of a line restriction is the `n`-th Fréchet derivative along the line. -/
theorem trkCK_iteratedDeriv_line {g : E → ℝ} (hg : ContDiff ℝ 3 g) (z Δ : E) {n : ℕ}
    (hn : n ≤ 3) (τ : ℝ) :
    iteratedDeriv n (fun τ : ℝ => g (z + τ • Δ)) τ =
      iteratedFDeriv ℝ n g (z + τ • Δ) (fun _ => Δ) := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) Δ with hL
  have hLx : ∀ t : ℝ, L t = t • Δ := fun t => by simp [hL]
  have hf : ContDiff ℝ 3 (fun v : E => g (z + v)) := hg.comp (contDiff_const.add contDiff_id)
  have hφ : (fun τ : ℝ => g (z + τ • Δ)) = (fun v : E => g (z + v)) ∘ L :=
    funext fun t => by simp [hLx]
  rw [hφ, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hf τ (i := n) (by exact_mod_cast hn),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp only [hLx, one_smul]

/-- The second-order Taylor estimate with the third-derivative remainder, on a normed space. -/
theorem trkCK_taylor2 {g : E → ℝ} {K : ℝ} (hg : ContDiff ℝ 3 g)
    (h3 : ∀ x : E, ‖iteratedFDeriv ℝ 3 g x‖ ≤ K) (z Δ : E) :
    |g (z + Δ) - g z - fderiv ℝ g z Δ - (1 / 2) * iteratedFDeriv ℝ 2 g z ![Δ, Δ]|
      ≤ K / 6 * ‖Δ‖ ^ 3 := by
  have hM : ∀ y : ℝ, |iteratedDeriv 3 (fun τ : ℝ => g (z + τ • Δ)) y| ≤ K * ‖Δ‖ ^ 3 := by
    intro y
    rw [trkCK_iteratedDeriv_line hg z Δ le_rfl y, ← Real.norm_eq_abs]
    calc ‖iteratedFDeriv ℝ 3 g (z + y • Δ) (fun _ => Δ)‖
        ≤ ‖iteratedFDeriv ℝ 3 g (z + y • Δ)‖ * ∏ _i : Fin 3, ‖Δ‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 3 g (z + y • Δ)‖ * ‖Δ‖ ^ 3 := by simp [Finset.prod_const]
      _ ≤ K * ‖Δ‖ ^ 3 := mul_le_mul_of_nonneg_right (h3 _) (by positivity)
  have key := VPFPChaos.Dynkin.taylor1d (φ := fun τ : ℝ => g (z + τ • Δ))
    (hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))) hM
  beta_reduce at key
  have d1 : iteratedDeriv 1 (fun τ : ℝ => g (z + τ • Δ)) 0 = fderiv ℝ g z Δ := by
    rw [trkCK_iteratedDeriv_line hg z Δ (by norm_num) 0, zero_smul, add_zero,
      iteratedFDeriv_one_apply]
  have d2 : iteratedDeriv 2 (fun τ : ℝ => g (z + τ • Δ)) 0 = iteratedFDeriv ℝ 2 g z ![Δ, Δ] := by
    rw [trkCK_iteratedDeriv_line hg z Δ (by norm_num) 0, zero_smul, add_zero]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [one_smul, zero_smul, add_zero] at key
  rw [d1, d2] at key
  calc _ ≤ K * ‖Δ‖ ^ 3 / 6 := key
    _ = K / 6 * ‖Δ‖ ^ 3 := by ring

/-- The diagonal of the second derivative changes at most linearly:
`|D²g(z)(x,x) - D²g(z)(y,y)| ≤ K (‖x‖ + ‖y‖) ‖x - y‖` if `‖D²g(z)‖ ≤ K`. -/
theorem trkCK_iter2_sub_le {g : E → ℝ} {K : ℝ} (z : E)
    (h2 : ‖iteratedFDeriv ℝ 2 g z‖ ≤ K) (x y : E) :
    |iteratedFDeriv ℝ 2 g z ![x, x] - iteratedFDeriv ℝ 2 g z ![y, y]|
      ≤ K * ((‖x‖ + ‖y‖) * ‖x - y‖) := by
  set f := iteratedFDeriv ℝ 2 g z with hf
  have e1 : f ![x, x] - f ![y, x] = f ![x - y, x] := by
    have := f.map_update_sub (![x, x] : Fin 2 → E) 0 x y
    have h1 : Function.update (![x, x] : Fin 2 → E) 0 (x - y) = ![x - y, x] := by
      funext i; fin_cases i <;> simp
    have h2' : Function.update (![x, x] : Fin 2 → E) 0 x = ![x, x] := by
      funext i; fin_cases i <;> simp
    have h3 : Function.update (![x, x] : Fin 2 → E) 0 y = ![y, x] := by
      funext i; fin_cases i <;> simp
    rw [h1, h2', h3] at this
    exact this.symm
  have e2 : f ![y, x] - f ![y, y] = f ![y, x - y] := by
    have := f.map_update_sub (![y, y] : Fin 2 → E) 1 x y
    have h1 : Function.update (![y, y] : Fin 2 → E) 1 (x - y) = ![y, x - y] := by
      funext i; fin_cases i <;> simp
    have h2' : Function.update (![y, y] : Fin 2 → E) 1 x = ![y, x] := by
      funext i; fin_cases i <;> simp
    have h3 : Function.update (![y, y] : Fin 2 → E) 1 y = ![y, y] := by
      funext i; fin_cases i <;> simp
    rw [h1, h2', h3] at this
    exact this.symm
  have hb : ∀ a b : E, ‖f ![a, b]‖ ≤ K * (‖a‖ * ‖b‖) := by
    intro a b
    calc ‖f ![a, b]‖ ≤ ‖f‖ * ∏ i : Fin 2, ‖(![a, b] : Fin 2 → E) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖f‖ * (‖a‖ * ‖b‖) := by simp [Fin.prod_univ_two]
      _ ≤ K * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hsplit : f ![x, x] - f ![y, y] = f ![x - y, x] + f ![y, x - y] := by
    linarith [e1, e2]
  rw [hsplit]
  calc |f ![x - y, x] + f ![y, x - y]| ≤ |f ![x - y, x]| + |f ![y, x - y]| := abs_add_le _ _
    _ = ‖f ![x - y, x]‖ + ‖f ![y, x - y]‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ K * (‖x - y‖ * ‖x‖) + K * (‖y‖ * ‖x - y‖) := add_le_add (hb _ _) (hb _ _)
    _ = K * ((‖x‖ + ‖y‖) * ‖x - y‖) := by ring

end VPFPChaos.Tracking.Core
