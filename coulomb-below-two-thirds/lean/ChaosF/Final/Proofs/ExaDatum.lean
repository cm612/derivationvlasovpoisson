module

public import RepulsiveChaos.Final.Example.Regularity

/-! # The datum of the example, every order (copy of Part D with the restriction `m ≤ 4` removed)

* `exa_exp_comp_bound`: derivatives of `exp ∘ (-s)` up to any order `m`;
* `exa_derivs m`: `‖D^j f₀(z)‖ ≤ C e^{-c‖z‖}` for all `j ≤ m`;
* `exa_density_decay`: decay of the transported density `f_t`, `C^m` and weighted bounds, without `m ≤ 4`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Pointwise bound for `exp ∘ (-s)`: the derivatives of order `j ≤ m` are `≤ j! D^j e^{-s z}`, where `D ≥ 1`
dominates the derivatives `1 … m` of `s`. -/
theorem exa_exp_comp_bound {D : ℝ} (hD1 : 1 ≤ D) (m j : ℕ) (hj : j ≤ m)
    (hDi : ∀ i, 1 ≤ i → i ≤ m → ∀ z, ‖iteratedFDeriv ℝ i exS z‖ ≤ D) (z : Phase) :
    ‖iteratedFDeriv ℝ j (Real.exp ∘ fun z => -exS z) z‖ ≤ (j.factorial : ℝ) * Real.exp (-exS z) * D ^ j := by
  have hsm : ContDiff ℝ ∞ (fun z => -exS z) := exS_contDiff.neg
  have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.exp) (f := fun z => -exS z)
    (n := j) (N := ∞) (t := univ) (subset_univ _) uniqueDiffOn_univ
    Real.contDiff_exp.contDiffOn hsm (by exact_mod_cast le_top) z
    (C := Real.exp (-exS z)) (D := D)
    (by
      intro i _
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
    (by
      intro i h1 h2
      have hi := hDi i h1 (h2.trans hj) z
      show ‖iteratedFDeriv ℝ i (-exS) z‖ ≤ D ^ i
      rw [iteratedFDeriv_neg_apply, norm_neg]
      exact hi.trans (le_self_pow₀ hD1 (by omega)))
  exact key

/-- Derivatives of the datum, every order: `‖D^j f₀(z)‖ ≤ C e^{-c‖z‖}` for `j ≤ m`, with `c = 1/2`. -/
theorem exa_derivs (m : ℕ) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j exampleDensity z‖ ≤ C * expW c z := by
  obtain ⟨Z, hZ, hdens, -, -⟩ := exampleDensity_formula
  have hfun : exampleDensity = (1 / Z) • (fun z => Real.exp (-exS z)) := by
    funext z
    rw [hdens z, Pi.smul_apply, smul_eq_mul]
    ring
  have hsm : ContDiff ℝ ∞ (fun z => Real.exp (-exS z)) := Real.contDiff_exp.comp exS_contDiff.neg
  have hb : ∀ i : ℕ, ∃ C : ℝ, 1 ≤ i → ∀ z, ‖iteratedFDeriv ℝ i exS z‖ ≤ C := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨C, hC⟩ := exS_smooth_bounded.2.2.2 i hi
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Cf hCf using hb
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 + ∑ i ∈ Finset.range (m + 1), |Cf i| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), |Cf i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hD1 : 1 ≤ D := by rw [hDdef]; linarith
  have hD0 : 0 ≤ D := by linarith
  have hDi : ∀ i, 1 ≤ i → i ≤ m → ∀ z, ‖iteratedFDeriv ℝ i exS z‖ ≤ D := by
    intro i h1 hm z
    have hsingle : |Cf i| ≤ ∑ k ∈ Finset.range (m + 1), |Cf k| :=
      Finset.single_le_sum (f := fun k => |Cf k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    calc ‖iteratedFDeriv ℝ i exS z‖ ≤ Cf i := hCf i h1 z
      _ ≤ |Cf i| := le_abs_self _
      _ ≤ D := by rw [hDdef]; linarith
  have hexp : ∀ z : Phase, Real.exp (-exS z) ≤ Real.exp (-(1 / 2) * ‖z‖) := by
    intro z
    apply Real.exp_le_exp.2
    have hn : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])
    have := exS_smooth_bounded.2.2.1 z
    linarith
  have hZi : 0 < 1 / Z := by positivity
  refine ⟨1 / Z * (m.factorial * D ^ m), 1 / 2, by norm_num, fun j hjm z => ?_⟩
  have hcont : ContDiffAt ℝ (j : ℕ∞ω) (fun z => Real.exp (-exS z)) z :=
    (hsm.contDiffAt).of_le (by exact_mod_cast le_top)
  have hT : iteratedFDeriv ℝ j exampleDensity z
      = (1 / Z) • iteratedFDeriv ℝ j (fun z => Real.exp (-exS z)) z := by
    rw [hfun]
    exact iteratedFDeriv_const_smul_apply hcont
  have hb' : ‖iteratedFDeriv ℝ j (fun z => Real.exp (-exS z)) z‖
      ≤ (j.factorial : ℝ) * Real.exp (-exS z) * D ^ j :=
    exa_exp_comp_bound hD1 m j hjm hDi z
  rw [hT, norm_smul, Real.norm_of_nonneg hZi.le]
  have hfac : (j.factorial : ℝ) * D ^ j ≤ (m.factorial : ℝ) * D ^ m :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hjm) (pow_le_pow_right₀ hD1 hjm)
      (pow_nonneg hD0 _) (Nat.cast_nonneg _)
  have hmD : 0 ≤ (m.factorial : ℝ) * D ^ m := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hD0 _)
  calc 1 / Z * ‖iteratedFDeriv ℝ j (fun z => Real.exp (-exS z)) z‖
      ≤ 1 / Z * ((j.factorial : ℝ) * Real.exp (-exS z) * D ^ j) :=
        mul_le_mul_of_nonneg_left hb' hZi.le
    _ = 1 / Z * (((j.factorial : ℝ) * D ^ j) * Real.exp (-exS z)) := by ring
    _ ≤ 1 / Z * (((m.factorial : ℝ) * D ^ m) * Real.exp (-(1 / 2) * ‖z‖)) := by
        apply mul_le_mul_of_nonneg_left _ hZi.le
        exact mul_le_mul hfac (hexp z) (Real.exp_pos _).le hmD
    _ = 1 / Z * ((m.factorial : ℝ) * D ^ m) * expW (1 / 2) z := by unfold expW; ring

/-- (V1) for every order: `f_t ∈ C^m` with weighted bounds on `D^j f_t`, `j ≤ m`, uniformly for `t ∈ [-1,2]`,
given `MS f φ m` (`m ≥ 1`). Same proof as `ex_density_decay`, with `exa_derivs m` in place of `exampleDensity_derivs`. -/
theorem exa_density_decay {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm1 : 1 ≤ m) (hM : MS f φ m) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ I2, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  obtain ⟨A, hA1, hA⟩ := ex_tail hS (ms_le hm1 hM)
  obtain ⟨C0, c0, hc0, hD3⟩ := exa_derivs m
  have hsm : ContDiff ℝ m exampleDensity :=
    exampleDensity_derivs.1.of_le (by exact_mod_cast le_top)
  have h0 : (0 : ℝ) ∈ I2 := by norm_num [I2]
  obtain ⟨Cm, hCm⟩ := hM
  set D : ℝ := max 1 Cm with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDC : Cm ≤ D := le_max_right _ _
  have hApos : 0 < A := by linarith
  have hft : ∀ t, f t = exampleDensity ∘ φ 0 t := fun t => funext fun z => ex_f_eq hS t z
  refine ⟨m.factorial * (|C0| * Real.exp c0) * D ^ m, c0 / A, div_pos hc0 hApos,
    fun t ht => ⟨?_, fun j hj z => ?_⟩⟩
  · rw [hft t]
    exact hsm.comp ((hCm t ht).2 0 h0).1
  · have hφ := ((hCm t ht).2 0 h0)
    have hcomp : ContDiff ℝ m (φ 0 t) := hφ.1
    have hC : ∀ i : ℕ, i ≤ j → ‖iteratedFDeriv ℝ i exampleDensity (φ 0 t z)‖ ≤
        |C0| * expW c0 (φ 0 t z) := by
      intro i hi
      refine (hD3 i (hi.trans hj) (φ 0 t z)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self C0) (Real.exp_pos _).le
    have hDb : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (φ 0 t) z‖ ≤ D ^ i := by
      intro i hi1 hi
      have hi' : i ≤ m := hi.trans hj
      exact (hφ.2 i hi1 hi' z).trans (hDC.trans (le_self_pow₀ hD1 (by omega)))
    have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := exampleDensity) (f := φ 0 t)
      hsm hcomp (by exact_mod_cast hj) z hC hDb
    have hexp : expW c0 (φ 0 t z) ≤ Real.exp c0 * expW (c0 / A) z := by
      unfold expW
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h4 : c0 / A * ‖z‖ = c0 * (‖z‖ / A) := by ring
      have h5 : ‖z‖ / A ≤ ‖φ 0 t z‖ + 1 := by
        rw [div_le_iff₀ hApos]
        linarith [hA t ht z]
      have h6 := mul_le_mul_of_nonneg_left h5 hc0.le
      nlinarith
    have h1 : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
    have hW : ∀ (c : ℝ) (y : Phase), 0 ≤ expW c y := fun c y => (Real.exp_pos _).le
    have h2 : D ^ j ≤ D ^ m := pow_le_pow_right₀ hD1 hj
    rw [hft t]
    calc ‖iteratedFDeriv ℝ j (exampleDensity ∘ φ 0 t) z‖
        ≤ (j.factorial : ℝ) * (|C0| * expW c0 (φ 0 t z)) * D ^ j := key
      _ ≤ (m.factorial : ℝ) * (|C0| * (Real.exp c0 * expW (c0 / A) z)) * D ^ m := by
          have hX : 0 ≤ |C0| * expW c0 (φ 0 t z) := mul_nonneg (abs_nonneg _) (hW _ _)
          have hXY : |C0| * expW c0 (φ 0 t z) ≤ |C0| * (Real.exp c0 * expW (c0 / A) z) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          have hY : 0 ≤ (m.factorial : ℝ) * (|C0| * (Real.exp c0 * expW (c0 / A) z)) :=
            mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (hW _ _)))
          exact mul_le_mul (mul_le_mul h1 hXY hX (Nat.cast_nonneg _)) h2
            (pow_nonneg (by linarith) _) hY
      _ = m.factorial * (|C0| * Real.exp c0) * D ^ m * expW (c0 / A) z := by ring

end ChaosF.Proofs
