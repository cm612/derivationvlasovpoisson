module

public import RepulsiveChaos.Final.Example.Score
public import RepulsiveChaos.Final.Example.Velocity

/-!
# Score bounds (plan `ExampleSplit`, A2)

A2 `ex_score_bounds`: the score `score f t` and its derivatives up to order `3` are bounded
uniformly in `t ∈ I2` and `z`.  Route: `score f t` is the negated Riesz map
of `(fderiv ℓ (φ 0 t z)) ∘ (fderiv (φ 0 t) z ∘ inr)` (`ex_score_formula`), `ℓ = log exampleDensity`; the derivatives of the
composition are bounded by the bilinear estimate, those of the first factor by the composition bound applied to `fderiv ℓ`.
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- Bound on the derivatives of `z ↦ fderiv ℓ (ψ z)`, `ℓ = log exampleDensity`. -/
theorem ex_dl_comp_bound {Kℓ Kψ D : ℝ} {ψ : Phase → Phase} (hψ : ContDiff ℝ 4 ψ)
    (hCℓ : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun z : Phase => Real.log (exampleDensity z)) z‖ ≤ Kℓ)
    (hCψ : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j ψ z‖ ≤ Kψ)
    (hD1 : 1 ≤ D) (hDψ : Kψ ≤ D) {i : ℕ} (hi : i ≤ 3) (z : Phase) :
    ‖iteratedFDeriv ℝ i
        (fun w : Phase => fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (ψ w)) z‖
      ≤ (Nat.factorial i : ℝ) * Kℓ * D ^ i := by
  have hℓ : ContDiff ℝ ∞ (fun z : Phase => Real.log (exampleDensity z)) := (example_log_derivs).1
  have hdℓ : ContDiff ℝ 4 (fderiv ℝ (fun y : Phase => Real.log (exampleDensity y))) :=
    hℓ.fderiv_right (m := 4) (by simp)
  have hC : ∀ i' ≤ i, ‖iteratedFDeriv ℝ i' (fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)))
      (ψ z)‖ ≤ Kℓ := fun i' hi' => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hCℓ (i' + 1) (by omega) (by omega) (ψ z)
  have hD : ∀ i' : ℕ, 1 ≤ i' → i' ≤ i → ‖iteratedFDeriv ℝ i' ψ (z)‖ ≤ D ^ i' := fun i' hi1 hi' =>
    (hCψ i' hi1 (by omega) z).trans ((hDψ.trans (le_self_pow₀ hD1 (by omega : i' ≠ 0))))
  exact norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)))
    (f := ψ) (N := 4) hdℓ hψ (by exact_mod_cast (show i ≤ 4 by omega)) z hC hD

/-- Derivatives of `w ↦ (a w) ∘ (b w)` for continuous linear maps (general spaces: for the concrete ones the norm of the
composition map is not found by instance search). -/
theorem ex_comp_clm_bound {X E' F' G' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {a : X → F' →L[ℝ] G'} {b : X → E' →L[ℝ] F'} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) {A B : ℝ} (hA : 0 ≤ A)
    (x : X) (haA : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i a x‖ ≤ A) (hbB : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i b x‖ ≤ B)
    {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun w => (a w).comp (b w)) x‖ ≤ 8 * (A * B) := by
  have h := (ContinuousLinearMap.compL ℝ E' F' G').norm_iteratedFDeriv_le_of_bilinear_of_le_one
    ha hb x (n := j) (by exact_mod_cast hj) (ContinuousLinearMap.norm_compL_le ℝ E' F' G')
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0 (by omega))
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (j - i) b x‖
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_le_mul_of_nonneg_left (mul_le_mul (haA i (by omega)) (hbB (j - i) (by omega)) (norm_nonneg _) hA)
          (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 8 * (A * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA hB)
        calc (2 : ℝ) ^ j ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
          _ = 8 := by norm_num

/-- Derivatives of `w ↦ (b w) ∘ Q` for a fixed `Q` of norm at most one. -/
theorem ex_comp_const_bound {X E' F' G' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (Q : E' →L[ℝ] F') (hQ : ‖Q‖ ≤ 1) {b : X → F' →L[ℝ] G'} (hb : ContDiff ℝ 3 b) {B : ℝ}
    (x : X) (hbB : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i b x‖ ≤ B) :
    ContDiff ℝ 3 (fun w => (b w).comp Q) ∧
      ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun w => (b w).comp Q) x‖ ≤ B := by
  set L : (F' →L[ℝ] G') →L[ℝ] (E' →L[ℝ] G') := (ContinuousLinearMap.compL ℝ E' F' G').flip Q
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    calc ‖y.comp Q‖ ≤ ‖y‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖y‖ := by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hQ
  refine ⟨L.contDiff.comp hb, fun i hi => ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (f := b) (x := x) (N := 3) (n := i) hb.contDiffAt (by exact_mod_cast hi)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hbB i hi))

/-- The negated Riesz map preserves the norms of the derivatives. -/
theorem ex_neg_riesz_bound {X E' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [CompleteSpace E'] (h : X → (E' →L[ℝ] ℝ)) (x : X) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun w => -(InnerProductSpace.toDual ℝ E').symm (h w)) x‖ = ‖iteratedFDeriv ℝ i h x‖ := by
  have e : (fun w => -(InnerProductSpace.toDual ℝ E').symm (h w)) =
      ((InnerProductSpace.toDual ℝ E').symm.trans (LinearIsometryEquiv.neg ℝ)) ∘ h := rfl
  rw [e]
  exact LinearIsometryEquiv.norm_iteratedFDeriv_comp_left _ _ _ _

/-- (A2) Score bounds: `score f t` and its derivatives of order `≤ 3` are bounded uniformly in `t ∈ I2` and `z`. -/
theorem ex_score_bounds {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    (hM : MS f φ 4) :
    ∃ C : ℝ, ∀ t ∈ I2, ∀ z : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C := by
  have h0 : (0 : ℝ) ∈ I2 := ⟨by norm_num, by norm_num⟩
  have hM1 : MS f φ 1 := by
    obtain ⟨C, hC⟩ := hM
    exact ⟨C, fun t ht => ⟨⟨(hC t ht).1.1.of_le (by norm_num), fun j hj => (hC t ht).1.2 j (by omega)⟩,
      fun s hs => ⟨((hC t ht).2 s hs).1.of_le (by norm_num),
        fun j hj1 hj2 => ((hC t ht).2 s hs).2 j hj1 (by omega)⟩⟩⟩
  obtain ⟨K, hK⟩ := hM
  obtain ⟨hl, Kl, hKl⟩ := example_log_derivs
  set D : ℝ := max K 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hKl0 : 0 ≤ Kl := (norm_nonneg _).trans (hKl 1 le_rfl (by norm_num) 0)
  have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    simp [Prod.norm_def]
  refine ⟨8 * (6 * Kl * D ^ 3 * D), fun t ht z j hj => ?_⟩
  have hφ : ContDiff ℝ 4 (φ 0 t) := by exact_mod_cast ((hK t ht).2 0 h0).1
  have hφK : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (φ 0 t) z‖ ≤ K := ((hK t ht).2 0 h0).2
  have hdφ : ContDiff ℝ 3 (fderiv ℝ (φ 0 t)) := hφ.fderiv_right (by norm_num)
  have hdl : ContDiff ℝ 3 (fderiv ℝ (fun y : Phase => Real.log (exampleDensity y))) := hl.fderiv_right (by simp)
  have hb := ex_comp_const_bound (ContinuousLinearMap.inr ℝ Pos Pos) hinr hdφ z (B := D) fun i hi => by
    rw [norm_iteratedFDeriv_fderiv]
    exact (hφK (i + 1) (by omega) (by omega) z).trans (le_max_left _ _)
  have ha : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i
      (fun w : Phase => fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t w)) z‖ ≤ 6 * Kl * D ^ 3 := by
    intro i hi
    refine (ex_dl_comp_bound hφ hKl hφK hD1 (le_max_left _ _) hi z).trans ?_
    have h1 : (Nat.factorial i : ℝ) ≤ 6 := by
      have := Nat.factorial_le hi
      exact_mod_cast this
    have h2 : D ^ i ≤ D ^ 3 := pow_le_pow_right₀ hD1 hi
    gcongr
  have e : score f t = fun w : Phase => -(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t w)).comp
        ((fderiv ℝ (φ 0 t) w).comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
    funext fun w => ex_score_formula hS hM1 ht w
  rw [e, ex_neg_riesz_bound]
  exact ex_comp_clm_bound (hdl.comp (hφ.of_le (by norm_num))) hb.1 (by positivity) z ha hb.2 hj

end RepulsiveChaos.ExampleSplit
