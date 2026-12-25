module

public import ChaosF.Final.Proofs.TheRbd1

/-! # `tsc_R` bounds, part 2: the two boundary terms of `tsc_scoT`

`trb_clm_right`: derivative bounds of `f ∘ g` for a continuous linear `g` with `‖g‖ ≤ 1`.
`trb_T1_bound`: `w ↦ ⟨E_t(w.1), ·⟩ ∘ fst` is `C^3` with bounds uniform in `t ∈ I2`.
`trb_T2_bound`: `w ↦ ⟨E_0((φ_{0,t} w).1), ·⟩ ∘ D(φ_{0,t}·).1 (w)` is `C^3` with bounds uniform in `t ∈ I2`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Derivatives of `f ∘ g` for a continuous linear `g` of norm at most one. -/
theorem trb_clm_right {E₁ E₂ F : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (g : E₁ →L[ℝ] E₂) (hg : ‖g‖ ≤ 1) (x : E₁) {i : ℕ}
    (hi : (i : ℕ∞ω) ≤ n) {C : ℝ} (hC : ‖iteratedFDeriv ℝ i f (g x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ C := by
  rw [g.iteratedFDeriv_comp_right hf x hi]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f (g x)) (fun _ : Fin i => g)
  have h2 : ∏ _j : Fin i, ‖g‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hg
  calc _ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * ∏ _j : Fin i, ‖g‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC

/-- `‖innerSL ℝ‖ ≤ 1`. -/
theorem trb_innerSL_le {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] :
    ‖(innerSL ℝ : P →L[ℝ] P →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [innerSL_apply_norm, one_mul]

/-- The `E`-term `w ↦ innerSL (E_t (w.1)) ∘ fst`: `C^3` and derivatives bounded by `M`, uniformly in `t ∈ I2`. -/
theorem trb_T1_bound {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ C : ℝ, ∀ t ∈ I2, ContDiff ℝ 3 (fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ Pos Pos)) ∧
      ∀ w : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ Pos Pos)) w‖ ≤ C := by
  obtain ⟨M, hM⟩ := (the_ladder hS 4 (by norm_num)).1
  have hfstn : ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  refine ⟨M, fun t ht => ?_⟩
  have hE4 : ContDiff ℝ 4 (E f t) := by exact_mod_cast (hM t ht).1.1
  have hEK : ∀ j ≤ 4, ∀ x : Pos, ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ M := fun j hj x => (hM t ht).1.2 j hj x
  have hb : ContDiff ℝ 3 (fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ)) := by
    have h1 : ContDiff ℝ 3 (fun w : Phase => E f t w.1) :=
      (hE4.of_le (by norm_num)).comp (contDiff_fst)
    exact (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).contDiff.comp h1
  have hbB : ∀ x : Phase, ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ)) x‖ ≤ M := by
    intro x i hi
    have e : (fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ))
        = (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) ∘ (E f t ∘ (ContinuousLinearMap.fst ℝ Pos Pos)) := rfl
    have hE' : ContDiffAt ℝ 4 (E f t ∘ (ContinuousLinearMap.fst ℝ Pos Pos)) x :=
      (hE4.comp (ContinuousLinearMap.fst ℝ Pos Pos).contDiff).contDiffAt
    have hE2 : ‖iteratedFDeriv ℝ i (E f t ∘ (ContinuousLinearMap.fst ℝ Pos Pos)) x‖ ≤ M :=
      trb_clm_right hE4 (ContinuousLinearMap.fst ℝ Pos Pos) hfstn x (by exact_mod_cast (show i ≤ 4 by omega))
        (hEK i (by omega) _)
    rw [e]
    calc ‖iteratedFDeriv ℝ i ((innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) ∘ (E f t ∘ (ContinuousLinearMap.fst ℝ Pos Pos))) x‖
        ≤ ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ i (E f t ∘ (ContinuousLinearMap.fst ℝ Pos Pos)) x‖ :=
          ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hE' (by exact_mod_cast (show i ≤ 4 by omega))
      _ ≤ 1 * M := mul_le_mul trb_innerSL_le hE2 (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hc : ContDiff ℝ 3 (fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ Pos Pos)) :=
    (ex_comp_const_bound (ContinuousLinearMap.fst ℝ Pos Pos) hfstn hb (0 : Phase) (B := M) (hbB 0)).1
  exact ⟨hc, fun w j hj =>
    (ex_comp_const_bound (ContinuousLinearMap.fst ℝ Pos Pos) hfstn hb w (B := M) (hbB w)).2 j hj⟩

/-- The `E_0`-term `w ↦ innerSL (E_0((φ_{0,t} w).1)) ∘ D(φ_{0,t}·).1 (w)`: `C^3`, bounds uniform in `t ∈ I2`. -/
theorem trb_T2_bound {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) :
    ∃ C : ℝ, ∀ t ∈ I2, ContDiff ℝ 3 (fun w : Phase => (innerSL ℝ (E f 0 (φ 0 t w).1) : Pos →L[ℝ] ℝ).comp
        (fderiv ℝ (fun u : Phase => (φ 0 t u).1) w)) ∧
      ∀ w : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun w : Phase => (innerSL ℝ (E f 0 (φ 0 t w).1) : Pos →L[ℝ] ℝ).comp
        (fderiv ℝ (fun u : Phase => (φ 0 t u).1) w)) w‖ ≤ C := by
  obtain ⟨M, hM⟩ := (the_ladder hS 4 (by norm_num)).1
  have h0 : (0 : ℝ) ∈ I2 := ⟨by norm_num, by norm_num⟩
  set D : ℝ := max (max M 0) 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := by linarith
  have hMD : M ≤ D := (le_max_left M 0).trans (le_max_left _ _)
  have hfstn : ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  refine ⟨8 * (6 * D ^ 3 * D * D), fun t ht => ?_⟩
  have hE0 : ContDiff ℝ 4 (E f 0) := by exact_mod_cast (hM 0 h0).1.1
  have hEK0 : ∀ j ≤ 4, ∀ x : Pos, ‖iteratedFDeriv ℝ j (E f 0) x‖ ≤ D := fun j hj x =>
    ((hM 0 h0).1.2 j hj x).trans hMD
  have hφ4 : ContDiff ℝ 4 (φ 0 t) := by exact_mod_cast ((hM t ht).2 0 h0).1
  have hφK : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (φ 0 t) z‖ ≤ D :=
    fun j hj1 hj4 z => (((hM t ht).2 0 h0).2 j hj1 hj4 z).trans hMD
  have hx4 : ContDiff ℝ 4 (fun u : Phase => (φ 0 t u).1) := contDiff_fst.comp hφ4
  have hxK : ∀ i, 1 ≤ i → i ≤ 4 → ∀ z : Phase, ‖iteratedFDeriv ℝ i (fun u : Phase => (φ 0 t u).1) z‖ ≤ D := by
    intro i hi1 hi4 z
    have e : (fun u : Phase => (φ 0 t u).1) = (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos) ∘ φ 0 t := rfl
    rw [e]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hφ4.contDiffAt (by exact_mod_cast hi4)).trans ?_
    calc _ ≤ 1 * ‖iteratedFDeriv ℝ i (φ 0 t) z‖ := mul_le_mul_of_nonneg_right hfstn (norm_nonneg _)
      _ ≤ D := by rw [one_mul]; exact hφK i hi1 hi4 z
  have hc : ContDiff ℝ 3 (fun w : Phase => (innerSL ℝ (E f 0 (φ 0 t w).1) : Pos →L[ℝ] ℝ)) :=
    (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ).contDiff.comp ((hE0.of_le (by norm_num)).comp (hx4.of_le (by norm_num)))
  have hcA : ∀ x : Phase, ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun w : Phase => (innerSL ℝ (E f 0 (φ 0 t w).1) : Pos →L[ℝ] ℝ)) x‖ ≤ 6 * D ^ 3 * D := by
    intro x i hi
    have e : (fun w : Phase => (innerSL ℝ (E f 0 (φ 0 t w).1) : Pos →L[ℝ] ℝ))
        = (innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ) ∘ (E f 0 ∘ (fun u : Phase => (φ 0 t u).1)) := rfl
    have hE' : ContDiffAt ℝ 4 (E f 0 ∘ (fun u : Phase => (φ 0 t u).1)) x :=
      (hE0.comp hx4).contDiffAt
    have hE2 : ‖iteratedFDeriv ℝ i (E f 0 ∘ (fun u : Phase => (φ 0 t u).1)) x‖ ≤
        (Nat.factorial i : ℝ) * D * D ^ i := by
      have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := E f 0) (f := fun u : Phase => (φ 0 t u).1)
        (N := 4) hE0 hx4 (by exact_mod_cast (show i ≤ 4 by omega)) x (C := D) (D := D)
        (fun i' hi' => hEK0 i' (by omega) _)
        (fun i' hi1 hi' => by
          rw [show (D : ℝ) ^ i' = D ^ i' from rfl]
          exact (hxK i' hi1 (by omega) x).trans (le_self_pow₀ hD1 (by omega : i' ≠ 0)))
      simpa [mul_assoc] using h
    have h6 : (Nat.factorial i : ℝ) ≤ 6 := by
      interval_cases i <;> norm_num [Nat.factorial]
    have hpw : (Nat.factorial i : ℝ) * D ^ i ≤ 6 * D ^ 3 :=
      mul_le_mul h6 (pow_le_pow_right₀ hD1 hi) (pow_nonneg hD0 _) (by norm_num)
    rw [e]
    calc _ ≤ ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ * ‖iteratedFDeriv ℝ i (E f 0 ∘ (fun u : Phase => (φ 0 t u).1)) x‖ :=
          ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hE' (by exact_mod_cast (show i ≤ 4 by omega))
      _ ≤ 1 * ((Nat.factorial i : ℝ) * D * D ^ i) := mul_le_mul trb_innerSL_le hE2 (norm_nonneg _) zero_le_one
      _ = ((Nat.factorial i : ℝ) * D ^ i) * D := by ring
      _ ≤ (6 * D ^ 3) * D := mul_le_mul_of_nonneg_right hpw hD0
      _ = 6 * D ^ 3 * D := rfl
  have hdx : ContDiff ℝ 3 (fun w : Phase => fderiv ℝ (fun u : Phase => (φ 0 t u).1) w) :=
    hx4.fderiv_right (m := 3) (by norm_num)
  have hdB : ∀ x : Phase, ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun w : Phase => fderiv ℝ (fun u : Phase => (φ 0 t u).1) w) x‖ ≤ D := by
    intro x i hi
    rw [norm_iteratedFDeriv_fderiv]
    exact hxK (i + 1) (by omega) (by omega) x
  refine ⟨hc.clm_comp hdx, fun w j hj => ?_⟩
  exact ex_comp_clm_bound hc hdx (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hD0 3)) hD0) w (hcA w) (hdB w) hj

end ChaosF.Proofs
