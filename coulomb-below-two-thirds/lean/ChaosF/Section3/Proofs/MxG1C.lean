module

public import ChaosF.Section3.Proofs.MxG1B2

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The test field `E(v) = Γ(v) • J(v)`. -/
noncomputable def mx_E (vs W : ℝ) (M : ℕ) (v : Pos) : Pos := mx_Gam vs W M v • mx_J W v

theorem mx_Ef_sym (M : ℕ) : ∃ Cf : ℝ, ∀ (vs W : ℝ), 0 < W → 0 ≤ vs →
    mx_Sym Cf W (fun v => mx_Gam vs W M v * mx_c W v) := by
  obtain ⟨CΓ, hΓ⟩ := mx_Gam_sym M
  obtain ⟨K, hK⟩ := mx_Sym_rpow (-1) (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1)
  refine ⟨8 * CΓ * K, fun vs W hW hvs => ?_⟩
  have hc : mx_Sym K W (mx_c W) := by
    have e : mx_c W = fun v : Pos => (W ^ 2 + ‖v‖ ^ 2) ^ (-1 : ℝ) :=
      funext fun v => by unfold mx_c; rw [Real.rpow_neg_one]
    rw [e]
    exact hK W _ hW (mx_Sym_base hW)
  exact mx_Sym_mul hW (hΓ vs W hW hvs) hc

theorem mx_E_eq_smul (vs W : ℝ) (M : ℕ) :
    mx_E vs W M = fun y => (mx_Gam vs W M y * mx_c W y) • y := by
  funext y
  unfold mx_E mx_J
  rw [smul_smul]

theorem mx_E_bound (M : ℕ) : ∃ C : ℝ, ∀ (vs W : ℝ) (v : Pos), 0 < W → 0 ≤ vs → ∀ m : ℕ, m ≤ 3 →
    ‖iteratedFDeriv ℝ m (mx_E vs W M) v‖ ≤ C * mx_Gam vs W M v * √(mx_c W v) ^ (m + 1) := by
  obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
  refine ⟨8 * Cf, fun vs W v hW hvs m hm => ?_⟩
  have hS := hCf vs W hW hvs
  have hCf0 : 0 ≤ Cf := hS.1
  have hFc : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_Gam vs W M y * mx_c W y) := hS.2.1
  have hs : 0 < √(W ^ 2 + ‖v‖ ^ 2) := mx_scale_pos hW v
  have hs2 : √(W ^ 2 + ‖v‖ ^ 2) ^ 2 = W ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hc_eq : mx_c W v = (√(W ^ 2 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    rw [hs2]
    rfl
  have hsq : √(mx_c W v) = (√(W ^ 2 + ‖v‖ ^ 2))⁻¹ := by
    unfold mx_c
    rw [Real.sqrt_inv]
  have hg0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc0 : 0 < mx_c W v := by unfold mx_c; positivity
  have hid : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => y) := contDiff_id
  rw [mx_E_eq_smul]
  have hLeib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hFc hid v (n := m) (by exact_mod_cast le_top)
  refine le_trans hLeib ?_
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => mx_Gam vs W M y * mx_c W y) v‖ *
        ‖iteratedFDeriv ℝ (m - i) (fun y : Pos => y) v‖ ≤
      (m.choose i : ℝ) * (Cf * (mx_Gam vs W M v * mx_c W v) * √(W ^ 2 + ‖v‖ ^ 2) *
        (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : ‖iteratedFDeriv ℝ i (fun y => mx_Gam vs W M y * mx_c W y) v‖ ≤
        Cf * (mx_Gam vs W M v * mx_c W v) * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ :=
      hS.2.2.2 v i (by omega)
    have h2 : ‖iteratedFDeriv ℝ (m - i) (fun y : Pos => y) v‖ ≤
        √(W ^ 2 + ‖v‖ ^ 2) * (√(W ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹ := by
      obtain h | h | h : m - i = 0 ∨ m - i = 1 ∨ 2 ≤ m - i := by omega
      · rw [h, norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one]
        have := Real.sqrt_le_sqrt (show ‖v‖ ^ 2 ≤ W ^ 2 + ‖v‖ ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (norm_nonneg _)] at this
      · rw [h]
        refine le_trans (mx_id_norm_one v) (le_of_eq ?_)
        rw [pow_one, mul_inv_cancel₀ hs.ne']
      · rw [mx_id_norm_two (m - i) h v]
        positivity
    have hpow : (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ * (√(W ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹ =
        (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by
      rw [← mul_inv, ← pow_add, Nat.add_sub_cancel' hi']
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc _ ≤ (Cf * (mx_Gam vs W M v * mx_c W v) * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹) *
          (√(W ^ 2 + ‖v‖ ^ 2) * (√(W ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by
          have e : (Cf * (mx_Gam vs W M v * mx_c W v) * (√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹) *
              (√(W ^ 2 + ‖v‖ ^ 2) * (√(W ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹) =
              Cf * (mx_Gam vs W M v * mx_c W v) * √(W ^ 2 + ‖v‖ ^ 2) *
                ((√(W ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ * (√(W ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹) := by ring
          rw [e, hpow]
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]
  have hC2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [hC2]
  have h8 : (2 : ℝ) ^ m ≤ 8 := by
    interval_cases m <;> norm_num
  have hnn : 0 ≤ Cf * (mx_Gam vs W M v * mx_c W v) * √(W ^ 2 + ‖v‖ ^ 2) *
      (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by
    have := hS.1
    positivity
  have h8' := mul_le_mul_of_nonneg_right h8 hnn
  refine le_trans h8' (le_of_eq ?_)
  rw [hsq, hc_eq]
  have hsne : √(W ^ 2 + ‖v‖ ^ 2) ≠ 0 := hs.ne'
  have hfin : (√(W ^ 2 + ‖v‖ ^ 2) ^ 2)⁻¹ * √(W ^ 2 + ‖v‖ ^ 2) *
      (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ = (√(W ^ 2 + ‖v‖ ^ 2))⁻¹ ^ (m + 1) := by
    rw [inv_pow, pow_succ]
    field_simp
    try ring
  calc _ = 8 * Cf * mx_Gam vs W M v * ((√(W ^ 2 + ‖v‖ ^ 2) ^ 2)⁻¹ * √(W ^ 2 + ‖v‖ ^ 2) *
        (√(W ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹) := by ring
    _ = _ := by rw [hfin]

end ChaosF.Proofs
