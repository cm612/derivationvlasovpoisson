module

public import RieszChaos.ProofsB.Zero.ZflFlow

/-! # Propagation of flatness: `flat_propagation` (PLAN-ZERO Z1). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- Faà di Bruno with a pointwise weight: if `‖D^i g (Φ z)‖ ≤ C` for `1 ≤ i ≤ n` and
`‖D^i Φ z‖ ≤ D^i`, then `‖D^n (g ∘ Φ) z‖ ≤ n! C D^n`. Only the value at `Φ z` enters, so `C` may
depend on `z`. The order-zero term is removed by subtracting the constant `g (Φ z)`. -/
theorem zfl_faa_weighted {g : Phase → ℝ} {Φ : Phase → Phase} {n : ℕ}
    (hg : ContDiff ℝ (n : WithTop ℕ∞) g) (hΦ : ContDiff ℝ (n : WithTop ℕ∞) Φ) (z : Phase)
    {C D : ℝ} (hC0 : 0 ≤ C) (hn : 1 ≤ n)
    (hCi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g (Φ z)‖ ≤ C)
    (hDi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Φ z‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun w => g (Φ w)) z‖ ≤ (Nat.factorial n : ℝ) * C * D ^ n := by
  let c : ℝ := g (Φ z)
  have hgc : ContDiff ℝ (n : WithTop ℕ∞) (fun w : Phase => g w - c) :=
    hg.sub contDiff_const
  have hmain := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := fun w : Phase => g w - c) (f := Φ)
    (n := n) (N := (n : WithTop ℕ∞)) hgc hΦ le_rfl z (C := C) (D := D)
    (fun i hin => by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        simp [c, hC0]
      · rw [iteratedFDeriv_sub_const hpos c]
        exact hCi i hpos hin)
    (fun i hi hin => hDi i hi hin)
  have hsub : iteratedFDeriv ℝ n (fun w : Phase => g (Φ w) - c) =
      iteratedFDeriv ℝ n (fun w : Phase => g (Φ w)) :=
    iteratedFDeriv_sub_const (by omega) c
  simpa [Function.comp_def, hsub] using hmain

/-- **Propagation of flatness.** For a flat profile, every positive-order phase derivative of
`f t` (`t ∈ [0,T+1]`) is bounded by a constant times `f t ^ (1-ell)`. -/
theorem flat_propagation {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) (n : ℕ) (hn : 0 < n) (ell : ℝ) (hl : ell ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z,
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C * f t z ^ (1 - ell) := by
  have hn1 : 1 ≤ n := hn
  obtain ⟨φ, hφchar, hφflow, hcdΦ, K, hK0, hK⟩ := zfl_flow_bound hα h (j := n) hn1
  -- constants of the derivatives of `f 0`
  have hCex : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ w : Phase, 0 < k →
      ‖iteratedFDeriv ℝ k (f 0) w‖ ≤ Ck * f 0 w ^ (1 - ell) := by
    intro k
    by_cases hk : 0 < k
    · obtain ⟨Ck, hCk0, hCk⟩ := h.flat k hk ell hl
      exact ⟨Ck, hCk0, fun w _ => hCk w⟩
    · exact ⟨0, le_rfl, fun w hk' => absurd hk' hk⟩
  choose Cf hCf0 hCf using hCex
  let Cmax : ℝ := ∑ k ∈ Finset.range (n + 1), Cf k
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg (fun k _ => hCf0 k)
  have hCle : ∀ k, k ≤ n → Cf k ≤ Cmax := by
    intro k hk
    exact Finset.single_le_sum (f := Cf) (fun k _ => hCf0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  let D : ℝ := K + 1
  have hD1 : 1 ≤ D := by
    dsimp [D]
    linarith
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  refine ⟨(Nat.factorial n : ℝ) * Cmax * D ^ n, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCmax0) (pow_nonneg (by linarith) _)
  intro t ht z
  have hfun : f t = fun w => f 0 (φ 0 t w) := funext fun w =>
    zfl_density_flow hα h hφchar hφflow ht w
  have hg : ContDiff ℝ (n : WithTop ℕ∞) (f 0) :=
    (h.schwartz.contDiff 0 h0).of_le (by exact_mod_cast le_top)
  have hnn : 0 ≤ f 0 (φ 0 t z) := h.nonnegative 0 h0 _
  have hCi : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (f 0) (φ 0 t z)‖ ≤ Cmax * f 0 (φ 0 t z) ^ (1 - ell) := by
    intro i hi hin
    have hr : 0 ≤ f 0 (φ 0 t z) ^ (1 - ell) := Real.rpow_nonneg hnn _
    calc ‖iteratedFDeriv ℝ i (f 0) (φ 0 t z)‖ ≤ Cf i * f 0 (φ 0 t z) ^ (1 - ell) :=
          hCf i (φ 0 t z) (by omega)
      _ ≤ Cmax * f 0 (φ 0 t z) ^ (1 - ell) := mul_le_mul_of_nonneg_right (hCle i hin) hr
  have hDi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun w => φ 0 t w) z‖ ≤ D ^ i := by
    intro i hi hin
    have hK' := hK t ht z i hi hin
    have hDle : D ≤ D ^ i := le_self_pow₀ hD1 (by omega)
    have hKD : K ≤ D := by
      dsimp [D]
      linarith
    exact hK'.trans (hKD.trans hDle)
  have hmain := zfl_faa_weighted (g := f 0) (Φ := fun w => φ 0 t w) (n := n) hg (hcdΦ t ht) z
    (C := Cmax * f 0 (φ 0 t z) ^ (1 - ell)) (D := D)
    (mul_nonneg hCmax0 (Real.rpow_nonneg hnn _)) hn1 hCi hDi
  rw [hfun]
  dsimp only
  calc ‖iteratedFDeriv ℝ n (fun w => f 0 (φ 0 t w)) z‖
      ≤ (Nat.factorial n : ℝ) * (Cmax * f 0 (φ 0 t z) ^ (1 - ell)) * D ^ n := hmain
    _ = ((Nat.factorial n : ℝ) * Cmax * D ^ n) * f 0 (φ 0 t z) ^ (1 - ell) := by ring

end RieszChaos
