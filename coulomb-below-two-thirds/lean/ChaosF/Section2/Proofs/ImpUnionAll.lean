module

public import ChaosF.Section2.Proofs.ImpUnion

/-! # Part F, Section 2: the union over the dyadic pieces (file ImpUnionAll)

`iu_Good` is the bound of `iv_piece` for one dyadic piece `(m,k)`, written for `id_int`.  `iv_all` intersects the events
of `iv_piece` over all pieces `1 ≤ m ≤ iu_n N`, `k < 2^m` (at most `iu_n N * 2^(iu_n N)` of them) and the event of the near
field `in_near` on the whole step `(a, b)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The six bounds of `iv_piece` for the dyadic piece `(m,k)` of the step `a → b`, in the `id_int` form. -/
def iu_Good (χ ζ : ℝ → ℝ) (β δd δh : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) {N : ℕ}
    (Sf : Finset (Fin N)) (Λ : ℝ) (m k : ℕ) (Z : Fin N → Phase) : Prop :=
  (∀ i, ‖id_int (fun u => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u
      (fun j => φ u a (Z j)) Sf i) a b m k‖ ≤
      Λ * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) * ((1 / 2 : ℝ) ^ m * |b - a|)) ∧
  (∑ i, ‖id_int (fun u => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u
      (fun j => φ u a (Z j)) Sf i) a b m k‖ ^ 2 ≤ Λ * logScale N ^ 3 * ((1 / 2 : ℝ) ^ m * |b - a|)) ∧
  (∀ i, ‖id_int (fun u => outRow (outForce χ ζ (coreRadius β N) (iv_r N)) f u
      (fun j => φ u a (Z j)) Sf i) a b m k‖ ≤ Λ * iv_r N * ((1 / 2 : ℝ) ^ m * |b - a|)) ∧
  (∀ i, ‖id_int (fun u => outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b
      (iv_ell N δh) u Z Sf i) a b m k‖ ≤
      Λ * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) * ((1 / 2 : ℝ) ^ m * |b - a|)) ∧
  (∑ i, ‖id_int (fun u => outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b
      (iv_ell N δh) u Z Sf i) a b m k‖ ^ 2 ≤ Λ * logScale N ^ 3 * ((1 / 2 : ℝ) ^ m * |b - a|)) ∧
  (∀ i, ‖id_int (fun u => outRowTerminal (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b
      (iv_ell N δh) u Z Sf i) a b m k‖ ≤ Λ * iv_r N * ((1 / 2 : ℝ) ^ m * |b - a|))

/-- `(1/2)^m` times the piece top point stays below one. -/
lemma iu_w_le {m k : ℕ} (hk : k < 2 ^ m) : ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 1 := by
  have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
    have : k + 1 ≤ 2 ^ m := hk
    exact_mod_cast this
  calc ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The two endpoints of a dyadic piece, in increasing order, lie in `[0,T]`. -/
lemma iu_minmax_mem {T x y : ℝ} (hx : x ∈ Icc (0 : ℝ) T) (hy : y ∈ Icc (0 : ℝ) T) :
    min x y ∈ Icc (0 : ℝ) T ∧ max x y ∈ Icc (0 : ℝ) T :=
  ⟨⟨le_min hx.1 hy.1, (min_le_left x y).trans hx.2⟩, ⟨(le_max_of_le_left hx.1), max_le hx.2 hy.2⟩⟩

/-- Scalars of the cut radii: `0 < d`, `d ≤ r`, `0 < r ≤ 1`, for `d = N^(-δd)` and `r = iv_r N`. -/
lemma iu_dr {δd δh : ℝ} (hexp : ExteriorExponents (100315 * eta) δd δh) {N : ℕ} (hN : 2 ≤ N) :
    0 < (N : ℝ) ^ (-δd) ∧ (N : ℝ) ^ (-δd) ≤ iv_r N ∧ 0 < iv_r N ∧ iv_r N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hθ : (0 : ℝ) < 100315 * eta := hexp.theta_pos
  have hθ1 : (100315 * eta : ℝ) ≤ 1 := by linarith [hexp.pp]
  have hd : (0 : ℝ) < (N : ℝ) ^ (-δd) := Real.rpow_pos_of_pos hNpos _
  have hdpq : ((N : ℝ) ^ (-δd)) ^ 3 ≤ likelihoodScale N * charge N :=
    xf_dpq N _ δd (by omega) hθ (by linarith [hexp.d_le])
  have hp : (0 : ℝ) < likelihoodScale N := Real.rpow_pos_of_pos hNpos _
  have hr0 : 0 < iv_r N := by
    unfold iv_r ChaosF.scD
    exact mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hp _)
  have hr3 : iv_r N ^ 3 = likelihoodScale N * charge N := iv_r_cube (by omega)
  have hpN : likelihoodScale N ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 hθ1
    rwa [Real.rpow_one] at h
  have hpq1 : likelihoodScale N * charge N ≤ 1 := by
    rw [iv_charge, ← div_eq_mul_inv, div_le_one hNpos]
    exact hpN
  refine ⟨hd, ?_, hr0, ?_⟩
  · exact (pow_le_pow_iff_left₀ hd.le hr0.le (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [hr3]; exact hdpq)
  · exact (pow_le_one_iff_of_nonneg hr0.le (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [hr3]; exact hpq1)

/-- The near-field constants: `4 C L^K h (r + 22 q/d²) ≤ Λ L^(K+1) h (r + q/d²)` for `Λ ≥ 88 C`, `L ≥ 1`. -/
lemma iu_near_conv {C Λ L h r q X : ℝ} {K : ℕ} (hC : 0 ≤ C) (hΛ : 88 * C ≤ Λ) (hL : 1 ≤ L) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hX : 0 ≤ X) :
    4 * (C * L ^ K) * (h * (r + 22 * q / X)) ≤ Λ * L ^ (K + 1) * (h * (r + q / X)) := by
  have hZ : 0 ≤ L ^ K := pow_nonneg (by linarith) K
  have hLK : L ^ K ≤ L ^ (K + 1) := by
    rw [pow_succ]; exact le_mul_of_one_le_right hZ hL
  have hY : 0 ≤ h * (r + q / X) := mul_nonneg hh (add_nonneg hr (div_nonneg hq hX))
  have hT : h * (r + 22 * q / X) ≤ 22 * (h * (r + q / X)) := by
    have e1 : 22 * (h * (r + q / X)) = 22 * h * r + 22 * h * (q / X) := by ring
    have e2 : h * (r + 22 * q / X) = h * r + 22 * (h * (q / X)) := by
      rw [mul_add, show h * (22 * q / X) = 22 * (h * (q / X)) by ring]
    have : 0 ≤ h * r := mul_nonneg hh hr
    have : 0 ≤ h * (q / X) := mul_nonneg hh (div_nonneg hq hX)
    nlinarith
  have hCZ : 0 ≤ C * L ^ K := mul_nonneg hC hZ
  calc 4 * (C * L ^ K) * (h * (r + 22 * q / X)) ≤ 4 * (C * L ^ K) * (22 * (h * (r + q / X))) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 88 * C * L ^ K * (h * (r + q / X)) := by ring
    _ ≤ Λ * L ^ K * (h * (r + q / X)) := by
        apply mul_le_mul_of_nonneg_right _ hY
        exact mul_le_mul_of_nonneg_right hΛ hZ
    _ ≤ Λ * L ^ (K + 1) * (h * (r + q / X)) := by
        apply mul_le_mul_of_nonneg_right _ hY
        apply mul_le_mul_of_nonneg_left hLK
        linarith

end ChaosF.Proofs
