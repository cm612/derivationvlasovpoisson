module

public import ChaosF.Section9.Proofs.LngCScales
public import ChaosF.Section9.Proofs.LngCSlabs
public import ChaosF.Section7.Proofs.PthScales

/-! The total weight budget for the long-interval slabs (L10620–10655). -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (Pm xT lp_sc_pos)
open Set
open scoped BigOperators

/-- Sum a uniform slab weight bound and account for the two speed ranges. -/
theorem lngC_budget {N : ℕ} (hN : 2 ≤ N) {z U t k s L M : ℝ} (hz : 0 < z) (hU : 0 < U)
    (ht : t ∈ Icc 0 (2 * sc xT N)) (hk : 0 ≤ k) (hs : 0 ≤ s) (hL : 0 ≤ L) (hM : 3 * L ≤ M)
    (w : Fin (lngC_slabCount t (sc (xT - z) N / max 1 U)) → ℝ)
    (hw : ∀ j, w j ≤ L * (k * s / U)) :
    ∑ j, w j ≤ M * (k * s * sc z N / min 1 U) := by
  let a := lngC_slabLen N z U
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have ha : 0 < a := lngC_slabLen_pos hN z U
  have hsmall : sc (-z) N ≤ 1 := by
    unfold sc
    rw [← Real.rpow_zero (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have haT : a ≤ sc xT N :=
    (lngC_slabLen_le hN z U).trans (mul_le_of_le_one_left (lp_sc_pos hNr xT).le hsmall)
  have hcount := (lngC_slab_bounds ha haT ht.1 ht.2).2
  have hscale : sc (xT - z) N * sc z N = sc xT N := by
    unfold sc
    rw [← Real.rpow_add hNpos, sub_add_cancel]
  have hratio : 3 * sc xT N / a = 3 * sc z N * max 1 U := by
    dsimp only [a, lngC_slabLen]
    rw [div_div_eq_mul_div]
    apply (div_eq_iff (lp_sc_pos hNr (xT - z)).ne').2
    rw [← hscale]
    ring
  have hloc : 0 ≤ L * (k * s / U) := mul_nonneg hL (div_nonneg (mul_nonneg hk hs) hU.le)
  have htarget : 0 ≤ k * s * sc z N / min 1 U :=
    div_nonneg (mul_nonneg (mul_nonneg hk hs) (lp_sc_pos hNr z).le) (le_min zero_le_one hU.le)
  change ∑ j : Fin (lngC_slabCount t a), w j ≤ M * (k * s * sc z N / min 1 U)
  calc
    _ ≤ ∑ _j : Fin (lngC_slabCount t a), L * (k * s / U) := Finset.sum_le_sum fun j _ => hw j
    _ = (lngC_slabCount t a : ℝ) * (L * (k * s / U)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (3 * sc xT N / a) * (L * (k * s / U)) := mul_le_mul_of_nonneg_right hcount hloc
    _ = (3 * L) * (k * s * sc z N / min 1 U) := by
      rw [hratio]
      by_cases h : U ≤ 1
      · rw [max_eq_left h, min_eq_right h]; ring
      · have h' : 1 ≤ U := le_of_lt (lt_of_not_ge h)
        rw [max_eq_right h', min_eq_left h', div_one]
        field_simp [hU.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hM htarget

/-- The slab-count constant and a fixed logarithmic loss fit inside `P.Lv` for large `N`. -/
theorem lngC_budget_log (P : Pm) (hκ : 0 < P.κ) (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 3 * C * logScale N ^ m ≤ P.Lv N := by
  obtain ⟨N₀, hN₀⟩ := pth_log_small (3 * C) (P.κ / 20) m (by positivity)
  refine ⟨N₀, fun N hlarge hN => ?_⟩
  have hpow : 0 < P.Lv N := lp_sc_pos (by exact_mod_cast hN) (P.κ / 20)
  exact (div_le_one₀ hpow).1 ((hN₀ N hlarge).trans (by norm_num))

end ChaosF.Proofs
