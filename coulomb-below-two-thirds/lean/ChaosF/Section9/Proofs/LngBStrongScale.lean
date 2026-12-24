module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: smallness of the strong-group virial budget (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (Pm xD xT xf)
open Set

private lemma lngB_strong_speed {N : ℕ} (hn : (1 : ℝ) ≤ N) {β : ℝ} (hβ : BetaRange β) :
    Real.sqrt (charge N / coreRadius β N) ≤ sc (-130500 * eta) N := by
  have hpos : (0 : ℝ) < N := zero_lt_one.trans_le hn
  unfold charge coreRadius sc
  rw [← Real.rpow_neg_one, ← Real.rpow_sub hpos, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]; linarith [hβ.2])

theorem lngB_strong_scale (P : Pm) (hp : 0 < P.C) (C : ℝ) (hc : 0 < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β, BetaRange β → ∀ t ∈ Icc 0 (2 * sc xT N),
      let k := (P.m₀ : ℝ) + 1
      sc xD N + k * (C * (k ^ 3 * Real.sqrt (charge N / coreRadius β N) +
        k * (k * (sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)))))) ≤
        (5 / 8) * sc xf N := by
  let e := -130500 * eta
  let θ := xf - e
  let k : ℝ := (P.m₀ : ℝ) + 1
  let A := 1 + k * (C * (k ^ 3 + k * (k * (1 + 3 * P.C))))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hθ : 0 < θ := by norm_num [θ, e, xf, eta]
  obtain ⟨N₀, hA⟩ := pth_log_small A θ P.mc hθ
  refine ⟨N₀, ?_⟩
  intro N hlarge hN β hβ t ht
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  let L := logScale N ^ P.mc
  have hL : 1 ≤ L := one_le_pow₀ (st_logScale_one hN)
  have he : 0 < sc e N := Real.rpow_pos_of_pos hn _
  have hf : 0 < sc xf N := Real.rpow_pos_of_pos hn _
  have hθN : 0 < sc θ N := Real.rpow_pos_of_pos hn _
  have hLe : sc e N ≤ L * sc e N := le_mul_of_one_le_left he.le hL
  have hD : sc xD N ≤ L * sc e N :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xD, e, eta])).trans hLe
  have hs : Real.sqrt (charge N / coreRadius β N) ≤ L * sc e N :=
    (lngB_strong_speed hn1 hβ).trans hLe
  have hT : sc xT N ≤ sc e N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, e, eta])
  have htail : (N : ℝ) ^ (-10 : ℝ) ≤ sc e N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [e, eta])
  have ht' : t + (N : ℝ) ^ (-10 : ℝ) ≤ 3 * sc e N := by linarith [ht.2]
  have hLc : 0 ≤ P.Lc N := mul_nonneg hp.le (zero_le_one.trans hL)
  have hrow : P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)) ≤ (P.C * L) * (3 * sc e N) :=
    mul_le_mul_of_nonneg_left ht' hLc
  have hprod : sc θ N * sc e N = sc xf N := by
    unfold sc
    rw [← Real.rpow_add hn]
    congr 1
    dsimp [θ]
    ring
  have hAL : A * L ≤ 1 / 2 * sc θ N := (div_le_iff₀ hθN).mp (hA N hlarge)
  change sc xD N + k * (C * (k ^ 3 * Real.sqrt (charge N / coreRadius β N) +
    k * (k * (sc xD N + P.Lc N * (t + (N : ℝ) ^ (-10 : ℝ)))))) ≤ (5 / 8) * sc xf N
  calc
    _ ≤ L * sc e N + k * (C * (k ^ 3 * (L * sc e N) +
        k * (k * (L * sc e N + (P.C * L) * (3 * sc e N))))) := by
      refine add_le_add hD (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc.le) hk)
      refine add_le_add (mul_le_mul_of_nonneg_left hs (pow_nonneg hk _)) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hD hrow) hk) hk
    _ = (A * L) * sc e N := by dsimp only [A]; ring
    _ ≤ (1 / 2 * sc θ N) * sc e N := mul_le_mul_of_nonneg_right hAL he.le
    _ = 1 / 2 * sc xf N := by rw [mul_assoc, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hf.le

#print axioms lngB_strong_scale

end ChaosF.Proofs
