module

public import ChaosF.Section9.Proofs.LngCConclusionDyadic
public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section7.Proofs.PthScales

/-! # The high velocity differences in the long-block conclusion -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eH)
open S9 (xD xT)
open Set Classical

theorem lngC_conc_high (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (S : Finset (Fin N)) (x : Fin N → ℝ) (k : ℝ), 0 ≤ k →
      (∀ i ∈ S, x i ≤ sc xD N) →
      (∀ d ∈ Icc (sc (eH - δ) N) (sc xD N),
        ((S.filter fun i => d ≤ x i).card : ℝ) ≤ C * (k * (sc xD N / d))) →
      (∑ i ∈ S.filter (fun i => sc (eH - δ) N ≤ x i), x i) ≤
        (N : ℝ) ^ (-c) * (k * sc xT N) := by
  let p := (xD - (eH - δ)) / Real.log 2
  have hexp : eH - δ ≤ xD := by
    norm_num [eH, xD, eta]
    linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hexp) (Real.log_nonneg (by norm_num))
  obtain ⟨N₀, hlog⟩ := pth_log_small (2 * C * (p + 2)) (1 / 1000) 1 (by norm_num)
  refine ⟨1 / 1000, by norm_num, N₀, ?_⟩
  intro N hN₀ hN S x k hk hx hc
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  let a := sc (eH - δ) N
  let D := sc xD N
  have ha : 0 < a := Real.rpow_pos_of_pos hNp _
  have hD : a ≤ D := Real.rpow_le_rpow_of_exponent_le hN₁ hexp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : Real.log (D / a) / Real.log 2 = p * Real.log N := by
    dsimp only [D, a, p, sc]
    rw [← Real.rpow_sub hNp, Real.log_rpow hNp]
    ring
  let m := ⌈p * Real.log N⌉₊
  have hm : D ≤ (2 : ℝ) ^ m * a := by
    apply (div_le_iff₀ ha).mp
    apply (Real.log_le_log_iff (div_pos (ha.trans_le hD) ha) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ hl2).mp (hratio.trans_le (Nat.le_ceil _))
  have hlogN : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hNp (by linarith)
  have hm_log : (m : ℝ) + 1 ≤ (p + 2) * logScale N := by
    have hceil : (m : ℝ) < p * Real.log N + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hp (Real.log_nonneg hN₁))
    have hlog₁ := st_logScale_one hN
    linarith [mul_le_mul_of_nonneg_left hlogN hp]
  have hsmall : 2 * C * (p + 2) * logScale N ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hNp (1 / 1000 : ℝ))).mp (hlog N hN₀)
    rw [pow_one] at h
    linarith [Real.rpow_nonneg hNp.le (1 / 1000 : ℝ)]
  have hgain : (N : ℝ) ^ (1 / 1000 : ℝ) * D ≤
      (N : ℝ) ^ (-(1 / 1000 : ℝ)) * sc xT N := by
    dsimp only [D, sc]
    rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [xD, xT, eta])
  calc
    _ ≤ ((m : ℝ) + 1) * (2 * C * k * D) :=
      lngC_conc_dyadic S x a D C k ha hD hC.le hk m hm hx hc
    _ ≤ ((p + 2) * logScale N) * (2 * C * k * D) :=
      mul_le_mul_of_nonneg_right hm_log (mul_nonneg (mul_nonneg (by positivity) hk) (ha.le.trans hD))
    _ = (2 * C * (p + 2) * logScale N) * (k * D) := by ring
    _ ≤ (N : ℝ) ^ (1 / 1000 : ℝ) * (k * D) :=
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg hk (ha.le.trans hD))
    _ = k * ((N : ℝ) ^ (1 / 1000 : ℝ) * D) := by ring
    _ ≤ k * ((N : ℝ) ^ (-(1 / 1000 : ℝ)) * sc xT N) := mul_le_mul_of_nonneg_left hgain hk
    _ = _ := by ring

end ChaosF.Proofs
