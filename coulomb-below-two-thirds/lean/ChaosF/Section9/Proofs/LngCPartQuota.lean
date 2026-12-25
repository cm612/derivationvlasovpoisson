module

public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! Choose integer quotas for the sampled partner lists. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc ep)
open S9

private lemma lngC_part_quota_log {N : ℕ} (hN : 2 ≤ N) :
    let m := ⌈4*logScale N⌉₊
    N < 2^m ∧ (m:ℝ) ≤ 5*logScale N := by
  intro m
  have hL := st_logScale_one hN
  have hm : 4*logScale N ≤ (m:ℝ) := Nat.le_ceil _
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.log (N:ℝ) < logScale N :=
    Real.log_lt_log hN₀ (show (N:ℝ) < 2*(N:ℝ) by linarith)
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (N:ℝ) < (2:ℝ)^m := by
    apply (Real.log_lt_log_iff hN₀ (by positivity)).mp
    rw [Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    linarith
  refine ⟨by exact_mod_cast hpow, ?_⟩
  have hu : (m:ℝ) < 4*logScale N + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

theorem lngC_part_quota (P : Pm) (hP : 0<P.C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ M x : ℝ, M ≤ ep → 0 ≤ x →
      ∃ k Ω m : ℕ, P.C*likelihoodScale N ≤ (Ω:ℝ) ∧ 0<Ω ∧ N < 2^m ∧
        ((2*m*k:ℕ):ℝ) ≤ sc (ep-M+x+200*lngC_part_δ) N ∧
        ∀ n : ℕ, sc (M-x-110*lngC_part_δ) N ≤ (n:ℝ) → Ω ≤ k*n := by
  let d := lngC_part_δ
  have hd : 0 < d := lngC_part_δ_pos
  obtain ⟨N₁, h₁⟩ := pth_log_small 20 (50*d) 1 (by positivity)
  obtain ⟨N₂, h₂⟩ := pth_log_small (P.C + 1) (40*d) 0 (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN₀ hN M x hM hx
  let e := ep-M+x+150*d
  let k := ⌈sc e N⌉₊
  let Ω := ⌈P.C*likelihoodScale N⌉₊
  let m := ⌈4*logScale N⌉₊
  have hΩ : P.C*likelihoodScale N ≤ (Ω:ℝ) := Nat.le_ceil _
  have hlik : likelihoodScale N = sc ep N := rfl
  have hlik₀ : 0 < likelihoodScale N := dps_sc_pos hN ep
  have hlik₁ : 1 ≤ likelihoodScale N := lngC_part_one hN (by norm_num [ep, eta])
  have hΩ₀ : 0 < Ω := by
    have h : (0:ℝ) < Ω := (mul_pos hP hlik₀).trans_le hΩ
    exact_mod_cast h
  have hk : sc e N ≤ (k:ℝ) := Nat.le_ceil _
  have hsc : 1 ≤ sc e N := lngC_part_one hN (by dsimp only [e]; linarith)
  have hk' : (k:ℝ) ≤ 2*sc e N := by
    have hu : (k:ℝ) < sc e N + 1 := Nat.ceil_lt_add_one (dps_sc_pos hN e).le
    linarith
  obtain ⟨hm, hm'⟩ := lngC_part_quota_log hN
  refine ⟨k, Ω, m, hΩ, hΩ₀, hm, ?_, ?_⟩
  · have hL := h₁ N ((le_max_left _ _).trans hN₀)
    rw [pow_one] at hL
    have hL' : 20*logScale N ≤ sc (50*d) N :=
      (div_le_one₀ (dps_sc_pos hN (50*d))).mp (hL.trans (by norm_num))
    push_cast
    calc
      _ ≤ 2 * (5*logScale N) * (2*sc e N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num)) hk' (Nat.cast_nonneg _)
          (by positivity [st_logScale_one hN])
      _ = (20*logScale N) * sc e N := by ring
      _ ≤ _ := lngC_part_absorb hN hL' (by dsimp only [e, d]; linarith)
  · intro n hn
    have hC := h₂ N ((le_max_right _ _).trans hN₀)
    rw [pow_zero, mul_one] at hC
    have hC' : P.C+1 ≤ sc (40*d) N :=
      (div_le_one₀ (dps_sc_pos hN (40*d))).mp (hC.trans (by norm_num))
    have hu : (Ω:ℝ) < P.C*likelihoodScale N + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hP.le hlik₀.le)
    have h : (Ω:ℝ) ≤ (k:ℝ)*n := by
      calc
        _ ≤ (P.C+1)*likelihoodScale N := by linarith
        _ ≤ sc (40*d) N * sc ep N := by rw [hlik]; exact mul_le_mul_of_nonneg_right hC' (dps_sc_pos hN _).le
        _ = sc e N * sc (M-x-110*d) N := by
          simp only [lngC_part_mul hN]
          apply congrArg (fun y => sc y N)
          dsimp only [e]
          ring
        _ ≤ _ := mul_le_mul hk hn (dps_sc_pos hN _).le (Nat.cast_nonneg _)
    exact_mod_cast h

end ChaosF.Proofs
