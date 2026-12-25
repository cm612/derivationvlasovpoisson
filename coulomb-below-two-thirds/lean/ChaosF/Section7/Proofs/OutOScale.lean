module

public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section7.RestartDefs

/-! # Absorbing the outer row error into the restart budget -/

@[expose] public section
namespace ChaosF.Proofs

open S6 S7

private theorem out_o_scale_main {N : ℕ} (hn : 0 < (N : ℝ)) (L : Restart N) (ho : L.Outer) :
    (N : ℝ)*scTau N^4*L.sq/scLam N = (N : ℝ)^(-0.1193265 : ℝ) := by
  have hs : L.sq = (N : ℝ)^(-0.6097915 : ℝ) := by
    rw [Restart.sq, ho.1, Real.sqrt_eq_rpow, charge, sch1, powScale, ← Real.rpow_neg_one,
      ← Real.rpow_add hn, ← Real.rpow_mul hn.le]
    congr 1
    norm_num [eta]
  rw [hs]
  unfold scTau scLam powScale
  nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_sub hn]
  congr 1
  norm_num [eta]

private theorem out_o_scale_tail {N : ℕ} (hn : 0 ≤ (N : ℝ)) :
    scTau N^3 = (N : ℝ)^(-0.300582 : ℝ) := by
  unfold scTau powScale
  rw [← Real.rpow_mul_natCast hn]
  congr 1
  norm_num [eta]

theorem out_o_scale (C : ℝ) (m : ℕ) (hC : 0 < C) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (L : Restart N), L.Outer →
      scTau N*(C*logScale N^m*((N:ℝ)*scTau N^3*L.sq/scLam N + scTau N^2)) ≤ tiny L eta := by
  obtain ⟨n,hn⟩ := pth_log_small C 0.0000575 m (by norm_num)
  refine ⟨max n 1, ?_⟩
  intro N hN L hO
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hlog : 0 ≤ logScale N := Real.log_nonneg (by linarith : 1 ≤ 2*(N:ℝ))
  have hcoef : 0 ≤ C*logScale N^m := mul_nonneg hC.le (pow_nonneg hlog _)
  have hsmall := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (0.0000575 : ℝ))).mp (hn N (by omega))
  have hpow : (N:ℝ)^(-0.300582 : ℝ) ≤ (N:ℝ)^(-0.1193265 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  calc
    _ = C*logScale N^m*((N:ℝ)*scTau N^4*L.sq/scLam N + scTau N^3) := by ring
    _ ≤ C*logScale N^m*(2*(N:ℝ)^(-0.1193265 : ℝ)) := by
      rw [out_o_scale_main hn₀ L hO, out_o_scale_tail hn₀.le]
      exact mul_le_mul_of_nonneg_left (by linarith) hcoef
    _ ≤ ((1/2 : ℝ)*(N:ℝ)^(0.0000575 : ℝ))*(2*(N:ℝ)^(-0.1193265 : ℝ)) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (N:ℝ)^(-0.119269 : ℝ) := by
      calc
        _ = (N:ℝ)^(0.0000575 : ℝ)*(N:ℝ)^(-0.1193265 : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
    _ = tiny L eta := by
      unfold tiny
      rw [hO.1, likelihoodScale_eq]
      unfold sch1 powScale
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
      congr 1
      norm_num [eta]

end ChaosF.Proofs
