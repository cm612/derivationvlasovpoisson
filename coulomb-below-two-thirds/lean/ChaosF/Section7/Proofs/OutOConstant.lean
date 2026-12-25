module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthScales

/-! # Absorbing the constant displacement on the outer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7

theorem out_o_const_scale (C : ℝ) (m : ℕ) :
    ∃ n : ℕ, ∀ N ≥ n,
      C*logScale N^m*((N : ℝ)*scTau N^4*scRf N) ≤ (N : ℝ)^(-eta)*likelihoodScale N := by
  obtain ⟨n, hsmall⟩ := pth_log_small C 0.003 m (by norm_num)
  refine ⟨max 1 n, fun N hN => ?_⟩
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast ((le_max_left 1 n).trans hN)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hpow : (N : ℝ) * scTau N^4 * scRf N = (N : ℝ)^(0.097305 : ℝ) := by
    unfold scTau scRf powScale
    nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_mul_natCast hn₀.le, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    norm_num [eta]
  have hsmall' := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (0.003 : ℝ))).mp (hsmall N (by omega))
  calc
    _ ≤ (N : ℝ)^(0.003 : ℝ) * (N : ℝ)^(0.097305 : ℝ) := by
      rw [hpow]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn₀.le _)
      exact hsmall'.trans (mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) (by norm_num))
    _ = (N : ℝ)^(0.100305 : ℝ) := by rw [← Real.rpow_add hn₀]; norm_num
    _ ≤ (N : ℝ)^(-eta)*likelihoodScale N := by
      rw [likelihoodScale, ← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])

theorem out_o_constant (C : ℝ) (m : ℕ) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (F : Pred) (L : Restart N) (b : Bool)
      (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N)), L.Outer →
      (∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
          Tw F L b Z (Icc L.I.b L.T') i k ≤ C*logScale N^m*(N*scTau N^3)) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N * ∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
          Tw F L b Z (Icc L.I.b L.T') i k * (L.I.h * scRf N) ≤ tiny L eta := by
  obtain ⟨n, hscale⟩ := out_o_const_scale C m
  refine ⟨max 1 n, ?_⟩
  intro N hN F L b Z y κ S hOuter hBound z hz
  let A := ∑ i ∈ S, ∑ j ∈ S.erase i,
    Ww F L b Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 ≤ L.I.h := by rw [hOuter.1]; exact Real.rpow_nonneg hn.le _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hRf : 0 ≤ scRf N := Real.rpow_nonneg hn.le _
  calc
    _ = scTau N * (A * (L.I.h * scRf N)) := by simp only [A, Finset.sum_mul, mul_assoc]
    _ ≤ scTau N * ((C*logScale N^m*(N*scTau N^3)) * (L.I.h * scRf N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBound z hz) (mul_nonneg hh hRf)) hτ
    _ = (C*logScale N^m*((N : ℝ)*scTau N^4*scRf N))*L.I.h := by ring
    _ ≤ ((N : ℝ)^(-eta)*likelihoodScale N)*L.I.h :=
      mul_le_mul_of_nonneg_right (hscale N (by omega)) hh
    _ = tiny L eta := by unfold tiny; ring

end ChaosF.Proofs
