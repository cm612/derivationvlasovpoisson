module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Error margins and uniform logarithmic costs for the inner step -/

@[expose] public section
namespace ChaosF.Proofs

theorem out_inner_small (B : ℝ) (hB : 0 < B) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      (N : ℝ)^(-eta) ≤ 1/8 ∧
      Step.regErr (B * logScale N ^ m) N ≤ (N : ℝ)^(-eta) * scd N ∧
      B * logScale N ^ m * powScale (-20700) N ≤ (N : ℝ)^(-eta) := by
  obtain ⟨n₁,h₁⟩ := cap_small_power eta (1/8) (by norm_num [eta]) (by norm_num)
  obtain ⟨n₂,h₂⟩ := pth_log_small (2*B) (20760*eta) m (by norm_num [eta])
  obtain ⟨n₃,h₃⟩ := pth_log_small B (20699*eta) m (by norm_num [eta])
  refine ⟨max n₁ (max n₂ n₃), fun N hN hN2 => ⟨h₁ N (by omega), ?_⟩⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hL : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_nonneg
    nlinarith
  have hH : 0 < scH N := Real.rpow_pos_of_pos hn _
  have hds : scH N ≤ scds N := by
    unfold scH scds powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  constructor
  · have hb := (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp ((h₂ N (by omega)).trans
        (show (1:ℝ)/2 ≤ 1 by norm_num))
    rw [one_mul] at hb
    unfold Step.regErr
    calc
      _ ≤ B * logScale N ^ m * (scH N * (2 * scds N)) := by gcongr; linarith
      _ = (2*B) * logScale N ^ m * (scH N * scds N) := by ring
      _ ≤ (N:ℝ)^(20760*eta) * (scH N * scds N) :=
        mul_le_mul_of_nonneg_right hb (mul_nonneg hH.le (hH.le.trans hds))
      _ = _ := by
        unfold scH scds scd powScale
        rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
        congr 1
        norm_num [eta]
  · have hb := (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp ((h₃ N (by omega)).trans
        (show (1:ℝ)/2 ≤ 1 by norm_num))
    rw [one_mul] at hb
    refine (mul_le_mul_of_nonneg_right hb (show 0 ≤ powScale (-20700) N from
      (Real.rpow_pos_of_pos hn _).le)).trans_eq ?_
    unfold powScale
    rw [← Real.rpow_add hn]
    congr 1
    norm_num [eta]

theorem out_inner_budget (L B D A : ℝ) (hL : 1 ≤ L) (hB : 0 < B) (hD : 0 < D)
    (hA : 0 < A) (m k l r : ℕ) :
    let C := 3*(2*(B+(r:ℝ)*(4*D+2*A))+D)+B+D
    let t := m+k+l+2
    B*L^m ≤ C*L^t ∧ D*L^k ≤ C*L^t ∧
    3*((1+L^2)*(B*L^m+(r:ℝ)*(4*(D*L^k)+2*(A*L^l)))+D*L^k) ≤ C*L^t := by
  intro C t
  have hL0 := zero_le_one.trans hL
  have hC : 0 ≤ 3*(2*(B+(r:ℝ)*(4*D+2*A))+D) := by positivity
  have hB' : B*L^m ≤ C*L^t := by
    have : B ≤ C := by unfold C; linarith
    exact mul_le_mul this (pow_le_pow_right₀ hL (by unfold t; omega)) (by positivity) (hB.le.trans this)
  have hD' : D*L^k ≤ C*L^t := by
    have : D ≤ C := by unfold C; linarith
    exact mul_le_mul this (pow_le_pow_right₀ hL (by unfold t; omega)) (by positivity) (hD.le.trans this)
  refine ⟨hB', hD', ?_⟩
  calc
    _ ≤ 3*((2*L^2)*(B*L^(m+k+l)+(r:ℝ)*(4*(D*L^(m+k+l))+2*(A*L^(m+k+l))))+D*L^t) := by
      have hsq : 1+L^2 ≤ 2*L^2 := by nlinarith
      unfold t
      gcongr <;> omega
    _ = 3*(2*(B+(r:ℝ)*(4*D+2*A))+D)*L^t := by
      unfold t
      rw [pow_add L (m+k+l)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)

end ChaosF.Proofs
