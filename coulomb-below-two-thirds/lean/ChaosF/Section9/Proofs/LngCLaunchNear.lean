module

public import ChaosF.Section9.Proofs.TubeGrid
public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.GtEdge

/-! Round the tube testing whether a launch reference approaches a prescribed path. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set

/-- The stated near condition is covered by a grid tube with a controlled mean. -/
lemma lngC_launch_near {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T) (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad)
    (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21) (hk : 0 < P.κ) (hk' : P.κ ≤ 1 / 100000)
    (z : Phase) (hz : ‖z‖ ≤ (N : ℝ) ^ P.m) (U : ℝ)
    (hU : U ∈ Icc (sc xVd N) ((N : ℝ) ^ P.m)) :
    ∃ σ ∈ s9TubeGrid D.φ D.t₀ (sc xT N) N (P.m + 1),
      (∀ i, Near D z (P.Lv N * sc (xT + xD) N) (P.Lv N * U) i →
        ∃ u, σ.Hit D.φ D.t₀ 17 u (D.γ 0 i)) ∧
      σ.mean ≤ 256 * (P.Lv N) ^ 6 * sc (3 * xT + 2 * xD) N * (U * min 1 (U ^ 3)) := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hNr
  let H := sc xT N
  let K := P.Lv N
  let B := sc (xT + xD) N
  let τ : VisitTest := ⟨fun u => ref D.φ D.t₀ u z, 0, 2 * H, K * B, K * U⟩
  have hH := gt_sc_pos xT N hN1
  have hB := gt_sc_pos (xT + xD) N hN1
  have hUpos := (gt_sc_pos xVd N hN1).trans_le hU.1
  have hK : 1 ≤ K := Real.one_le_rpow hNr (by positivity)
  have hKpos := zero_lt_one.trans_le hK
  have hKU : 0 < K * U := mul_pos hKpos hUpos
  have hKB : 0 < K * B := mul_pos hKpos hB
  have hKexp : P.κ / 20 ≤ 10 * eta := by norm_num [eta]; linarith
  have hKN : K ≤ N := by
    calc
      _ ≤ sc (10 * eta) N := gt_sc_le _ _ N hN1 hKexp
      _ ≤ sc 1 N := gt_sc_le _ _ N hN1 (by norm_num [eta])
      _ = _ := Real.rpow_one _
  have hNU : (N : ℝ) ≤ (N : ℝ) ^ (P.m + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hNr (show 1 ≤ P.m + 1 by omega)
  have hinv : ((N : ℝ) ^ (P.m + 1))⁻¹ ≤ sc (-1) N := by
    unfold sc
    rw [Real.rpow_neg_one]
    exact inv_anti₀ hNp hNU
  have hBbounds : ((N : ℝ) ^ (P.m + 1))⁻¹ ≤ τ.B ∧ τ.B ≤ (N : ℝ) ^ (P.m + 1) :=
    ⟨(hinv.trans (gt_sc_le _ _ N hN1 (by norm_num [xT, xD, eta]))).trans (le_mul_of_one_le_left hB.le hK),
      (mul_le_of_le_one_right hKpos.le (gt_sc_le_one _ N hN1 (by norm_num [xT, xD, eta]))).trans
        (hKN.trans hNU)⟩
  have hUbounds : ((N : ℝ) ^ (P.m + 1))⁻¹ ≤ τ.U ∧ τ.U ≤ (N : ℝ) ^ (P.m + 1) := by
    refine ⟨((hinv.trans (gt_sc_le _ _ N hN1 (by norm_num [xVd, eta]))).trans hU.1).trans
      (le_mul_of_one_le_left hUpos.le hK), ?_⟩
    change K * U ≤ _
    rw [pow_succ' (N : ℝ) P.m]
    exact mul_le_mul hKN hU.2 hUpos.le (Nat.cast_nonneg N)
  have hmesh : τ.B / τ.U ≤ τ.len := by
    have hBU : B ≤ H * U := by
      dsimp only [B, H]
      rw [gt_sc_add _ _ N hN1]
      exact mul_le_mul_of_nonneg_left ((gt_sc_le _ _ N hN1 (by norm_num [xD, xVd, eta])).trans hU.1) hH.le
    apply (div_le_iff₀ hKU).2
    change K * B ≤ 2 * H * (K * U)
    have h := mul_le_mul_of_nonneg_left hBU hKpos.le
    nlinarith only [h, show 0 ≤ K * (H * U) by positivity]
  have hτ : TubeGridOk D.φ D.t₀ H τ :=
    ⟨⟨z, rfl⟩, ⟨le_rfl, by change 0 + 2 * H ≤ 3 * H; linarith⟩, hKB, hKU, hmesh⟩
  have hzm : ‖z‖ ≤ (N : ℝ) ^ (P.m + 1) := hz.trans (pow_le_pow_right₀ hNr (by omega))
  obtain ⟨σ, hσ, hhit, hl₁, hl₂, hb₁, hb₂, hu₁, hu₂⟩ :=
    tube_disc_ref hf hφ ht hN (K := 16) (by norm_num) hH1 hHpad hHg hH.le τ z hzm rfl hτ hBbounds hUbounds
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu, hpos, hvel⟩ := hi
    have h : τ.Hit D.φ D.t₀ 16 u (D.γ 0 i) :=
      ⟨by simpa only [τ, H, zero_add] using hu, hpos, hvel.trans (by
        change K * U ≤ 16 * (K * U)
        linarith [hKU.le])⟩
    exact ⟨u, by simpa only [show (16 : ℝ) + 1 = 17 by norm_num] using hhit u _ h⟩
  · have hlen : 0 ≤ τ.len := by dsimp [τ]; positivity
    have hm := vc_mean_ratio τ σ hlen hKU hl₂ (hlen.trans hl₁) hb₂ (hKB.le.trans hb₁)
      hu₂ (hKU.le.trans hu₁)
    have hmin : min 1 ((K * U) ^ 3) ≤ K ^ 3 * min 1 (U ^ 3) := by
      by_cases hu : U ^ 3 ≤ 1
      · rw [min_eq_right hu, ← mul_pow]
        exact min_le_right _ _
      · rw [min_eq_left (le_of_lt (lt_of_not_ge hu)), mul_one]
        exact (min_le_left _ _).trans (one_le_pow₀ hK)
    have hscale : H * B ^ 2 = sc (3 * xT + 2 * xD) N := by
      dsimp only [H, B]
      rw [gt_sc_nat_mul, ← gt_sc_add _ _ N hN1]
      congr 1
      push_cast
      ring
    have hτmean : τ.mean ≤ 2 * K ^ 6 * sc (3 * xT + 2 * xD) N * (U * min 1 (U ^ 3)) := by
      change 2 * H * (K * B) ^ 2 * (K * U) * min 1 ((K * U) ^ 3) ≤ _
      calc
        _ ≤ 2 * H * (K * B) ^ 2 * (K * U) * (K ^ 3 * min 1 (U ^ 3)) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = _ := by rw [← hscale]; ring
    calc
      _ ≤ 128 * τ.mean := hm
      _ ≤ 128 * (2 * K ^ 6 * sc (3 * xT + 2 * xD) N * (U * min 1 (U ^ 3))) :=
        mul_le_mul_of_nonneg_left hτmean (by norm_num)
      _ = _ := by dsimp only [K]; ring

end ChaosF.Proofs
