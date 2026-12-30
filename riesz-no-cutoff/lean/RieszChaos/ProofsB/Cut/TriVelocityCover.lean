module

public import RieszChaos.ProofsB.Cut.TriTubeEstimate
public import RieszChaos.ProofsB.Cut.CutRepeatShellCount

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The unit velocity ball is the saturation ball together with
logarithmically many annuli. -/
theorem cut_tri_dynamic_tube_unit {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (D : Pos) {A L : ℝ} (hA : 0 < A) (hL : 0 ≤ L)
    (hscale : (1 / 2 : ℝ) ≤ (N : ℝ) * predictionTheta row N (signB row N)) :
    let p := predictionP row
    let θ := predictionTheta row N (signB row N)
    let b := signB row N
    volume.real {W : Pos | ‖W‖ ≤ 1 ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ A + L * predictionRadius row N b W} ≤
      (Nat.log 2 N + 3 : ℕ) * (1600 * (A ^ 2 + (L * (b * (4 : ℝ) ^ p)) ^ 2 * θ ^ (3 - 4 * p))) := by
  intro p θ b
  have hb : 0 < b := signB_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hθ1 : θ ≤ 1 := predictionTheta_le_one hrow hN
  have hp : 1 ≤ p := predictionP_one_le hrow
  let U := fun j : Fin (Nat.log 2 N + 2) => 1 / (2 : ℝ) ^ (j : ℕ)
  let P := fun W : Pos => ∃ t : ℝ, ‖W + t • D‖ ≤ A + L * predictionRadius row N b W
  let F : Option (Fin (Nat.log 2 N + 2)) → Set Pos := fun j =>
    match j with
    | none => {W | ‖W‖ ≤ θ ∧ P W}
    | some k => {W | U k / 2 ≤ ‖W‖ ∧ ‖W‖ ≤ U k ∧ P W}
  let H := 1600 * (A ^ 2 + (L * (b * (4 : ℝ) ^ p)) ^ 2 * θ ^ (3 - 4 * p))
  have hU (k : Fin (Nat.log 2 N + 2)) : U k ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by dsimp [U]; positivity, ?_⟩
    dsimp [U]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hsub : {W : Pos | ‖W‖ ≤ 1 ∧ P W} ⊆ ⋃ j, F j := by
    rintro W ⟨hW,hP⟩
    by_cases h : ‖W‖ ≤ θ
    · exact mem_iUnion.2 ⟨none, h, hP⟩
    have hW' : ‖W‖ ≤ 2 * (1 / 2 : ℝ) := by linarith
    obtain ⟨j, hj, hl, hu⟩ := cut_repeat_dyadic_cover hθ (le_of_lt (lt_of_not_ge h)) hW' hscale
    let k : Fin (Nat.log 2 N + 2) := ⟨j, Finset.mem_range.mp hj⟩
    have he : U k / 2 = (1 / 2 : ℝ) / 2 ^ j := by dsimp [U, k]; ring
    have he' : 2 * ((1 / 2 : ℝ) / 2 ^ j) = U k := by dsimp [U, k]; ring
    exact mem_iUnion.2 ⟨some k, he.trans_le hl, hu.trans_eq he', hP⟩
  have hfin : volume (⋃ j, F j) ≠ ⊤ := by
    have hball : (⋃ j, F j) ⊆ Metric.closedBall (0 : Pos) 1 := by
      intro W hW
      obtain ⟨j, hj⟩ := mem_iUnion.1 hW
      have he : ‖W‖ ≤ 1 := by
        cases j with
        | none => exact hj.1.trans hθ1
        | some k => exact hj.2.1.trans (hU k).2
      simpa [Metric.mem_closedBall] using he
    exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
  have hF (j : Option (Fin (Nat.log 2 N + 2))) : volume.real (F j) ≤ H := by
    cases j with
    | some k =>
      refine (cut_tri_dynamic_tube_annulus hrow hN D (hU k) hA hL).trans ?_
      have hh := mul_le_mul_of_nonneg_left (hU k).2 (sq_nonneg A)
      dsimp [H]
      linarith only [hh]
    | none =>
      let Q := A + L * b * θ ^ (-p)
      have hQ : 0 < Q := by dsimp [Q]; positivity
      let G := {W : Pos | ‖W‖ ≤ θ ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ Q}
      have hFG : F none ⊆ G := by
        rintro W ⟨hW,t,ht⟩
        refine ⟨hW,t,ht.trans ?_⟩
        have hρ := predictionTheta_le_predictionRho hrow hN W
        have hpow := Real.rpow_le_rpow_of_nonpos hθ hρ
          (neg_nonpos.mpr ((by norm_num : (0 : ℝ) ≤ 1).trans hp))
        change A + L * (b * predictionRho row N (signB row N) W ^ (-p)) ≤ Q
        dsimp [Q]
        rw [mul_assoc L b]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hb.le) hL)
      have hGfin : volume G ≠ ⊤ := by
        have hball : G ⊆ Metric.closedBall (0 : Pos) θ := by
          intro W hW
          simpa [Metric.mem_closedBall] using hW.1
        exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
      refine (measureReal_mono hFG hGfin).trans
        ((cut_tri_clipped_tube_quadratic D hQ hθ.le).trans ?_)
      have hs : Q ^ 2 ≤ 2 * (A ^ 2 + (L * b * θ ^ (-p)) ^ 2) := by
        dsimp [Q]
        nlinarith only [sq_nonneg (A - L * b * θ ^ (-p))]
      have hv := mul_le_mul_of_nonneg_right hs hθ.le
      have ht := mul_le_mul_of_nonneg_left hθ1 (sq_nonneg A)
      have hg := cut_tri_shell_speed_power hθ hθ1 hθ.le hp
      rw [max_self] at hg
      have hpow : (θ ^ (-p)) ^ 2 = θ ^ (-2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
        congr 1
        ring
      rw [mul_pow, hpow] at hv
      have hg' := mul_le_mul_of_nonneg_left hg (sq_nonneg (L * b))
      have he : (L * b) ^ 2 ≤ (L * (b * (4 : ℝ) ^ p)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have h4 := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4)
          ((by norm_num : (0 : ℝ) ≤ 1).trans hp)
        simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left h4 (mul_nonneg hL hb.le)
      have he' := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hθ.le (3 - 4 * p))
      dsimp [H]
      nlinarith only [hv, ht, hg', he']
  calc
    _ ≤ volume.real (⋃ j, F j) := measureReal_mono hsub hfin
    _ ≤ ∑ j, volume.real (F j) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ _j : Option (Fin (Nat.log 2 N + 2)), H := Finset.sum_le_sum fun j _ => hF j
    _ = _ := by simp [H, Fintype.card_option, nsmul_eq_mul, Nat.add_assoc]

end RieszChaos.ProofsB
