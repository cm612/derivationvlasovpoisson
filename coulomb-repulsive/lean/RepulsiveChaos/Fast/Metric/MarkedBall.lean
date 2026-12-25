module
public import RepulsiveChaos.Fast.Metric.Defs
public import RepulsiveChaos.Stress.Chord.Weights
public import RepulsiveChaos.Stress.Chord.Gap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem marked_frameZ_cross_time {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (i j : Fin n) :
    frameZ a P H τ b i - frameZ a P H 0 b j =
      spaceTimeVector τ (projection P (a.x (τ/H) i - a.x 0 j - τ • frameVec b)) := by
  ext k
  simp only [frameZ, zero_div, zero_smul, sub_zero, PiLp.sub_apply, StressChord.spaceTimeVector_apply]
  cases k using Fin.cases with
  | zero => simp
  | succ k =>
    simp [projection, PiLp.sub_apply, PiLp.smul_apply]
    ring

/-- M4.1: the mean-centered frame ball does not require absolute spatial position bounds. -/
theorem marked_ball_membership (D : ℝ) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.D = D → N₀ ≤ p.N →
      StressData p a → ∀ (P : CoordinateProj d) (H s : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      ∀ b : Frame, ‖frameVec b‖ ≤ (p.N : ℝ) ^ (p.D + 2) → ∀ τ ∈ Icc 0 (H * s), ∀ i,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) := by
  refine ⟨18,?_⟩
  intro n d p a hp hN ha P H s hH hs b hb τ hτ i
  have hN' : (18:ℝ) ≤ p.N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ p.N := by linarith
  have hNp : 0 < (p.N:ℝ) := by linarith
  have hpD : 0 < p.D := hp ▸ hD
  obtain ⟨_,_,hH1,hH8⟩ := hH
  have hHp : 0 < H := by linarith
  let A := (p.N:ℝ)^p.D
  let B := (p.N:ℝ)^(p.D+2)
  have hA : 1 ≤ A := Real.one_le_rpow hN1 hpD.le
  have hB : 1 ≤ B := Real.one_le_rpow hN1 (by linarith)
  have hT : 0 ≤ p.T := hs.1.trans hs.2
  have hTA : p.T ≤ A := by
    have h := ha.polyBound 0 ⟨le_rfl,hT⟩ i i
    dsimp [A]
    linarith [norm_nonneg (a.v 0 i), norm_nonneg (relX a 0 i i),show 0 ≤ (p.k:ℝ) by positivity, show relR a 0 i i = ‖relX a 0 i i‖ by rfl]
  have ht : τ/H ∈ Icc 0 p.T := ⟨div_nonneg hτ.1 hHp.le, (div_le_iff₀ hHp).2 (by
    calc τ ≤ H*s := hτ.2
         _ ≤ p.T*H := by rw [mul_comm p.T H]; exact mul_le_mul_of_nonneg_left hs.2 hHp.le)⟩
  have hτA : τ ≤ 8*A*A := by
    calc τ ≤ H*s := hτ.2
         _ ≤ (8*A)*A := mul_le_mul hH8 (hs.2.trans hTA) hs.1 (by positivity)
  have hv (t : ℝ) (ht : t ∈ Icc 0 p.T) : ‖a.v t i‖ ≤ A := by
    have h := ha.polyBound t ht i i
    dsimp [A]
    linarith [norm_nonneg (relX a t i i),show 0 ≤ (p.k:ℝ) by positivity,show relR a t i i = ‖relX a t i i‖ by rfl]
  have hx : ‖a.x (τ/H) i - a.x 0 i‖ ≤ A*A := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' (ha.pos_ode i)
      (fun t ht => hv t (Ico_subset_Icc_self ht)) (τ/H) ht
    rw [sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (ht.2.trans hTA) (by linarith))
  have hτB : τ * ‖frameVec b‖ ≤ 8*A*A*B := mul_le_mul hτA hb (norm_nonneg _) (by positivity)
  have hcross (j : Fin n) : ‖frameZ a P H τ b i - frameZ a P H 0 b j‖ ≤ 18*A*A*B := by
    rw [marked_frameZ_cross_time]
    have hrel : ‖a.x 0 i - a.x 0 j‖ ≤ A := by
      have h := ha.polyBound 0 ⟨le_rfl,hT⟩ i j
      change (p.k:ℝ)+p.T+‖a.v 0 i‖+‖a.x 0 i-a.x 0 j‖ ≤ A at h
      linarith [norm_nonneg (a.v 0 i),show 0 ≤ (p.k:ℝ) by positivity]
    have he : a.x (τ/H) i - a.x 0 j - τ • frameVec b =
        (a.x (τ/H) i - a.x 0 i) + (a.x 0 i-a.x 0 j) - τ • frameVec b := by abel
    calc
      _ ≤ |τ| + ‖a.x (τ/H) i - a.x 0 j - τ • frameVec b‖ := (StressChord.projection_norms P _ _).2.2
      _ ≤ τ + (‖a.x (τ/H) i-a.x 0 i‖ + ‖a.x 0 i-a.x 0 j‖ + τ*‖frameVec b‖) := by
        rw [abs_of_nonneg hτ.1, he]
        gcongr
        calc _ ≤ ‖(a.x (τ/H) i-a.x 0 i)+(a.x 0 i-a.x 0 j)‖ + ‖τ • frameVec b‖ := norm_sub_le _ _
             _ ≤ _ := by rw [norm_smul, Real.norm_of_nonneg hτ.1]; gcongr; exact norm_add_le _ _
      _ ≤ 18*A*A*B := by
        have hAA : A ≤ A*A := by nlinarith
        have hAAB : A*A ≤ A*A*B := by nlinarith
        nlinarith [hτA,hx,hrel,hτB]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hm : frameZ a P H τ b i - frameCenter a P H b =
      (n:ℝ)⁻¹ • ∑ j, (frameZ a P H τ b i - frameZ a P H 0 b j) := by
    unfold frameCenter
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  have hbudget : 18*A*A*B ≤ metricRadius p := by
    have he : A*A*B = (p.N:ℝ)^(3*p.D+2) := by
      dsimp [A,B]
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      congr 1
      ring
    rw [show 18*A*A*B = 18*(A*A*B) by ring, he, metricRadius]
    calc
      _ ≤ (p.N:ℝ) * (p.N:ℝ) ^ (3*p.D+2) := mul_le_mul_of_nonneg_right hN' (by positivity)
      _ = (p.N:ℝ) ^ (1+(3*p.D+2)) := by rw [Real.rpow_add hNp (1:ℝ) (3*p.D+2), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [Metric.mem_closedBall, dist_eq_norm, hm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  refine le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hcross j))) (inv_nonneg.mpr hn.le)) ?_
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul, ← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  exact hbudget

end RepulsiveChaos
