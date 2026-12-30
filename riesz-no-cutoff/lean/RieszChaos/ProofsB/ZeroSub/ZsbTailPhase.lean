module

public import RieszChaos.ProofsB.ZeroSub.ZsbTailPos
public import RieszChaos.ProofsB.ZeroSub.ZsbDensity

/-! # Uniform weighted row estimate for the singular remainder -/
@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

variable {α T d : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}

theorem zsb_tail_phase (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hd : d ≤ 2-α)
    (H : ZsbFamily α T f F E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ n, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      ∀ x : Pos, ∀ q : ℝ, 0 ≤ q → q ≤ 1/2 →
        let b := fun z : Phase => (F n t z)^(1-q) * ‖zsbDiff α χ R (x-z.1)‖
        Integrable b ∧ (∫ z, b z) ≤ C * R^(1+d) := by
  obtain ⟨B,hB,hb⟩ := zsb_tail_pos hα hχ hd
  obtain ⟨A,hA,ha⟩ := H.decay 28
  let v := fun y : Pos => (1 + ‖y‖)^(-(4:ℝ))
  have hv : 0 ≤ ∫ y, v y := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  have hm : 0 ≤ max A 1 := hA.trans (le_max_left _ _)
  refine ⟨max A 1 * B * (∫ y, v y), by positivity,
    fun R hR hu n hn t ht x q hq hq' => ?_⟩
  let K := fun y : Pos => ‖zsbDiff α χ R (x-y)‖
  obtain ⟨hi,hk⟩ := hb R hR hu x
  let G := fun z : Phase => max A 1 * (K z.1 * v z.2)
  have hg : Integrable G := by
    rw [Measure.volume_eq_prod]
    exact (hi.mul_prod pr_ipow4_integrable).const_mul _
  have hp := (H.trans n hn).positive t ht
  let b := fun z : Phase => (F n t z)^(1-q) * K z.1
  have hle : ∀ᵐ z : Phase ∂volume, ‖b z‖ ≤ G z := by
    refine Eventually.of_forall fun z => ?_
    have hl := Zmo.zmo_majorant hA hp (ha n hn t ht) hq hq' z
    have hvz : (1 + ‖z‖)^(-(14:ℝ)) ≤ v z.2 := by
      unfold v
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z] : 1 ≤ 1 + ‖z‖)
        (by norm_num : -(14:ℝ) ≤ -4)).trans ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_snd_le z]) (by norm_num)
    have hkz : 0 ≤ K z.1 := norm_nonneg _
    unfold b G
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hp _).le _) hkz),
      mul_comm (K z.1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left hvz hm)) hkz
  have hbm : Measurable b := ((H.meas n t ht).pow_const _).mul
    ((zsb_diff_meas α hχ hR).comp (measurable_const.sub measurable_fst)).norm
  refine ⟨hg.mono' hbm.aestronglyMeasurable hle, ?_⟩
  refine (le_abs_self (∫ z, b z)).trans ((norm_integral_le_of_norm_le hg hle).trans ?_)
  unfold G
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul]
  calc
    _ ≤ max A 1 * (B * R^(1+d) * (∫ y, v y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hv) hm
    _ = _ := by ring

#print axioms zsb_tail_phase

end RieszChaos.ProofsB
