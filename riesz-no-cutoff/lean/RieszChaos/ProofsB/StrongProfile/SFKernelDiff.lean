module

public import RieszChaos.ProofsB.StrongProfile.SFKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lipschitz estimate for differences of the Riesz kernel

For `0 < α`, `|K_α(z) - K_α(z')| ≤ C_α |z - z'| (|z|^{-(α+1)} + |z'|^{-(α+1)})`.
This gives the uniform Lipschitz bound of the Riesz field map without
differentiating under the singular integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

lemma scalar_rpow_neg_sub_le {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    b * |a ^ (-p) - b ^ (-p)| ≤ (2 * p + 2) * |a - b| * (a ^ (-p) + b ^ (-p)) := by
  have hap : 0 < a ^ (-p) := Real.rpow_pos_of_pos ha _
  have hbp : 0 < b ^ (-p) := Real.rpow_pos_of_pos hb _
  have hderiv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun t : ℝ => t ^ (-p)) (-p * t ^ (-p - 1)) t := by
    intro t ht
    simpa [sub_eq_add_neg, mul_comm, mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := t) (p := -p) (Or.inl ht))
  have hpow_a : a * a ^ (-p - 1) = a ^ (-p) := by
    calc a * a ^ (-p - 1) = a ^ (1 : ℝ) * a ^ (-p - 1) := by rw [Real.rpow_one]
      _ = a ^ ((1 : ℝ) + (-p - 1)) := (Real.rpow_add ha 1 (-p - 1)).symm
      _ = a ^ (-p) := by ring_nf
  have hpow_b : b * b ^ (-p - 1) = b ^ (-p) := by
    calc b * b ^ (-p - 1) = b ^ (1 : ℝ) * b ^ (-p - 1) := by rw [Real.rpow_one]
      _ = b ^ ((1 : ℝ) + (-p - 1)) := (Real.rpow_add hb 1 (-p - 1)).symm
      _ = b ^ (-p) := by ring_nf
  rcases le_total a b with hab | hab
  · rcases le_or_gt (2 * a) b with h2a | h2a
    · -- `2a ≤ b`, so `|a^{-p} - b^{-p}| ≤ a^{-p} + b^{-p}` and `b ≤ 2 (b-a)`
      have hdiff : |a ^ (-p) - b ^ (-p)| ≤ a ^ (-p) + b ^ (-p) := by
        rw [abs_le]
        constructor <;> linarith [hap.le, hbp.le]
      have habs : |a - b| = b - a := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
      have hd : b ≤ 2 * (b - a) := by linarith
      have h4 : (2 * p + 2) * (b - a) * (a ^ (-p) + b ^ (-p)) ≤
          (2 * p + 2) * |a - b| * (a ^ (-p) + b ^ (-p)) := by
        rw [habs]
      calc b * |a ^ (-p) - b ^ (-p)|
          ≤ b * (a ^ (-p) + b ^ (-p)) := mul_le_mul_of_nonneg_left hdiff hb.le
        _ ≤ (2 * (b - a)) * (a ^ (-p) + b ^ (-p)) := by gcongr
        _ ≤ (2 * p + 2) * (b - a) * (a ^ (-p) + b ^ (-p)) := by
            have hsum0 : 0 ≤ a ^ (-p) + b ^ (-p) := by linarith [hap.le, hbp.le]
            have hd0 : 0 ≤ b - a := by linarith
            have hcoef : 2 ≤ 2 * p + 2 := by linarith
            have h1 := mul_le_mul_of_nonneg_right hcoef hd0
            exact mul_le_mul_of_nonneg_right h1 hsum0
        _ ≤ (2 * p + 2) * |a - b| * (a ^ (-p) + b ^ (-p)) := h4
    · -- `b < 2a`: mean value theorem on `[a,b]`
      have hbound : ∀ t ∈ Set.Icc a b,
          ‖(-p * t ^ (-p - 1) : ℝ)‖ ≤ p * a ^ (-p - 1) := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        have hpowpos : 0 < t ^ (-p - 1) := Real.rpow_pos_of_pos htpos _
        have hle : t ^ (-p - 1) ≤ a ^ (-p - 1) :=
          Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos hpowpos]
        exact mul_le_mul_of_nonneg_left hle hp.le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ => t ^ (-p)) (f' := fun t : ℝ => -p * t ^ (-p - 1))
        (s := Set.Icc a b) (C := p * a ^ (-p - 1))
        (fun t ht => (hderiv t (ne_of_gt (lt_of_lt_of_le ha ht.1))).hasDerivWithinAt)
        hbound (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
      have hm : |b ^ (-p) - a ^ (-p)| ≤ p * a ^ (-p - 1) * (b - a) := by
        have h := hmvt
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hab)] at h
        exact h
      have habs : |a - b| = b - a := by
        rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
      have hb_le : b ≤ 2 * a := le_of_lt h2a
      have hd0 : 0 ≤ b - a := by linarith
      have h1 : b * |a ^ (-p) - b ^ (-p)| ≤ b * (p * a ^ (-p - 1) * (b - a)) := by
        rw [abs_sub_comm]
        gcongr
      have h2 : b * (p * a ^ (-p - 1) * (b - a)) ≤
          (2 * a) * (p * a ^ (-p - 1) * (b - a)) := by gcongr
      have h3 : (2 * a) * (p * a ^ (-p - 1) * (b - a)) =
          (2 * p) * (b - a) * a ^ (-p) := by
        rw [← hpow_a]; ring
      have h4 : (2 * p) * (b - a) * a ^ (-p) ≤
          (2 * p + 2) * (b - a) * (a ^ (-p) + b ^ (-p)) := by
        have hcoef : 2 * p ≤ 2 * p + 2 := by linarith
        have hsum : a ^ (-p) ≤ a ^ (-p) + b ^ (-p) := by linarith [hbp.le]
        have hleft : 0 ≤ (2 * p) * (b - a) := by positivity
        have hright : 0 ≤ (2 * p + 2) * (b - a) := by positivity
        calc (2 * p) * (b - a) * a ^ (-p)
            ≤ ((2 * p + 2) * (b - a)) * a ^ (-p) := by
              apply mul_le_mul_of_nonneg_right _ hap.le
              exact mul_le_mul_of_nonneg_right hcoef hd0
          _ ≤ ((2 * p + 2) * (b - a)) * (a ^ (-p) + b ^ (-p)) := by
              exact mul_le_mul_of_nonneg_left hsum hright
      have hfinal := h1.trans (h2.trans (h3.le.trans h4))
      simpa [habs] using hfinal
  · rcases le_or_gt (2 * b) a with h2b | h2b
    · -- `2b ≤ a`
      have hdiff : |a ^ (-p) - b ^ (-p)| ≤ a ^ (-p) + b ^ (-p) := by
        rw [abs_le]
        constructor <;> linarith [hap.le, hbp.le]
      have habs : |a - b| = a - b := by
        exact abs_of_nonneg (sub_nonneg.mpr hab)
      have hd : b ≤ a - b := by linarith
      have h1 : b * |a ^ (-p) - b ^ (-p)| ≤ b * (a ^ (-p) + b ^ (-p)) :=
        mul_le_mul_of_nonneg_left hdiff hb.le
      have h2 : b * (a ^ (-p) + b ^ (-p)) ≤ (a - b) * (a ^ (-p) + b ^ (-p)) := by
        have hsum0 : 0 ≤ a ^ (-p) + b ^ (-p) := by linarith [hap.le, hbp.le]
        gcongr
      have h3 : (a - b) * (a ^ (-p) + b ^ (-p)) ≤
          (2 * p + 2) * (a - b) * (a ^ (-p) + b ^ (-p)) := by
        have hsum0 : 0 ≤ a ^ (-p) + b ^ (-p) := by linarith [hap.le, hbp.le]
        have hd0 : 0 ≤ a - b := by linarith
        have hcoef : 1 ≤ 2 * p + 2 := by linarith
        have h := mul_le_mul_of_nonneg_right hcoef hd0
        calc (a - b) * (a ^ (-p) + b ^ (-p))
            = 1 * (a - b) * (a ^ (-p) + b ^ (-p)) := by ring
          _ ≤ (2 * p + 2) * (a - b) * (a ^ (-p) + b ^ (-p)) := by
              exact mul_le_mul_of_nonneg_right h hsum0
      have hfinal := h1.trans (h2.trans h3)
      simpa [habs] using hfinal
    · -- `a < 2b`
      have hbound : ∀ t ∈ Set.Icc b a,
          ‖(-p * t ^ (-p - 1) : ℝ)‖ ≤ p * b ^ (-p - 1) := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le hb ht.1
        have hpowpos : 0 < t ^ (-p - 1) := Real.rpow_pos_of_pos htpos _
        have hle : t ^ (-p - 1) ≤ b ^ (-p - 1) :=
          Real.rpow_le_rpow_of_nonpos hb ht.1 (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp, abs_of_pos hpowpos]
        exact mul_le_mul_of_nonneg_left hle hp.le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ => t ^ (-p)) (f' := fun t : ℝ => -p * t ^ (-p - 1))
        (s := Set.Icc b a) (C := p * b ^ (-p - 1))
        (fun t ht => (hderiv t (ne_of_gt (lt_of_lt_of_le hb ht.1))).hasDerivWithinAt)
        hbound (convex_Icc b a) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
      have hm : |a ^ (-p) - b ^ (-p)| ≤ p * b ^ (-p - 1) * (a - b) := by
        have h := hmvt
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hab)] at h
        exact h
      have habs : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hab)
      have hd0 : 0 ≤ a - b := by linarith
      have h1 : b * |a ^ (-p) - b ^ (-p)| ≤ b * (p * b ^ (-p - 1) * (a - b)) := by
        gcongr
      have h2 : b * (p * b ^ (-p - 1) * (a - b)) = p * (a - b) * b ^ (-p) := by
        rw [← hpow_b]; ring
      have h3 : p * (a - b) * b ^ (-p) ≤
          (2 * p + 2) * (a - b) * (a ^ (-p) + b ^ (-p)) := by
        have hcoef : p ≤ 2 * p + 2 := by linarith
        have hsum : b ^ (-p) ≤ a ^ (-p) + b ^ (-p) := by linarith [hap.le]
        have hright : 0 ≤ (2 * p + 2) * (a - b) := by positivity
        calc p * (a - b) * b ^ (-p)
            ≤ ((2 * p + 2) * (a - b)) * b ^ (-p) := by
              apply mul_le_mul_of_nonneg_right _ hbp.le
              exact mul_le_mul_of_nonneg_right hcoef hd0
          _ ≤ ((2 * p + 2) * (a - b)) * (a ^ (-p) + b ^ (-p)) := by
              exact mul_le_mul_of_nonneg_left hsum hright
      have hfinal : b * |a ^ (-p) - b ^ (-p)| ≤
          (2 * p + 2) * (a - b) * (a ^ (-p) + b ^ (-p)) :=
        h1.trans (h2.le.trans h3)
      simpa [habs] using hfinal

/-- Pointwise Lipschitz-type difference bound for the Riesz kernel. -/
lemma norm_rieszKernel_sub_le {α : ℝ} (hα : 0 < α) (z z' : Pos) :
    ‖rieszKernel α z - rieszKernel α z'‖ ≤
      (2 * α + 6) * ‖z - z'‖ *
        (‖z‖ ^ (-(1 + α)) + ‖z'‖ ^ (-(1 + α))) := by
  have hp : 0 < 1 + α := by linarith
  have hC : 0 ≤ 2 * α + 6 := by linarith
  by_cases hz : z = 0
  · subst hz
    by_cases hz' : z' = 0
    · subst hz'; simp [rieszKernel_zero]
    · have hb : 0 < ‖z'‖ := norm_pos_iff.mpr hz'
      rw [rieszKernel_zero, zero_sub, norm_neg, norm_rieszKernel α hz',
        zero_sub, norm_neg, norm_zero]
      have hzeroPow : (0 : ℝ) ^ (-(1 + α)) = 0 := Real.zero_rpow (by linarith)
      simp only [hzeroPow, zero_add]
      have hmul : ‖z'‖ * ‖z'‖ ^ (-(1 + α)) = ‖z'‖ ^ (-α) := by
        calc ‖z'‖ * ‖z'‖ ^ (-(1 + α)) = ‖z'‖ ^ (1 : ℝ) * ‖z'‖ ^ (-(1 + α)) := by
              rw [Real.rpow_one]
          _ = ‖z'‖ ^ ((1 : ℝ) + (-(1 + α))) := (Real.rpow_add hb 1 _).symm
          _ = ‖z'‖ ^ (-α) := by ring_nf
      calc ‖z'‖ ^ (-α) = ‖z'‖ * ‖z'‖ ^ (-(1 + α)) := hmul.symm
        _ ≤ (2 * α + 6) * ‖z'‖ * (‖z'‖ ^ (-(1 + α))) := by
            have hcoef : 1 ≤ 2 * α + 6 := by linarith
            have hbc : 0 ≤ ‖z'‖ * ‖z'‖ ^ (-(1 + α)) := by positivity
            nlinarith [hbc, mul_nonneg hC hb.le, hb.le]
  · by_cases hz' : z' = 0
    · subst hz'
      have ha : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [rieszKernel_zero, sub_zero, norm_rieszKernel α hz,
        sub_zero, norm_zero]
      have hzeroPow : (0 : ℝ) ^ (-(1 + α)) = 0 := Real.zero_rpow (by linarith)
      simp only [hzeroPow, add_zero]
      have hmul : ‖z‖ * ‖z‖ ^ (-(1 + α)) = ‖z‖ ^ (-α) := by
        calc ‖z‖ * ‖z‖ ^ (-(1 + α)) = ‖z‖ ^ (1 : ℝ) * ‖z‖ ^ (-(1 + α)) := by
              rw [Real.rpow_one]
          _ = ‖z‖ ^ ((1 : ℝ) + (-(1 + α))) := (Real.rpow_add ha 1 _).symm
          _ = ‖z‖ ^ (-α) := by ring_nf
      calc ‖z‖ ^ (-α) = ‖z‖ * ‖z‖ ^ (-(1 + α)) := hmul.symm
        _ ≤ (2 * α + 6) * ‖z‖ * (‖z‖ ^ (-(1 + α))) := by
            have hcoef : 1 ≤ 2 * α + 6 := by linarith
            have hbc : 0 ≤ ‖z‖ * ‖z‖ ^ (-(1 + α)) := by positivity
            nlinarith [hbc, mul_nonneg hC ha.le, ha.le]
    · have ha : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hb : 0 < ‖z'‖ := norm_pos_iff.mpr hz'
      have hap : 0 < ‖z‖ ^ (-(1 + α)) := Real.rpow_pos_of_pos ha _
      have hK : rieszKernel α z = (‖z‖ ^ (-(1 + α))) • z :=
        rieszKernel_of_ne_zero α hz
      have hK' : rieszKernel α z' = (‖z'‖ ^ (-(1 + α))) • z' :=
        rieszKernel_of_ne_zero α hz'
      rw [hK, hK']
      have hdecomp :
          (‖z‖ ^ (-(1 + α))) • z - (‖z'‖ ^ (-(1 + α))) • z' =
            (‖z‖ ^ (-(1 + α))) • (z - z') +
              ((‖z‖ ^ (-(1 + α)) - ‖z'‖ ^ (-(1 + α))) • z') := by
        module
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(‖z‖ ^ (-(1 + α))) • (z - z')‖ ≤
          ‖z - z'‖ * ‖z‖ ^ (-(1 + α)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hap, mul_comm]
      have hscalar := scalar_rpow_neg_sub_le (p := 1 + α) hp ha hb
      have hd : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
      have h2 : ‖((‖z‖ ^ (-(1 + α)) - ‖z'‖ ^ (-(1 + α))) • z')‖ ≤
          (2 * (1 + α) + 2) * ‖z - z'‖ *
            (‖z‖ ^ (-(1 + α)) + ‖z'‖ ^ (-(1 + α))) := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        calc ‖z'‖ * |‖z‖ ^ (-(1 + α)) - ‖z'‖ ^ (-(1 + α))|
            ≤ (2 * (1 + α) + 2) * |‖z‖ - ‖z'‖| *
                (‖z‖ ^ (-(1 + α)) + ‖z'‖ ^ (-(1 + α))) := hscalar
          _ ≤ (2 * (1 + α) + 2) * ‖z - z'‖ *
                (‖z‖ ^ (-(1 + α)) + ‖z'‖ ^ (-(1 + α))) := by gcongr
      have hsum' : ‖z - z'‖ * ‖z‖ ^ (-(1 + α)) +
          (2 * (1 + α) + 2) * ‖z - z'‖ *
            (‖z‖ ^ (-(1 + α)) + ‖z'‖ ^ (-(1 + α)))
          ≤ (2 * α + 6) * ‖z - z'‖ *
            (‖z‖ ^ (-(1 + α)) + ‖z'‖ ^ (-(1 + α))) := by
        set A := ‖z‖ ^ (-(1 + α))
        set B := ‖z'‖ ^ (-(1 + α))
        set d := ‖z - z'‖
        have hd0 : 0 ≤ d := norm_nonneg _
        have hA0 : 0 ≤ A := hap.le
        have hB0 : 0 ≤ B := (Real.rpow_pos_of_pos hb _).le
        have hAB0 : 0 ≤ A + B := by linarith
        have step1 : d * A + (2 * (1 + α) + 2) * d * (A + B) =
            (2 * α + 5) * d * A + (2 * α + 4) * d * B := by
          have hα : α = α := rfl
          ring
        have step2 : (2 * α + 5) * d * A + (2 * α + 4) * d * B ≤
            (2 * α + 5) * d * A + (2 * α + 5) * d * B := by
          have hcoef : 2 * α + 4 ≤ 2 * α + 5 := by linarith
          have hdB0 : 0 ≤ d * B := mul_nonneg hd0 hB0
          gcongr
        have step3 : (2 * α + 5) * d * A + (2 * α + 5) * d * B =
            (2 * α + 5) * d * (A + B) := by ring
        have step4 : (2 * α + 5) * d * (A + B) ≤ (2 * α + 6) * d * (A + B) := by
          have hcoef : 2 * α + 5 ≤ 2 * α + 6 := by linarith
          have hdAB0 : 0 ≤ d * (A + B) := mul_nonneg hd0 hAB0
          gcongr
        calc d * A + (2 * (1 + α) + 2) * d * (A + B)
            = (2 * α + 5) * d * A + (2 * α + 4) * d * B := step1
          _ ≤ (2 * α + 5) * d * A + (2 * α + 5) * d * B := step2
          _ = (2 * α + 5) * d * (A + B) := step3
          _ ≤ (2 * α + 6) * d * (A + B) := step4
      exact (add_le_add h1 h2).trans hsum'

end RieszChaos.I1
