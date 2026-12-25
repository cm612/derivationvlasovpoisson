module

public import RepulsiveChaos.Infra.Profile

/-! # The Part D profile `g = min (r^(1-sigma)) (r^(-2))` satisfies the contracts of G1 -/

@[expose] public section
namespace RepulsiveChaos
open Set

theorem minG_div (σ r : ℝ) (hr : 0 < r) : minG σ r / r = min (r ^ (-σ)) (r ^ (-3 : ℝ)) := by
  unfold minG
  rw [← min_div_div_right hr.le, rpow_one_sub_div σ r hr, rpow_neg_two_div r hr]

theorem minH_lip (s m p q : ℝ) (hs : 0 < s) (hs1 : s < 1) (hm : 0 < m) (hmp : m ≤ p)
    (hpq : p ≤ q) :
    |min (p ^ (-s)) (p ^ (-3 : ℝ)) - min (q ^ (-s)) (q ^ (-3 : ℝ))| ≤
      (s * m ^ (-s - 1) + 3 * m ^ (-4 : ℝ)) * (q - p) := by
  have h1 := rpow_diff_le (-s) m p q (by linarith) hm hmp hpq
  have h2 := rpow_diff_le (-3) m p q (by norm_num) hm hmp hpq
  rw [neg_neg] at h1
  have e : -(-3 : ℝ) * m ^ ((-3 : ℝ) - 1) = 3 * m ^ (-4 : ℝ) := by norm_num
  rw [e] at h2
  have hq : 0 ≤ q - p := by linarith
  have hB0 : 0 ≤ 3 * m ^ (-4 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hm.le _)
  have hA0 : 0 ≤ s * m ^ (-s - 1) := mul_nonneg hs.le (Real.rpow_nonneg hm.le _)
  calc |min (p ^ (-s)) (p ^ (-3 : ℝ)) - min (q ^ (-s)) (q ^ (-3 : ℝ))|
      ≤ max |p ^ (-s) - q ^ (-s)| |p ^ (-3 : ℝ) - q ^ (-3 : ℝ)| := abs_min_sub_min_le_max _ _ _ _
    _ ≤ (s * m ^ (-s - 1) + 3 * m ^ (-4 : ℝ)) * (q - p) := by
        apply max_le
        · nlinarith [mul_nonneg hB0 hq, mul_nonneg hA0 hq]
        · nlinarith [mul_nonneg hB0 hq, mul_nonneg hA0 hq]

theorem minH_ann (s p : ℝ) (hs : 0 < s) (hs1 : s < 1) (hp1 : 1 / 4 ≤ p) :
    min (p ^ (-s)) (p ^ (-3 : ℝ)) ≤ 4 := by
  refine (min_le_left _ _).trans ?_
  have h1 : p ^ (-s) ≤ (1 / 4 : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by linarith)
  have h2 : (1 / 4 : ℝ) ^ (-s) ≤ (1 / 4 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h3 : (1 / 4 : ℝ) ^ (-1 : ℝ) = 4 := by
    rw [Real.rpow_neg_one]; norm_num
  linarith

theorem minH_lip_ann (s p q : ℝ) (hs : 0 < s) (hs1 : s < 1) (hp : 1 / 4 ≤ p) (hq : 1 / 4 ≤ q)
    (hpq : p ≤ q) :
    |min (p ^ (-s)) (p ^ (-3 : ℝ)) - min (q ^ (-s)) (q ^ (-3 : ℝ))| ≤ 800 * (q - p) := by
  have hm : (0 : ℝ) < 1 / 4 := by norm_num
  have hl := minH_lip s (1 / 4) p q hs hs1 hm hp hpq
  have e1 : (1 / 4 : ℝ) ^ (-s - 1) ≤ 16 := by
    have : (1 / 4 : ℝ) ^ (-s - 1) ≤ (1 / 4 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h16 : (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  have e2 : (1 / 4 : ℝ) ^ (-4 : ℝ) = 256 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have hpos : 0 ≤ (1 / 4 : ℝ) ^ (-s - 1) := Real.rpow_nonneg (by norm_num) _
  have hq' : 0 ≤ q - p := by linarith
  have hcoef : s * (1 / 4 : ℝ) ^ (-s - 1) + 3 * (1 / 4 : ℝ) ^ (-4 : ℝ) ≤ 800 := by
    rw [e2]
    nlinarith
  exact hl.trans (mul_le_mul_of_nonneg_right hcoef hq')

theorem minG_continuousOn (σ : ℝ) : ContinuousOn (minG σ) (Ioi 0) := by
  unfold minG
  have h1 : ContinuousOn (fun r : ℝ => r ^ (1 - σ)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  have h2 : ContinuousOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  exact (continuous_fst.min continuous_snd).comp_continuousOn (h1.prodMk h2)

theorem minG_spec (σ : ℝ) (hs : 0 < σ) (hs1 : σ < 1) : IsRadialProfile σ 4100 (minG σ) := by
  have hnn : ∀ r : ℝ, 0 < r → 0 ≤ minG σ r := fun r hr =>
    le_min (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _)
  have hin : ∀ r : ℝ, 0 < r → r ≤ 3 / 4 → minG σ r = r ^ (1 - σ) := by
    intro r hr0 hr
    unfold minG
    exact min_eq_left (Real.rpow_le_rpow_of_exponent_ge hr0 (by linarith) (by linarith))
  have hout : ∀ r : ℝ, 1 ≤ r → minG σ r = r ^ (-2 : ℝ) := by
    intro r hr
    unfold minG
    exact min_eq_right (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
  refine ⟨?_, ?_, ?_, ?_, hin, hout, ?_, ?_⟩
  · intro r hr
    exact lt_min (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _)
  · exact minG_continuousOn σ
  · intro r hr
    have := hnn r hr
    unfold minG at *
    nlinarith
  · intro r hr
    have := hnn r hr
    unfold minG at *
    nlinarith
  · intro x y hx1 hx2 hy1 hy2
    have hM : ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 5 → 0 ≤ minG σ p / p ∧ minG σ p / p ≤ 4 := by
      intro p hp1 _
      have hp : 0 < p := by linarith
      rw [minG_div σ p hp]
      exact ⟨le_min (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _),
        minH_ann σ p hs hs1 hp1⟩
    have hL : ∀ p q : ℝ, 1 / 4 ≤ p → p ≤ 5 → 1 / 4 ≤ q → q ≤ 5 → p ≤ q →
        |minG σ p / p - minG σ q / q| ≤ 800 * (q - p) := by
      intro p q hp _ hq _ hpq
      rw [minG_div σ p (by linarith), minG_div σ q (by linarith)]
      exact minH_lip_ann σ p q hs hs1 hp hq hpq
    have := profField_lip_ann_of (minG σ) 800 4 hM hL x y hx1 hx2 hy1 hy2
    have hd := norm_nonneg (x - y)
    nlinarith
  · intro m hm x y hmx hmy hd
    have := profField_lip_far (minG σ) hout m hm x y hmx hmy hd
    have h3 : 0 ≤ m ^ (-3 : ℝ) * ‖x - y‖ :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (norm_nonneg _)
    nlinarith

/-- The Part D profile family. -/
@[instance_reducible] noncomputable def minFamily : ProfileFamily where
  g := fun _ => minG
  Cg := 4100
  one_le := by norm_num
  spec := fun _ => minG_spec
  nonneg := fun _ σ r hr => le_min (Real.rpow_nonneg hr _) (Real.rpow_nonneg hr _)
  zero := fun _ σ hσ => by
    have h : (1 - σ) ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
    unfold minG
    rw [Real.zero_rpow h, Real.zero_rpow (by norm_num)]; simp
  cont := fun _ => minG_continuousOn

-- Part D's profile is the default only inside `open scoped MinProfile`.
namespace MinProfile
noncomputable scoped instance minFamilyInstance : ProfileFamily := minFamily
end MinProfile

end RepulsiveChaos
