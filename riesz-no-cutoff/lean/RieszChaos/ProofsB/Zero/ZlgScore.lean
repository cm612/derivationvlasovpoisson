module

public import RieszChaos.ProofsB.Zero.ZlgField
public import RieszChaos.ProofsB.Zero.ZlgAbs

/-! # Z3 item (3): the velocity score of the transported mixture is `O(F^{-lam})` and Hölder-type. -/

@[expose] public section

open Set
open scoped Real ContDiff InnerProductSpace

namespace RieszChaos

theorem zlgP_le_one (z : Phase) : zlgP z ≤ 1 := by
  unfold zlgP
  have h1 : (1 : ℝ) ≤ (1 + ‖z.1‖ ^ 2) ^ 4 * (1 + ‖z.2‖ ^ 2) ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  exact inv_le_one_of_one_le₀ h1

theorem zlg_vs_eq (f : ℝ → Phase → ℝ) (t : ℝ) (hF : ContDiff ℝ 2 (f t))
    (hpos : ∀ z, 0 < f t z) (z : Phase) :
    velocityScore f t z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun u => Real.log (f t u)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have hlog : HasFDerivAt (fun u => Real.log (f t u)) (fderiv ℝ (fun u => Real.log (f t u)) z) z :=
    (((zlg_abs_reg hF).1 z).hasFDerivAt.log (hpos z).ne').differentiableAt.hasFDerivAt
  have hd0 := HasFDerivAt.comp (g := fun u => Real.log (f t u)) z.2 hlog
    (hasFDerivAt_prodMk_right z.1 z.2)
  have hd : HasFDerivAt (fun w : Pos => Real.log (f t (z.1, w)))
      ((fderiv ℝ (fun u => Real.log (f t u)) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    hd0
  unfold velocityScore
  rw [if_neg (hpos z).ne']
  unfold gradient
  rw [hd.fderiv]

theorem zlg_vs_norm (M : Phase →L[ℝ] ℝ) :
    ‖(InnerProductSpace.toDual ℝ Pos).symm (M.comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ≤ ‖M‖ := by
  rw [LinearIsometryEquiv.norm_map]
  have hi : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  calc ‖M.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤ ‖M‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖M‖ * 1 := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = ‖M‖ := mul_one _

theorem zlg_vs_diff (M N : Phase →L[ℝ] ℝ) :
    ‖(InnerProductSpace.toDual ℝ Pos).symm (M.comp (ContinuousLinearMap.inr ℝ Pos Pos)) -
      (InnerProductSpace.toDual ℝ Pos).symm (N.comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ≤ ‖M - N‖ := by
  rw [← map_sub, ← ContinuousLinearMap.sub_comp]
  exact zlg_vs_norm _

/-- **Z3 (3)**: the velocity score of `zlgF η t` satisfies the two bounds, uniformly in
`η ∈ (0, 1/2]` and `t ∈ profileTimeInterval T`. -/
theorem zlg_score {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ t ∈ profileTimeInterval T,
      (∀ z : Phase, ‖velocityScore (zlgF hα h g0 η) t z‖ ≤
          C * zlgF hα h g0 η t z ^ (-lam)) ∧
      (∀ z z' : Phase, ‖velocityScore (zlgF hα h g0 η) t z - velocityScore (zlgF hα h g0 η) t z'‖ ≤
          C * ‖z - z'‖ * (zlgF hα h g0 η t z ^ (-(2 * lam)) +
            zlgF hα h g0 η t z' ^ (-(2 * lam)))) := by
  obtain ⟨Cf, hCf0, hCf⟩ := zlg_f_decay h
  obtain ⟨Cg, hCg0, hCg⟩ := zlg_G_decay hα h hE
  obtain ⟨C1, hC10, hC1⟩ := zlg_deriv hα h hE (n := 1) one_pos hlam0 (by linarith)
  obtain ⟨C2, hC20, hC2⟩ := zlg_deriv hα h hE (n := 2) two_pos hlam0 (by linarith)
  obtain ⟨Cc, hCcdef⟩ : ∃ c : ℝ, c = C1 + C2 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ a : ℝ, a = Cf + Cg := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by rw [hCcdef]; linarith
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  obtain ⟨K, hKdef⟩ : ∃ k : ℝ, k = 4 * (Cc * A ^ lam + Cc ^ 2) + 3 * Cc * (lam * Cc + 1) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    have h1 : 0 ≤ A ^ lam := Real.rpow_nonneg hA0 lam
    have h2 : 0 ≤ lam * Cc := mul_nonneg hlam0.le hCc0
    have h3 : 0 ≤ 3 * Cc * (lam * Cc + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hCc0) (by linarith)
    have h4 : 0 ≤ Cc * A ^ lam := mul_nonneg hCc0 h1
    nlinarith [sq_nonneg Cc]
  refine ⟨K + Cc, add_nonneg hK0 hCc0, fun η hη t ht => ?_⟩
  have hη0 : 0 < η := hη.1
  have hη1 : η ≤ 1 / 2 := hη.2
  have h1η : 0 ≤ 1 - η := by linarith
  have hft : ContDiff ℝ 2 (f t) := (h.schwartz.contDiff t ht).of_le (by norm_num)
  have hGc : ContDiff ℝ 2 (zlgG hα h g0 t) :=
    (zlgG_contDiff hα h hE ht).of_le (by norm_num)
  have hFc : ContDiff ℝ 2 (zlgF hα h g0 η t) :=
    (contDiff_const.mul hft).add (contDiff_const.mul hGc)
  have hpos : ∀ z, 0 < zlgF hα h g0 η t z := fun z =>
    add_pos_of_nonneg_of_pos (mul_nonneg h1η (h.nonnegative t ht z))
      (mul_pos hη0 (zlgG_pos hα h hE t z))
  have hA : ∀ z, zlgF hα h g0 η t z ≤ A := by
    intro z
    have hfz : f t z ≤ Cf := (hCf t ht z).trans (mul_le_of_le_one_right hCf0 (zlgP_le_one z))
    have hGz : zlgG hα h g0 t z ≤ Cg :=
      (hCg t ht z).trans (mul_le_of_le_one_right hCg0 (zlgP_le_one z))
    show (1 - η) * f t z + η * zlgG hα h g0 t z ≤ A
    rw [hAdef]
    nlinarith [mul_le_mul_of_nonneg_left hfz h1η, mul_le_mul_of_nonneg_left hGz hη0.le,
      mul_nonneg hη0.le hCf0, mul_nonneg h1η hCg0]
  have hd1 : ∀ z, ‖fderiv ℝ (zlgF hα h g0 η t) z‖ ≤ Cc * zlgF hα h g0 η t z ^ (1 - lam) := by
    intro z
    have hz := (hC1 η ⟨hη0, hη1⟩ t ht z).1
    rw [norm_iteratedFDeriv_one] at hz
    calc _ ≤ C1 * zlgF hα h g0 η t z ^ (1 - lam) := hz
      _ ≤ Cc * zlgF hα h g0 η t z ^ (1 - lam) :=
          mul_le_mul_of_nonneg_right (by rw [hCcdef]; linarith)
            (Real.rpow_nonneg (hpos z).le _)
  have hd2 : ∀ z, ‖iteratedFDeriv ℝ 2 (zlgF hα h g0 η t) z‖ ≤
      Cc * zlgF hα h g0 η t z ^ (1 - lam) := by
    intro z
    have hz := (hC2 η ⟨hη0, hη1⟩ t ht z).1
    calc _ ≤ C2 * zlgF hα h g0 η t z ^ (1 - lam) := hz
      _ ≤ Cc * zlgF hα h g0 η t z ^ (1 - lam) :=
          mul_le_mul_of_nonneg_right (by rw [hCcdef]; linarith)
            (Real.rpow_nonneg (hpos z).le _)
  constructor
  · intro z
    rw [zlg_vs_eq (zlgF hα h g0 η) t hFc hpos z]
    refine (zlg_vs_norm _).trans ?_
    have hF1 := zlg_abs_first hFc hpos hA hlam0 hCc0 hd1 hd2 z
    have hpow : 0 ≤ zlgF hα h g0 η t z ^ (-lam) := Real.rpow_nonneg (hpos z).le _
    nlinarith [mul_nonneg hK0 hpow]
  · intro z z'
    rw [zlg_vs_eq (zlgF hα h g0 η) t hFc hpos z, zlg_vs_eq (zlgF hα h g0 η) t hFc hpos z']
    refine (zlg_vs_diff _ _).trans ?_
    refine (zlg_abs_lip hFc hpos hA hlam0 hCc0 hd1 hd2 z z').trans ?_
    rw [hKdef]
    have hQ : 0 ≤ zlgF hα h g0 η t z ^ (-(2 * lam)) + zlgF hα h g0 η t z' ^ (-(2 * lam)) :=
      add_nonneg (Real.rpow_nonneg (hpos z).le _) (Real.rpow_nonneg (hpos z').le _)
    nlinarith [mul_nonneg (mul_nonneg hCc0 (norm_nonneg (z - z'))) hQ]

end RieszChaos
