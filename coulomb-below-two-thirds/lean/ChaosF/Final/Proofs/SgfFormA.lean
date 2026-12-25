module

public import ChaosF.Final.Proofs.SgfK

/-! # Part B (sgf), form bound, kernel part: `|K(z)| = G0(z) + H(z)` with `G0 = flx_G 1`, `0 <= H <= 1`,
and the product integrals of `G0(x-y) c(x)`, `G0(x-y) c(y)` used for the `bb` term of `sgf_form`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Metric
open scoped ENNReal

lemma sgf_G_meas : Measurable (flx_G 1) := by
  have hind : flx_G 1 = (ball (0 : Pos) 1).indicator (fun z => (‖z‖ ^ 2)⁻¹) := by
    funext z
    by_cases h : ‖z‖ < 1 <;> simp [flx_G, h]
  rw [hind]
  exact ((measurable_norm.pow_const 2).inv).indicator measurableSet_ball

lemma sgf_G_nonneg (z : Pos) : 0 ≤ flx_G 1 z := by
  unfold flx_G
  split_ifs <;> positivity

lemma sgf_G_int_sub (x : Pos) : ∫ y, flx_G 1 (x - y) = ∫ z, flx_G 1 z := by
  have h : ∀ y : Pos, flx_G 1 (x - y) = flx_G 1 (y - x) := fun y => by
    unfold flx_G
    rw [norm_sub_rev]
  simp_rw [h]
  exact integral_sub_right_eq_self (flx_G 1) x

lemma sgf_knorm_swap (x y : Pos) :
    ‖CoulombCutoff.coulombKernel 1 (x - y)‖ = ‖CoulombCutoff.coulombKernel 1 (y - x)‖ := by
  rw [flx_kernel_norm, flx_kernel_norm, norm_sub_rev]

lemma sgf_prod_eq (f g : Pos → ℝ)
    (h : Integrable (fun p : Pos × Pos => f p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * g p.2))
      (volume.prod volume)) :
    ∫ p : Pos × Pos, f p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * g p.2) ∂(volume.prod volume) =
      ∫ x, f x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * g y := by
  rw [integral_prod _ h]
  congr 1
  funext x
  dsimp only
  rw [integral_const_mul]

lemma sgf_G_prod_fst_int {c : Pos → ℝ} (hcm : Measurable c) (hc0 : ∀ y, 0 ≤ c y) (hci : Integrable c) :
    Integrable (fun p : Pos × Pos => flx_G 1 (p.1 - p.2) * c p.1) (volume.prod volume) := by
  have hG := flx_G_integrable 1
  have hmeas : Measurable (fun p : Pos × Pos => flx_G 1 (p.1 - p.2) * c p.1) :=
    (sgf_G_meas.comp (measurable_fst.sub measurable_snd)).mul (hcm.comp measurable_fst)
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
  · have h2 : Integrable (fun y : Pos => flx_G 1 (x - y)) := by
      refine (hG.comp_sub_right x).congr (ae_of_all _ fun y => ?_)
      dsimp only
      unfold flx_G
      rw [norm_sub_rev]
    exact h2.mul_const (c x)
  · have hfun : ∀ x, ∫ y, ‖flx_G 1 (x - y) * c x‖ = (∫ z, flx_G 1 z) * c x := by
      intro x
      have hn : ∀ y, ‖flx_G 1 (x - y) * c x‖ = flx_G 1 (x - y) * c x := fun y =>
        Real.norm_of_nonneg (mul_nonneg (sgf_G_nonneg _) (hc0 x))
      simp_rw [hn]
      rw [integral_mul_const, sgf_G_int_sub x]
    exact (hci.const_mul _).congr (ae_of_all _ fun x => (hfun x).symm)

lemma sgf_G_prod_snd_int {c : Pos → ℝ} (hcm : Measurable c) (hc0 : ∀ y, 0 ≤ c y) (hci : Integrable c) :
    Integrable (fun p : Pos × Pos => flx_G 1 (p.1 - p.2) * c p.2) (volume.prod volume) := by
  have hG := flx_G_integrable 1
  have hmeas : Measurable (fun p : Pos × Pos => flx_G 1 (p.1 - p.2) * c p.2) :=
    (sgf_G_meas.comp (measurable_fst.sub measurable_snd)).mul (hcm.comp measurable_snd)
  refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ fun y => ?_, ?_⟩
  · exact (hG.comp_sub_right y).mul_const (c y)
  · have hfun : ∀ y, ∫ x, ‖flx_G 1 (x - y) * c y‖ = (∫ z, flx_G 1 z) * c y := by
      intro y
      have hn : ∀ x, ‖flx_G 1 (x - y) * c y‖ = flx_G 1 (x - y) * c y := fun x =>
        Real.norm_of_nonneg (mul_nonneg (sgf_G_nonneg _) (hc0 y))
      simp_rw [hn]
      rw [integral_mul_const, integral_sub_right_eq_self (flx_G 1) y]
    exact (hci.const_mul _).congr (ae_of_all _ fun y => (hfun y).symm)

lemma sgf_G_prod_fst_eq {c : Pos → ℝ} (hcm : Measurable c) (hc0 : ∀ y, 0 ≤ c y) (hci : Integrable c) :
    ∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * c p.1 ∂(volume.prod volume) =
      (∫ z, flx_G 1 z) * ∫ x, c x := by
  rw [integral_prod _ (sgf_G_prod_fst_int hcm hc0 hci)]
  have h1 : ∀ x, ∫ y, flx_G 1 (x - y) * c x = (∫ z, flx_G 1 z) * c x := fun x => by
    rw [integral_mul_const, sgf_G_int_sub x]
  simp_rw [h1]
  rw [integral_const_mul]

lemma sgf_G_prod_snd_eq {c : Pos → ℝ} (hcm : Measurable c) (hc0 : ∀ y, 0 ≤ c y) (hci : Integrable c) :
    ∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * c p.2 ∂(volume.prod volume) =
      (∫ z, flx_G 1 z) * ∫ x, c x := by
  rw [integral_prod_symm _ (sgf_G_prod_snd_int hcm hc0 hci)]
  have h1 : ∀ y, ∫ x, flx_G 1 (x - y) * c y = (∫ z, flx_G 1 z) * c y := fun y => by
    rw [integral_mul_const, integral_sub_right_eq_self (flx_G 1) y]
  simp_rw [h1]
  rw [integral_const_mul]

lemma sgf_sq_int {Mb : ℝ} {b : Pos → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hbm : Measurable b) (hbM : ∀ y, b y ≤ Mb)
    (hbi : Integrable b) : Integrable (fun y => b y ^ 2) := by
  refine Integrable.mono' (hbi.const_mul Mb) (hbm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [hb0 y, hbM y]

lemma sgf_bb_pt (z : Pos) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * (‖CoulombCutoff.coulombKernel 1 z‖ * v) ≤
      (flx_G 1 z * u ^ 2 + flx_G 1 z * v ^ 2) / 2 + u * v := by
  have hG0 := sgf_G_nonneg z
  rw [sgf_knorm_eq z]
  split_ifs with h
  · have hH0 : 0 ≤ (‖z‖ ^ 2)⁻¹ := by positivity
    have hH1 : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have hG : flx_G 1 z = 0 := by
      unfold flx_G
      simp [h]
    rw [hG]
    nlinarith [mul_nonneg (mul_nonneg hu hv) (sub_nonneg.2 hH1)]
  · rw [add_zero]
    nlinarith [mul_nonneg hG0 (sq_nonneg (u - v)), mul_nonneg hu hv]

end ChaosF.Proofs
