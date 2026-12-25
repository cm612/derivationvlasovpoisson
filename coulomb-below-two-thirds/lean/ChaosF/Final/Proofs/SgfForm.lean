module

public import ChaosF.Final.Proofs.SgfK
public import ChaosF.Final.Proofs.SgfFormB

/-! # Part B (sgf), the form bound `sgf_form` (Job B2): for `a, b >= 0` bounded and integrable on `Pos = R^3`,
`int (a+b)(x) (K * (a+b))(x) dx` is integrable on `Pos x Pos` and bounded by
`C0 (Sa^(4/3) Ma^(2/3) + Sa (Mb + Sb) + B2 + Sb^2)`, with `K = coulombKernel 1`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Metric
open scoped ENNReal

theorem sgf_form : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (a b : Pos → ℝ) (Ma Mb Sa Sb B₂ : ℝ), Measurable a → Measurable b →
    (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) → (∀ y, a y ≤ Ma) → (∀ y, b y ≤ Mb) → Integrable a → Integrable b →
    0 < Ma → 0 ≤ Mb → 0 < Sa → ∫ y, a y ≤ Sa → ∫ y, b y ≤ Sb → ∫ y, b y ^ 2 ≤ B₂ →
    Integrable (fun p : Pos × Pos => (a p.1 + b p.1) * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * (a p.2 + b p.2)))
      (volume.prod volume) ∧
    ∫ x, (a x + b x) * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * (a y + b y) ≤
      C₀ * (Sa ^ (4/3 : ℝ) * Ma ^ (2/3 : ℝ) + Sa * (Mb + Sb) + B₂ + Sb ^ 2) := by
  refine ⟨2 * (3 * volume.real (Metric.ball (0 : Pos) 1) + 1) + (∫ z, flx_G 1 z) + 2, ?_, ?_⟩
  · have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    have hG : 0 ≤ ∫ z, flx_G 1 z := integral_nonneg sgf_G_nonneg
    linarith
  intro a b Ma Mb Sa Sb B₂ ha hb ha0 hb0 haM hbM hai hbi hMa hMb hSa haS hbS hb2
  have hbnn : 0 ≤ ∫ y, b y := integral_nonneg hb0
  have hSb0 : 0 ≤ Sb := hbnn.trans hbS
  have hB0 : 0 ≤ ∫ y, b y ^ 2 := integral_nonneg fun y => sq_nonneg (b y)
  have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hG0 : 0 ≤ ∫ z, flx_G 1 z := integral_nonneg sgf_G_nonneg
  have hI_bb : Integrable (fun p : Pos × Pos =>
      b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)) (volume.prod volume) :=
    sgf_bb_integrable hb0 hb hbM hMb hbi
  have hI_aa : Integrable (fun p : Pos × Pos =>
      a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)) (volume.prod volume) :=
    sgf_prod_int a a ha0 ha0 ha ha haM hai hai hMa hSa haS
  have hI_ba : Integrable (fun p : Pos × Pos =>
      b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)) (volume.prod volume) :=
    sgf_prod_int a b ha0 hb0 ha hb haM hai hbi hMa hSa haS
  have hI_ab : Integrable (fun p : Pos × Pos =>
      a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)) (volume.prod volume) :=
    sgf_prod_int (Ma := Mb + 1) (Sa := (∫ y, b y) + 1) b a hb0 ha0 hb ha (fun y => by linarith [hbM y])
      hbi hai (by linarith) (by linarith) (by linarith)
  have hint : Integrable (fun p : Pos × Pos =>
      (a p.1 + b p.1) * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * (a p.2 + b p.2))) (volume.prod volume) := by
    refine (((hI_aa.add hI_ab).add hI_ba).add hI_bb).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]
    ring
  refine ⟨hint, ?_⟩
  have hLHS : ∫ x, (a x + b x) * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * (a y + b y) =
      ∫ p : Pos × Pos, (a p.1 + b p.1) * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * (a p.2 + b p.2))
        ∂(volume.prod volume) := by
    rw [integral_prod _ hint]
    congr 1
    funext x
    dsimp only
    rw [integral_const_mul]
  have hfsplit : ∫ p : Pos × Pos,
      (a p.1 + b p.1) * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * (a p.2 + b p.2)) ∂(volume.prod volume) =
      ∫ p : Pos × Pos, (a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
        a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) +
        b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
        b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)) ∂(volume.prod volume) :=
    integral_congr_ae (ae_of_all _ fun p => by ring)
  have s1 : ∫ p : Pos × Pos, (a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
      a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)) ∂(volume.prod volume) =
      (∫ p : Pos × Pos, a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) ∂(volume.prod volume)) +
      ∫ p : Pos × Pos, a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) ∂(volume.prod volume) :=
    integral_add hI_aa hI_ab
  have s2 : ∫ p : Pos × Pos, (a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
      a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) +
      b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)) ∂(volume.prod volume) =
      (∫ p : Pos × Pos, (a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
        a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)) ∂(volume.prod volume)) +
      ∫ p : Pos × Pos, b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) ∂(volume.prod volume) :=
    integral_add (hI_aa.add hI_ab) hI_ba
  have s3 : ∫ p : Pos × Pos, (a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
      a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) +
      b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
      b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)) ∂(volume.prod volume) =
      (∫ p : Pos × Pos, (a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2) +
        a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) +
        b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)) ∂(volume.prod volume)) +
      ∫ p : Pos × Pos, b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) ∂(volume.prod volume) :=
    integral_add ((hI_aa.add hI_ab).add hI_ba) hI_bb
  have haa_eq : ∫ p : Pos × Pos, a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)
      ∂(volume.prod volume) = ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y :=
    sgf_prod_eq a a hI_aa
  have hab_eq : ∫ p : Pos × Pos, a p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2)
      ∂(volume.prod volume) = ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b y :=
    sgf_prod_eq a b hI_ab
  have hba_eq : ∫ p : Pos × Pos, b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)
      ∂(volume.prod volume) = ∫ x, b x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y :=
    sgf_prod_eq b a hI_ba
  have hsym : ∫ x, b x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y =
      ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b y := by
    rw [sgf_sym a b ha0 hb0 ha hb haM hai hbi hMa hSa haS]
    congr 1
    funext t
    congr 1
    congr 1
    funext s
    rw [sgf_knorm_swap]
  have hX1 := sgf_aa a ha0 ha haM hai hMa hSa haS
  have hX2 := sgf_ab a b ha0 hb0 hbM hMb hai hbi haS
  have hbb := sgf_bb_prod hb0 hb hbM hMb hbi
  have e43 : Sa ^ (4 / 3 : ℝ) = Sa ^ (1 / 3 : ℝ) * Sa := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.rpow_add hSa, Real.rpow_one]
  have hQ0 : 0 ≤ Sa ^ (4 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ) := by positivity
  have hX1' : ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y ≤
      (3 * volume.real (Metric.ball (0 : Pos) 1) + 1) * (Sa ^ (4 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ)) :=
    hX1.trans_eq (by rw [e43]; ring)
  rw [hLHS, hfsplit, s3, s2, s1, haa_eq, hab_eq, hba_eq, hsym]
  set V := volume.real (Metric.ball (0 : Pos) 1) with hVd
  set G := ∫ z, flx_G 1 z with hGd
  have hinv : ((1 : ℝ)⁻¹) ^ 2 = 1 := by norm_num
  have h1 : (3 * V + 1) * (Sa ^ (4 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ)) ≤
      (2 * (3 * V + 1) + G + 2) * (Sa ^ (4 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hQ0
  have h2 : 2 * ((Mb * (3 * V * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ y, b y) * Sa) ≤
      (2 * (3 * V + 1) + G + 2) * (Sa * (Mb + Sb)) := by
    rw [hinv]
    nlinarith [mul_le_mul_of_nonneg_right hbS hSa.le,
      mul_nonneg (mul_nonneg hMb hSa.le) (show (0 : ℝ) ≤ 2 * (3 * V + 1) + G + 2 - 6 * V by linarith),
      mul_nonneg (mul_nonneg hSa.le hSb0) (show (0 : ℝ) ≤ 2 * (3 * V + 1) + G + 2 - 2 by linarith)]
  have h3 : G * ∫ y, b y ^ 2 ≤ (2 * (3 * V + 1) + G + 2) * B₂ :=
    mul_le_mul (by linarith) hb2 hB0 (by linarith)
  have h4 : (∫ y, b y) ^ 2 ≤ (2 * (3 * V + 1) + G + 2) * Sb ^ 2 := by
    nlinarith [mul_le_mul hbS hbS hbnn hSb0, mul_nonneg (show (0 : ℝ) ≤ 2 * (3 * V + 1) + G + 2 - 1 by linarith)
      (sq_nonneg Sb)]
  nlinarith [hX1', hX2, hbb, h1, h2, h3, h4]

end ChaosF.Proofs
