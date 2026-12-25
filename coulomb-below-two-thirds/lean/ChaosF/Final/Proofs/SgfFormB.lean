module

public import ChaosF.Final.Proofs.SgfFormA

/-! # Part B (sgf), form bound, `bb` term: `int b(x) |K(x-y)| b(y)` is integrable and
`<= (int G0) int b^2 + (int b)^2` for `0 <= b <= Mb`, `b` integrable (`G0 = flx_G 1`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Metric
open scoped ENNReal

lemma sgf_bb_integrable {Mb : ℝ} {b : Pos → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hbm : Measurable b)
    (hbM : ∀ y, b y ≤ Mb) (hMb : 0 ≤ Mb) (hbi : Integrable b) :
    Integrable (fun p : Pos × Pos => b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2))
      (volume.prod volume) := by
  have hI : 0 ≤ ∫ y, b y := integral_nonneg hb0
  exact sgf_prod_int (Ma := Mb + 1) (Sa := (∫ y, b y) + 1) b b hb0 hb0 hbm hbm
    (fun y => by linarith [hbM y]) hbi hbi (by linarith) (by linarith) (by linarith)

lemma sgf_bb_prod {Mb : ℝ} {b : Pos → ℝ} (hb0 : ∀ y, 0 ≤ b y) (hbm : Measurable b)
    (hbM : ∀ y, b y ≤ Mb) (hMb : 0 ≤ Mb) (hbi : Integrable b) :
    ∫ p : Pos × Pos, b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * b p.2) ∂(volume.prod volume) ≤
      (∫ z, flx_G 1 z) * (∫ y, b y ^ 2) + (∫ y, b y) ^ 2 := by
  have hb2 : Integrable (fun y => b y ^ 2) := sgf_sq_int hb0 hbm hbM hbi
  have hF := sgf_bb_integrable hb0 hbm hbM hMb hbi
  have hP1 : Integrable (fun p : Pos × Pos => flx_G 1 (p.1 - p.2) * b p.1 ^ 2) (volume.prod volume) :=
    sgf_G_prod_fst_int (c := fun y => b y ^ 2) (hbm.pow_const 2) (fun y => sq_nonneg _) hb2
  have hP2 : Integrable (fun p : Pos × Pos => flx_G 1 (p.1 - p.2) * b p.2 ^ 2) (volume.prod volume) :=
    sgf_G_prod_snd_int (c := fun y => b y ^ 2) (hbm.pow_const 2) (fun y => sq_nonneg _) hb2
  have hPb : Integrable (fun p : Pos × Pos => b p.1 * b p.2) (volume.prod volume) := Integrable.mul_prod hbi hbi
  have hG1 : Integrable (fun p : Pos × Pos =>
      (1 / 2 : ℝ) * (flx_G 1 (p.1 - p.2) * b p.1 ^ 2 + flx_G 1 (p.1 - p.2) * b p.2 ^ 2))
      (volume.prod volume) := (hP1.add hP2).const_mul (1 / 2 : ℝ)
  have hGI : Integrable (fun p : Pos × Pos =>
      (1 / 2 : ℝ) * (flx_G 1 (p.1 - p.2) * b p.1 ^ 2 + flx_G 1 (p.1 - p.2) * b p.2 ^ 2) + b p.1 * b p.2)
      (volume.prod volume) := hG1.add hPb
  have hint := integral_mono hF hGI (fun p => by
    have := sgf_bb_pt (p.1 - p.2) (hb0 p.1) (hb0 p.2)
    linarith)
  have eP1 : ∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * b p.1 ^ 2 ∂(volume.prod volume) =
      (∫ z, flx_G 1 z) * ∫ x, b x ^ 2 :=
    sgf_G_prod_fst_eq (c := fun y => b y ^ 2) (hbm.pow_const 2) (fun y => sq_nonneg _) hb2
  have eP2 : ∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * b p.2 ^ 2 ∂(volume.prod volume) =
      (∫ z, flx_G 1 z) * ∫ x, b x ^ 2 :=
    sgf_G_prod_snd_eq (c := fun y => b y ^ 2) (hbm.pow_const 2) (fun y => sq_nonneg _) hb2
  have ePb : ∫ p : Pos × Pos, b p.1 * b p.2 ∂(volume.prod volume) = (∫ y, b y) ^ 2 := by
    rw [integral_prod_mul, sq]
  have eG : ∫ p : Pos × Pos,
      (1 / 2 : ℝ) * (flx_G 1 (p.1 - p.2) * b p.1 ^ 2 + flx_G 1 (p.1 - p.2) * b p.2 ^ 2) + b p.1 * b p.2
        ∂(volume.prod volume) =
      (1 / 2 : ℝ) * ((∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * b p.1 ^ 2 ∂(volume.prod volume)) +
        ∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * b p.2 ^ 2 ∂(volume.prod volume)) +
        ∫ p : Pos × Pos, b p.1 * b p.2 ∂(volume.prod volume) := by
    have e2 : ∫ p : Pos × Pos, (flx_G 1 (p.1 - p.2) * b p.1 ^ 2 + flx_G 1 (p.1 - p.2) * b p.2 ^ 2)
        ∂(volume.prod volume) = (∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * b p.1 ^ 2 ∂(volume.prod volume)) +
        ∫ p : Pos × Pos, flx_G 1 (p.1 - p.2) * b p.2 ^ 2 ∂(volume.prod volume) := integral_add hP1 hP2
    have e1 : ∫ p : Pos × Pos, (1 / 2 : ℝ) * (flx_G 1 (p.1 - p.2) * b p.1 ^ 2 + flx_G 1 (p.1 - p.2) * b p.2 ^ 2)
        ∂(volume.prod volume) = (1 / 2 : ℝ) * ∫ p : Pos × Pos,
          (flx_G 1 (p.1 - p.2) * b p.1 ^ 2 + flx_G 1 (p.1 - p.2) * b p.2 ^ 2) ∂(volume.prod volume) :=
      integral_const_mul _ _
    rw [integral_add hG1 hPb, e1, e2]
  rw [eG, eP1, eP2, ePb] at hint
  linarith

end ChaosF.Proofs
