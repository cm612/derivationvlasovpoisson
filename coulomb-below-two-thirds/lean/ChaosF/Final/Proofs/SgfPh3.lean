module

public import ChaosF.Final.Proofs.SgfPh2

/-! # Part B (sgf), phase-level bounds for `sgf_phase`: the small-density part `B`
(`int B <= sqrt(6D)` by weighted AM-GM, `B <= R`, `int B^2 <= 6 R D` by Cauchy-Schwarz in the fibre),
the fibrewise identities `rho_N - rho_f = int psi dv` and `int |psi| dv <= A + B` with `psi = (s-1) f`,
and the elementary constant inequality used in `sgf_phase`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

lemma sgp_slice_of_bound {f F : Phase → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFle : ∀ z, F z ≤ f z) (y : Pos) (hfy : Integrable (fun v => f (y, v))) :
    Integrable (fun v => F (y, v)) :=
  Integrable.mono' hfy (hFm.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hF0 _)]; exact hFle _)

lemma sgp_sqrt_alg {s X Y D : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 6 * D) (hX : X ≤ 6 * D) (hY : Y ≤ 1) :
    (1 / s) / 2 * X + 1 / (2 * (1 / s)) * Y ≤ s := by
  have h1 : (1 / s) / 2 * X ≤ (1 / s) / 2 * (6 * D) := mul_le_mul_of_nonneg_left hX (by positivity)
  have h2 : 1 / (2 * (1 / s)) * Y ≤ 1 / (2 * (1 / s)) := mul_le_of_le_one_right (by positivity) hY
  have e1 : (1 / s) / 2 * (6 * D) = s / 2 := by rw [← hs2]; field_simp
  have e2 : 1 / (2 * (1 / s)) = s / 2 := by field_simp
  linarith

/-- `int B dy <= sqrt(6 D)` (weighted AM-GM on the phase space). -/
lemma sgp_B_bound (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) (hfint : ∫ z, f z = 1) {D : ℝ}
    (hD : 0 < D) (hKL : klDiv g (sgpNu f) ≤ ENNReal.ofReal D) :
    ∫ y, sgpB g f y ≤ Real.sqrt (6 * D) := by
  have hQ : ∫ z, sgpFQ g f z ≤ 6 * D := by
    have e := (sgp_fubini _ (sgpFQ_int g f hf hfpos hfi)).2
    rw [← e]; exact sgp_Q_bound g f hf hfpos hfi hD hKL
  have hJ : ∫ z, sgpFJ g f z ≤ 1 := by
    have := integral_mono (sgpFJ_int g f hf hfpos hfi) hfi (sgpFJ_le g f hfpos)
    rw [hfint] at this; exact this
  have hs0 : 0 < Real.sqrt (6 * D) := Real.sqrt_pos.2 (by linarith)
  have hs2 : (Real.sqrt (6 * D)) ^ 2 = 6 * D := Real.sq_sqrt (by linarith)
  have hlam : 0 < 1 / Real.sqrt (6 * D) := by positivity
  have hpt : ∀ z, sgpFB g f z ≤ (1 / Real.sqrt (6 * D)) / 2 * sgpFQ g f z +
      1 / (2 * (1 / Real.sqrt (6 * D))) * sgpFJ g f z := by
    intro z
    unfold sgpFB sgpFQ sgpFJ
    have h0 := sgpS_nonneg g f z
    have hf0 := (hfpos z).le
    split_ifs with h
    · have h1 := mul_le_mul_of_nonneg_left (sgp_absle (sgpS g f z - 1) _ hlam) hf0
      nlinarith [h1]
    · simp
  have hI : Integrable (fun z => (1 / Real.sqrt (6 * D)) / 2 * sgpFQ g f z +
      1 / (2 * (1 / Real.sqrt (6 * D))) * sgpFJ g f z) volume :=
    ((sgpFQ_int g f hf hfpos hfi).const_mul _).add ((sgpFJ_int g f hf hfpos hfi).const_mul _)
  have hint := integral_mono (sgpFB_int g f hf hfpos hfi) hI hpt
  rw [integral_add ((sgpFQ_int g f hf hfpos hfi).const_mul _) ((sgpFJ_int g f hf hfpos hfi).const_mul _),
    integral_const_mul, integral_const_mul] at hint
  have hB : ∫ y, sgpB g f y = ∫ z, sgpFB g f z := (sgp_fubini _ (sgpFB_int g f hf hfpos hfi)).2
  rw [hB]
  exact le_trans hint (sgp_sqrt_alg hs0 hs2 hQ hJ)

lemma sgp_B_le (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) {R : ℝ} (hslice : ∀ y : Pos, ∫ v, f (y, v) ≤ R)
    (y : Pos) : sgpB g f y ≤ R := by
  unfold sgpB
  calc ∫ v, sgpFB g f (y, v) ≤ ∫ v, f (y, v) :=
        integral_mono (sgp_slice_of_bound (sgpFB_meas g f hf) (sgpFB_nonneg g f hfpos)
          (sgpFB_le g f hfpos) y (hfy y)) (hfy y) (fun v => sgpFB_le g f hfpos _)
    _ ≤ R := hslice y

/-- Cauchy-Schwarz in the fibre: `B(y)^2 <= rho_f(y) Q(y)`. -/
lemma sgp_B_sq (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) (y : Pos) :
    (sgpB g f y) ^ 2 ≤ (∫ v, f (y, v)) * sgpQ g f y := by
  have hui := sgp_slice_of_bound (sgpFB_meas g f hf) (sgpFB_nonneg g f hfpos) (sgpFB_le g f hfpos) y (hfy y)
  have hqi := sgp_slice_of_bound (sgpFQ_meas g f hf) (sgpFQ_nonneg g f hfpos) (sgpFQ_le g f hfpos) y (hfy y)
  have hji := sgp_slice_of_bound (sgpFJ_meas g f hf) (sgpFJ_nonneg g f hfpos) (sgpFJ_le g f hfpos) y (hfy y)
  have hpt : ∀ c : ℝ, 0 ≤ c → ∀ v, 2 * c * sgpFB g f (y, v) ≤ sgpFQ g f (y, v) + c ^ 2 * sgpFJ g f (y, v) := by
    intro c hc v
    unfold sgpFB sgpFQ sgpFJ
    have h0 := sgpS_nonneg g f (y, v)
    have hf0 := (hfpos (y, v)).le
    split_ifs with h
    · have hb : 2 * c * |sgpS g f (y, v) - 1| ≤ (sgpS g f (y, v) - 1) ^ 2 + c ^ 2 := by
        nlinarith [sq_abs (sgpS g f (y, v) - 1), sq_nonneg (|sgpS g f (y, v) - 1| - c)]
      nlinarith [mul_le_mul_of_nonneg_left hb hf0]
    · simp
  exact sgp_cs (u := fun v => sgpFB g f (y, v)) (q := fun v => sgpFQ g f (y, v))
    (j := fun v => sgpFJ g f (y, v)) (p := fun v => f (y, v))
    (fun v => sgpFB_nonneg g f hfpos _) (fun v => sgpFQ_nonneg g f hfpos _)
    (fun v => sgpFJ_nonneg g f hfpos _) hui hqi hji (hfy y) (fun v => sgpFJ_le g f hfpos _)
    (sgp_rho_pos f hfpos y (hfy y)) hpt

/-- `int B^2 dy <= 6 R D`. -/
lemma sgp_B_sq_int (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f)
    (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) {R D : ℝ} (hR : 0 ≤ R)
    (hslice : ∀ y : Pos, ∫ v, f (y, v) ≤ R) (hD : 0 < D)
    (hKL : klDiv g (sgpNu f) ≤ ENNReal.ofReal D) : ∫ y, (sgpB g f y) ^ 2 ≤ 6 * R * D := by
  have hQi := sgp_Q_int g f hf hfpos hfi
  have hQ0 : ∀ y, 0 ≤ sgpQ g f y := fun y => integral_nonneg (fun v => sgpFQ_nonneg g f hfpos _)
  have hint : ∫ y, (sgpB g f y) ^ 2 ≤ ∫ y, R * sgpQ g f y :=
    integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (hQi.const_mul R)
      (ae_of_all _ fun y => by
        have h1 := sgp_B_sq g f hf hfpos hfy y
        have h2 := mul_le_mul_of_nonneg_right (hslice y) (hQ0 y)
        linarith)
  rw [integral_const_mul] at hint
  have hQb := sgp_Q_bound g f hf hfpos hfi hD hKL
  nlinarith [mul_le_mul_of_nonneg_left hQb hR]

lemma sgp_psi_le (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    |sgpPsi g f z| ≤ sgpFA g f z + sgpFB g f z := by
  unfold sgpPsi sgpFA sgpFB
  have hf0 := (hfpos z).le
  by_cases h : 2 < sgpS g f z
  · have hn : ¬ sgpS g f z ≤ 2 := not_le.2 h
    simp only [if_pos h, if_neg hn, mul_zero, add_zero]
    rw [abs_mul, abs_of_nonneg hf0, abs_of_nonneg (by linarith : (0:ℝ) ≤ sgpS g f z - 1)]
    nlinarith
  · have hle : sgpS g f z ≤ 2 := not_lt.1 h
    simp only [if_neg h, if_pos hle, mul_zero, zero_add]
    rw [abs_mul, abs_of_nonneg hf0, mul_comm]

/-- Fibrewise identity: `rho_N(y) - rho_f(y) = int psi(y,v) dv` for a.e. `y`. -/
lemma sgp_rho_identity (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hac : g ≪ sgpNu f) (hfy : ∀ y : Pos, Integrable (fun v => f (y, v))) :
    ∀ᵐ y ∂(volume : Measure Pos),
      (∫ v, sgpPsi g f (y, v)) = ((g.map Prod.fst).rnDeriv volume y).toReal - ∫ v, f (y, v) := by
  have hSp : Integrable (fun z : Phase => sgpS g f z * f z) ((volume : Measure Pos).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact sgp_Sf_int g f hf hfpos
  filter_upwards [sgp_marg g f hf hfpos hac, hSp.prod_right_ae] with y hy hyi
  have hy' : ((g.map Prod.fst).rnDeriv volume y).toReal = (∫ v, sgpS g f (y, v) * f (y, v)) := hy
  have h1 : (∫ v, sgpPsi g f (y, v)) = (∫ v, (sgpS g f (y, v) * f (y, v) - f (y, v))) :=
    integral_congr_ae (ae_of_all _ fun v => by unfold sgpPsi; ring)
  have h2 : (∫ v, (sgpS g f (y, v) * f (y, v) - f (y, v))) =
      (∫ v, sgpS g f (y, v) * f (y, v)) - (∫ v, f (y, v)) :=
    integral_sub hyi (hfy y)
  linarith [h1, h2, hy']

/-- `int |psi(y,v)| dv <= A(y) + B(y)` for a.e. `y`. -/
lemma sgp_phi_le (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) :
    ∀ᵐ y ∂(volume : Measure Pos), ∫ v, |sgpPsi g f (y, v)| ≤ sgpA g f y + sgpB g f y := by
  have hAp : Integrable (sgpFA g f) ((volume : Measure Pos).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact sgpFA_int g f hf hfpos
  have hBp : Integrable (sgpFB g f) ((volume : Measure Pos).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact sgpFB_int g f hf hfpos hfi
  filter_upwards [hAp.prod_right_ae, hBp.prod_right_ae] with y hAy hBy
  unfold sgpA sgpB
  rw [← integral_add hAy hBy]
  exact integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg _) (hAy.add hBy)
    (ae_of_all _ fun v => sgp_psi_le g f hfpos (y, v))

/-- `A(y) <= rho_N(y)` for a.e. `y`. -/
lemma sgp_A_le_rho (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hac : g ≪ sgpNu f) :
    ∀ᵐ y ∂(volume : Measure Pos), sgpA g f y ≤ ((g.map Prod.fst).rnDeriv volume y).toReal := by
  have hSp : Integrable (fun z : Phase => sgpS g f z * f z) ((volume : Measure Pos).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact sgp_Sf_int g f hf hfpos
  have hAp : Integrable (sgpFA g f) ((volume : Measure Pos).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact sgpFA_int g f hf hfpos
  filter_upwards [sgp_marg g f hf hfpos hac, hSp.prod_right_ae, hAp.prod_right_ae] with y hy hSy hAy
  rw [hy]
  exact integral_mono hAy hSy (fun v => sgpFA_le g f hfpos (y, v))

/-- Elementary constant bound. -/
lemma sgp_arith {D M R : ℝ} (hD : 0 < D) (hM : 0 < M) (hR : 0 ≤ R) :
    (6 * D) ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + 6 * D * (R + Real.sqrt (6 * D)) + 6 * R * D +
        (Real.sqrt (6 * D)) ^ 2 ≤
      15 * (D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) + (1 + R) * (D + D ^ (3 / 2 : ℝ))) := by
  have hpow : ((6 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 = 1296 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hnn : 0 ≤ (6 : ℝ) ^ (4 / 3 : ℝ) := by positivity
  have h6 : (6 : ℝ) ^ (4 / 3 : ℝ) ≤ 12 := by nlinarith [sq_nonneg ((6 : ℝ) ^ (4 / 3 : ℝ) - 12)]
  have e1 : (6 * D) ^ (4 / 3 : ℝ) = (6 : ℝ) ^ (4 / 3 : ℝ) * D ^ (4 / 3 : ℝ) :=
    Real.mul_rpow (by norm_num) hD.le
  have hsq : (Real.sqrt (6 * D)) ^ 2 = 6 * D := Real.sq_sqrt (by positivity)
  have e2 : Real.sqrt (6 * D) = Real.sqrt 6 * Real.sqrt D := Real.sqrt_mul (by norm_num) D
  have e3 : D ^ (3 / 2 : ℝ) = D * Real.sqrt D := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one, Real.sqrt_eq_rpow]
  have hs6 : Real.sqrt 6 ≤ 5 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]
  have hsD := Real.sqrt_nonneg D
  have hW : 0 ≤ D * Real.sqrt D := mul_nonneg hD.le hsD
  have hZ : 0 ≤ D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by positivity
  rw [hsq, e1, e2, e3]
  have A1 : (6 : ℝ) ^ (4 / 3 : ℝ) * (D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ)) ≤ 15 * (D ^ (4 / 3 : ℝ) * M ^ (2 / 3 : ℝ)) := by
    nlinarith
  have A2 : Real.sqrt 6 * (D * Real.sqrt D) ≤ 5 / 2 * (D * Real.sqrt D) := mul_le_mul_of_nonneg_right hs6 hW
  have A4 : 6 * D * R + 6 * R * D + 6 * D ≤ 15 * (1 + R) * D := by nlinarith
  have A5 : 15 * (D * Real.sqrt D) ≤ 15 * ((1 + R) * (D * Real.sqrt D)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    nlinarith
  nlinarith [A1, A2, A4, A5]

end ChaosF.Proofs
