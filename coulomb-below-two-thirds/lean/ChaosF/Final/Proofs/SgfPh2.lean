module

public import ChaosF.Final.Proofs.SgfPh1

/-! # Part B (sgf), phase-level setup for `sgf_phase`: the field difference `Delta = E_N - E` written through
the spatial densities, its measurability, the slice quantities `A`, `B`, `Q` (fibrewise integrals of
`f (s 1{s>2})`, `f |s-1| 1{s<=2}`, `f (s-1)^2 1{s<=2}`, `s = dg/d(f dz)`), and their integrability and bounds. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- The density `s = dg/d(f dz)` as a real function on the phase space. -/
noncomputable def sgpS (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : ℝ :=
  (g.rnDeriv (sgpNu f) z).toReal

/-- The field difference `Delta(x) = E_N(x) - E(x)` (`E_N` through `g`, `E` through `f`). -/
noncomputable def sgpDelta (g : Measure Phase) (f : Phase → ℝ) (x : Pos) : Pos :=
  (∫ z, CoulombCutoff.coulombKernel 1 (x - z.1) ∂g) -
    ∫ y, (∫ v, f (y, v)) • CoulombCutoff.coulombKernel 1 (x - y)

/-- Phase-level excess integrand `f 1{s>2} s`. -/
noncomputable def sgpFA (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : ℝ :=
  f z * (if 2 < sgpS g f z then sgpS g f z else 0)

/-- Phase-level small-density integrand `f |s-1| 1{s<=2}`. -/
noncomputable def sgpFB (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : ℝ :=
  f z * (if sgpS g f z ≤ 2 then |sgpS g f z - 1| else 0)

/-- Phase-level integrand `f (s-1)^2 1{s<=2}`. -/
noncomputable def sgpFQ (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : ℝ :=
  f z * (if sgpS g f z ≤ 2 then (sgpS g f z - 1) ^ 2 else 0)

/-- Phase-level integrand `f 1{s<=2}`. -/
noncomputable def sgpFJ (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : ℝ :=
  f z * (if sgpS g f z ≤ 2 then 1 else 0)

/-- `psi = (s-1) f = s f - f`. -/
noncomputable def sgpPsi (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : ℝ :=
  (sgpS g f z - 1) * f z

/-- Fibrewise excess `A(y) = int f 1{s>2} s dv`. -/
noncomputable def sgpA (g : Measure Phase) (f : Phase → ℝ) (y : Pos) : ℝ :=
  ∫ v, sgpFA g f (y, v)

/-- Fibrewise small-density part `B(y) = int f |s-1| 1{s<=2} dv`. -/
noncomputable def sgpB (g : Measure Phase) (f : Phase → ℝ) (y : Pos) : ℝ :=
  ∫ v, sgpFB g f (y, v)

/-- Fibrewise `Q(y) = int f (s-1)^2 1{s<=2} dv`. -/
noncomputable def sgpQ (g : Measure Phase) (f : Phase → ℝ) (y : Pos) : ℝ :=
  ∫ v, sgpFQ g f (y, v)

lemma sgp_mS (g : Measure Phase) (f : Phase → ℝ) : Measurable (sgpS g f) :=
  (Measure.measurable_rnDeriv g (sgpNu f)).ennreal_toReal

lemma sgpS_nonneg (g : Measure Phase) (f : Phase → ℝ) (z : Phase) : 0 ≤ sgpS g f z :=
  ENNReal.toReal_nonneg

lemma sgp_Kmeas_fun : Measurable (fun w : Pos => CoulombCutoff.coulombKernel 1 w) := by
  unfold CoulombCutoff.coulombKernel
  exact (measurable_const.mul ((measurable_id.norm.pow_const 3).inv)).smul measurable_id

lemma sgp_rho_meas (f : Phase → ℝ) (hf : Measurable f) : Measurable (fun y : Pos => ∫ v, f (y, v)) :=
  (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

lemma sgp_delta_meas (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) (hf : Measurable f) :
    Measurable (sgpDelta g f) := by
  have hK := sgp_Kmeas_fun
  have h1 : Measurable (fun p : Pos × Phase => CoulombCutoff.coulombKernel 1 (p.1 - p.2.1)) :=
    hK.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  have m1 : Measurable (fun x : Pos => ∫ z, CoulombCutoff.coulombKernel 1 (x - z.1) ∂g) :=
    (h1.stronglyMeasurable.integral_prod_right' (ν := g)).measurable
  have h2 : Measurable (fun p : Pos × Pos => (∫ v, f (p.2, v)) • CoulombCutoff.coulombKernel 1 (p.1 - p.2)) :=
    ((sgp_rho_meas f hf).comp measurable_snd).smul (hK.comp (measurable_fst.sub measurable_snd))
  have m2 : Measurable (fun x : Pos => ∫ y, (∫ v, f (y, v)) • CoulombCutoff.coulombKernel 1 (x - y)) :=
    (h2.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  unfold sgpDelta
  exact m1.sub m2

/-- `E_N(x) = int K(x-y) rho_N(y) dy` through the spatial density of the first marginal. -/
lemma sgp_fluxField_eq (g : Measure Phase) [IsFiniteMeasure g] (hPac : g.map Prod.fst ≪ volume) (x : Pos) :
    ∫ z, CoulombCutoff.coulombKernel 1 (x - z.1) ∂g =
      ∫ y, ((g.map Prod.fst).rnDeriv volume y).toReal • CoulombCutoff.coulombKernel 1 (x - y) := by
  have h1 : ∫ z, CoulombCutoff.coulombKernel 1 (x - z.1) ∂g =
      ∫ y, CoulombCutoff.coulombKernel 1 (x - y) ∂(g.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable (sgp_Km x).aestronglyMeasurable).symm
  rw [h1]
  exact (integral_rnDeriv_smul hPac).symm

lemma sgp_fst_ac (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hac : g ≪ sgpNu f) :
    g.map Prod.fst ≪ volume := by
  have hfm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  refine (hac.map measurable_fst).trans ?_
  unfold sgpNu
  rw [sgp_fst_withDensity _ hfm]
  exact withDensity_absolutelyContinuous _ _

lemma sgp_rho_pos (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (y : Pos) (hi : Integrable (fun v => f (y, v))) :
    0 < ∫ v, f (y, v) := by
  rw [integral_pos_iff_support_of_nonneg (fun v => (hfpos (y, v)).le) hi]
  have hs : Function.support (fun v => f (y, v)) = univ := by
    ext v; simp [(hfpos (y, v)).ne']
  rw [hs]
  simp

/-- `Delta(x) = int K(x-y) (rho_N(y) - rho_f(y)) dy` (both densities bounded, integrable). -/
lemma sgp_delta_eq (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) (hPac : g.map Prod.fst ≪ volume)
    {M R : ℝ} (hρN : Integrable (fun y => ((g.map Prod.fst).rnDeriv volume y).toReal))
    (hρNb : ∀ᵐ y ∂(volume : Measure Pos), ((g.map Prod.fst).rnDeriv volume y).toReal ≤ M)
    (hρf : Integrable (fun y : Pos => ∫ v, f (y, v))) (hρfb : ∀ y : Pos, ∫ v, f (y, v) ≤ R)
    (hρf0 : ∀ y : Pos, 0 ≤ ∫ v, f (y, v)) (x : Pos) :
    sgpDelta g f x = ∫ y, (((g.map Prod.fst).rnDeriv volume y).toReal - ∫ v, f (y, v)) •
      CoulombCutoff.coulombKernel 1 (x - y) := by
  have hA := sgp_smul_ae x _ (fun y => ENNReal.toReal_nonneg) hρN M hρNb
  have hB := sgp_smul_ae x (fun y : Pos => ∫ v, f (y, v)) hρf0 hρf R (ae_of_all _ hρfb)
  unfold sgpDelta
  rw [sgp_fluxField_eq g hPac x, ← integral_sub hA hB]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [sub_smul]


lemma sgpFA_nonneg (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    0 ≤ sgpFA g f z := by
  unfold sgpFA
  have := sgpS_nonneg g f z
  split_ifs <;> nlinarith [hfpos z]

lemma sgpFA_le (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    sgpFA g f z ≤ sgpS g f z * f z := by
  unfold sgpFA
  have := sgpS_nonneg g f z
  split_ifs <;> nlinarith [hfpos z]

lemma sgpFB_nonneg (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    0 ≤ sgpFB g f z := by
  unfold sgpFB
  split_ifs
  · exact mul_nonneg (hfpos z).le (abs_nonneg _)
  · simp

lemma sgpFB_le (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    sgpFB g f z ≤ f z := by
  unfold sgpFB
  have := sgpS_nonneg g f z
  split_ifs with h
  · have h1 : |sgpS g f z - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [hfpos z]
  · nlinarith [hfpos z]

lemma sgpFQ_nonneg (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    0 ≤ sgpFQ g f z := by
  unfold sgpFQ
  split_ifs
  · exact mul_nonneg (hfpos z).le (sq_nonneg _)
  · simp

lemma sgpFQ_le (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    sgpFQ g f z ≤ f z := by
  unfold sgpFQ
  have := sgpS_nonneg g f z
  split_ifs with h
  · have h1 : (sgpS g f z - 1) ^ 2 ≤ 1 := by nlinarith
    nlinarith [hfpos z]
  · nlinarith [hfpos z]

lemma sgpFJ_nonneg (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    0 ≤ sgpFJ g f z := by
  unfold sgpFJ
  split_ifs
  · exact mul_nonneg (hfpos z).le zero_le_one
  · simp

lemma sgpFJ_le (g : Measure Phase) (f : Phase → ℝ) (hfpos : ∀ z, 0 < f z) (z : Phase) :
    sgpFJ g f z ≤ f z := by
  unfold sgpFJ
  split_ifs
  · nlinarith [hfpos z]
  · nlinarith [hfpos z]

lemma sgpFA_meas (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) : Measurable (sgpFA g f) := by
  unfold sgpFA
  exact hf.mul (Measurable.ite (measurableSet_lt measurable_const (sgp_mS g f)) (sgp_mS g f) measurable_const)

lemma sgpFB_meas (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) : Measurable (sgpFB g f) := by
  unfold sgpFB
  exact hf.mul (Measurable.ite (measurableSet_le (sgp_mS g f) measurable_const)
    (continuous_abs.measurable.comp ((sgp_mS g f).sub measurable_const)) measurable_const)

lemma sgpFQ_meas (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) : Measurable (sgpFQ g f) := by
  unfold sgpFQ
  exact hf.mul (Measurable.ite (measurableSet_le (sgp_mS g f) measurable_const)
    (((sgp_mS g f).sub measurable_const).pow_const 2) measurable_const)

lemma sgpFJ_meas (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) : Measurable (sgpFJ g f) := by
  unfold sgpFJ
  exact hf.mul (Measurable.ite (measurableSet_le (sgp_mS g f) measurable_const) measurable_const measurable_const)

lemma sgpFA_int (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) : Integrable (sgpFA g f) volume :=
  Integrable.mono' (sgp_Sf_int g f hf hfpos) (sgpFA_meas g f hf).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sgpFA_nonneg g f hfpos z)]; exact sgpFA_le g f hfpos z)

lemma sgpFB_int (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfi : Integrable f) : Integrable (sgpFB g f) volume :=
  Integrable.mono' hfi (sgpFB_meas g f hf).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sgpFB_nonneg g f hfpos z)]; exact sgpFB_le g f hfpos z)

lemma sgpFQ_int (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfi : Integrable f) : Integrable (sgpFQ g f) volume :=
  Integrable.mono' hfi (sgpFQ_meas g f hf).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sgpFQ_nonneg g f hfpos z)]; exact sgpFQ_le g f hfpos z)

lemma sgpFJ_int (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfi : Integrable f) : Integrable (sgpFJ g f) volume :=
  Integrable.mono' hfi (sgpFJ_meas g f hf).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sgpFJ_nonneg g f hfpos z)]; exact sgpFJ_le g f hfpos z)

/-- Fubini on the phase space for an integrable function: fibre integrals are integrable and
integrate to the total integral. -/
lemma sgp_fubini (F : Phase → ℝ) (hF : Integrable F volume) :
    Integrable (fun y : Pos => ∫ v, F (y, v)) volume ∧ ∫ y, ∫ v, F (y, v) = ∫ z, F z := by
  have hp : Integrable F ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hF
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [Measure.volume_eq_prod]
  exact (integral_prod F hp).symm

lemma sgp_A_int (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) : Integrable (sgpA g f) volume :=
  (sgp_fubini _ (sgpFA_int g f hf hfpos)).1

lemma sgp_B_int (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfi : Integrable f) : Integrable (sgpB g f) volume :=
  (sgp_fubini _ (sgpFB_int g f hf hfpos hfi)).1

lemma sgp_Q_int (g : Measure Phase) (f : Phase → ℝ) (hf : Measurable f) (hfpos : ∀ z, 0 < f z)
    (hfi : Integrable f) : Integrable (sgpQ g f) volume :=
  (sgp_fubini _ (sgpFQ_int g f hf hfpos hfi)).1

lemma sgp_A_bound (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) {D : ℝ} (hD : 0 < D)
    (hKL : klDiv g (sgpNu f) ≤ ENNReal.ofReal D) : ∫ y, sgpA g f y ≤ 6 * D := by
  have h := sgp_excess_le g f hf hfpos hfi hD hKL
  have e : ∫ y, sgpA g f y = ∫ z, sgpFA g f z := (sgp_fubini _ (sgpFA_int g f hf hfpos)).2
  rw [e]
  exact h

lemma sgp_Q_bound (g : Measure Phase) [IsFiniteMeasure g] (f : Phase → ℝ) [IsFiniteMeasure (sgpNu f)]
    (hf : Measurable f) (hfpos : ∀ z, 0 < f z) (hfi : Integrable f) {D : ℝ} (hD : 0 < D)
    (hKL : klDiv g (sgpNu f) ≤ ENNReal.ofReal D) : ∫ y, sgpQ g f y ≤ 6 * D := by
  have h := sgp_small_le g f hf hfpos hfi hD hKL
  have e : ∫ y, sgpQ g f y = ∫ z, sgpFQ g f z := (sgp_fubini _ (sgpFQ_int g f hf hfpos hfi)).2
  rw [e]
  exact h

end ChaosF.Proofs
