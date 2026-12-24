module

public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Parametric kernel families closed under composition

A `BqFam μ G` is a family `y ↦ G y` of real kernels on phase space, jointly
continuous with bounded phase derivatives, `C¹` in the phase variables.  The
composition `∫ G y z w * H y w z' dμ(w)` of two such families is again such a
family when `μ` is a probability measure.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProduct

namespace RieszChaos.Proofs

/-- A parametric family of real kernels on phase space with joint continuity,
uniform bounds, `C¹` regularity in the phase variables, and continuity and
boundedness of the phase derivative. -/
structure BqFam {Y : Type*} [TopologicalSpace Y] (μ : Measure Phase)
    (G : Y → Phase → Phase → ℝ) : Prop where
  cont : Continuous fun p : Y × (Phase × Phase) => G p.1 p.2.1 p.2.2
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y z z', |G y z z'| ≤ C
  diff : ∀ y, ContDiff ℝ 1 (fun q : Phase × Phase => G y q.1 q.2)
  dcont : Continuous fun p : Y × (Phase × Phase) =>
    fderiv ℝ (fun q : Phase × Phase => G p.1 q.1 q.2) p.2
  dbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ y (p : Phase × Phase),
    ‖fderiv ℝ (fun q : Phase × Phase => G y q.1 q.2) p‖ ≤ C

/-- The composition kernel `(G ∘ H)(y, z, z') = ∫ G y z w * H y w z' dμ(w)`. -/
noncomputable def bqComp {Y : Type*} (μ : Measure Phase) (G H : Y → Phase → Phase → ℝ)
    (y : Y) (z z' : Phase) : ℝ :=
  ∫ w : Phase, G y z w * H y w z' ∂μ

/-- The projection `v ↦ (v.1, 0)` on `Phase × Phase`. -/
noncomputable def bqP1 : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (ContinuousLinearMap.fst ℝ Phase Phase).prod (0 : (Phase × Phase) →L[ℝ] Phase)

/-- The projection `v ↦ (0, v.2)` on `Phase × Phase`. -/
noncomputable def bqP2 : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (0 : (Phase × Phase) →L[ℝ] Phase).prod (ContinuousLinearMap.snd ℝ Phase Phase)

lemma bqP1_norm_le : ‖bqP1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h : bqP1 v = (v.1, 0) := rfl
  rw [h, one_mul, Prod.norm_def, norm_zero]
  exact max_le (norm_fst_le v) (norm_nonneg v)

lemma bqP2_norm_le : ‖bqP2‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h : bqP2 v = (0, v.2) := rfl
  rw [h, one_mul, Prod.norm_def, norm_zero]
  exact max_le (norm_nonneg v) (norm_snd_le v)

section Comp

variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {μ : Measure Phase}
  [IsProbabilityMeasure μ] {G H : Y → Phase → Phase → ℝ}

/-- The phase derivative of the integrand of `bqComp` at `p = (y, q)` in the
variable `q`, for the fixed `w`. -/
noncomputable def bqDer (G H : Y → Phase → Phase → ℝ) (p : Y × (Phase × Phase)) (w : Phase) :
    (Phase × Phase) →L[ℝ] ℝ :=
  G p.1 p.2.1 w • ((fderiv ℝ (fun r : Phase × Phase => H p.1 r.1 r.2) (w, p.2.2)).comp bqP2) +
    H p.1 w p.2.2 • ((fderiv ℝ (fun r : Phase × Phase => G p.1 r.1 r.2) (p.2.1, w)).comp bqP1)

lemma bq_hasFDerivAt_left (hG : BqFam μ G) (y : Y) (w : Phase) (q : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => G y q.1 w)
      ((fderiv ℝ (fun r : Phase × Phase => G y r.1 r.2) (q.1, w)).comp bqP1) q := by
  have h1 : HasFDerivAt (fun r : Phase × Phase => G y r.1 r.2)
      (fderiv ℝ (fun r : Phase × Phase => G y r.1 r.2) (q.1, w)) (q.1, w) :=
    ((hG.diff y).differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasFDerivAt (fun r : Phase × Phase => (r.1, w)) bqP1 q :=
    (hasFDerivAt_fst).prodMk (hasFDerivAt_const w q)
  exact h1.comp q h2

lemma bq_hasFDerivAt_right (hH : BqFam μ H) (y : Y) (w : Phase) (q : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => H y w q.2)
      ((fderiv ℝ (fun r : Phase × Phase => H y r.1 r.2) (w, q.2)).comp bqP2) q := by
  have h1 : HasFDerivAt (fun r : Phase × Phase => H y r.1 r.2)
      (fderiv ℝ (fun r : Phase × Phase => H y r.1 r.2) (w, q.2)) (w, q.2) :=
    ((hH.diff y).differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasFDerivAt (fun r : Phase × Phase => (w, r.2)) bqP2 q :=
    (hasFDerivAt_const w q).prodMk (hasFDerivAt_snd)
  exact h1.comp q h2

/-- Pointwise (in `w`) derivative of the integrand of the composition. -/
lemma bq_hasFDerivAt_integrand (hG : BqFam μ G) (hH : BqFam μ H) (y : Y) (w : Phase)
    (q : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => G y q.1 w * H y w q.2) (bqDer G H (y, q) w) q := by
  exact (bq_hasFDerivAt_left hG y w q).mul (bq_hasFDerivAt_right hH y w q)

/-- Norm bound for the integrand derivative. -/
lemma bq_der_norm_le {CG DG CH DH : ℝ} (hCG : ∀ y z z', |G y z z'| ≤ CG)
    (hCH : ∀ y z z', |H y z z'| ≤ CH)
    (hDG : ∀ y (p : Phase × Phase), ‖fderiv ℝ (fun q : Phase × Phase => G y q.1 q.2) p‖ ≤ DG)
    (hDH : ∀ y (p : Phase × Phase), ‖fderiv ℝ (fun q : Phase × Phase => H y q.1 q.2) p‖ ≤ DH)
    (hCG0 : 0 ≤ CG) (hCH0 : 0 ≤ CH) (hDG0 : 0 ≤ DG) (hDH0 : 0 ≤ DH)
    (p : Y × (Phase × Phase)) (w : Phase) :
    ‖bqDer G H p w‖ ≤ CG * DH + CH * DG := by
  unfold bqDer
  have hA : ‖(fderiv ℝ (fun r : Phase × Phase => H p.1 r.1 r.2) (w, p.2.2)).comp bqP2‖ ≤ DH := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ DH * 1 := mul_le_mul (hDH p.1 _) bqP2_norm_le (norm_nonneg _) hDH0
      _ = DH := mul_one _
  have hB : ‖(fderiv ℝ (fun r : Phase × Phase => G p.1 r.1 r.2) (p.2.1, w)).comp bqP1‖ ≤ DG := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ DG * 1 := mul_le_mul (hDG p.1 _) bqP1_norm_le (norm_nonneg _) hDG0
      _ = DG := mul_one _
  have h1 : ‖G p.1 p.2.1 w‖ ≤ CG := by
    rw [Real.norm_eq_abs]; exact hCG _ _ _
  have h2 : ‖H p.1 w p.2.2‖ ≤ CH := by
    rw [Real.norm_eq_abs]; exact hCH _ _ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have e1 := mul_le_mul h1 hA (norm_nonneg _) hCG0
  have e2 := mul_le_mul h2 hB (norm_nonneg _) hCH0
  linarith


lemma bq_cont_w_G (hG : BqFam μ G) (y : Y) (z : Phase) : Continuous fun w : Phase => G y z w :=
  hG.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma bq_cont_w_H (hH : BqFam μ H) (y : Y) (z' : Phase) : Continuous fun w : Phase => H y w z' :=
  hH.cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

lemma bq_cont_bqDer_w (hG : BqFam μ G) (hH : BqFam μ H) (p : Y × (Phase × Phase)) :
    Continuous fun w : Phase => bqDer G H p w := by
  unfold bqDer
  have hdH : Continuous fun w : Phase => fderiv ℝ (fun r : Phase × Phase => H p.1 r.1 r.2) (w, p.2.2) :=
    hH.dcont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hdG : Continuous fun w : Phase => fderiv ℝ (fun r : Phase × Phase => G p.1 r.1 r.2) (p.2.1, w) :=
    hG.dcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact ((bq_cont_w_G hG p.1 p.2.1).smul (hdH.clm_comp continuous_const)).add
    ((bq_cont_w_H hH p.1 p.2.2).smul (hdG.clm_comp continuous_const))

lemma bq_cont_bqDer_p (hG : BqFam μ G) (hH : BqFam μ H) (w : Phase) :
    Continuous fun p : Y × (Phase × Phase) => bqDer G H p w := by
  unfold bqDer
  have hdH : Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun r : Phase × Phase => H p.1 r.1 r.2) (w, p.2.2) :=
    hH.dcont.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  have hdG : Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun r : Phase × Phase => G p.1 r.1 r.2) (p.2.1, w) :=
    hG.dcont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const))
  have hG' : Continuous fun p : Y × (Phase × Phase) => G p.1 p.2.1 w :=
    hG.cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const))
  have hH' : Continuous fun p : Y × (Phase × Phase) => H p.1 w p.2.2 :=
    hH.cont.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  exact (hG'.smul (hdH.clm_comp continuous_const)).add (hH'.smul (hdG.clm_comp continuous_const))

/-- The composed kernel has the expected derivative at every point. -/
lemma bq_comp_hasFDerivAt (hG : BqFam μ G) (hH : BqFam μ H) (y : Y) (q : Phase × Phase) :
    HasFDerivAt (fun x : Phase × Phase => bqComp μ G H y x.1 x.2)
      (∫ w, bqDer G H (y, q) w ∂μ) q := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.bdd
  obtain ⟨CH, hCH0, hCH⟩ := hH.bdd
  obtain ⟨DG, hDG0, hDG⟩ := hG.dbdd
  obtain ⟨DH, hDH0, hDH⟩ := hH.dbdd
  have hbd : ∀ (p : Y × (Phase × Phase)) (w : Phase),
      ‖bqDer G H p w‖ ≤ CG * DH + CH * DG :=
    fun p w => bq_der_norm_le hCG hCH hDG hDH hCG0 hCH0 hDG0 hDH0 p w
  have hint : ∀ (x : Phase × Phase), Integrable (fun w : Phase => G y x.1 w * H y w x.2) μ := by
    intro x
    refine (integrable_const (CG * CH)).mono' ((bq_cont_w_G hG y x.1).mul
      (bq_cont_w_H hH y x.2)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hCG _ _ _) (hCH _ _ _) (abs_nonneg _) hCG0
  unfold bqComp
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (x : Phase × Phase) (w : Phase) => G y x.1 w * H y w x.2)
    (F' := fun (x : Phase × Phase) (w : Phase) => bqDer G H (y, x) w)
    (bound := fun _ => CG * DH + CH * DG) Filter.univ_mem
    (Filter.Eventually.of_forall fun x =>
      ((bq_cont_w_G hG y x.1).mul (bq_cont_w_H hH y x.2)).aestronglyMeasurable)
    (hint q) (bq_cont_bqDer_w hG hH (y, q)).aestronglyMeasurable
    (ae_of_all _ fun w x _ => hbd (y, x) w) (integrable_const _)
    (ae_of_all _ fun w x _ => bq_hasFDerivAt_integrand hG hH y w x)

lemma bq_comp_fderiv (hG : BqFam μ G) (hH : BqFam μ H) (y : Y) (q : Phase × Phase) :
    fderiv ℝ (fun x : Phase × Phase => bqComp μ G H y x.1 x.2) q =
      ∫ w, bqDer G H (y, q) w ∂μ :=
  (bq_comp_hasFDerivAt hG hH y q).fderiv

lemma bq_comp_dcont_aux (hG : BqFam μ G) (hH : BqFam μ H) :
    Continuous fun p : Y × (Phase × Phase) => ∫ w, bqDer G H p w ∂μ := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.bdd
  obtain ⟨CH, hCH0, hCH⟩ := hH.bdd
  obtain ⟨DG, hDG0, hDG⟩ := hG.dbdd
  obtain ⟨DH, hDH0, hDH⟩ := hH.dbdd
  refine continuous_of_dominated (bound := fun _ => CG * DH + CH * DG)
    (fun p => (bq_cont_bqDer_w hG hH p).aestronglyMeasurable)
    (fun p => ae_of_all _ fun w => bq_der_norm_le hCG hCH hDG hDH hCG0 hCH0 hDG0 hDH0 p w)
    (integrable_const _) (ae_of_all _ fun w => bq_cont_bqDer_p hG hH w)

/-- The composition of two families is a family. -/
theorem bq_comp (hG : BqFam μ G) (hH : BqFam μ H) : BqFam μ (bqComp μ G H) := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.bdd
  obtain ⟨CH, hCH0, hCH⟩ := hH.bdd
  obtain ⟨DG, hDG0, hDG⟩ := hG.dbdd
  obtain ⟨DH, hDH0, hDH⟩ := hH.dbdd
  have hcont : Continuous fun p : Y × (Phase × Phase) => bqComp μ G H p.1 p.2.1 p.2.2 := by
    unfold bqComp
    refine continuous_of_dominated (bound := fun _ => CG * CH)
      (fun p => ((bq_cont_w_G hG p.1 p.2.1).mul (bq_cont_w_H hH p.1 p.2.2)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun w => ?_) (integrable_const _)
      (ae_of_all _ fun w => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hCG _ _ _) (hCH _ _ _) (abs_nonneg _) hCG0
    · exact (hG.cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        continuous_const))).mul (hH.cont.comp (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hdiff : ∀ y, ContDiff ℝ 1 (fun q : Phase × Phase => bqComp μ G H y q.1 q.2) := by
    intro y
    refine contDiff_one_iff_fderiv.2 ⟨fun q => (bq_comp_hasFDerivAt hG hH y q).differentiableAt, ?_⟩
    have e : fderiv ℝ (fun q : Phase × Phase => bqComp μ G H y q.1 q.2) =
        fun q => ∫ w, bqDer G H (y, q) w ∂μ := funext fun q => bq_comp_fderiv hG hH y q
    rw [e]
    exact (bq_comp_dcont_aux hG hH).comp (continuous_const.prodMk continuous_id)
  refine ⟨hcont, ⟨CG * CH, mul_nonneg hCG0 hCH0, fun y z z' => ?_⟩, hdiff, ?_, ?_⟩
  · unfold bqComp
    have hb : ∀ w : Phase, ‖G y z w * H y w z'‖ ≤ CG * CH := fun w => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hCG _ _ _) (hCH _ _ _) (abs_nonneg _) hCG0
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := CG * CH)
      (Filter.Eventually.of_forall hb)
    simpa [Real.norm_eq_abs] using this
  · have e : ∀ p : Y × (Phase × Phase), fderiv ℝ (fun x : Phase × Phase => bqComp μ G H p.1 x.1 x.2) p.2 =
        ∫ w, bqDer G H p w ∂μ := fun p => bq_comp_fderiv hG hH p.1 p.2
    simp only [e]
    exact bq_comp_dcont_aux hG hH
  · refine ⟨CG * DH + CH * DG, by positivity, fun y p => ?_⟩
    rw [bq_comp_fderiv hG hH y p]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := CG * DH + CH * DG)
      (Filter.Eventually.of_forall fun w => bq_der_norm_le hCG hCH hDG hDH hCG0 hCH0 hDG0 hDH0 (y, p) w)
    simpa using this

end Comp

section Ops

variable {Y : Type*} [TopologicalSpace Y] {μ : Measure Phase}

/-- The projection `v ↦ (v.2, v.1)` on `Phase × Phase`, of norm at most one. -/
noncomputable def bqSwapCLM : (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  (ContinuousLinearMap.snd ℝ Phase Phase).prod (ContinuousLinearMap.fst ℝ Phase Phase)

lemma bqSwapCLM_norm_le : ‖bqSwapCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h : bqSwapCLM v = (v.2, v.1) := rfl
  rw [h, one_mul, Prod.norm_def]
  exact max_le (norm_snd_le v) (norm_fst_le v)

/-- Sum of two families. -/
theorem bq_add {G H : Y → Phase → Phase → ℝ} (hG : BqFam μ G) (hH : BqFam μ H) :
    BqFam μ (fun y z z' => G y z z' + H y z z') := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.bdd
  obtain ⟨CH, hCH0, hCH⟩ := hH.bdd
  obtain ⟨DG, hDG0, hDG⟩ := hG.dbdd
  obtain ⟨DH, hDH0, hDH⟩ := hH.dbdd
  have e : ∀ p : Y × (Phase × Phase), fderiv ℝ (fun q : Phase × Phase => G p.1 q.1 q.2 + H p.1 q.1 q.2) p.2 =
      fderiv ℝ (fun q : Phase × Phase => G p.1 q.1 q.2) p.2 +
        fderiv ℝ (fun q : Phase × Phase => H p.1 q.1 q.2) p.2 := fun p =>
    fderiv_add ((hG.diff p.1).differentiable (by norm_num) _)
      ((hH.diff p.1).differentiable (by norm_num) _)
  refine ⟨hG.cont.add hH.cont, ⟨CG + CH, add_nonneg hCG0 hCH0, fun y z z' => ?_⟩,
    fun y => (hG.diff y).add (hH.diff y), ?_, ⟨DG + DH, add_nonneg hDG0 hDH0, fun y p => ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (hCG _ _ _) (hCH _ _ _))
  · show Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => G p.1 q.1 q.2 + H p.1 q.1 q.2) p.2
    simp only [e]
    exact hG.dcont.add hH.dcont
  · show ‖fderiv ℝ (fun q : Phase × Phase => G y q.1 q.2 + H y q.1 q.2) p‖ ≤ DG + DH
    have h : fderiv ℝ (fun q : Phase × Phase => G y q.1 q.2 + H y q.1 q.2) p =
        fderiv ℝ (fun q : Phase × Phase => G y q.1 q.2) p +
          fderiv ℝ (fun q : Phase × Phase => H y q.1 q.2) p := e (y, p)
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (hDG _ _) (hDH _ _))

/-- Negation of a family. -/
theorem bq_neg {G : Y → Phase → Phase → ℝ} (hG : BqFam μ G) :
    BqFam μ (fun y z z' => -G y z z') := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.bdd
  obtain ⟨DG, hDG0, hDG⟩ := hG.dbdd
  refine ⟨hG.cont.neg, ⟨CG, hCG0, fun y z z' => ?_⟩, fun y => (hG.diff y).neg,
    ?_, ⟨DG, hDG0, fun y p => ?_⟩⟩
  · rw [abs_neg]; exact hCG _ _ _
  · have e : ∀ p : Y × (Phase × Phase), fderiv ℝ (fun q : Phase × Phase => -G p.1 q.1 q.2) p.2 =
        -fderiv ℝ (fun q : Phase × Phase => G p.1 q.1 q.2) p.2 := fun p =>
      ((((hG.diff p.1).differentiable (by norm_num) _).hasFDerivAt).neg).fderiv
    show Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => -G p.1 q.1 q.2) p.2
    simp only [e]
    exact hG.dcont.neg
  · show ‖fderiv ℝ (fun q : Phase × Phase => -G y q.1 q.2) p‖ ≤ DG
    have h : fderiv ℝ (fun q : Phase × Phase => -G y q.1 q.2) p =
        -fderiv ℝ (fun q : Phase × Phase => G y q.1 q.2) p :=
      ((((hG.diff y).differentiable (by norm_num) _).hasFDerivAt).neg).fderiv
    rw [h, norm_neg]
    exact hDG _ _

/-- Transposition of a family. -/
theorem bq_transpose {G : Y → Phase → Phase → ℝ} (hG : BqFam μ G) :
    BqFam μ (fun y z z' => G y z' z) := by
  obtain ⟨CG, hCG0, hCG⟩ := hG.bdd
  obtain ⟨DG, hDG0, hDG⟩ := hG.dbdd
  have hsw : ∀ y (p : Phase × Phase), fderiv ℝ (fun q : Phase × Phase => G y q.2 q.1) p =
      (fderiv ℝ (fun r : Phase × Phase => G y r.1 r.2) (p.2, p.1)).comp bqSwapCLM := by
    intro y p
    have hd : HasFDerivAt (fun r : Phase × Phase => G y r.1 r.2)
        (fderiv ℝ (fun r : Phase × Phase => G y r.1 r.2) (p.2, p.1)) (p.2, p.1) :=
      ((hG.diff y).differentiable (by norm_num) _).hasFDerivAt
    have hs : HasFDerivAt (fun q : Phase × Phase => (q.2, q.1)) bqSwapCLM p :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    exact (hd.comp p hs).fderiv
  refine ⟨?_, ⟨CG, hCG0, fun y z z' => hCG _ _ _⟩, fun y => ?_, ?_, ⟨DG, hDG0, fun y p => ?_⟩⟩
  · exact hG.cont.comp (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_snd)))
  · exact (ContDiff.comp (hG.diff y) (contDiff_snd.prodMk contDiff_fst))
  · show Continuous fun p : Y × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => G p.1 q.2 q.1) p.2
    simp only [hsw]
    exact (hG.dcont.comp (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_snd)))).clm_comp continuous_const
  · show ‖fderiv ℝ (fun q : Phase × Phase => G y q.2 q.1) p‖ ≤ DG
    rw [hsw]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ DG * 1 := mul_le_mul (hDG _ _) bqSwapCLM_norm_le (norm_nonneg _) hDG0
      _ = DG := mul_one _

/-- Precomposition of a family with a continuous reparametrisation. -/
theorem bq_precomp {Y' : Type*} [TopologicalSpace Y'] {G : Y → Phase → Phase → ℝ}
    (hG : BqFam μ G) {g : Y' → Y} (hg : Continuous g) :
    BqFam μ (fun y' => G (g y')) :=
  ⟨hG.cont.comp ((hg.comp continuous_fst).prodMk continuous_snd),
    (by obtain ⟨C, hC0, hC⟩ := hG.bdd; exact ⟨C, hC0, fun y' => hC (g y')⟩),
    fun y' => hG.diff (g y'),
    hG.dcont.comp ((hg.comp continuous_fst).prodMk continuous_snd),
    (by obtain ⟨C, hC0, hC⟩ := hG.dbdd; exact ⟨C, hC0, fun y' => hC (g y')⟩)⟩

end Ops

section Unique

open RieszChaos

/-- A continuous bounded kernel representing an integral operator on `L²(μ)` is
unique at every point, for an open-positive finite measure `μ`. -/
theorem bq_unique {μ : Measure Phase} [IsFiniteMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
    {K₁ K₂ : Phase → Phase → ℝ}
    (hK₁ : Continuous fun p : Phase × Phase => K₁ p.1 p.2)
    (hK₂ : Continuous fun p : Phase × Phase => K₂ p.1 p.2)
    (hB₁ : ∃ C : ℝ, ∀ z z', |K₁ z z'| ≤ C) (hB₂ : ∃ C : ℝ, ∀ z z', |K₂ z z'| ≤ C)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h₁ : RepresentsIntegralOperator K₁ T) (h₂ : RepresentsIntegralOperator K₂ T) :
    ∀ z z', K₁ z z' = K₂ z z' := by
  obtain ⟨C₁, hC₁⟩ := hB₁
  obtain ⟨C₂, hC₂⟩ := hB₂
  intro z0 z1
  by_contra hne
  set D : Phase × Phase → ℝ := fun p => K₁ p.1 p.2 - K₂ p.1 p.2 with hD
  have hDc : Continuous D := hK₁.sub hK₂
  have hDb : ∀ z z', |K₁ z z' - K₂ z z'| ≤ C₁ + C₂ := fun z z' =>
    (abs_sub _ _).trans (add_le_add (hC₁ z z') (hC₂ z z'))
  have hδ : D (z0, z1) ≠ 0 := sub_ne_zero.2 hne
  set δ := D (z0, z1) with hδdef
  have hδpos : 0 < δ ^ 2 := by positivity
  have hlt : δ ^ 2 / 2 < δ * δ := by nlinarith
  have hev : ∀ᶠ p in 𝓝 (z0, z1), δ ^ 2 / 2 < δ * D p :=
    ((hDc.continuousAt (x := (z0, z1))).tendsto.const_mul δ).eventually
      (Ioi_mem_nhds hlt)
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨V, hVsub, hVo, hz1V⟩ := mem_nhds_iff.1 hb
  have hVm : MeasurableSet V := hVo.measurableSet
  have hμV : 0 < μ V := hVo.measure_pos μ ⟨z1, hz1V⟩
  have hμVr : 0 < μ.real V := ENNReal.toReal_pos hμV.ne' (measure_ne_top μ V)
  set F : Lp ℝ 2 μ := indicatorConstLp (2 : ENNReal) hVm (measure_ne_top μ V) (1 : ℝ) with hF
  have hFae : (F : Phase → ℝ) =ᵐ[μ] V.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  have hKint : ∀ (K : Phase → Phase → ℝ) (C : ℝ), Continuous (fun p : Phase × Phase => K p.1 p.2) →
      (∀ z z', |K z z'| ≤ C) → ∀ x, Integrable (fun y => K x y) μ := by
    intro K C hK hKC x
    refine (integrable_const C).mono'
      ((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]; exact hKC x y
  have hDint : ∀ x, Integrable (fun y => D (x, y)) μ := fun x =>
    (integrable_const (C₁ + C₂)).mono'
      ((hDc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hDb x y)
  -- the two representations agree a.e. in `x`, after testing against `F`
  have hrep : ∀ᵐ x ∂μ, ∫ y, V.indicator (fun y => K₁ x y) y ∂μ =
      ∫ y, V.indicator (fun y => K₂ x y) y ∂μ := by
    filter_upwards [h₁ F, h₂ F] with x e1 e2
    have i1 : ∫ y, K₁ x y * (F : Phase → ℝ) y ∂μ = ∫ y, V.indicator (fun y => K₁ x y) y ∂μ := by
      refine integral_congr_ae (hFae.mono fun y hy => ?_)
      dsimp only; rw [hy]; by_cases hyV : y ∈ V <;> simp [hyV]
    have i2 : ∫ y, K₂ x y * (F : Phase → ℝ) y ∂μ = ∫ y, V.indicator (fun y => K₂ x y) y ∂μ := by
      refine integral_congr_ae (hFae.mono fun y hy => ?_)
      dsimp only; rw [hy]; by_cases hyV : y ∈ V <;> simp [hyV]
    rw [← i1, ← i2, ← e1, ← e2]
  have hI : ∀ᵐ x ∂μ, ∫ y, V.indicator (fun y => D (x, y)) y ∂μ = 0 := by
    filter_upwards [hrep] with x hx
    have hsplit : (fun y => V.indicator (fun y => D (x, y)) y) =
        fun y => V.indicator (fun y => K₁ x y) y - V.indicator (fun y => K₂ x y) y := by
      funext y; by_cases hyV : y ∈ V <;> simp [hD, hyV]
    rw [hsplit, integral_sub, hx, sub_self]
    · exact ((hKint K₁ C₁ hK₁ hC₁ x).indicator hVm)
    · exact ((hKint K₂ C₂ hK₂ hC₂ x).indicator hVm)
  -- positivity on `U × V`
  have hpos : ∀ x ∈ {x | pa x}, ∫ y, V.indicator (fun y => D (x, y)) y ∂μ ≠ 0 := by
    intro x hx
    have hmono : ∫ y, V.indicator (fun _ => δ ^ 2 / 2) y ∂μ ≤
        ∫ y, δ * V.indicator (fun y => D (x, y)) y ∂μ := by
      refine integral_mono ((integrable_const _).indicator hVm)
        (((hDint x).indicator hVm).const_mul δ) (fun y => ?_)
      by_cases hyV : y ∈ V
      · simp only [Set.indicator_of_mem hyV]
        exact le_of_lt (hab hx (hVsub hyV))
      · simp [hyV]
    rw [integral_const_mul, integral_indicator_const _ hVm] at hmono
    intro h0
    rw [h0, mul_zero] at hmono
    simp only [smul_eq_mul] at hmono
    nlinarith [hδpos, hμVr]
  -- contradiction with `μ U > 0`
  have hUpos : 0 < μ {x | pa x} := MeasureTheory.Measure.measure_pos_of_mem_nhds μ ha
  have hnull := ae_iff.1 hI
  refine hUpos.ne' (measure_mono_null (fun x hx => ?_) hnull)
  exact fun h => hpos x hx h

end Unique

end RieszChaos.Proofs
