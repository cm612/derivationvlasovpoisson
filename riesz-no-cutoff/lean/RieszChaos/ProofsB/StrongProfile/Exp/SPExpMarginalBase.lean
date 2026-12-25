module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpJetBootstrap
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Marginal jets: differentiating `y ↦ ∫ v, f (y, v) dv`

We restrict phase multilinear forms to the position subspace and differentiate
under the velocity integral.  The main output is `marginalJets`: if
`f : Phase → ℝ` is `C^m` with exponentially decaying iterated derivatives,
then `ρ y = ∫ v, f (y, v) dv` has iterated derivatives
`iteratedFDeriv ℝ j ρ y = ∫ v, yJet j f y v dv` with exponential decay, and
`fderiv (iteratedFDeriv ℝ j ρ) y = curryLeft (iteratedFDeriv ℝ (j+1) ρ y)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1

open RieszChaos

/-- The inclusion `y ↦ (y, 0)` of position space into phase space. -/
noncomputable def posInl : Pos →L[ℝ] Phase := ContinuousLinearMap.inl ℝ Pos Pos

lemma norm_posInl_le : ‖posInl‖ ≤ 1 := by
  rw [posInl]
  exact ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos

/-- Restriction of a phase multilinear form to position directions in every
slot, as a continuous linear map. -/
noncomputable def phaseRestrL (j : ℕ) :
    (Phase [×j]→L[ℝ] ℝ) →L[ℝ] (Pos [×j]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => posInl)

/-- Restriction of a phase multilinear form to position directions in every
slot. -/
noncomputable def phaseRestr (j : ℕ) (L : Phase [×j]→L[ℝ] ℝ) : Pos [×j]→L[ℝ] ℝ :=
  phaseRestrL j L

lemma phaseRestr_apply (j : ℕ) (L : Phase [×j]→L[ℝ] ℝ) :
    phaseRestr j L = L.compContinuousLinearMap (fun _ : Fin j => posInl) := by
  simp only [phaseRestr, phaseRestrL, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

lemma norm_phaseRestrL_le (j : ℕ) : ‖phaseRestrL j‖ ≤ 1 := by
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMapL_le (𝕜 := ℝ)
    (E := fun _ : Fin j => Pos) (E₁ := fun _ : Fin j => Phase) ℝ
    (fun _ : Fin j => posInl)
  have hprod : ∏ _i : Fin j, ‖posInl‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) norm_posInl_le
  exact h.trans hprod

lemma norm_phaseRestr_le (j : ℕ) (L : Phase [×j]→L[ℝ] ℝ) :
    ‖phaseRestr j L‖ ≤ ‖L‖ := by
  have h := phaseRestrL j |>.le_opNorm L
  calc ‖phaseRestr j L‖ ≤ ‖phaseRestrL j‖ * ‖L‖ := h
    _ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right (norm_phaseRestrL_le j) (norm_nonneg _)
    _ = ‖L‖ := one_mul _

/-- The `j`-th iterated phase derivative of `f` at `(y, v)` restricted to
`j` position directions. -/
noncomputable def yJet (j : ℕ) (f : Phase → ℝ) (y v : Pos) : Pos [×j]→L[ℝ] ℝ :=
  phaseRestr j (iteratedFDeriv ℝ j f (y, v))

lemma norm_yJet_le (j : ℕ) (f : Phase → ℝ) (y v : Pos) :
    ‖yJet j f y v‖ ≤ ‖iteratedFDeriv ℝ j f (y, v)‖ :=
  norm_phaseRestr_le j _

/-- Algebraic compatibility of position restriction with left currying. -/
lemma phaseRestr_curryLeft_apply {j : ℕ} (L : Phase [×(j + 1)]→L[ℝ] ℝ) (h : Pos) :
    phaseRestr j (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Phase) ℝ L
        (posInl h)) =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (phaseRestr (j + 1) L)) h := by
  apply ContinuousMultilinearMap.ext
  intro w
  simp only [phaseRestr_apply, continuousMultilinearCurryLeftEquiv_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ k => simp

/-- Differentiating the position-restricted `j`-th phase derivative in the
position variable. -/
lemma hasFDerivAt_yJet {m : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f)
    {j : ℕ} (hj : j + 1 ≤ m) (v : Pos) (y : Pos) :
    HasFDerivAt (fun y' : Pos => yJet j f y' v)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f y v)) y := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (y, v) := by
    have h1 : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
      (contDiff_nat_iff_continuous_differentiable.mp (hf.of_le (by exact_mod_cast hj))).2 j
        (by omega)
    exact h1 (y, v)
  have hfderiv : fderiv ℝ (iteratedFDeriv ℝ j f) (y, v) =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Phase) ℝ
        (iteratedFDeriv ℝ (j + 1) f (y, v)) := by
    have h := congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (E := Phase) (F := ℝ)
      (f := f) (n := j)) (y, v)
    simpa [Function.comp_def] using h
  -- chain rule with `y' ↦ (y', v)`
  have hsub : HasFDerivAt (fun y' : Pos => (y', v)) posInl y := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const v y)
    exact h
  have hcomp := hdiff.hasFDerivAt.comp y hsub
  have hcomp' : HasFDerivAt (fun y' : Pos => iteratedFDeriv ℝ j f (y', v))
      ((fderiv ℝ (iteratedFDeriv ℝ j f) (y, v)).comp posInl) y := by
    simpa [Function.comp_def] using hcomp
  -- postcompose with the restriction
  have hpost := (phaseRestrL j).hasFDerivAt.comp y hcomp'
  have hEq : (phaseRestrL j).comp
        ((fderiv ℝ (iteratedFDeriv ℝ j f) (y, v)).comp posInl) =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f y v) := by
    apply ContinuousLinearMap.ext
    intro h
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hfderiv]
    exact phaseRestr_curryLeft_apply _ h
  rw [← hEq]
  exact hpost


/-! ## Decay and integrability of the restricted jets -/

lemma phase_norm_le_max_sum (y v : Pos) :
    (‖y‖ + ‖v‖) / 2 ≤ ‖((y, v) : Phase)‖ := by
  rw [Prod.norm_def]
  have h1 : ‖y‖ ≤ max ‖y‖ ‖v‖ := le_max_left _ _
  have h2 : ‖v‖ ≤ max ‖y‖ ‖v‖ := le_max_right _ _
  linarith

lemma yJet_decay {j : ℕ} {f : Phase → ℝ} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hb : ∀ z : Phase, ‖iteratedFDeriv ℝ j f z‖ ≤ C * Real.exp (-(c * ‖z‖))) (y v : Pos) :
    ‖yJet j f y v‖ ≤
      C * Real.exp (-(c / 2 * ‖y‖)) * Real.exp (-(c / 2 * ‖v‖)) := by
  have h1 := norm_yJet_le j f y v
  have h2 := hb (y, v)
  have h3 : Real.exp (-(c * ‖((y, v) : Phase)‖)) ≤
      Real.exp (-(c / 2 * ‖y‖)) * Real.exp (-(c / 2 * ‖v‖)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmax := phase_norm_le_max_sum y v
    have h4 : c * ((‖y‖ + ‖v‖) / 2) ≤ c * ‖((y, v) : Phase)‖ :=
      mul_le_mul_of_nonneg_left hmax hc.le
    have heq : c / 2 * ‖y‖ + c / 2 * ‖v‖ = c * ((‖y‖ + ‖v‖) / 2) := by ring
    linarith
  calc ‖yJet j f y v‖ ≤ ‖iteratedFDeriv ℝ j f (y, v)‖ := h1
    _ ≤ C * Real.exp (-(c * ‖((y, v) : Phase)‖)) := h2
    _ ≤ C * (Real.exp (-(c / 2 * ‖y‖)) * Real.exp (-(c / 2 * ‖v‖))) :=
        mul_le_mul_of_nonneg_left h3 hC0
    _ = C * Real.exp (-(c / 2 * ‖y‖)) * Real.exp (-(c / 2 * ‖v‖)) := by ring

lemma yJet_continuous {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f) (hj : j ≤ m) (y : Pos) :
    Continuous (fun v : Pos => yJet j f y v) := by
  have hle : (j : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hj
  have h1 : Continuous (fun z : Phase => iteratedFDeriv ℝ j f z) :=
    (contDiff_nat_iff_continuous_differentiable.mp (hf.of_le hle)).1 j le_rfl
  have h2 : Continuous (fun v : Pos => ((y, v) : Phase)) :=
    continuous_const.prodMk continuous_id
  exact (phaseRestrL j).continuous.comp (h1.comp h2)

lemma yJet_integrable {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f) (hj : j ≤ m)
    {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hb : ∀ z : Phase, ‖iteratedFDeriv ℝ j f z‖ ≤ C * Real.exp (-(c * ‖z‖))) (y : Pos) :
    Integrable (fun v : Pos => yJet j f y v) volume := by
  have hint : Integrable (fun v : Pos =>
      (C * Real.exp (-(c / 2 * ‖y‖))) * Real.exp (-(c / 2 * ‖v‖))) volume :=
    (spExp_integrable_exp_neg_norm (a := c / 2) (by positivity)).const_mul _
  refine hint.mono' (yJet_continuous hf hj y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  exact yJet_decay hC0 hc hb y v

/-- `yJet 0` is the zero-multilinear form with value `f (y, v)`. -/
lemma yJet_zero (f : Phase → ℝ) (y v : Pos) :
    yJet 0 f y v = (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (f (y, v)) := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [yJet, phaseRestr_apply]
  have hw : w = (0 : Fin 0 → Pos) := Subsingleton.elim _ _
  rw [hw]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hval : (fun i : Fin 0 => posInl ((0 : Fin 0 → Pos) i)) = (0 : Fin 0 → Phase) := by
    funext i; exact Fin.elim0 i
  rw [hval]
  have hL : iteratedFDeriv ℝ 0 f (y, v) =
      (continuousMultilinearCurryFin0 ℝ Phase ℝ).symm (f (y, v)) := rfl
  rw [hL]
  have hLval : (continuousMultilinearCurryFin0 ℝ Phase ℝ).symm (f (y, v))
      (0 : Fin 0 → Phase) = f (y, v) := by
    rw [← continuousMultilinearCurryFin0_apply, LinearIsometryEquiv.apply_symm_apply]
  have hRval : (continuousMultilinearCurryFin0 ℝ Pos ℝ).symm (f (y, v))
      (0 : Fin 0 → Pos) = f (y, v) := by
    rw [← continuousMultilinearCurryFin0_apply, LinearIsometryEquiv.apply_symm_apply]
  exact hLval.trans hRval.symm

/-! ## The marginal jet theorem -/

/-- **Marginal jets.**  If `f : Phase → ℝ` is `C^m` with exponentially decaying
iterated derivatives, then `ρ y = ∫ v, f (y, v) dv` has iterated derivatives
`iteratedFDeriv ℝ j ρ y = ∫ v, yJet j f y v dv` with exponential decay, and
each `iteratedFDeriv ℝ j ρ` (`j < m`) is differentiable with derivative
`curryLeft (iteratedFDeriv ℝ (j+1) ρ y)`.

The auxiliary results above (`phaseRestr`, `hasFDerivAt_yJet`, decay and
integrability of `yJet`) are proved here; the dominated-differentiation
assembly finishing `marginal_jets` is in `SPExpMarginal.lean`. -/

lemma yJet_joint_continuous {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f) (hj : j ≤ m) :
    Continuous (fun p : Pos × Pos => yJet j f p.1 p.2) := by
  have hle : (j : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hj
  have h1 : Continuous (fun z : Phase => iteratedFDeriv ℝ j f z) :=
    (contDiff_nat_iff_continuous_differentiable.mp (hf.of_le hle)).1 j le_rfl
  exact (phaseRestrL j).continuous.comp h1

lemma yJet_continuous_left {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f) (hj : j ≤ m)
    (v : Pos) :
    Continuous (fun y : Pos => yJet j f y v) := by
  have hle : (j : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hj
  have h1 : Continuous (fun z : Phase => iteratedFDeriv ℝ j f z) :=
    (contDiff_nat_iff_continuous_differentiable.mp (hf.of_le hle)).1 j le_rfl
  have h2 : Continuous (fun y : Pos => ((y, v) : Phase)) :=
    continuous_id.prodMk continuous_const
  exact (phaseRestrL j).continuous.comp (h1.comp h2)

/-- Fundamental theorem of calculus along a line for the restricted jet. -/
lemma yJet_sub_integral {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f) (hj : j + 1 ≤ m)
    (v y h : Pos) :
    yJet j f (y + h) v - yJet j f y v =
      ∫ t in (0 : ℝ)..1,
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (yJet (j + 1) f (y + t • h) v)) h := by
  let G : ℝ → Pos [×j]→L[ℝ] ℝ := fun t => yJet j f (y + t • h) v
  have hG : ∀ t : ℝ, HasDerivAt G
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h) t := by
    intro t
    have hlin : HasDerivAt (fun t : ℝ => y + t • h) h t := by
      have h1 : HasDerivAt (fun t : ℝ => t • h) h t := by
        simpa using (hasDerivAt_id t).smul_const h
      exact h1.const_add y
    have hfd := hasFDerivAt_yJet (m := m) hf (j := j) hj v (y + t • h)
    have hcomp := hfd.comp_hasDerivAt t hlin
    simpa [G, Function.comp_def] using hcomp
  have hcont : Continuous (fun t : ℝ =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h) := by
    have h1 : Continuous (fun t : ℝ => yJet (j + 1) f (y + t • h) v) :=
      (yJet_continuous_left hf hj v).comp (by fun_prop : Continuous fun t : ℝ => y + t • h)
    exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => Pos) ℝ).continuous.comp h1).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := G) (f' := fun t =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h)
    (fun t _ => hG t) (hcont.intervalIntegrable (μ := volume) 0 1)
  have hG10 : G 1 - G 0 = yJet j f (y + h) v - yJet j f y v := by simp [G]
  rw [← hG10, ← hftc]

/-- Evaluating the curried integral at a direction. -/
lemma curryLeft_integral_apply {j : ℕ} {ψ : Pos → (Pos [×(j + 1)]→L[ℝ] ℝ)}
    (hc : Continuous ψ) (hint : Integrable ψ volume) (h : Pos) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (∫ v, ψ v)) h =
      ∫ v, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (ψ v)) h := by
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
  have hcont_e : Continuous (fun v : Pos => e (ψ v)) := e.continuous.comp hc
  have hint2 : Integrable (fun v : Pos => (e (ψ v)) h) volume := by
    have hmeas : AEStronglyMeasurable (fun v : Pos => (e (ψ v)) h) volume :=
      (hcont_e.clm_apply continuous_const).aestronglyMeasurable
    refine (hint.norm.const_mul ‖h‖).mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
    calc ‖(e (ψ v)) h‖ ≤ ‖e (ψ v)‖ * ‖h‖ := (e (ψ v)).le_opNorm h
      _ = ‖ψ v‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖h‖ * ‖ψ v‖ := by ring
  apply ContinuousMultilinearMap.ext
  intro w
  have hL : (e (∫ v, ψ v)) h w = (∫ v, ψ v) (Fin.cons h w) :=
    continuousMultilinearCurryLeftEquiv_apply (∫ v, ψ v) h w
  rw [hL, ContinuousMultilinearMap.integral_apply hint (Fin.cons h w)]
  rw [ContinuousMultilinearMap.integral_apply hint2 w]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v =>
    (continuousMultilinearCurryLeftEquiv_apply (ψ v) h w).symm

lemma yJet_eval_integrable {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f) (hj : j + 1 ≤ m)
    {Cq cq : ℝ} (hCq0 : 0 ≤ Cq) (hcq : 0 < cq)
    (hCq : ∀ z : Phase, ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ Cq * Real.exp (-(cq * ‖z‖)))
    (y h : Pos) :
    Integrable (fun v : Pos => (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => Pos) ℝ (yJet (j + 1) f y v)) h) volume := by
  have hcont : Continuous (fun v : Pos => yJet (j + 1) f y v) :=
    yJet_continuous hf hj y
  have hmeas : AEStronglyMeasurable (fun v : Pos =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f y v)) h) volume :=
    (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ).continuous.comp
      hcont).clm_apply continuous_const).aestronglyMeasurable
  refine ((spExp_integrable_exp_neg_norm hcq).const_mul (Cq * ‖h‖)).mono'
    hmeas (Filter.Eventually.of_forall fun v => ?_)
  have h1 : ‖yJet (j + 1) f y v‖ ≤ Cq * Real.exp (-(cq * ‖v‖)) := by
    refine (norm_yJet_le _ _ _ _).trans ((hCq _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hCq0
    apply Real.exp_le_exp.mpr
    have hv : ‖v‖ ≤ ‖((y, v) : Phase)‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    nlinarith
  calc ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f y v)) h‖
      ≤ ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (yJet (j + 1) f y v)‖ * ‖h‖ :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (yJet (j + 1) f y v)).le_opNorm h
    _ = ‖yJet (j + 1) f y v‖ * ‖h‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (Cq * Real.exp (-(cq * ‖v‖))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = Cq * ‖h‖ * Real.exp (-(cq * ‖v‖)) := by ring

lemma yJet_tavg_integrable {m j : ℕ} {f : Phase → ℝ} (hf : ContDiff ℝ m f)
    (hj : j + 1 ≤ m)
    {Cq cq : ℝ} (hCq0 : 0 ≤ Cq) (hcq : 0 < cq)
    (hCq : ∀ z : Phase, ‖iteratedFDeriv ℝ (j + 1) f z‖ ≤ Cq * Real.exp (-(cq * ‖z‖)))
    (y h : Pos) :
    Integrable (fun v : Pos => ∫ t in (0 : ℝ)..1,
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h) volume := by
  have hjc : Continuous (Function.uncurry (fun (v : Pos) (t : ℝ) =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h)) := by
    have hbase : Continuous (fun q : Pos × ℝ =>
        yJet (j + 1) f (y + q.2 • h) q.1) :=
      (yJet_joint_continuous hf hj).comp
        (by fun_prop : Continuous fun q : Pos × ℝ => ((y + q.2 • h), q.1))
    exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => Pos) ℝ).continuous.clm_apply continuous_const).comp hbase
  have hcontv := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hjc 0 1
  refine ((spExp_integrable_exp_neg_norm hcq).const_mul (Cq * ‖h‖)).mono'
    hcontv.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h‖ ≤ Cq * ‖h‖ * Real.exp (-(cq * ‖v‖)) := by
    intro t _
    have h1 : ‖yJet (j + 1) f (y + t • h) v‖ ≤ Cq * Real.exp (-(cq * ‖v‖)) := by
      refine (norm_yJet_le _ _ _ _).trans ((hCq _).trans ?_)
      apply mul_le_mul_of_nonneg_left _ hCq0
      apply Real.exp_le_exp.mpr
      have hv : ‖v‖ ≤ ‖((y + t • h, v) : Phase)‖ := by
        rw [Prod.norm_def]; exact le_max_right _ _
      nlinarith
    calc ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (yJet (j + 1) f (y + t • h) v)) h‖
        ≤ ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (yJet (j + 1) f (y + t • h) v)‖ * ‖h‖ :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
            (yJet (j + 1) f (y + t • h) v)).le_opNorm h
      _ = ‖yJet (j + 1) f (y + t • h) v‖ * ‖h‖ := by
          rw [LinearIsometryEquiv.norm_map]
      _ ≤ (Cq * Real.exp (-(cq * ‖v‖))) * ‖h‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = Cq * ‖h‖ * Real.exp (-(cq * ‖v‖)) := by ring
  have hcont_norm : Continuous (fun t : ℝ =>
      ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
        (yJet (j + 1) f (y + t • h) v)) h‖) := by
    have hbase : Continuous (fun t : ℝ => yJet (j + 1) f (y + t • h) v) :=
      (yJet_continuous_left hf hj v).comp (by fun_prop)
    exact (((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j + 1) => Pos) ℝ).continuous.comp hbase).clm_apply
        continuous_const).norm
  calc ‖∫ t in (0 : ℝ)..1,
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (yJet (j + 1) f (y + t • h) v)) h‖
      ≤ ∫ t in (0 : ℝ)..1, ‖(continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => Pos) ℝ (yJet (j + 1) f (y + t • h) v)) h‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, Cq * ‖h‖ * Real.exp (-(cq * ‖v‖)) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hcont_norm.intervalIntegrable _ _) intervalIntegrable_const
          (fun t ht => hpt t ht)
    _ = Cq * ‖h‖ * Real.exp (-(cq * ‖v‖)) := by
        rw [intervalIntegral.integral_const]; simp

end RieszChaos.I1
