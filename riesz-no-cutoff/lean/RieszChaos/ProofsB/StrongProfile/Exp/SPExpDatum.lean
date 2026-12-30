module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationMain
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The non-Gaussian test datum `exp(-⟨z⟩)`

The Gaussian datum `spDatum` of `SFGauss.lean` has velocity score `-2v` and
logarithm `const - |z|²`, so it cannot satisfy `UniformBoundedLipschitzScore`
or `UniformLogDerivativeBounds` (see `SPGaussianObstruction.lean`).  The
paper's example datum (TeX 123) is `exp(-⟨z⟩ + u)` with `u ∈ C_b^∞`.

This file records the simplest case `u = 0`: the normalised density
`spExpDatum z = Z⁻¹ exp(-japaneseBracket z)`, a positive probability
density with smoothness of all orders, exponential decay of all derivatives,
bounded logarithmic derivatives of all positive orders, and a bounded
Lipschitz velocity score `-v / ⟨z⟩`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## Basic properties of the Japanese bracket -/

lemma japaneseBracket_contDiff : ContDiff ℝ (⊤ : ℕ∞) japaneseBracket := by
  unfold japaneseBracket
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => ‖z.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => ‖z.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => 1 + phaseNormSq z) := by
    unfold phaseNormSq
    exact contDiff_const.add (h1.add h2)
  exact ContDiff.sqrt h (fun z => by
    have := phaseNormSq_nonneg z
    positivity)

lemma japaneseBracket_pos' (z : Phase) : 0 < japaneseBracket z := japaneseBracket_pos z

lemma one_le_japaneseBracket' (z : Phase) : 1 ≤ japaneseBracket z := one_le_japaneseBracket z

lemma phaseNorm_le_japaneseBracket (z : Phase) : phaseNorm z ≤ japaneseBracket z := by
  have h : phaseNorm z = Real.sqrt (phaseNormSq z) := rfl
  rw [h, japaneseBracket]
  exact Real.sqrt_le_sqrt (by linarith [phaseNormSq_nonneg z])

lemma le_japaneseBracket_fst (z : Phase) : ‖z.1‖ ≤ japaneseBracket z := by
  have h1 : ‖z.1‖ ^ 2 ≤ 1 + phaseNormSq z := by
    unfold phaseNormSq; nlinarith [sq_nonneg ‖z.2‖]
  calc ‖z.1‖ = Real.sqrt (‖z.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt h1
    _ = japaneseBracket z := rfl

lemma le_japaneseBracket_snd (z : Phase) : ‖z.2‖ ≤ japaneseBracket z := by
  have h1 : ‖z.2‖ ^ 2 ≤ 1 + phaseNormSq z := by
    unfold phaseNormSq; nlinarith [sq_nonneg ‖z.1‖]
  calc ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt h1
    _ = japaneseBracket z := rfl

/-! ## Derivative bounds of the Japanese bracket -/

/-- Homogeneous norm `exN` on `ℝ × Phase` (copy of Part D `DatumJets.exN`,
with reference). -/
noncomputable def spExN (w : ℝ × Phase) : ℝ :=
  Real.sqrt (w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2)

lemma spExN_sq_pos {w : ℝ × Phase} (hw : w ≠ 0) :
    0 < w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2 := by
  by_contra h
  have h := not_lt.1 h
  apply hw
  have h1 : w.1 ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
  have h2 : ‖w.2.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
  have h3 : ‖w.2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg ‖w.2.1‖, sq_nonneg ‖w.2.2‖]
  exact Prod.ext (by simpa using h1) (Prod.ext (by simpa using h2) (by simpa using h3))

lemma spExN_contDiff_quad :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × Phase => w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × Phase => w.1 ^ 2) :=
    (contDiff_fst (E := ℝ) (F := Phase)).pow 2
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × Phase => ‖w.2.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × Phase => ‖w.2.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)
  exact (h1.add h2).add h3

lemma spExN_contDiffAt {w : ℝ × Phase} (hw : w ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) spExN w :=
  (spExN_contDiff_quad.contDiffAt).sqrt (spExN_sq_pos hw).ne'

lemma spExN_smul {c : ℝ} (hc : 0 < c) (w : ℝ × Phase) : spExN (c • w) = c * spExN w := by
  unfold spExN
  have e : (c • w).1 ^ 2 + ‖(c • w).2.1‖ ^ 2 + ‖(c • w).2.2‖ ^ 2
      = c ^ 2 * (w.1 ^ 2 + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

lemma spExN_iteratedFDeriv_scale {c : ℝ} (hc : 0 < c) {x : ℝ × Phase} (hx : x ≠ 0) (j : ℕ) :
    c ^ j * ‖iteratedFDeriv ℝ j spExN (c • x)‖ = c * ‖iteratedFDeriv ℝ j spExN x‖ := by
  set g : (ℝ × Phase) ≃L[ℝ] (ℝ × Phase) :=
    (LinearEquiv.smulOfNeZero ℝ (ℝ × Phase) c hc.ne').toContinuousLinearEquiv with hg
  have hgx : ∀ y, g y = c • y := fun y => rfl
  have hfun : (spExN ∘ g) = c • spExN := by
    funext y
    simp only [Function.comp, hgx, Pi.smul_apply, smul_eq_mul, spExN_smul hc]
  have h1 := g.iteratedFDerivWithin_comp_right spExN uniqueDiffOn_univ (mem_univ (g x)) j
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h1
  rw [hfun] at h1
  have hsm : ContDiffAt ℝ (j : ℕ∞ω) spExN x :=
    (spExN_contDiffAt hx).of_le (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ j (c • spExN) x = c • iteratedFDeriv ℝ j spExN x :=
    iteratedFDeriv_const_smul_apply hsm
  rw [h2] at h1
  have h3 : (iteratedFDeriv ℝ j spExN (g x)).compContinuousLinearMap (fun _ => g)
      = c ^ j • iteratedFDeriv ℝ j spExN (c • x) := by
    ext m
    have e : iteratedFDeriv ℝ j spExN (c • x) (fun i => c • m i)
        = (∏ _i : Fin j, c) • iteratedFDeriv ℝ j spExN (c • x) m := by
      simpa using (iteratedFDeriv ℝ j spExN (c • x)).map_smul_univ (fun _ : Fin j => c) m
    have hgc : ∀ y, (g : (ℝ × Phase) →L[ℝ] (ℝ × Phase)) y = c • y := fun y => rfl
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hgc, hgx, e]
    simp [Finset.prod_const, smul_apply, smul_eq_mul]
  rw [h3] at h1
  have h4 := congrArg norm h1
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos (pow_pos hc j)] at h4
  linarith

lemma spExN_iteratedFDeriv_sphere (j : ℕ) :
    ∃ C : ℝ, ∀ v : ℝ × Phase, ‖v‖ = 1 → ‖iteratedFDeriv ℝ j spExN v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℝ × Phase) 1).exists_bound_of_continuousOn
    (f := fun v => iteratedFDeriv ℝ j spExN v) (fun v hv => by
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv
      exact ((spExN_contDiffAt hv0).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)).continuousWithinAt)
  exact ⟨C, fun v hv => hC v (by simpa using hv)⟩

lemma spExN_iteratedFDeriv_ge (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ w : ℝ × Phase, 1 ≤ ‖w‖ → ‖iteratedFDeriv ℝ j spExN w‖ ≤ C := by
  obtain ⟨C, hC⟩ := spExN_iteratedFDeriv_sphere j
  refine ⟨C, fun w hw => ?_⟩
  have hr : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  have hv : ‖‖w‖⁻¹ • w‖ = 1 := norm_smul_inv_norm hw0
  have key := spExN_iteratedFDeriv_scale hr (x := ‖w‖⁻¹ • w) (by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv) j
  rw [smul_inv_smul₀ hr.ne'] at key
  have hD := hC _ hv
  have hrj : ‖w‖ ≤ ‖w‖ ^ j := le_self_pow₀ hw (by omega)
  have h1 : ‖w‖ * ‖iteratedFDeriv ℝ j spExN w‖ ≤ ‖w‖ * C := by
    calc ‖w‖ * ‖iteratedFDeriv ℝ j spExN w‖ ≤ ‖w‖ ^ j * ‖iteratedFDeriv ℝ j spExN w‖ :=
          mul_le_mul_of_nonneg_right hrj (norm_nonneg _)
      _ = ‖w‖ * ‖iteratedFDeriv ℝ j spExN (‖w‖⁻¹ • w)‖ := key
      _ ≤ ‖w‖ * C := mul_le_mul_of_nonneg_left hD hr.le
  exact le_of_mul_le_mul_left h1 hr

/-- The inclusion `z ↦ (0, z)`. -/
noncomputable def spExInr : Phase →L[ℝ] (ℝ × Phase) := ContinuousLinearMap.inr ℝ ℝ Phase

lemma spExInr_norm_le : ‖spExInr‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ Phase

lemma spExInr_shift_ne (z : Phase) : (1, (0 : Phase)) + spExInr z ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [spExInr] at h1

lemma japaneseBracket_eq_comp (z : Phase) :
    japaneseBracket z = spExN ((1, (0 : Phase)) + spExInr z) := by
  simp [japaneseBracket, spExN, spExInr, phaseNormSq]
  ring_nf

lemma japaneseBracket_contDiff' : ContDiff ℝ (⊤ : ℕ∞) japaneseBracket := by
  have e : japaneseBracket = fun z => spExN ((1, (0 : Phase)) + spExInr z) :=
    funext japaneseBracket_eq_comp
  rw [e]
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) spExN ((1, (0 : Phase)) + spExInr z) :=
    spExN_contDiffAt (spExInr_shift_ne z)
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (1, (0 : Phase)) + spExInr y) z :=
    (contDiff_const.add spExInr.contDiff).contDiffAt
  exact ContDiffAt.comp (g := spExN) z hg hf

/-- Every positive-order iterated derivative of `⟨z⟩` is bounded. -/
lemma japaneseBracket_iteratedFDeriv_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ j japaneseBracket z‖ ≤ C := by
  obtain ⟨C, hC⟩ := spExN_iteratedFDeriv_ge j hj
  refine ⟨C, fun z => ?_⟩
  set s : Set (ℝ × Phase) := (fun w : ℝ × Phase => (1, (0 : Phase)) + w) ⁻¹' {0}ᶜ with hs_def
  have hsO : IsOpen s := isOpen_compl_singleton.preimage (continuous_const.add continuous_id)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × Phase => spExN ((1, (0 : Phase)) + w)) s := by
    intro w hw
    have hw' : (1, (0 : Phase)) + w ≠ 0 := hw
    exact ((spExN_contDiffAt hw').comp w (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt
  have hpre : spExInr ⁻¹' s = univ := by
    ext y
    simp only [hs_def, Set.mem_preimage, Set.mem_univ, iff_true, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact spExInr_shift_ne y
  have hxs : spExInr z ∈ s := spExInr_shift_ne z
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right spExInr hF hsO.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hxs (i := j) (by exact_mod_cast le_top)
  have e : japaneseBracket = (fun w : ℝ × Phase => spExN ((1, (0 : Phase)) + w)) ∘ spExInr :=
    funext fun y => japaneseBracket_eq_comp y
  have hL : iteratedFDeriv ℝ j japaneseBracket z
      = (iteratedFDeriv ℝ j (fun w : ℝ × Phase => spExN ((1, (0 : Phase)) + w)) (spExInr z)).compContinuousLinearMap
          (fun _ => spExInr) := by
    rw [e, ← iteratedFDerivWithin_univ, ← hpre, hcomp, iteratedFDerivWithin_of_isOpen j hsO hxs]
  have hT : ‖iteratedFDeriv ℝ j (fun w : ℝ × Phase => spExN ((1, (0 : Phase)) + w)) (spExInr z)‖
      = ‖iteratedFDeriv ℝ j spExN ((1, (0 : Phase)) + spExInr z)‖ := by
    rw [iteratedFDeriv_comp_add_left]
  have hone : 1 ≤ ‖((1, (0 : Phase)) + spExInr z)‖ := by
    have : (1, (0 : Phase)) + spExInr z = (1, z) := by simp [spExInr]
    rw [this]
    exact (by simp : (1:ℝ) ≤ ‖((1 : ℝ), z).1‖).trans (norm_fst_le ((1 : ℝ), z))
  have hb := hC _ hone
  rw [hL]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (fun w : ℝ × Phase => spExN ((1, (0 : Phase)) + w)) (spExInr z))
    (fun _ : Fin j => spExInr)
  have hprod : ∏ _i : Fin j, ‖spExInr‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) spExInr_norm_le
  calc _ ≤ _ := hnorm
    _ ≤ ‖iteratedFDeriv ℝ j (fun w : ℝ × Phase => spExN ((1, (0 : Phase)) + w)) (spExInr z)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j spExN ((1, (0 : Phase)) + spExInr z)‖ := by rw [mul_one, hT]
    _ ≤ C := hb

/-! ## The non-Gaussian datum -/

/-- Unnormalised non-Gaussian weight `exp(-⟨z⟩)`. -/
noncomputable def spExpRaw (z : Phase) : ℝ := Real.exp (-japaneseBracket z)

lemma spExpRaw_pos (z : Phase) : 0 < spExpRaw z := Real.exp_pos _

lemma spExpRaw_contDiff : ContDiff ℝ (⊤ : ℕ∞) spExpRaw :=
  Real.contDiff_exp.comp japaneseBracket_contDiff.neg

lemma japaneseBracket_ge_sum (z : Phase) :
    (‖z.1‖ + ‖z.2‖) / Real.sqrt 2 ≤ japaneseBracket z := by
  have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
  have h1 : (‖z.1‖ + ‖z.2‖) ^ 2 ≤ 2 * (1 + phaseNormSq z) := by
    unfold phaseNormSq
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  have h2 : ((‖z.1‖ + ‖z.2‖) / Real.sqrt 2) ^ 2 ≤ japaneseBracket z ^ 2 := by
    rw [hsq]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hs]
    linarith
  have h0 : 0 ≤ (‖z.1‖ + ‖z.2‖) / Real.sqrt 2 := by positivity
  have hjb0 : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
  calc (‖z.1‖ + ‖z.2‖) / Real.sqrt 2
      = Real.sqrt (((‖z.1‖ + ‖z.2‖) / Real.sqrt 2) ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (japaneseBracket z ^ 2) := Real.sqrt_le_sqrt h2
    _ = japaneseBracket z := Real.sqrt_sq hjb0

/-- `exp(-a‖v‖)` is integrable on `ℝ³` (same proof as `ChaosF.Proofs.the_integrable_exp_pos`,
with reference). -/
theorem spExp_integrable_exp_neg_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Pos => Real.exp (-(a * ‖v‖))) (volume : Measure Pos) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos) (f := fun r => Real.exp (-(a * r)))]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := a) (by norm_num) one_pos ha
  simp only [finrank_euclideanSpace_fin]
  refine (this.congr_fun (fun x hx => ?_) measurableSet_Ioi)
  simp [mul_comm]

lemma spExpRaw_le_exp_prod (z : Phase) :
    spExpRaw z ≤
      Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖)) := by
  unfold spExpRaw
  have h := japaneseBracket_ge_sum z
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : -(1 / Real.sqrt 2 * ‖z.1‖) + -(1 / Real.sqrt 2 * ‖z.2‖) =
      -((‖z.1‖ + ‖z.2‖) / Real.sqrt 2) := by ring
  rw [h2]
  linarith

lemma spExpRaw_integrable : Integrable spExpRaw (volume : Measure Phase) := by
  let a : ℝ := 1 / Real.sqrt 2
  have ha : 0 < a := by positivity
  have h1 : Integrable (fun v : Pos => Real.exp (-(a * ‖v‖))) (volume : Measure Pos) :=
    spExp_integrable_exp_neg_norm ha
  have hprod : Integrable (fun z : Phase =>
      Real.exp (-(a * ‖z.1‖)) * Real.exp (-(a * ‖z.2‖))) volume := h1.mul_prod h1
  refine hprod.mono' spExpRaw_contDiff.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (spExpRaw_pos z).le]
  exact spExpRaw_le_exp_prod z

lemma spExpRaw_integral_pos : 0 < ∫ z : Phase, spExpRaw z := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (spExpRaw_pos z).le) spExpRaw_integrable]
  have hs : Function.support spExpRaw = univ := by
    ext z
    simp [Function.mem_support, (spExpRaw_pos z).ne']
  rw [hs]
  exact isOpen_univ.measure_pos volume univ_nonempty

/-- The normalised non-Gaussian probability datum `Z⁻¹ exp(-⟨z⟩)`. -/
noncomputable def spExpDatum (z : Phase) : ℝ :=
  (∫ w : Phase, spExpRaw w)⁻¹ * spExpRaw z

lemma spExpDatum_pos (z : Phase) : 0 < spExpDatum z :=
  mul_pos (inv_pos.mpr spExpRaw_integral_pos) (spExpRaw_pos z)

lemma spExpDatum_contDiff : ContDiff ℝ (⊤ : ℕ∞) spExpDatum :=
  contDiff_const.mul spExpRaw_contDiff

lemma spExpDatum_integrable : Integrable spExpDatum (volume : Measure Phase) :=
  spExpRaw_integrable.const_mul _

lemma spExpDatum_integral : (∫ z : Phase, spExpDatum z) = 1 := by
  unfold spExpDatum
  rw [integral_const_mul]
  exact inv_mul_cancel₀ spExpRaw_integral_pos.ne'

/-! ## Exponential integrability on physical space -/

end RieszChaos.I1
