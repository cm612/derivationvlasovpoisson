module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Constructions
public import Mathlib.Basic.NNReal.Defs
public import CoulombCutoff.Setting.PhaseSpace

/-!
# Group E2, static part: `energy_static`

Static energy inequality of the blueprint (`HIERARCHY.md`, section 4, EN3 and EN4). For `p = m + 2 ≥ 3`,
`G ≥ 0` compactly supported and `C²`, and a positive `C²` weight `w`, the weighted entropy-production term
of the transport--Fokker--Planck structure is bounded by the corresponding term for `w` plus the velocity
flux contribution `(p(p-1)/(2σ) + p/2) ∑_i ∫ G^{p-2} |𝒥_i|² w`.

Proof outline. Integrate by parts in the velocity and position variables (`integral_fderiv_field_eq_zero`
kills the transport field, `per_ij` treats each direction `linV i (e_j)` with the pointwise Young bound
`energy_pw_bound`), then identify the resulting sums with the stated right-hand side using slice
calculus (`laplacian_slice_eq`, `sum_grad_eq_fderiv_field`, `norm_sq_grad_log_slice`).
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Filter Topology Function
open scoped NNReal

namespace VPFPChaos.Hierarchy
variable {k : ℕ}

/-- Phase space carries the product Lebesgue measure, which is Haar. -/
instance instSigmaFinitePhase : SigmaFinite (volume : Measure Phase) := by
  show SigmaFinite (volume.prod volume : Measure Phase)
  infer_instance

/-- The phase space carries a Haar measure (the product of Lebesgue measures). -/
instance instHaarPhase : (volume : Measure Phase).IsAddHaarMeasure := by
  show (volume.prod volume : Measure Phase).IsAddHaarMeasure
  infer_instance

/-- The finite product of copies of the phase space carries a Haar measure. -/
instance instHaarPi : (volume : Measure (Fin k → Phase)).IsAddHaarMeasure := by
  show (Measure.pi fun _ : Fin k => (volume : Measure Phase)).IsAddHaarMeasure
  infer_instance

/-- The embedding of a velocity increment `c` into the `i`-th phase coordinate: `c ↦ (0, c)`. -/
noncomputable def linV (i : Fin k) : Pos →L[ℝ] (Fin k → Phase) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin k => Phase) i).comp (ContinuousLinearMap.inr ℝ Pos Pos)

/-- The map `linV i` places its argument in the velocity slot `i`. -/
lemma linV_apply (i : Fin k) (c : Pos) : linV i c = Pi.single i (0, c) := by
  simp [linV]

/-- Embedding of a position increment `c` into the `i`-th phase coordinate: `c ↦ (c, 0)`. -/
noncomputable def linX (i : Fin k) : Pos →L[ℝ] (Fin k → Phase) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin k => Phase) i).comp (ContinuousLinearMap.inl ℝ Pos Pos)

/-- The map `linX i` places its argument in the position slot `i`. -/
lemma linX_apply (i : Fin k) (c : Pos) : linX i c = Pi.single i (c, 0) := by
  simp [linX]

/-- Replacing the velocity of slot `i` decomposes as a position-slot update plus `linV i`. -/
lemma update_eq_add_linV (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    update z i ((z i).1, v) = update z i ((z i).1, 0) + linV i v := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [linV_apply]
  · simp [hj, linV_apply]

/-- A single slot decomposes as its position part plus its velocity part. -/
lemma single_eq_linX_add_linV (i : Fin k) (u c : Pos) :
    (Pi.single i ((u, c) : Phase) : Fin k → Phase) = linX i u + linV i c := by
  rw [linX_apply, linV_apply, ← Pi.single_add]
  simp

/-- Derivative of the velocity slice `v ↦ G (update z i (x_i, v))` along `c` is the derivative of `G` along `linV i c`. -/
lemma slice_fderiv (G : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (i : Fin k) (v c : Pos)
    (hG : DifferentiableAt ℝ G (update z i ((z i).1, v))) :
    fderiv ℝ (fun y : Pos => G (update z i ((z i).1, y))) v c
      = fderiv ℝ G (update z i ((z i).1, v)) (linV i c) := by
  have hA : HasFDerivAt (fun y : Pos => update z i ((z i).1, 0) + linV i y) (linV i) v :=
    (linV i).hasFDerivAt.const_add _
  have hc : update z i ((z i).1, v) = update z i ((z i).1, 0) + linV i v := update_eq_add_linV z i v
  have hGc : HasFDerivAt G (fderiv ℝ G (update z i ((z i).1, v))) (update z i ((z i).1, 0) + linV i v) := by
    rw [← hc]; exact hG.hasFDerivAt
  have hcomp := hGc.comp v hA
  have hfun : (fun y : Pos => G (update z i ((z i).1, y)))
      = G ∘ (fun y : Pos => update z i ((z i).1, 0) + linV i y) := by
    funext y; simp [Function.comp, update_eq_add_linV z i y]
  rw [hfun, hcomp.fderiv]
  simp

/-- A function differentiable at `z` has differentiable velocity slices at `z`. -/
lemma slice_differentiableAt (F : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (i : Fin k)
    (hF : DifferentiableAt ℝ F z) :
    DifferentiableAt ℝ (fun y : Pos => F (update z i ((z i).1, y))) (z i).2 := by
  have hA : DifferentiableAt ℝ (fun y : Pos => update z i ((z i).1, 0) + linV i y) (z i).2 :=
    ((linV i).differentiableAt).const_add _
  have hFz : DifferentiableAt ℝ F (update z i ((z i).1, 0) + linV i (z i).2) := by
    rw [← update_eq_add_linV, update_eq_self]; exact hF
  have hfun : (fun y : Pos => F (update z i ((z i).1, y)))
      = F ∘ (fun y : Pos => update z i ((z i).1, 0) + linV i y) := by
    funext y; simp [Function.comp, update_eq_add_linV z i y]
  rw [hfun]
  exact DifferentiableAt.comp (z i).2 (f := fun y : Pos => update z i ((z i).1, 0) + linV i y)
    (g := F) hFz hA

/-- Second derivative of a slice: the Laplacian in `v_i` at `z` as a sum over the ONB of `Pos`. -/
lemma energy_laplacian_slice (G : (Fin k → Phase) → ℝ) (hG : ContDiff ℝ 2 G) (z : Fin k → Phase) (i : Fin k) :
    Laplacian.laplacian (fun y : Pos => G (update z i ((z i).1, y))) (z i).2
      = ∑ j : Fin 3, fderiv ℝ (fderiv ℝ G) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hz' : update z i ((z i).1, 0) + linV i (z i).2 = z := by
    rw [← update_eq_add_linV, update_eq_self]
  have hfun : (fun y : Pos => G (update z i ((z i).1, y)))
      = (fun y : (Fin k → Phase) => G (update z i ((z i).1, 0) + y)) ∘ linV i := by
    funext y; simp [Function.comp, update_eq_add_linV z i y]
  have hf2 : ContDiff ℝ 2 (fun y : (Fin k → Phase) => G (update z i ((z i).1, 0) + y)) :=
    hG.comp (contDiff_const.add contDiff_id)
  have key : ∀ m : Fin 2 → Pos, iteratedFDeriv ℝ 2 (fun y : Pos => G (update z i ((z i).1, y))) (z i).2 m
      = fderiv ℝ (fderiv ℝ G) z (linV i (m 0)) (linV i (m 1)) := by
    intro m
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf2 _ (le_refl 2)]
    rw [iteratedFDeriv_comp_add_left']
    dsimp only
    rw [hz', ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact key _

/-- Directional derivative of a function of `z` along a fixed vector is again `fderiv`. -/
lemma fderiv_apply_const (G : (Fin k → Phase) → ℝ) (hG : ContDiff ℝ 2 G) (z : Fin k → Phase)
    (P Q : Fin k → Phase) :
    fderiv ℝ (fun y => fderiv ℝ G y P) z Q = fderiv ℝ (fderiv ℝ G) z Q P := by
  have hD : DifferentiableAt ℝ (fderiv ℝ G) z :=
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ G) (u := fun _ => P) (x := z) hD (differentiableAt_const P)
  rw [show (fun y => fderiv ℝ G y P) = fun y => fderiv ℝ G y P from rfl, this]
  simp

/-- Integration by parts in one direction, for a `C¹` function against a compactly supported one. -/
lemma ibp_C1 {f g : (Fin k → Phase) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (v : Fin k → Phase) :
    ∫ x, f x * fderiv ℝ g x v = -∫ x, fderiv ℝ f x v * g x := by
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  have hDg : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDf : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsDg : HasCompactSupport fun x => fderiv ℝ g x v := hgs.fderiv_apply ℝ v
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) ?_ ?_ ?_ ?_ ?_
  · have hcs : HasCompactSupport (fun x => fderiv ℝ f x v * g x) :=
      hgs.mul_left (f := fun x => fderiv ℝ f x v)
    exact Continuous.integrable_of_hasCompactSupport (hDf.mul hgc) hcs
  · have hcs : HasCompactSupport (fun x => f x * fderiv ℝ g x v) := hsDg.mul_left (f := f)
    exact Continuous.integrable_of_hasCompactSupport (hfc.mul hDg) hcs
  · have hcs : HasCompactSupport (fun x => f x * g x) := hgs.mul_left (f := f)
    exact Continuous.integrable_of_hasCompactSupport (hfc.mul hgc) hcs
  · intro x _; exact (hf.differentiable (by norm_num)) x
  · intro x _; exact (hg.differentiable (by norm_num)) x


/-- A continuous function times a continuous compactly supported one is integrable. -/
lemma integrable_mul_of_cs {f g : (Fin k → Phase) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  Continuous.integrable_of_hasCompactSupport (hf.mul hg) (hgs.mul_left (f := f))

/-- Gradient on `Pos` paired with `c` is the derivative in direction `c`. -/
lemma inner_gradient_eq (g : Pos → ℝ) (x c : Pos) :
    inner ℝ c (gradient g x) = fderiv ℝ g x c := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Squared norm of a gradient on `Pos`, in the basis `EuclideanSpace.basisFun`. -/
lemma norm_sq_gradient_eq (g : Pos → ℝ) (x : Pos) :
    ‖gradient g x‖ ^ 2 = ∑ j : Fin 3, (fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner (gradient g x) (gradient g x)
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, inner_gradient_eq g x]
  ring

/-- The `v_i`-gradient of a slice paired with `c` is the derivative of `F` along `linV i c`. -/
lemma inner_gradient_slice_v (F : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (i : Fin k) (c : Pos)
    (hF : DifferentiableAt ℝ F z) :
    inner ℝ c (gradient (fun y : Pos => F (update z i ((z i).1, y))) (z i).2)
      = fderiv ℝ F z (linV i c) := by
  rw [inner_gradient_eq]
  have : update z i ((z i).1, (z i).2) = z := update_eq_self i z
  rw [slice_fderiv F z i (z i).2 c (by rw [this]; exact hF), this]

/-- The `x_i`-gradient of a slice paired with `c` is the derivative of `F` along `linX i c`. -/
lemma inner_gradient_slice_x (F : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (i : Fin k) (c : Pos)
    (hF : DifferentiableAt ℝ F z) :
    inner ℝ c (gradient (fun x : Pos => F (update z i (x, (z i).2))) (z i).1)
      = fderiv ℝ F z (linX i c) := by
  rw [inner_gradient_eq]
  have hz : update z i ((z i).1, (z i).2) = z := update_eq_self i z
  have hA : HasFDerivAt (fun x : Pos => update z i (0, (z i).2) + linX i x) (linX i) (z i).1 :=
    (linX i).hasFDerivAt.const_add _
  have hc : update z i ((z i).1, (z i).2) = update z i (0, (z i).2) + linX i (z i).1 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [linX_apply]
    · simp [hj, linX_apply]
  have hGc : HasFDerivAt F (fderiv ℝ F z) (update z i (0, (z i).2) + linX i (z i).1) := by
    rw [← hc, hz]; exact hF.hasFDerivAt
  have hfun : (fun x : Pos => F (update z i (x, (z i).2)))
      = F ∘ (fun x : Pos => update z i (0, (z i).2) + linX i x) := by
    funext x
    simp only [Function.comp]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp [linX_apply]
    · simp [hj, linX_apply]
  rw [hfun, (hGc.comp (z i).1 hA).fderiv]
  simp


/-- A function of the positions only has zero line derivative along `linV i c`. -/
lemma hasLineDerivAt_linV_zero (φ : (Fin k → Phase) → ℝ)
    (hφ : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → φ z = φ z')
    (x : Fin k → Phase) (i : Fin k) (c : Pos) :
    HasLineDerivAt ℝ φ 0 x (linV i c) := by
  unfold HasLineDerivAt
  have h : (fun t : ℝ => φ (x + t • linV i c)) = fun _ => φ x := by
    funext t
    apply hφ
    intro i'
    by_cases hi : i' = i
    · subst hi
      simp [linV_apply]
    · simp [hi, linV_apply]
  rw [h]
  exact hasDerivAt_const _ _

/-- The scalar component `z ↦ ⟪c, (z i).2⟫` as a continuous linear form. -/
noncomputable def innerSnd (c : Pos) (i : Fin k) : (Fin k → Phase) →L[ℝ] ℝ :=
  (innerSL ℝ c).comp ((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.proj i))

/-- Application of the continuous linear map `innerSnd` to a configuration. -/
lemma innerSnd_apply (c : Pos) (i : Fin k) (z : Fin k → Phase) :
    innerSnd c i z = inner ℝ c (z i).2 := by
  simp [innerSnd]

/-- Derivative of the map `z ↦ ⟪c, (z i).2⟫`. -/
lemma fderiv_inner_snd (c : Pos) (i : Fin k) (z h : Fin k → Phase) :
    fderiv ℝ (fun z : Fin k → Phase => inner ℝ c (z i).2) z h = inner ℝ c (h i).2 := by
  have hL : (fun z : Fin k → Phase => inner ℝ c (z i).2) = innerSnd c i := by
    funext z; rw [innerSnd_apply]
  rw [hL, (innerSnd c i).fderiv]
  rw [innerSnd_apply]

/-- The map `z ↦ ⟪c, (z i).2⟫` is smooth. -/
lemma contDiff_inner_snd (c : Pos) (i : Fin k) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : Fin k → Phase => inner ℝ c (z i).2) := by
  have hL : (fun z : Fin k → Phase => inner ℝ c (z i).2) = innerSnd c i := by
    funext z; rw [innerSnd_apply]
  rw [hL]
  exact (innerSnd c i).contDiff

/-- Divergence-free transport: the field `z ↦ (v_i, b_i(x))_i` integrates `Dχ` to zero. -/
theorem integral_fderiv_field_eq_zero {χ : (Fin k → Phase) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχs : HasCompactSupport χ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z') :
    ∫ z, fderiv ℝ χ z (fun i => ((z i).2, b z i)) = 0 := by
  set e := EuclideanSpace.basisFun (Fin 3) ℝ with he
  have hlin : ∀ (z : Fin k → Phase) (L : Pos →L[ℝ] (Fin k → Phase)) (u : Pos),
      fderiv ℝ χ z (L u) = ∑ j, inner ℝ (e j) u * fderiv ℝ χ z (L (e j)) := by
    intro z L u
    conv_lhs => rw [← e.sum_repr' u]
    simp [map_sum, map_smul]
  have hdec : ∀ z, fderiv ℝ χ z (fun i => ((z i).2, b z i))
      = ∑ i, ∑ j, (inner ℝ (e j) (z i).2 * fderiv ℝ χ z (linX i (e j))
          + inner ℝ (e j) (b z i) * fderiv ℝ χ z (linV i (e j))) := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single (fun i => ((z i).2, b z i))]
    simp only [map_sum, single_eq_linX_add_linV, map_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlin z (linX i) ((z i).2), hlin z (linV i) (b z i), Finset.sum_add_distrib]
  have hcont_b : ∀ i, Continuous fun z : Fin k → Phase => b z i := fun i =>
    (continuous_apply i).comp hb.continuous
  have hFint : ∀ i j, Integrable (fun z : Fin k → Phase =>
      inner ℝ (e j) (z i).2 * fderiv ℝ χ z (linX i (e j))) := by
    intro i j
    refine integrable_mul_of_cs (f := fun z : Fin k → Phase => inner ℝ (e j) (z i).2)
      (g := fun z => fderiv ℝ χ z (linX i (e j))) ?_ ?_ ?_
    · exact continuous_const.inner (continuous_snd.comp (continuous_apply i))
    · exact (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    · exact hχs.fderiv_apply ℝ _
  have hHint : ∀ i j, Integrable (fun z : Fin k → Phase =>
      inner ℝ (e j) (b z i) * fderiv ℝ χ z (linV i (e j))) := by
    intro i j
    refine integrable_mul_of_cs (f := fun z : Fin k → Phase => inner ℝ (e j) (b z i))
      (g := fun z => fderiv ℝ χ z (linV i (e j))) ?_ ?_ ?_
    · exact continuous_const.inner (hcont_b i)
    · exact (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    · exact hχs.fderiv_apply ℝ _
  have hFzero : ∀ i j, ∫ z : Fin k → Phase, inner ℝ (e j) (z i).2 * fderiv ℝ χ z (linX i (e j)) = 0 := by
    intro i j
    have hf : ContDiff ℝ 1 (fun z : Fin k → Phase => inner ℝ (e j) (z i).2) :=
      contDiff_inner_snd (e j) i 1
    rw [ibp_C1 hf hχ hχs (linX i (e j))]
    have h0 : ∀ z : Fin k → Phase, fderiv ℝ (fun z : Fin k → Phase => inner ℝ (e j) (z i).2) z (linX i (e j))
        * χ z = 0 := by
      intro z
      rw [fderiv_inner_snd, linX_apply]
      simp
    simp only [h0, integral_zero, neg_zero]
  have hHzero : ∀ i j, ∫ z : Fin k → Phase, inner ℝ (e j) (b z i) * fderiv ℝ χ z (linV i (e j)) = 0 := by
    intro i j
    have hφ : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) →
        inner ℝ (e j) (b z i) = inner ℝ (e j) (b z' i) := fun z z' h => by rw [hbx z z' h]
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := fun z : Fin k → Phase => inner ℝ (e j) (b z i))
      (f' := fun _ => (0 : ℝ)) (g := χ) (g' := fun z => fderiv ℝ χ z (linV i (e j)))
      (v := linV i (e j)) ?_ ?_ ?_ ?_ ?_
    · simpa using h
    · simp
    · simpa using hHint i j
    · simp only [ContinuousLinearMap.mul_apply']
      exact integrable_mul_of_cs (f := fun z : Fin k → Phase => inner ℝ (e j) (b z i))
        (g := χ) (continuous_const.inner (hcont_b i)) hχ.continuous hχs
    · intro x _
      exact hasLineDerivAt_linV_zero (fun z : Fin k → Phase => inner ℝ (e j) (b z i)) hφ x i (e j)
    · intro x _
      exact ((hχ.differentiable (by norm_num) x).hasFDerivAt).hasLineDerivAt _
  have hsum : ∀ i j, Integrable (fun z : Fin k → Phase =>
      inner ℝ (e j) (z i).2 * fderiv ℝ χ z (linX i (e j))
        + inner ℝ (e j) (b z i) * fderiv ℝ χ z (linV i (e j))) :=
    fun i j => (hFint i j).add (hHint i j)
  have hinner : ∀ i, Integrable (fun z : Fin k → Phase => ∑ j, (inner ℝ (e j) (z i).2
      * fderiv ℝ χ z (linX i (e j)) + inner ℝ (e j) (b z i) * fderiv ℝ χ z (linV i (e j)))) :=
    fun i => integrable_finsetSum _ (fun j _ => hsum i j)
  simp_rw [hdec]
  rw [integral_finsetSum _ (fun i _ => hinner i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hsum i j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_add (hFint i j) (hHint i j), hFzero i j, hHzero i j, add_zero]


/-- Integration by parts with the compactly supported factor on the left. -/
lemma ibp_cs {f g : (Fin k → Phase) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : HasCompactSupport f) (v : Fin k → Phase) :
    ∫ x, f x * fderiv ℝ g x v = -∫ x, fderiv ℝ f x v * g x := by
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  have hDg : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDf : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsDf : HasCompactSupport fun x => fderiv ℝ f x v := hfs.fderiv_apply ℝ v
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) ?_ ?_ ?_ ?_ ?_
  · have hcs : HasCompactSupport (fun x => fderiv ℝ f x v * g x) := hsDf.mul_right (f' := g)
    exact Continuous.integrable_of_hasCompactSupport (hDf.mul hgc) hcs
  · have hcs : HasCompactSupport (fun x => f x * fderiv ℝ g x v) := hfs.mul_right (f' := fun x => fderiv ℝ g x v)
    exact Continuous.integrable_of_hasCompactSupport (hfc.mul hDg) hcs
  · have hcs : HasCompactSupport (fun x => f x * g x) := hfs.mul_right (f' := g)
    exact Continuous.integrable_of_hasCompactSupport (hfc.mul hgc) hcs
  · intro x _; exact (hf.differentiable (by norm_num)) x
  · intro x _; exact (hg.differentiable (by norm_num)) x

/-- Derivative of a natural power. -/
lemma fderiv_pow_apply (G : (Fin k → Phase) → ℝ) (z v : Fin k → Phase) (hG : DifferentiableAt ℝ G z)
    (n : ℕ) :
    fderiv ℝ (fun y => G y ^ n) z v = (n : ℝ) * G z ^ (n - 1) * fderiv ℝ G z v := by
  rw [(hG.hasFDerivAt.pow n).fderiv]
  simp [nsmul_eq_mul]

/-- Compact support of a power. -/
lemma hasCompactSupport_pow {G : (Fin k → Phase) → ℝ} (hGs : HasCompactSupport G) (n : ℕ) (hn : 0 < n) :
    HasCompactSupport (fun y => G y ^ n) := by
  have := hGs.comp_left (g := fun x : ℝ => x ^ n) (by simp [zero_pow (Nat.pos_iff_ne_zero.mp hn)])
  exact this

/-- Continuous and `C^1` for powers. -/
lemma contDiff_pow_one {G : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (n : ℕ) :
    ContDiff ℝ 1 (fun y => G y ^ n) :=
  (hG.of_le (by norm_num)).pow n


/-- Pointwise product rule for the derivative of a product of two functions. -/
lemma fderiv_mul_apply (A B : (Fin k → Phase) → ℝ) (z v : Fin k → Phase) (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) :
    fderiv ℝ (fun y => A y * B y) z v = A z * fderiv ℝ B z v + B z * fderiv ℝ A z v := by
  have h : HasFDerivAt (fun y => A y * B y) (A z • fderiv ℝ B z + B z • fderiv ℝ A z) z :=
    hA.hasFDerivAt.mul hB.hasFDerivAt
  rw [h.fderiv]
  simp

/-- Pointwise derivative of a constant multiple of a function. -/
lemma fderiv_const_mul_apply (c : ℝ) (A : (Fin k → Phase) → ℝ) (z v : Fin k → Phase)
    (hA : DifferentiableAt ℝ A z) :
    fderiv ℝ (fun y => c * A y) z v = c * fderiv ℝ A z v := by
  rw [(hA.hasFDerivAt.const_mul c).fderiv]
  simp

/-- For `G` of class `C²`, the map `z ↦ fderiv G z P` is of class `C¹`. -/
lemma contDiff_fderiv_apply_const {G : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (P : Fin k → Phase) :
    ContDiff ℝ 1 (fun z => fderiv ℝ G z P) :=
  (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- For `G` of class `C²`, the map `z ↦ fderiv (fderiv G) z P Q` is continuous. -/
lemma continuous_fderiv_fderiv_apply {G : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (P Q : Fin k → Phase) :
    Continuous (fun z => fderiv ℝ (fderiv ℝ G) z P Q) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
  exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const

/-- Integration by parts in direction `P` for the Laplacian of `G` against `Φ`. -/
lemma int_Phi_DDG {G w : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) (m : ℕ) (P : Fin k → Phase) :
    ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) * fderiv ℝ (fun y => fderiv ℝ G y P) z P
      = ∫ z, (G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P
          - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P ^ 2)) := by
  set c : ℝ := ((m + 2 : ℕ) : ℝ) with hc
  have hG1 : ContDiff ℝ 1 (fun y => G y ^ (m + 1)) := contDiff_pow_one hG (m + 1)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hΦ : ContDiff ℝ 1 (fun z => c * G z ^ (m + 1) * w z) :=
    ((contDiff_const.mul hG1).mul hw1)
  have hΦs : HasCompactSupport (fun z => c * G z ^ (m + 1) * w z) := by
    have h1 : HasCompactSupport (fun z => c * G z ^ (m + 1)) :=
      (hasCompactSupport_pow hGs (m + 1) (by omega)).mul_left (f := fun _ => c)
    exact h1.mul_right (f' := w)
  have hdΦ : ∀ z, fderiv ℝ (fun y => c * G y ^ (m + 1) * w y) z P
      = (c * G z ^ (m + 1)) * fderiv ℝ w z P + w z * (c * (((m + 1 : ℕ) : ℝ) * G z ^ m * fderiv ℝ G z P)) := by
    intro z
    rw [fderiv_mul_apply (fun y => c * G y ^ (m + 1)) w z P
      ((contDiff_const.mul hG1).differentiable (by norm_num) z) (hw1.differentiable (by norm_num) z)]
    rw [fderiv_const_mul_apply c (fun y => G y ^ (m + 1)) z P
      (hG1.differentiable (by norm_num) z), fderiv_pow_apply G z P (hG.differentiable (by norm_num) z)]
    simp only [Nat.add_sub_cancel]
  have hint1 := ibp_cs hΦ (contDiff_fderiv_apply_const hG P) hΦs P
  have hDG_cs : HasCompactSupport (fun x => fderiv ℝ G x P) := hGs.fderiv_apply ℝ P
  have hDG_c : Continuous (fun x => fderiv ℝ G x P) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDw_c : Continuous (fun x => fderiv ℝ w x P) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hG_c : Continuous G := hG.continuous
  have hw_c : Continuous w := hw.continuous
  have hpt : ∀ x, fderiv ℝ (fun y => c * G y ^ (m + 1) * w y) x P * fderiv ℝ G x P
      = fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P)
        + c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P) := by
    intro x; rw [hdΦ x]; ring
  have hD2 : ∀ x, fderiv ℝ (fun y => G y ^ (m + 2)) x P = c * G x ^ (m + 1) * fderiv ℝ G x P := by
    intro x
    rw [fderiv_pow_apply G x P (hG.differentiable (by norm_num) x)]
    have h2 : m + 2 - 1 = m + 1 := by omega
    rw [h2]
  have hA : HasCompactSupport (fun x => c * G x ^ (m + 1) * fderiv ℝ G x P) :=
    hDG_cs.mul_left (f := fun x => c * G x ^ (m + 1))
  have hB : HasCompactSupport (fun x => fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P)) :=
    hA.mul_left (f := fun x => fderiv ℝ w x P)
  have hI1 : Integrable (fun x => fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P)) :=
    Continuous.integrable_of_hasCompactSupport (hDw_c.mul (((continuous_const.mul (hG_c.pow (m + 1))).mul hDG_c))) hB
  have hI2cs : HasCompactSupport (fun x => c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P)) :=
    (hDG_cs.mul_left (f := fun x => G x ^ m * w x * fderiv ℝ G x P)).mul_left
      (f := fun _ => c * ((m + 1 : ℕ) : ℝ))
  have hI2 : Integrable (fun x => c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P)) :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul ((((hG_c.pow _).mul hw_c).mul hDG_c).mul hDG_c)) hI2cs
  have hE1 : ∫ x, fderiv ℝ (fun y => c * G y ^ (m + 1) * w y) x P * fderiv ℝ G x P
      = (∫ x, fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P))
        + ∫ x, c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P) := by
    have hsplit : ∫ x, (fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P)
        + c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P))
        = (∫ x, fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P))
          + ∫ x, c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P) :=
      integral_add hI1 hI2
    rw [← hsplit]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hE2 : ∫ x, fderiv ℝ w x P * (c * G x ^ (m + 1) * fderiv ℝ G x P)
      = ∫ x, fderiv ℝ w x P * fderiv ℝ (fun y => G y ^ (m + 2)) x P := by
    simp_rw [hD2]
  have hcsP : HasCompactSupport (fun x => G x ^ (m + 2)) := hasCompactSupport_pow hGs (m + 2) (by omega)
  have hE3 : ∫ x, fderiv ℝ w x P * fderiv ℝ (fun y => G y ^ (m + 2)) x P
      = -∫ x, fderiv ℝ (fderiv ℝ w) x P P * G x ^ (m + 2) := by
    have h := ibp_C1 (f := fun x => fderiv ℝ w x P) (g := fun x => G x ^ (m + 2))
      (contDiff_fderiv_apply_const hw P) (contDiff_pow_one hG (m + 2)) hcsP P
    simp only [fderiv_apply_const w hw] at h
    exact h
  have hGDD : Integrable (fun x => G x ^ (m + 2) * fderiv ℝ (fderiv ℝ w) x P P) :=
    Continuous.integrable_of_hasCompactSupport
      ((hG_c.pow _).mul (continuous_fderiv_fderiv_apply hw P P)) (hcsP.mul_right (f' := fun x => fderiv ℝ (fderiv ℝ w) x P P))
  have hX : Integrable (fun x => c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P ^ 2)) := by
    have hcs : HasCompactSupport (fun x => c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P ^ 2)) := by
      have h1 : HasCompactSupport (fun x => G x ^ m * w x * fderiv ℝ G x P ^ 2) := by
        have h2 : HasCompactSupport (fun x => fderiv ℝ G x P * fderiv ℝ G x P) :=
          hDG_cs.mul_right (f' := fun x => fderiv ℝ G x P)
        have h3 : HasCompactSupport (fun x => G x ^ m * w x * (fderiv ℝ G x P * fderiv ℝ G x P)) :=
          h2.mul_left (f := fun x => G x ^ m * w x)
        have e : (fun x => G x ^ m * w x * fderiv ℝ G x P ^ 2)
            = (fun x => G x ^ m * w x * (fderiv ℝ G x P * fderiv ℝ G x P)) := by
          funext x; ring
        rw [e]; exact h3
      exact h1.mul_left (f := fun _ => c * ((m + 1 : ℕ) : ℝ))
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (((hG_c.pow _).mul hw_c).mul (hDG_c.pow 2))) hcs
  have E4 : ∫ x, fderiv ℝ (fderiv ℝ w) x P P * G x ^ (m + 2)
      = ∫ x, G x ^ (m + 2) * fderiv ℝ (fderiv ℝ w) x P P :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have E5 : ∫ x, c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P * fderiv ℝ G x P)
      = ∫ x, c * ((m + 1 : ℕ) : ℝ) * (G x ^ m * w x * fderiv ℝ G x P ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hint1, integral_sub hGDD hX]
  linarith [hE1, hE2, hE3, E4, E5]


/-- Derivative of `Φ = c G^{m+1} w` in direction `P`, with `c = m + 2`. -/
lemma fderiv_Phi_apply {G w : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hw : ContDiff ℝ 2 w) (m : ℕ)
    (P z : Fin k → Phase) :
    fderiv ℝ (fun y => ((m + 2 : ℕ) : ℝ) * G y ^ (m + 1) * w y) z P
      = (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) * fderiv ℝ w z P
        + w z * (((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * G z ^ m * fderiv ℝ G z P)) := by
  have hG1 : ContDiff ℝ 1 (fun y => G y ^ (m + 1)) := contDiff_pow_one hG (m + 1)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  rw [fderiv_mul_apply (fun y => ((m + 2 : ℕ) : ℝ) * G y ^ (m + 1)) w z P
    ((contDiff_const.mul hG1).differentiable (by norm_num) z) (hw1.differentiable (by norm_num) z)]
  rw [fderiv_const_mul_apply _ (fun y => G y ^ (m + 1)) z P (hG1.differentiable (by norm_num) z),
    fderiv_pow_apply G z P (hG.differentiable (by norm_num) z)]
  simp only [Nat.add_sub_cancel]

/-- Integration by parts in direction `P` for a `C¹` function `J` against `Φ = c G^{m+1} w`. -/
lemma int_Phi_DJ {G w J : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) (hJ : ContDiff ℝ 1 J) (m : ℕ) (P : Fin k → Phase) :
    ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) * fderiv ℝ J z P
      = ∫ z, (-(((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
          - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z)) := by
  have hG1 : ContDiff ℝ 1 (fun y => G y ^ (m + 1)) := contDiff_pow_one hG (m + 1)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hΦ : ContDiff ℝ 1 (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) :=
    ((contDiff_const.mul hG1).mul hw1)
  have hΦs : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) := by
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) :=
      (hasCompactSupport_pow hGs (m + 1) (by omega)).mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ))
    exact h1.mul_right (f' := w)
  rw [ibp_cs hΦ hJ hΦs P]
  have hpt : ∀ z, -(((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
          - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z)
        = -(fderiv ℝ (fun y => ((m + 2 : ℕ) : ℝ) * G y ^ (m + 1) * w y) z P * J z) := by
    intro z
    rw [fderiv_Phi_apply hG hw m P z]
    ring
  simp_rw [hpt]
  rw [integral_neg]

/-- The transport term: `∫ Φ DG(T) = -∫ G^{m+2} Dw(T)` for the divergence-free field `T`. -/
lemma int_Phi_fG {G w : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z') (m : ℕ) :
    ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z)
        * fderiv ℝ G z (fun i => ((z i).2, b z i))
      = -∫ z, G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i)) := by
  have hG1 : ContDiff ℝ 1 (fun y => G y ^ (m + 2)) := contDiff_pow_one hG (m + 2)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hχ : ContDiff ℝ 1 (fun z => G z ^ (m + 2) * w z) := hG1.mul hw1
  have hχs : HasCompactSupport (fun z => G z ^ (m + 2) * w z) :=
    (hasCompactSupport_pow hGs (m + 2) (by omega)).mul_right (f' := w)
  have hfield := integral_fderiv_field_eq_zero hχ hχs b hb hbx
  have hTc : Continuous (fun z : Fin k → Phase => fun i => ((z i).2, b z i)) :=
    continuous_pi fun i => (continuous_snd.comp (continuous_apply i)).prodMk
      ((continuous_apply i).comp hb.continuous)
  have hDw : Continuous (fun z : Fin k → Phase => fderiv ℝ w z (fun i => ((z i).2, b z i))) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply hTc
  have hDG : Continuous (fun z : Fin k → Phase => fderiv ℝ G z (fun i => ((z i).2, b z i))) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply hTc
  have hpt : ∀ z, fderiv ℝ (fun z => G z ^ (m + 2) * w z) z (fun i => ((z i).2, b z i))
      = G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))
        + ((((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) * w z) * fderiv ℝ G z (fun i => ((z i).2, b z i)) := by
    intro z
    rw [fderiv_mul_apply (fun y => G y ^ (m + 2)) w z _
      ((hG.differentiable (by norm_num) z).pow _ ) (hw1.differentiable (by norm_num) z)]
    rw [fderiv_pow_apply G z _ (hG.differentiable (by norm_num) z)]
    simp only [show m + 2 - 1 = m + 1 from by omega]
    ring
  simp_rw [hpt] at hfield
  have hΦs' : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) := by
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) :=
      (hasCompactSupport_pow hGs (m + 1) (by omega)).mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ))
    exact h1.mul_right (f' := w)
  have I1 : Integrable (fun z : Fin k → Phase => G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))) :=
    Continuous.integrable_of_hasCompactSupport ((hG.continuous.pow _).mul hDw)
      ((hasCompactSupport_pow hGs (m + 2) (by omega)).mul_right
        (f' := fun z => fderiv ℝ w z (fun i => ((z i).2, b z i))))
  have I2 : Integrable (fun z : Fin k → Phase =>
      ((((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) * w z) * fderiv ℝ G z (fun i => ((z i).2, b z i))) :=
    Continuous.integrable_of_hasCompactSupport
      ((((continuous_const.mul (hG.continuous.pow _)).mul hw.continuous)).mul hDG)
      (hΦs'.mul_right (f' := fun z => fderiv ℝ G z (fun i => ((z i).2, b z i))))
  have hsplit : ∫ z, (G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))
        + ((((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) * w z) * fderiv ℝ G z (fun i => ((z i).2, b z i)))
      = (∫ z, G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i)))
        + ∫ z, ((((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) * w z) * fderiv ℝ G z (fun i => ((z i).2, b z i)) :=
    integral_add I1 I2
  have hΦ' : ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z)
        * fderiv ℝ G z (fun i => ((z i).2, b z i))
      = ∫ z, ((((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) * w z) * fderiv ℝ G z (fun i => ((z i).2, b z i)) := rfl
  rw [hΦ']
  linarith [hfield, hsplit]


/-- Pointwise Young-type bound behind `energy_static` (the bracket is a sum of squares). -/
lemma energy_pw_bound (σ c mm G Gm w Dw a J : ℝ) (hσ : 0 < σ) (hc : 0 ≤ c) (hmm : 0 ≤ mm) (hGm : 0 ≤ Gm)
    (hw : 0 < w) :
    -(σ * c * mm * (Gm * w * a ^ 2)) + c * mm * (Gm * w * a * J) + c * (G * Gm * Dw * J)
      ≤ c / 2 * (G * G * Gm * w * (w⁻¹ * Dw) ^ 2) + (c * mm / (2 * σ) + c / 2) * (Gm * w * J ^ 2) := by
  have key : c / 2 * (G * G * Gm * w * (w⁻¹ * Dw) ^ 2) + (c * mm / (2 * σ) + c / 2) * (Gm * w * J ^ 2)
      - (-(σ * c * mm * (Gm * w * a ^ 2)) + c * mm * (Gm * w * a * J) + c * (G * Gm * Dw * J))
      = Gm * w * (c * mm * ((σ * a - J / 2) ^ 2 / σ) + c / 2 * (G * (w⁻¹ * Dw) - J) ^ 2
          + c * mm / (4 * σ) * J ^ 2) := by
    field_simp
    ring
  have hnn : 0 ≤ Gm * w * (c * mm * ((σ * a - J / 2) ^ 2 / σ) + c / 2 * (G * (w⁻¹ * Dw) - J) ^ 2
          + c * mm / (4 * σ) * J ^ 2) := by
    apply mul_nonneg (mul_nonneg hGm hw.le)
    have h1 : 0 ≤ c * mm * ((σ * a - J / 2) ^ 2 / σ) :=
      mul_nonneg (mul_nonneg hc hmm) (div_nonneg (sq_nonneg _) hσ.le)
    have h2 : 0 ≤ c / 2 * (G * (w⁻¹ * Dw) - J) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ c * mm / (4 * σ) * J ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hc hmm) (by linarith)) (sq_nonneg _)
    linarith
  linarith [key, hnn]


/-- Per-direction estimate: one `(i,j)` term of the static inequality, after integration by parts. -/
lemma per_ij {G w J : (Fin k → Phase) → ℝ} {σ : ℝ} (hσ : 0 < σ) (hG : ContDiff ℝ 2 G)
    (hGs : HasCompactSupport G) (hG0 : ∀ z, 0 ≤ G z) (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z)
    (hJ : ContDiff ℝ 1 J) {m : ℕ} (hm : 0 < m) (P : Fin k → Phase) :
    ∫ z, (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) * (σ * fderiv ℝ (fun y => fderiv ℝ G y P) z P - fderiv ℝ J z P)
      ≤ σ * (∫ z, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P)
        + (∫ z, (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * ∫ z, G z ^ m * w z * J z ^ 2 := by
  have hG1 : ContDiff ℝ 1 (fun y => G y ^ (m + 1)) := contDiff_pow_one hG (m + 1)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hΦs : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) := by
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) :=
      (hasCompactSupport_pow hGs (m + 1) (by omega)).mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ))
    exact h1.mul_right (f' := w)
  have hΦc : Continuous (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) :=
    (continuous_const.mul (hG.continuous.pow _)).mul hw.continuous
  have hA_c : Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ G y P) z P) :=
    ((contDiff_fderiv_apply_const hG P).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hB_c : Continuous (fun z => fderiv ℝ J z P) :=
    (hJ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hIA : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z
      * fderiv ℝ (fun y => fderiv ℝ G y P) z P) :=
    Continuous.integrable_of_hasCompactSupport (hΦc.mul hA_c) (hΦs.mul_right (f' := fun z => fderiv ℝ (fun y => fderiv ℝ G y P) z P))
  have hIB : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ J z P) :=
    Continuous.integrable_of_hasCompactSupport (hΦc.mul hB_c) (hΦs.mul_right (f' := fun z => fderiv ℝ J z P))
  have hsplit : ∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * (σ * fderiv ℝ (fun y => fderiv ℝ G y P) z P - fderiv ℝ J z P)
      = σ * (∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ (fun y => fderiv ℝ G y P) z P)
        - ∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ J z P := by
    have e : ∀ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * (σ * fderiv ℝ (fun y => fderiv ℝ G y P) z P - fderiv ℝ J z P)
        = σ * (((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ (fun y => fderiv ℝ G y P) z P)
          - ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ J z P := fun z => by ring
    simp_rw [e]
    rw [integral_sub (hIA.const_mul σ) hIB, integral_const_mul]
  rw [hsplit, int_Phi_DDG hG hGs hw m P, int_Phi_DJ hG hGs hw hJ m P]
  have hGm_cs : HasCompactSupport (fun z => G z ^ m) := hasCompactSupport_pow hGs m hm
  have hDG_cs : HasCompactSupport (fun z => fderiv ℝ G z P) := hGs.fderiv_apply ℝ P
  have hDG_c : Continuous (fun z => fderiv ℝ G z P) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDw_c : Continuous (fun z => fderiv ℝ w z P) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hGc : Continuous G := hG.continuous
  have hwc : Continuous w := hw.continuous
  have hGDD : Integrable (fun z => G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P) :=
    Continuous.integrable_of_hasCompactSupport ((hGc.pow _).mul (continuous_fderiv_fderiv_apply hw P P))
      ((hasCompactSupport_pow hGs (m + 2) (by omega)).mul_right
        (f' := fun z => fderiv ℝ (fderiv ℝ w) z P P))
  have hX : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2)) := by
    have h1 : HasCompactSupport (fun z => G z ^ m * w z * fderiv ℝ G z P ^ 2) := by
      have h2 : HasCompactSupport (fun z => fderiv ℝ G z P * fderiv ℝ G z P) :=
        hDG_cs.mul_right (f' := fun z => fderiv ℝ G z P)
      have h3 : HasCompactSupport (fun z => G z ^ m * w z * (fderiv ℝ G z P * fderiv ℝ G z P)) :=
        h2.mul_left (f := fun z => G z ^ m * w z)
      have e : (fun z => G z ^ m * w z * fderiv ℝ G z P ^ 2)
          = (fun z => G z ^ m * w z * (fderiv ℝ G z P * fderiv ℝ G z P)) := by
        funext z; ring
      rw [e]; exact h3
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (((hGc.pow _).mul hwc).mul (hDG_c.pow 2))) (h1.mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))
  have hJc : Continuous J := hJ.continuous
  have hY1 : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z) := by
    have h2 : HasCompactSupport (fun z => G z ^ (m + 1)) := hasCompactSupport_pow hGs (m + 1) (by omega)
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z) :=
      (((h2.mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ))).mul_right (f' := fun z => fderiv ℝ w z P)).mul_right
        (f' := J))
    exact Continuous.integrable_of_hasCompactSupport
      (((continuous_const.mul (hGc.pow (m + 1))).mul hDw_c).mul hJc) h1
  have hY2 : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P * J z)) := by
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
        * (G z ^ m * w z * fderiv ℝ G z P * J z)) :=
      ((((hDG_cs.mul_left (f := fun z => G z ^ m * w z)).mul_right (f' := J)).mul_left
        (f := fun _ => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))))
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_const.mul ((((hGc.pow m).mul hwc).mul hDG_c).mul hJc))) h1
  have hR1 : Integrable (fun z => ((m + 2 : ℕ) : ℝ) / 2
      * (G z ^ (m + 2) * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)) := by
    have hwi : Continuous (fun z => (w z)⁻¹) := hwc.inv₀ (fun z => (hw0 z).ne')
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) / 2
        * (G z ^ (m + 2) * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)) :=
      (((hasCompactSupport_pow hGs (m + 2) (by omega)).mul_right (f' := w)).mul_right
        (f' := fun z => ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)).mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ) / 2)
    have hinv : Continuous (fun z => (w z)⁻¹ * fderiv ℝ w z P) := Continuous.mul hwi hDw_c
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (((hGc.pow (m + 2)).mul hwc).mul (hinv.pow 2))) h1
  have hR2 : Integrable (fun z => (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
      * (G z ^ m * w z * J z ^ 2)) := by
    have h1 : HasCompactSupport (fun z => (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ)
        + ((m + 2 : ℕ) : ℝ) / 2) * (G z ^ m * w z * J z ^ 2)) :=
      ((hGm_cs.mul_right (f' := w)).mul_right (f' := fun z => J z ^ 2)).mul_left
        (f := fun _ => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (((hGc.pow m).mul hwc).mul (hJc.pow 2))) h1
  have hGDD' := hGDD
  have hQint : Integrable (fun z => -(σ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2))) + ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z
      + ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z)) :=
    ((hX.const_mul σ).neg.add hY1).add hY2
  have hpt : ∀ z, -(σ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2))) + ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z
      + ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z)
      ≤ ((m + 2 : ℕ) : ℝ) / 2 * (G z ^ (m + 2) * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * (G z ^ m * w z * J z ^ 2) := by
    intro z
    have h := energy_pw_bound σ (((m + 2 : ℕ) : ℝ)) (((m + 1 : ℕ) : ℝ)) (G z) (G z ^ m) (w z)
      (fderiv ℝ w z P) (fderiv ℝ G z P) (J z) hσ (by positivity) (by positivity)
      (pow_nonneg (hG0 z) m) (hw0 z)
    have e1 : G z ^ (m + 1) = G z * G z ^ m := by ring
    have e2 : G z ^ (m + 2) = G z * G z * G z ^ m := by ring
    rw [e1, e2]
    linarith [h]
  have hmono : ∫ z, (-(σ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2))) + ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z
      + ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z))
      ≤ ∫ z, (((m + 2 : ℕ) : ℝ) / 2 * (G z ^ (m + 2) * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * (G z ^ m * w z * J z ^ 2)) :=
    integral_mono hQint (hR1.add hR2) hpt
  have hQ0 : Integrable (fun z => -(σ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2)))) := (hX.const_mul σ).neg
  have hQ1 : Integrable (fun z => -(σ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2))) + ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z) :=
    hQ0.add hY1
  have hQeq : ∫ z, (-(σ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
      * (G z ^ m * w z * fderiv ℝ G z P ^ 2))) + ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z
      + ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z))
      = -(σ * ∫ z, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)
            * (G z ^ m * w z * fderiv ℝ G z P ^ 2))
        + (∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
        + ∫ z, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z) := by
    rw [integral_add hQ1 hY2, integral_add hQ0 hY1, integral_neg, integral_const_mul]
  have hI_DDG : ∫ z, (G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P
      - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P ^ 2))
      = (∫ z, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z P P)
        - ∫ z, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P ^ 2) :=
    integral_sub hGDD hX
  have hY1n : Integrable (fun z => -(((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)) :=
    hY1.neg
  have hI_DJ : ∫ z, (-(((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
          - ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z))
      = -(∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * fderiv ℝ w z P * J z)
        - ∫ z, ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (G z ^ m * w z * fderiv ℝ G z P * J z) := by
    rw [integral_sub hY1n hY2, integral_neg]
  have hsumR := integral_add hR1 hR2
  have hCR := integral_const_mul (μ := (volume : Measure (Fin k → Phase)))
    (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
    (fun z => G z ^ m * w z * J z ^ 2)
  rw [hI_DDG, hI_DJ, mul_sub]
  linarith [hmono, hQeq, hsumR, hCR]


/-- The `v_i`-Laplacian of a slice as a sum of second derivatives along `linV i (e j)`. -/
lemma laplacian_slice_eq (G : (Fin k → Phase) → ℝ) (hG : ContDiff ℝ 2 G) (z : Fin k → Phase) (i : Fin k) :
    Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2
      = ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
          z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
  rw [energy_laplacian_slice G hG z i]
  exact Finset.sum_congr rfl fun j _ => (fderiv_apply_const G hG z _ _).symm

/-- The transport field: `∑_i (⟪v_i, ∇_x⟫ + ⟪b_i, ∇_v⟫)` of a function equals its derivative along `T`. -/
lemma sum_grad_eq_fderiv_field (F : (Fin k → Phase) → ℝ) (hF : Differentiable ℝ F) (b : (Fin k → Phase) → Fin k → Pos)
    (z : Fin k → Phase) :
    ∑ i, (inner ℝ (z i).2 (gradient (fun x => F (update z i (x, (z i).2))) (z i).1)
        + inner ℝ (b z i) (gradient (fun v => F (update z i ((z i).1, v))) (z i).2))
      = fderiv ℝ F z (fun i => ((z i).2, b z i)) := by
  have hz : ∀ i, inner ℝ (z i).2 (gradient (fun x => F (update z i (x, (z i).2))) (z i).1)
      = fderiv ℝ F z (linX i (z i).2) := fun i => inner_gradient_slice_x F z i _ (hF z)
  have hv : ∀ i, inner ℝ (b z i) (gradient (fun v => F (update z i ((z i).1, v))) (z i).2)
      = fderiv ℝ F z (linV i (b z i)) := fun i => inner_gradient_slice_v F z i _ (hF z)
  simp only [hz, hv]
  conv_rhs => rw [← Finset.univ_sum_single (fun i => ((z i).2, b z i))]
  simp only [map_sum, single_eq_linX_add_linV, map_add]

/-- Squared norm of a vector in `Pos` in the basis `EuclideanSpace.basisFun`. -/
lemma norm_sq_eq_sum_basis (x : Pos) :
    ‖x‖ ^ 2 = ∑ j : Fin 3, (inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ j) x) ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, sq]

/-- Derivative of `log w` along `P`. -/
lemma fderiv_log_apply {w : (Fin k → Phase) → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z)
    (z P : Fin k → Phase) :
    fderiv ℝ (fun y => Real.log (w y)) z P = (w z)⁻¹ * fderiv ℝ w z P := by
  rw [((hw.differentiable (by norm_num) z).hasFDerivAt.log (hw0 z).ne').fderiv]
  simp

/-- Squared norm of the `v_i`-gradient of `log w` in terms of `w` and its derivatives. -/
lemma norm_sq_grad_log_slice {w : (Fin k → Phase) → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z)
    (z : Fin k → Phase) (i : Fin k) :
    ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2
      = ∑ j : Fin 3, ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2 := by
  have hlog : DifferentiableAt ℝ (fun y => Real.log (w y)) z :=
    (hw.differentiable (by norm_num) z).log (hw0 z).ne'
  have hsl := slice_differentiableAt (fun y => Real.log (w y)) z i hlog
  rw [norm_sq_gradient_eq]
  have hbase : update z i ((z i).1, (z i).2) = z := update_eq_self i z
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slice_fderiv (fun y => Real.log (w y)) z i (z i).2 _ (by rw [hbase]; exact hlog), hbase,
    fderiv_log_apply hw hw0]


/-- `ℝ`-valued real inner product with a basis vector, squared norm version. -/
lemma norm_sq_eq_sum_basis' (x : Pos) :
    ‖x‖ ^ 2 = ∑ j : Fin 3, (inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
  rw [norm_sq_eq_sum_basis]
  exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]

/-- Product of a compactly supported continuous weight with a continuous function is integrable. -/
lemma integrable_mul_cs_cont {Φ g : (Fin k → Phase) → ℝ} (hΦs : HasCompactSupport Φ)
    (hΦc : Continuous Φ) (hg : Continuous g) : Integrable (fun z => Φ z * g z) :=
  Continuous.integrable_of_hasCompactSupport (hΦc.mul hg) (hΦs.mul_right (f' := g))

/-- Integrability of a finite double sum. -/
lemma integrable_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → (Fin k → Phase) → ℝ)
    (hF : ∀ i j, Integrable (F i j) volume) :
    Integrable (fun z => ∑ i, ∑ j, F i j z) volume :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j

/-- Integral of a finite double sum. -/
lemma integral_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → (Fin k → Phase) → ℝ)
    (hF : ∀ i j, Integrable (F i j) volume) :
    ∫ z, ∑ i, ∑ j, F i j z = ∑ i, ∑ j, ∫ z, F i j z := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hF i j

/-- Integrability of `G^n * D²w(P,P)`. -/
lemma integrable_G_D2w {G w : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) (n : ℕ) (hn : 0 < n) (P : Fin k → Phase) :
    Integrable (fun z => G z ^ n * fderiv ℝ (fderiv ℝ w) z P P) := by
  have hD2 : Continuous (fun z => fderiv ℝ (fderiv ℝ w) z P P) :=
    (((hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  exact integrable_mul_cs_cont (Φ := fun z => G z ^ n) (hasCompactSupport_pow hGs n hn)
    (hG.continuous.pow n) hD2

/-- Integrability of the quadratic term `(n/2) G^n w (w⁻¹ ∂_P w)²`. -/
lemma integrable_R1 {G w : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z) (n : ℕ) (hn : 0 < n) (P : Fin k → Phase) :
    Integrable (fun z => ((n : ℝ) / 2) * (G z ^ n * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)) := by
  have hwc : Continuous w := hw.continuous
  have hDw : Continuous (fun z => fderiv ℝ w z P) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hinv : Continuous (fun z => (w z)⁻¹ * fderiv ℝ w z P) :=
    (hwc.inv₀ fun z => (hw0 z).ne').mul hDw
  have h1 : HasCompactSupport (fun z => ((n : ℝ) / 2) * (G z ^ n * w z * ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)) :=
    (((hasCompactSupport_pow hGs n hn).mul_right (f' := w)).mul_right
      (f' := fun z => ((w z)⁻¹ * fderiv ℝ w z P) ^ 2)).mul_left (f := fun _ => (n : ℝ) / 2)
  exact Continuous.integrable_of_hasCompactSupport
    (continuous_const.mul (((hG.continuous.pow n).mul hwc).mul (hinv.pow 2))) h1

/-- Integrability of `G^n w J²`. -/
lemma integrable_GJ {G w J : (Fin k → Phase) → ℝ} (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hw : ContDiff ℝ 2 w) (hJ : ContDiff ℝ 1 J) (n : ℕ) (hn : 0 < n) :
    Integrable (fun z => G z ^ n * w z * J z ^ 2) := by
  have h1 : HasCompactSupport (fun z => G z ^ n * w z * J z ^ 2) :=
    ((hasCompactSupport_pow hGs n hn).mul_right (f' := w)).mul_right (f' := fun z => J z ^ 2)
  exact Continuous.integrable_of_hasCompactSupport
    (((hG.continuous.pow n).mul hw.continuous).mul (hJ.continuous.pow 2)) h1


/-- Pull a constant through a double sum. -/
lemma sum_mul_sum_swap {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ℝ) (f : ι → κ → ℝ) :
    ∑ i, ∑ j, a * f i j = a * ∑ i, ∑ j, f i j := by
  simp only [Finset.mul_sum]

/-- Pull a constant times a factor through a double sum. -/
lemma sum_mul_sum_swap2 {ι κ : Type*} [Fintype ι] [Fintype κ] (c a : ℝ) (f : ι → κ → ℝ) :
    ∑ i, ∑ j, c * (a * f i j) = c * a * ∑ i, ∑ j, f i j := by
  simp only [Finset.mul_sum, mul_assoc]

/-- Static energy inequality (EN3 and EN4 of the blueprint, `p = m + 2 ≥ 3`). -/
theorem energy_static (σ : ℝ) (hσ : 0 < σ) (p : ℕ) (hp : 3 ≤ p) {Lb : ℝ≥0}
    (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (G : (Fin k → Phase) → ℝ) (hG : ContDiff ℝ 2 G) (hGs : HasCompactSupport G)
    (hG0 : ∀ z, 0 ≤ G z)
    (𝒥 : Fin k → (Fin k → Phase) → Pos) (h𝒥 : ∀ i, ContDiff ℝ 1 (𝒥 i))
    (w : (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z) :
    (∫ z, (p : ℝ) * G z ^ (p - 1) * w z *
        (σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2)
          - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2)))
          - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j))
              z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j)))))
      ≤ (∫ z, G z ^ p * w z *
          (((∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2))) +
            σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
            + (p / 2 : ℝ) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2))
        + ((p : ℝ) * ((p : ℝ) - 1) / (2 * σ) + p / 2) * ∑ i, ∫ z, G z ^ (p - 2) * ‖𝒥 i z‖ ^ 2 * w z := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
  have hm : 0 < m := by omega
  have hC1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [show m + 2 - 1 = m + 1 from by omega, show m + 2 - 2 = m from by omega, hC1]
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hGc : Continuous G := hG.continuous
  have hwc : Continuous w := hw.continuous
  have hΦs : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) := by
    have h1 : HasCompactSupport (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1)) :=
      (hasCompactSupport_pow hGs (m + 1) (by omega)).mul_left (f := fun _ => ((m + 2 : ℕ) : ℝ))
    exact h1.mul_right (f' := w)
  have hΦc : Continuous (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z) :=
    (continuous_const.mul (hGc.pow _)).mul hwc
  have hJ : ∀ i j, ContDiff ℝ 1 (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) :=
    fun i j => ContDiff.inner ℝ (h𝒥 i) contDiff_const
  have hTc : Continuous (fun z : Fin k → Phase => (fun i => ((z i).2, b z i))) :=
    continuous_pi fun i => Continuous.prodMk (continuous_snd.comp (continuous_apply i))
      ((continuous_apply i).comp hb.continuous)
  have hfwT : Continuous (fun z => fderiv ℝ w z (fun i => ((z i).2, b z i))) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply hTc
  have hfGT : Continuous (fun z => fderiv ℝ G z (fun i => ((z i).2, b z i))) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply hTc
  have hD2c : ∀ i j, Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ G y
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    fun i j => ((contDiff_fderiv_apply_const hG _).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDJc : ∀ i j, Continuous (fun z => fderiv ℝ (fun y => inner ℝ (𝒥 i y)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    fun i j => ((hJ i j).continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the integrable pieces on the left
  have hI_q : ∀ i j, Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      (σ * fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        - fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))) :=
    fun i j => integrable_mul_cs_cont hΦs hΦc ((continuous_const.mul (hD2c i j)).sub (hDJc i j))
  have hI_fG : Integrable (fun z => ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      fderiv ℝ G z (fun i => ((z i).2, b z i))) :=
    integrable_mul_cs_cont hΦs hΦc hfGT
  -- pointwise left-hand side
  have hL : ∀ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      (σ * (∑ i, Laplacian.laplacian (fun v => G (update z i ((z i).1, v))) (z i).2)
        - (∑ i, (inner ℝ (z i).2 (gradient (fun x => G (update z i (x, (z i).2))) (z i).1)
            + inner ℝ (b z i) (gradient (fun v => G (update z i ((z i).1, v))) (z i).2)))
        - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j))
            z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))
      = (∑ i, ∑ j : Fin 3, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
            (σ * fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
              - fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z
                (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))))
        - ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z * fderiv ℝ G z (fun i => ((z i).2, b z i)) := by
    intro z
    simp only [laplacian_slice_eq G hG, ← linV_apply]
    rw [sum_grad_eq_fderiv_field G hGd b z]
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring
  -- pointwise right-hand side
  have hR : ∀ z, G z ^ (m + 2) * w z *
      (((∑ i, (inner ℝ (z i).2 (gradient (fun x => w (update z i (x, (z i).2))) (z i).1)
            + inner ℝ (b z i) (gradient (fun v => w (update z i ((z i).1, v))) (z i).2)))
          + σ * (∑ i, Laplacian.laplacian (fun v => w (update z i ((z i).1, v))) (z i).2)) / w z
        + (((m + 2 : ℕ) : ℝ) / 2) * ∑ i, ‖gradient (fun v => Real.log (w (update z i ((z i).1, v)))) (z i).2‖ ^ 2)
      = G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))
        + σ * ∑ i, ∑ j : Fin 3, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        + ∑ i, ∑ j : Fin 3, (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z *
            ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2) := by
    intro z
    have hwz : w z ≠ 0 := (hw0 z).ne'
    simp only [laplacian_slice_eq w hw, fderiv_apply_const w hw, norm_sq_grad_log_slice hw hw0]
    rw [sum_grad_eq_fderiv_field w hwd b z, sum_mul_sum_swap, sum_mul_sum_swap2]
    field_simp
  -- integrability of the right-hand side pieces
  have I_A : Integrable (fun z => G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))) :=
    integrable_mul_cs_cont (Φ := fun z => G z ^ (m + 2)) (hasCompactSupport_pow hGs (m + 2) (by omega))
      (hGc.pow _) hfwT
  have I_GD : ∀ i j, Integrable (fun z => G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    fun i j => integrable_G_D2w hG hGs hw (m + 2) (by omega) _
  have I_R : ∀ i j, Integrable (fun z => (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z *
      ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2)) :=
    fun i j => integrable_R1 hG hGs hw hw0 (m + 2) (by omega) _
  have hGJ : ∀ i j, Integrable (fun z => G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2) :=
    fun i j => integrable_GJ hG hGs hw (hJ i j) m hm
  -- the (i,j)-bounds
  have hper : ∀ i j, ∫ z, ((m + 2 : ℕ) : ℝ) * G z ^ (m + 1) * w z *
      (σ * fderiv ℝ (fun y => fderiv ℝ G y (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))
        - fderiv ℝ (fun y => inner ℝ (𝒥 i y) (EuclideanSpace.basisFun (Fin 3) ℝ j)) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
      ≤ σ * (∫ z, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
        + (∫ z, (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z *
            ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * ∫ z, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 :=
    fun i j => per_ij hσ hG hGs hG0 hw hw0 (hJ i j) hm _
  -- the Fi-part of the left side
  have hfG := int_Phi_fG hG hGs hw b hb hbx m
  have hCi : ∀ i, ∫ z, G z ^ m * ‖𝒥 i z‖ ^ 2 * w z
      = ∑ j, ∫ z, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
    intro i
    rw [← integral_finsetSum _ (fun j _ => hGJ i j)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show G z ^ m * ‖𝒥 i z‖ ^ 2 * w z = ∑ j, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2
    rw [norm_sq_eq_sum_basis' (𝒥 i z), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- assemble
  simp_rw [hL, hR]
  have hS : Integrable (fun z => σ * ∑ i, ∑ j : Fin 3, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
      (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    (integrable_sum_sum _ fun i j => I_GD i j).const_mul σ
  have hA1 : Integrable (fun z => G z ^ (m + 2) * fderiv ℝ w z (fun i => ((z i).2, b z i))
      + σ * ∑ i, ∑ j : Fin 3, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
          (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) :=
    I_A.add hS
  have hR1 : Integrable (fun z => ∑ i, ∑ j : Fin 3, (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z *
      ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2)) :=
    integrable_sum_sum _ fun i j => I_R i j
  rw [integral_sub (integrable_sum_sum _ fun i j => hI_q i j) hI_fG,
    integral_sum_sum _ fun i j => hI_q i j,
    integral_add hA1 hR1, integral_add I_A hS,
    integral_const_mul (μ := (volume : Measure (Fin k → Phase))) σ,
    integral_sum_sum _ fun i j => I_GD i j, integral_sum_sum _ fun i j => I_R i j]
  rw [Finset.sum_congr rfl fun i _ => hCi i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hper i j
  have hre : ∑ i, ∑ j : Fin 3, (σ * (∫ z, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
        + (∫ z, (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z *
            ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * ∫ z, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2)
      = σ * (∑ i, ∑ j : Fin 3, ∫ z, G z ^ (m + 2) * fderiv ℝ (fderiv ℝ w) z
            (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)) (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j)))
        + (∑ i, ∑ j : Fin 3, ∫ z, (((m + 2 : ℕ) : ℝ) / 2) * (G z ^ (m + 2) * w z *
            ((w z)⁻¹ * fderiv ℝ w z (linV i (EuclideanSpace.basisFun (Fin 3) ℝ j))) ^ 2))
        + (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) / (2 * σ) + ((m + 2 : ℕ) : ℝ) / 2)
          * ∑ i, ∑ j : Fin 3, ∫ z, G z ^ m * w z * (inner ℝ (𝒥 i z) (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hfG]
  linarith [hsum, hre]

end VPFPChaos.Hierarchy

end
