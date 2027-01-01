module
public import VPFPChaos.Tracking.A4.A4WeightCalculus
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
/-!
# A4 support: weighted integration by parts for the backward energy identity
This file supplies the calculus infrastructure for the weak-backward energy identity
of block A4.  It proves smoothness of the Gaussian-polynomial weight `trkA4_w`,
expands the spatial and velocity gradients and the velocity Laplacian of a phase
function in the standard basis of `ℝ³`, and records the weighted integrability
predicate needed for integration by parts without compact support.
-/
@[expose] public section
namespace VPFPChaos.Tracking.A4
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
/-- The `j`-th position direction in phase space. -/
noncomputable def trkA4_dirX (j : Fin 3) : Phase :=
  (EuclideanSpace.basisFun (Fin 3) ℝ j, 0)
/-- The `j`-th velocity direction in phase space. -/
noncomputable def trkA4_dirV (j : Fin 3) : Phase :=
  (0, EuclideanSpace.basisFun (Fin 3) ℝ j)
/-- The Gaussian-polynomial weight is `C²` in the phase variable. -/
lemma trkA4_w_contDiff (m lam : ℝ) :
    ContDiff ℝ 2 (fun z : Phase => trkA4_w m lam z) := by
  unfold trkA4_w
  have hn2 : ContDiff ℝ 2 (fun y : Pos => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hxbase : ContDiff ℝ 2 (fun z : Phase => 1 + ‖z.1‖ ^ 2) :=
    contDiff_const.add (hn2.comp contDiff_fst)
  have hx : ContDiff ℝ 2 (fun z : Phase => (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) :=
    hxbase.rpow_const_of_ne (fun z => by positivity)
  have hvbase : ContDiff ℝ 2 (fun z : Phase => -(lam * ‖z.2‖ ^ 2)) :=
    (contDiff_const.mul (hn2.comp contDiff_snd)).neg
  have hv : ContDiff ℝ 2 (fun z : Phase => Real.exp (-(lam * ‖z.2‖ ^ 2))) :=
    (Real.contDiff_exp (n := 2)).comp hvbase
  exact hx.mul hv
/-- The derivative of the position slice is the phase derivative on a position
direction. -/
lemma trkA4_fderiv_fst_apply (f : Phase → ℝ) (z : Phase)
    (hf : DifferentiableAt ℝ f z) (y : Pos) :
    fderiv ℝ (fun x : Pos => f (x, z.2)) z.1 y = fderiv ℝ f z (y, 0) := by
  have hlin : HasFDerivAt (fun x : Pos => (x, z.2))
      (ContinuousLinearMap.inl ℝ Pos Pos) z.1 :=
    hasFDerivAt_prodMk_left z.1 z.2
  have hcomp := hf.hasFDerivAt.comp z.1 hlin
  have hfd : fderiv ℝ (fun x : Pos => f (x, z.2)) z.1 =
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ Pos Pos) := by
    simpa [Function.comp_def] using hcomp.fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
/-- The derivative of the velocity slice is the phase derivative on a velocity
direction. -/
lemma trkA4_fderiv_snd_apply (f : Phase → ℝ) (z : Phase)
    (hf : DifferentiableAt ℝ f z) (y : Pos) :
    fderiv ℝ (fun v : Pos => f (z.1, v)) z.2 y = fderiv ℝ f z (0, y) := by
  have hlin : HasFDerivAt (fun v : Pos => (z.1, v))
      (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hcomp := hf.hasFDerivAt.comp z.2 hlin
  have hfd : fderiv ℝ (fun v : Pos => f (z.1, v)) z.2 =
      (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    simpa [Function.comp_def] using hcomp.fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
/-- Expansion of the position-gradient pairing in the standard basis. -/
lemma trkA4_inner_gradient_fst_eq_sum (f : Phase → ℝ) (z : Phase)
    (hf : DifferentiableAt ℝ f z) :
    inner ℝ z.2 (gradient (fun x : Pos => f (x, z.2)) z.1) =
      ∑ j : Fin 3, z.2 j * fderiv ℝ f z (trkA4_dirX j) := by
  rw [real_inner_comm, inner_gradient_left]
  have hrepr : ∑ j : Fin 3, z.2 j • EuclideanSpace.basisFun (Fin 3) ℝ j = z.2 := by
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z.2
  have hdir : fderiv ℝ f z (z.2, (0 : Pos)) =
      ∑ j : Fin 3, z.2 j * fderiv ℝ f z (trkA4_dirX j) := by
    have hlin : (∑ j : Fin 3, z.2 j • trkA4_dirX j) =
        (z.2, (0 : Pos)) := by
      have h := congrArg (ContinuousLinearMap.inl ℝ Pos Pos) hrepr
      simpa [trkA4_dirX, map_sum, map_smul] using h
    rw [← hlin, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    simp [trkA4_dirX]
  rw [trkA4_fderiv_fst_apply f z hf z.2, hdir]
/-- Expansion of the velocity-gradient pairing in the standard basis. -/
lemma trkA4_inner_gradient_snd_eq_sum (f : Phase → ℝ) (E : Pos → Pos) (z : Phase)
    (hf : DifferentiableAt ℝ f z) :
    inner ℝ (E z.1) (gradient (fun v : Pos => f (z.1, v)) z.2) =
      ∑ j : Fin 3, (E z.1) j * fderiv ℝ f z (trkA4_dirV j) := by
  rw [real_inner_comm, inner_gradient_left]
  have hrepr : ∑ j : Fin 3, (E z.1) j • EuclideanSpace.basisFun (Fin 3) ℝ j = E z.1 := by
    simpa [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (E z.1)
  have hdir : fderiv ℝ f z ((0 : Pos), E z.1) =
      ∑ j : Fin 3, (E z.1) j * fderiv ℝ f z (trkA4_dirV j) := by
    have hlin : (∑ j : Fin 3, (E z.1) j • trkA4_dirV j) =
        ((0 : Pos), E z.1) := by
      have h := congrArg (ContinuousLinearMap.inr ℝ Pos Pos) hrepr
      simpa [trkA4_dirV, map_sum, map_smul] using h
    rw [← hlin, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    simp [trkA4_dirV]
  rw [trkA4_fderiv_snd_apply f z hf (E z.1), hdir]
/-- The velocity Laplacian of a phase function is the sum of its second derivatives
along the standard velocity directions. -/
lemma trkA4_laplacian_slice_eq (f : Phase → ℝ) (hf : ContDiff ℝ 2 f) (z : Phase) :
    Laplacian.laplacian (fun v : Pos => f (z.1, v)) z.2 =
      ∑ j : Fin 3,
        fderiv ℝ (fderiv ℝ f) z (trkA4_dirV j) (trkA4_dirV j) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  let hp : Phase := (z.1, (0 : Pos))
  have hfun : (fun v : Pos => f (z.1, v)) =
      (fun y : Phase => f (hp + y)) ∘ (ContinuousLinearMap.inr ℝ Pos Pos) := by
    funext v
    simp [hp, Function.comp_def]
  have hf2 : ContDiff ℝ 2 (fun y : Phase => f (hp + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have key : ∀ m : Fin 2 → Pos,
      iteratedFDeriv ℝ 2 (fun v : Pos => f (z.1, v)) z.2 m =
        fderiv ℝ (fderiv ℝ f) z ((0 : Pos), m 0) ((0 : Pos), m 1) := by
    intro m
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf2 _ (le_refl 2)]
    rw [iteratedFDeriv_comp_add_left']
    dsimp only
    have hz : hp + ContinuousLinearMap.inr ℝ Pos Pos z.2 = z := by
      ext <;> simp [hp]
    rw [hz, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_two_apply]
    simp [trkA4_dirV, ContinuousLinearMap.inr_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [trkA4_dirV, ContinuousLinearMap.inr_apply] using
    key ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j]
/-- Directional derivative of a phase function's derivative is the second Fréchet
derivative with the directions swapped. -/
lemma trkA4_fderiv_apply_dir (f : Phase → ℝ) (hf : ContDiff ℝ 2 f) (z : Phase)
    (P Q : Phase) :
    fderiv ℝ (fun y => fderiv ℝ f y P) z Q =
      fderiv ℝ (fderiv ℝ f) z Q P := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  have h := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ f)
    (u := fun _ : Phase => P) (x := z) hD (differentiableAt_const P)
  have h' : (fun y : Phase => fderiv ℝ f y P) =
      fun y => (fderiv ℝ f y) ((fun _ : Phase => P) y) := by
    funext y
    simp
  rw [h', h]
  simp
/-- The standard position and velocity directions have norm at most one. -/
lemma trkA4_norm_dirX_le (j : Fin 3) : ‖trkA4_dirX j‖ ≤ 1 := by
  simp [trkA4_dirX, Prod.norm_def]
/-- The standard velocity direction has norm at most one. -/
lemma trkA4_norm_dirV_le (j : Fin 3) : ‖trkA4_dirV j‖ ≤ 1 := by
  simp [trkA4_dirV, Prod.norm_def]
/-- Coordinates are bounded by the norm. -/
lemma trkA4_abs_coord_le_norm (v : Pos) (j : Fin 3) : |v j| ≤ ‖v‖ :=
  PiLp.norm_apply_le v j
/-- Product rule for line derivatives along a fixed direction. -/
lemma trkA4_hasLineDerivAt_mul {F G : Phase → ℝ} {F' G' : Phase → ℝ}
    {z v : Phase} (hF : HasLineDerivAt ℝ F (F' z) z v)
    (hG : HasLineDerivAt ℝ G (G' z) z v) :
    HasLineDerivAt ℝ (fun z => F z * G z) (F' z * G z + F z * G' z) z v := by
  change HasDerivAt (fun t : ℝ => F (z + t • v) * G (z + t • v))
    (F' z * G z + F z * G' z) 0
  have h := hF.mul hG
  simp only [zero_smul, add_zero] at h
  convert h using 1
/-- A function constant on the line `z + t • v` has zero line derivative. -/
lemma trkA4_hasLineDerivAt_zero_of_const {F : Phase → ℝ} {z v : Phase}
    (h : ∀ t : ℝ, F (z + t • v) = F z) :
    HasLineDerivAt ℝ F 0 z v := by
  rw [HasLineDerivAt]
  have heq : (fun t : ℝ => F (z + t • v)) = fun _ => F z := funext h
  rw [heq]
  simpa using hasDerivAt_const (0 : ℝ) (F z)
/-- A velocity coordinate is constant along a position direction. -/
lemma trkA4_hasLineDerivAt_coord_snd_dirX (l : Fin 3) (z : Phase) (j : Fin 3) :
    HasLineDerivAt ℝ (fun z : Phase => z.2 l) 0 z (trkA4_dirX j) := by
  refine trkA4_hasLineDerivAt_zero_of_const (fun t => ?_)
  simp [trkA4_dirX]
/-- A field component of the position is constant along a velocity direction. -/
lemma trkA4_hasLineDerivAt_field_dirV (E : Pos → Pos) (l : Fin 3) (z : Phase) (j : Fin 3) :
    HasLineDerivAt ℝ (fun z : Phase => E z.1 l) 0 z (trkA4_dirV j) := by
  refine trkA4_hasLineDerivAt_zero_of_const (fun t => ?_)
  simp [trkA4_dirV]
/-- Scalar integration by parts along a fixed direction for relatively integrable
functions, in line-derivative form. -/
lemma trkA4_line_ibp_mul {F F' G G' : Phase → ℝ} {v : Phase}
    (hF'G : Integrable (fun z => F' z * G z) volume)
    (hFG' : Integrable (fun z => F z * G' z) volume)
    (hFG : Integrable (fun z => F z * G z) volume)
    (hF : ∀ z ∈ tsupport G, HasLineDerivAt ℝ F (F' z) z v)
    (hG : ∀ z ∈ tsupport F, HasLineDerivAt ℝ G (G' z) z v) :
    ∫ z, F z * G' z = -∫ z, F' z * G z := by
  have _hP : (volume : Measure Phase).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure Pos) (volume : Measure Pos)
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Phase)) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := F) (f' := F') (g := G) (g' := G') (v := v)
    hF'G hFG' hFG hF hG
  simpa using h
/-- Weighted integrability assumptions used for the A4 integration-by-parts energy
identity.  All terms are dominated by the Gaussian-polynomial weight `trkA4_w`; the
factor `1 + ‖z.2‖` absorbs the velocity coefficients `z.2 j`. -/
structure trkA4_WeightedIBPIntegrable (m lam : ℝ) (f : Phase → ℝ) : Prop where
  /-- `|f|` times the first derivative against `W`, with a linear velocity factor. -/
  int_f_df : Integrable (fun z : Phase =>
    |f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z * (1 + ‖z.2‖)) volume
  /-- `f²` times the first derivative of `W`, with a linear velocity factor. -/
  int_f2_dW : Integrable (fun z : Phase =>
    f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)) volume
  /-- `f²` times `W`, with a linear velocity factor. -/
  int_f2_W : Integrable (fun z : Phase =>
    f z ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖)) volume
  /-- `|f|` times the second derivative against `W`, with a linear velocity factor. -/
  int_f_d2f : Integrable (fun z : Phase =>
    |f z| * ‖fderiv ℝ (fderiv ℝ f) z‖ * trkA4_w m lam z * (1 + ‖z.2‖)) volume
  /-- Squared first derivative against `W`, with a linear velocity factor. -/
  int_df2_W : Integrable (fun z : Phase =>
    ‖fderiv ℝ f z‖ ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖)) volume
  /-- `|f| |Df| |DW|`, with a linear velocity factor. -/
  int_f_df_dW : Integrable (fun z : Phase =>
    |f z| * ‖fderiv ℝ f z‖ * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)) volume
  /-- `f²` times the second derivative of `W`, with a linear velocity factor. -/
  int_f2_d2W : Integrable (fun z : Phase =>
    f z ^ 2 * ‖fderiv ℝ (fderiv ℝ (trkA4_w m lam)) z‖ * (1 + ‖z.2‖)) volume
/-- A norm bound with an integrable majorant gives integrability. -/
lemma trkA4_integrable_of_norm_le {g h : Phase → ℝ}
    (hh : Integrable h volume) (hg : Measurable g) (hle : ∀ z, ‖g z‖ ≤ h z) :
    Integrable g volume :=
  hh.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hle)
/-- Continuity of the first derivative of a `C²` function. -/
lemma trkA4_continuous_fderiv {f : Phase → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun z : Phase => fderiv ℝ f z) :=
  hf.continuous_fderiv (by norm_num)
/-- Continuity of the second derivative of a `C²` function. -/
lemma trkA4_continuous_fderiv_fderiv {f : Phase → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ f) z) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  exact h1.continuous_fderiv (by norm_num)
/-- First-order weighted integration by parts in one direction, with a coefficient
that is constant along that direction. -/
lemma trkA4_ibp_first_order
    {m lam C₀ : ℝ} (hC₀ : 0 ≤ C₀) {f c : Phase → ℝ} {v : Phase}
    (hf : ContDiff ℝ 2 f) (hInt : trkA4_WeightedIBPIntegrable m lam f)
    (hc_meas : Measurable c) (hc_deriv : ∀ z, HasLineDerivAt ℝ c 0 z v)
    (hc_bd : ∀ z, |c z| ≤ C₀ * (1 + ‖z.2‖)) (hv : ‖v‖ ≤ 1) :
    Integrable (fun z => f z * c z * fderiv ℝ f z v * trkA4_w m lam z) volume ∧
    Integrable (fun z => f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v) volume ∧
    ∫ z, f z * c z * fderiv ℝ f z v * trkA4_w m lam z
      = -(1 / 2 : ℝ) *
          ∫ z, f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v := by
  classical
  have hW := trkA4_w_contDiff m lam
  have hf_c : Continuous f := hf.continuous
  have hDf_c : Continuous (fun z : Phase => fderiv ℝ f z) := trkA4_continuous_fderiv hf
  have hDW_c : Continuous (fun z : Phase => fderiv ℝ (trkA4_w m lam) z) :=
    trkA4_continuous_fderiv hW
  have hW_c : Continuous (fun z : Phase => trkA4_w m lam z) := hW.continuous
  have hDf_apply_c : Continuous (fun z : Phase => fderiv ℝ f z v) :=
    hDf_c.clm_apply continuous_const
  have hDW_apply_c : Continuous (fun z : Phase => fderiv ℝ (trkA4_w m lam) z v) :=
    hDW_c.clm_apply continuous_const
  have hcoord_c : Continuous (fun z : Phase => 1 + ‖z.2‖) :=
    continuous_const.add (continuous_norm.comp continuous_snd)
  -- line derivatives
  have hf_line : ∀ z, HasLineDerivAt ℝ f (fderiv ℝ f z v) z v := fun z =>
    ((hf.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt v)
  have hW_line : ∀ z, HasLineDerivAt ℝ (trkA4_w m lam)
      (fderiv ℝ (trkA4_w m lam) z v) z v := fun z =>
    ((hW.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt v)
  -- convenience integrability
  have hA := hInt.int_f_df
  have hB := hInt.int_f2_dW
  have hC := hInt.int_f2_W
  -- the three integrable products of the integration-by-parts lemma
  have hI1_meas : Measurable (fun z : Phase =>
      f z * c z * fderiv ℝ f z v * trkA4_w m lam z) :=
    (((hf_c.measurable.mul hc_meas).mul hDf_apply_c.measurable).mul hW_c.measurable)
  have hI1_le : ∀ z : Phase,
      ‖f z * c z * fderiv ℝ f z v * trkA4_w m lam z‖ ≤
        C₀ * (|f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z * (1 + ‖z.2‖)) := by
    intro z
    have hW_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    have hD : |fderiv ℝ f z v| ≤ ‖fderiv ℝ f z‖ := by
      calc |fderiv ℝ f z v| ≤ ‖fderiv ℝ f z‖ * ‖v‖ :=
            (fderiv ℝ f z).le_opNorm v
        _ ≤ ‖fderiv ℝ f z‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = ‖fderiv ℝ f z‖ := mul_one _
    have h1 : |f z| * |c z| * |fderiv ℝ f z v| * trkA4_w m lam z ≤
        C₀ * (|f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z * (1 + ‖z.2‖)) := by
      have hcb := hc_bd z
      have hnonneg : 0 ≤ 1 + ‖z.2‖ := by positivity
      have hc' : |c z| ≤ C₀ * (1 + ‖z.2‖) := hcb
      calc |f z| * |c z| * |fderiv ℝ f z v| * trkA4_w m lam z
          ≤ |f z| * (C₀ * (1 + ‖z.2‖)) * ‖fderiv ℝ f z‖ * trkA4_w m lam z := by
            gcongr
          _ = C₀ * (|f z| * ‖fderiv ℝ f z‖ * trkA4_w m lam z * (1 + ‖z.2‖)) := by ring
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn, mul_assoc] using h1
  have hI1 : Integrable (fun z : Phase =>
      f z * c z * fderiv ℝ f z v * trkA4_w m lam z) :=
    trkA4_integrable_of_norm_le (hA.const_mul C₀) hI1_meas hI1_le
  have hsq_meas : Measurable (fun z : Phase => f z ^ 2) := by
    have h := hf_c.measurable.mul hf_c.measurable
    convert h using 1
    funext z
    simp [Pi.mul_apply, sq]
  have hI2_meas : Measurable (fun z : Phase =>
      f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v) :=
    ((hsq_meas.mul hc_meas).mul hDW_apply_c.measurable)
  have hI2_le : ∀ z : Phase,
      ‖f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v‖ ≤
        C₀ * (f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)) := by
    intro z
    have hD : |fderiv ℝ (trkA4_w m lam) z v| ≤ ‖fderiv ℝ (trkA4_w m lam) z‖ := by
      calc |fderiv ℝ (trkA4_w m lam) z v| ≤
            ‖fderiv ℝ (trkA4_w m lam) z‖ * ‖v‖ :=
            (fderiv ℝ (trkA4_w m lam) z).le_opNorm v
        _ ≤ ‖fderiv ℝ (trkA4_w m lam) z‖ * 1 :=
            mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = ‖fderiv ℝ (trkA4_w m lam) z‖ := mul_one _
    have h1 : |f z ^ 2| * |c z| * |fderiv ℝ (trkA4_w m lam) z v| ≤
        C₀ * (f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)) := by
      have hcb := hc_bd z
      have hsq : |f z ^ 2| = f z ^ 2 := abs_of_nonneg (sq_nonneg _)
      rw [hsq]
      calc f z ^ 2 * |c z| * |fderiv ℝ (trkA4_w m lam) z v|
          ≤ f z ^ 2 * (C₀ * (1 + ‖z.2‖)) * ‖fderiv ℝ (trkA4_w m lam) z‖ := by
            gcongr
          _ = C₀ * (f z ^ 2 * ‖fderiv ℝ (trkA4_w m lam) z‖ * (1 + ‖z.2‖)) := by ring
    simpa [Real.norm_eq_abs, abs_mul] using h1
  have hI2 : Integrable (fun z : Phase =>
      f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v) :=
    trkA4_integrable_of_norm_le (hB.const_mul C₀) hI2_meas hI2_le
  -- build the two functions and their line derivatives
  let F : Phase → ℝ := fun z => f z * trkA4_w m lam z * c z
  let F' : Phase → ℝ := fun z =>
    (fderiv ℝ f z v * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z v) * c z
  let G : Phase → ℝ := f
  let G' : Phase → ℝ := fun z => fderiv ℝ f z v
  have hF_line : ∀ z, HasLineDerivAt ℝ F (F' z) z v := by
    intro z
    have h1 := trkA4_hasLineDerivAt_mul (F := f) (G := fun z => trkA4_w m lam z)
      (F' := fun z => fderiv ℝ f z v) (G' := fun z => fderiv ℝ (trkA4_w m lam) z v)
      (hf_line z) (hW_line z)
    have h2 := trkA4_hasLineDerivAt_mul (F := fun z => f z * trkA4_w m lam z)
      (G := c) (F' := fun z => fderiv ℝ f z v * trkA4_w m lam z +
        f z * fderiv ℝ (trkA4_w m lam) z v) (G' := fun _ => 0)
      h1 (hc_deriv z)
    simpa [F, F', mul_zero, add_zero] using h2
  have hG_line : ∀ z, HasLineDerivAt ℝ G (G' z) z v := fun z => hf_line z
  -- integrability of the three products for the line IBP lemma
  have hFG' : Integrable (fun z => F z * G' z) := by
    refine hI1.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [F, G', mul_assoc, mul_left_comm, mul_comm]
  have hFG : Integrable (fun z => F z * G z) := by
    have hmeas : Measurable (fun z : Phase =>
        f z * trkA4_w m lam z * c z * f z) :=
      ((((hf_c.measurable.mul hW_c.measurable).mul hc_meas).mul hf_c.measurable))
    have hle : ∀ z : Phase, ‖f z * trkA4_w m lam z * c z * f z‖ ≤
        C₀ * (f z ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖)) := by
      intro z
      have hW_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
      have hcb := hc_bd z
      have h1 : |f z * trkA4_w m lam z * c z * f z| ≤
          C₀ * (f z ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖)) := by
        have hsq : |f z * f z| = f z ^ 2 := by
          rw [← sq, abs_of_nonneg (sq_nonneg _)]
        calc |f z * trkA4_w m lam z * c z * f z|
            = |f z * f z| * trkA4_w m lam z * |c z| := by
              rw [show f z * trkA4_w m lam z * c z * f z =
                  (f z * f z) * trkA4_w m lam z * c z by ring]
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hW_nn]
          _ = f z ^ 2 * trkA4_w m lam z * |c z| := by rw [hsq]
          _ ≤ f z ^ 2 * trkA4_w m lam z * (C₀ * (1 + ‖z.2‖)) := by gcongr
          _ = C₀ * (f z ^ 2 * trkA4_w m lam z * (1 + ‖z.2‖)) := by ring
      simpa [Real.norm_eq_abs] using h1
    simpa [F, G] using trkA4_integrable_of_norm_le (hC.const_mul C₀) hmeas hle
  have hF'G : Integrable (fun z => F' z * G z) := by
    have hsum := hI1.norm.add hI2.norm
    have hmeas : Measurable (fun z : Phase =>
        (fderiv ℝ f z v * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z v) * c z * f z) :=
      (((((hDf_apply_c.measurable.mul hW_c.measurable).add
          (hf_c.measurable.mul hDW_apply_c.measurable)).mul hc_meas).mul hf_c.measurable))
    have hle : ∀ z : Phase,
        ‖(fderiv ℝ f z v * trkA4_w m lam z + f z * fderiv ℝ (trkA4_w m lam) z v) * c z * f z‖ ≤
          ‖f z * c z * fderiv ℝ f z v * trkA4_w m lam z‖ +
            ‖f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v‖ := by
      intro z
      have htri : |(fderiv ℝ f z v * trkA4_w m lam z +
            f z * fderiv ℝ (trkA4_w m lam) z v) * c z * f z| ≤
          |f z * c z * fderiv ℝ f z v * trkA4_w m lam z| +
            |f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v| := by
        have hEq : (fderiv ℝ f z v * trkA4_w m lam z +
              f z * fderiv ℝ (trkA4_w m lam) z v) * c z * f z =
            f z * c z * fderiv ℝ f z v * trkA4_w m lam z +
              f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v := by ring
        rw [hEq]
        exact abs_add_le _ _
      simpa [Real.norm_eq_abs] using htri
    simpa [F', G] using trkA4_integrable_of_norm_le hsum hmeas hle
  have hibp := trkA4_line_ibp_mul (F := F) (F' := F') (G := G) (G' := G')
    (v := v) hF'G hFG' hFG
    (fun z _ => hF_line z) (fun z _ => hG_line z)
  -- rewrite the IBP identity into the stated half-difference form
  have hLeft : ∫ z, F z * G' z = ∫ z, f z * c z * fderiv ℝ f z v * trkA4_w m lam z := by
    apply integral_congr_ae
    filter_upwards with z
    simp [F, G', mul_assoc, mul_left_comm, mul_comm]
  have hRight : ∫ z, F' z * G z =
      (∫ z, f z * c z * fderiv ℝ f z v * trkA4_w m lam z) +
        ∫ z, f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v := by
    have hEq : (fun z : Phase => F' z * G z) =
        fun z => f z * c z * fderiv ℝ f z v * trkA4_w m lam z +
          f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v := by
      funext z
      simp [F', G]
      ring
    rw [hEq]
    exact integral_add hI1 hI2
  rw [hLeft, hRight] at hibp
  have hDouble : 2 * ∫ z, f z * c z * fderiv ℝ f z v * trkA4_w m lam z =
      -(∫ z, f z ^ 2 * c z * fderiv ℝ (trkA4_w m lam) z v) := by
    linarith
  refine ⟨hI1, hI2, ?_⟩
  linarith
end VPFPChaos.Tracking.A4
