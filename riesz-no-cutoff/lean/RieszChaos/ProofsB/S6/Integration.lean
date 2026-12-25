module

public import RieszChaos.ProofsB.S6.Piola
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Forest/Jacobian integration lemma (S6)

For `C²` `T` with `det DT ≠ 0`, `C¹` density `G`, and compactly supported
`C¹` `φ`, we prove `∫ D_e φ · G = -∫ φ · (D_e G - G · D_e log |det DT|)`,
where `D_e = ∑ k (DT⁻¹)_{k e} ∂_k`, together with change of variables.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Matrix

namespace RieszChaos.ProofsB.S6

/-- The pullback vector field `D_e = ∑ k (DT⁻¹)_{k e} ∂_k` applied to a
scalar function, written with coordinate line derivatives. -/
noncomputable def pullbackLineDeriv (n : ℕ)
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (e : Fin n)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (jacobian n T x)⁻¹ k e * coordLineDeriv f k x

/-! ## Line-derivative and continuity support lemmas -/

private lemma coordLineDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (k : Fin n) :
    coordLineDeriv f k x = fderiv ℝ f x (coordBasis n k) := by
  simpa [coordLineDeriv] using (hf.hasFDerivAt.hasLineDerivAt (coordBasis n k)).deriv

private lemma hasLineDerivAt_of_differentiable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (k : Fin n) :
    HasLineDerivAt ℝ f (coordLineDeriv f k x) x (coordBasis n k) := by
  have h := hf.hasFDerivAt.hasLineDerivAt (coordBasis n k)
  rw [coordLineDeriv_eq_fderiv hf k]
  exact h

private lemma differentiable_of_contDiff_one {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) : Differentiable ℝ f := hf.differentiable (by norm_num)

private lemma continuous_coordLineDeriv_of_contDiff {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (k : Fin n) :
    Continuous fun x : Fin n → ℝ => coordLineDeriv f k x := by
  have hdiff : Differentiable ℝ f := differentiable_of_contDiff_one hf
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hfun : (fun x : Fin n → ℝ => coordLineDeriv f k x) =
      fun x => fderiv ℝ f x (coordBasis n k) := by
    funext x
    exact coordLineDeriv_eq_fderiv (hdiff x) k
  rw [hfun]
  exact ((ContinuousLinearMap.apply (𝕜 := ℝ) (E' := (Fin n → ℝ)) (Fₗ' := ℝ))
    (coordBasis n k)).continuous.comp hfd

private lemma hasCompactSupport_coordLineDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (k : Fin n) :
    HasCompactSupport (fun x : Fin n → ℝ => coordLineDeriv f k x) := by
  have hdiff : Differentiable ℝ f := differentiable_of_contDiff_one hf
  have hfun : (fun x : Fin n → ℝ => coordLineDeriv f k x) =
      fun x => fderiv ℝ f x (coordBasis n k) := by
    funext x
    exact coordLineDeriv_eq_fderiv (hdiff x) k
  rw [hfun]
  exact hfc.fderiv_apply ℝ (coordBasis n k)

private lemma continuous_jacobian {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : ContDiff ℝ 2 T) : Continuous (jacobian n T) := by
  have hfd : Continuous (fderiv ℝ T) := hT.continuous_fderiv (by norm_num)
  refine continuous_matrix fun i j => ?_
  let ev : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.apply (𝕜 := ℝ) (E' := (Fin n → ℝ)) (Fₗ' := (Fin n → ℝ)))
      (coordBasis n j)
  have hcomp : Continuous fun x : Fin n → ℝ => jacobian n T x i j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).continuous.comp
      (ev.continuous.comp hfd)
  simpa [jacobian] using hcomp

private lemma continuous_inv_entry {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (hdet : ∀ x, (jacobian n T x).det ≠ 0) (i j : Fin n) :
    Continuous fun x : Fin n → ℝ => (jacobian n T x)⁻¹ i j := by
  have hJac : Continuous (jacobian n T) := continuous_jacobian hT
  have hAdj : Continuous fun x : Fin n → ℝ => (jacobian n T x).adjugate :=
    hJac.matrix_adjugate
  have hDet : Continuous fun x : Fin n → ℝ => (jacobian n T x).det :=
    hJac.matrix_det
  have hInvDet : Continuous fun x : Fin n → ℝ => ((jacobian n T x).det)⁻¹ :=
    hDet.inv₀ (fun x => hdet x)
  have hfun : (fun x : Fin n → ℝ => (jacobian n T x)⁻¹ i j) =
      fun x => ((jacobian n T x).det)⁻¹ * (jacobian n T x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hfun]
  exact hInvDet.mul (hAdj.matrix_elem i j)

private lemma contDiff_jacobian_entry {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T) (a b : Fin n) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => jacobian n T y a b) := by
  let E := Fin n → ℝ
  have hfdapp : ContDiff ℝ 1 (fun p : E × E => (fderiv ℝ T p.1) p.2) :=
    hT.contDiff_fderiv_apply (m := 1) (by norm_num)
  have hval : ContDiff ℝ 1 (fun p : E × E => (fderiv ℝ T p.1) p.2 a) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).contDiff.comp hfdapp
  have hmap : ContDiff ℝ 1 (fun y : E => (y, coordBasis n b)) :=
    contDiff_id.prodMk contDiff_const
  simpa [Function.comp_def, jacobian] using hval.comp hmap

private lemma continuous_jacobianPart {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T) (r a b : Fin n) :
    Continuous fun x : Fin n → ℝ => jacobianPart n T x r a b := by
  have hcd : ContDiff ℝ 1 (fun y : Fin n → ℝ => jacobian n T y a b) :=
    contDiff_jacobian_entry hT a b
  have hdiff : Differentiable ℝ (fun y : Fin n → ℝ => jacobian n T y a b) :=
    hcd.differentiable (by norm_num)
  have hfd : Continuous (fderiv ℝ (fun y : Fin n → ℝ => jacobian n T y a b)) :=
    hcd.continuous_fderiv (by norm_num)
  have hfun : (fun x : Fin n → ℝ => jacobianPart n T x r a b) =
      fun x => fderiv ℝ (fun y : Fin n → ℝ => jacobian n T y a b) x
        (coordBasis n r) := by
    funext x
    rw [jacobianPart_eq_line hT x r a b, coordLineDeriv_eq_fderiv (hdiff x) r]
  rw [hfun]
  exact ((ContinuousLinearMap.apply (𝕜 := ℝ) (E' := (Fin n → ℝ)) (Fₗ' := ℝ))
    (coordBasis n r)).continuous.comp hfd

private lemma hasLineDerivAt_inv_entry {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (hdet : ∀ x, (jacobian n T x).det ≠ 0) (x : Fin n → ℝ) (r i j : Fin n) :
    HasLineDerivAt ℝ (fun y : Fin n → ℝ => (jacobian n T y)⁻¹ i j)
      (-∑ a : Fin n, ∑ b : Fin n,
        (jacobian n T x)⁻¹ i a * jacobianPart n T x r a b *
          (jacobian n T x)⁻¹ b j)
      x (coordBasis n r) := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => jacobian n T (x + t • coordBasis n r)
  have hM : ∀ a b : Fin n,
      HasDerivAt (fun t : ℝ => M t a b) (jacobianPart n T x r a b) 0 := by
    intro a b
    simpa [M] using hasDerivAt_jacobian_entry_line (T := T) hT x r a b
  have hdet0 : (M 0).det ≠ 0 := by
    simpa [M] using hdet x
  have h := hasDerivAt_inv_entry (M := M) (M' := jacobianPart n T x r)
    hM hdet0 i j
  simpa [HasLineDerivAt, M] using h

private lemma coordLineDeriv_inv_entry {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (hdet : ∀ x, (jacobian n T x).det ≠ 0)
    (x : Fin n → ℝ) (r i j : Fin n) :
    coordLineDeriv (fun y : Fin n → ℝ => (jacobian n T y)⁻¹ i j) r x =
      -∑ a : Fin n, ∑ b : Fin n,
        (jacobian n T x)⁻¹ i a * jacobianPart n T x r a b *
          (jacobian n T x)⁻¹ b j := by
  simpa [coordLineDeriv] using (hasLineDerivAt_inv_entry (T := T) hT hdet x r i j).deriv

private lemma continuous_coordLineDeriv_inv_entry {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (hdet : ∀ x, (jacobian n T x).det ≠ 0) (r i j : Fin n) :
    Continuous fun x : Fin n → ℝ =>
      coordLineDeriv (fun y : Fin n → ℝ => (jacobian n T y)⁻¹ i j) r x := by
  have hfun : (fun x : Fin n → ℝ =>
      coordLineDeriv (fun y : Fin n → ℝ => (jacobian n T y)⁻¹ i j) r x) =
      fun x => -∑ a : Fin n, ∑ b : Fin n,
        (jacobian n T x)⁻¹ i a * jacobianPart n T x r a b *
          (jacobian n T x)⁻¹ b j := by
    funext x
    exact coordLineDeriv_inv_entry hT hdet x r i j
  rw [hfun]
  refine Continuous.neg ?_
  refine continuous_finsetSum _ fun a _ => ?_
  refine continuous_finsetSum _ fun b _ => ?_
  exact ((continuous_inv_entry hT hdet i a).mul
    (continuous_jacobianPart hT r a b)).mul (continuous_inv_entry hT hdet b j)

private lemma lineDeriv_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    {f' g' : ℝ} {x v : Fin n → ℝ}
    (hf : HasLineDerivAt ℝ f f' x v) (hg : HasLineDerivAt ℝ g g' x v) :
    HasLineDerivAt ℝ (fun y => f y * g y) (f' * g x + f x * g') x v := by
  change HasDerivAt (fun t : ℝ => f (x + t • v) * g (x + t • v)) _ 0
  have hfm : HasDerivAt (fun t : ℝ => f (x + t • v)) f' 0 := hf
  have hgm : HasDerivAt (fun t : ℝ => g (x + t • v)) g' 0 := hg
  convert hfm.mul hgm using 1
  simp

private lemma hasLineDerivAt_of_contDiff_one {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : Fin n → ℝ) (k : Fin n) :
    HasLineDerivAt ℝ f (coordLineDeriv f k x) x (coordBasis n k) :=
  hasLineDerivAt_of_differentiable (differentiable_of_contDiff_one hf x) k

private noncomputable def lineDerivProduct {n : ℕ}
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (G : (Fin n → ℝ) → ℝ)
    (r e : Fin n) (x : Fin n → ℝ) : ℝ :=
  coordLineDeriv G r x * (jacobian n T x)⁻¹ r e +
    G x * coordLineDeriv (fun y : Fin n → ℝ => (jacobian n T y)⁻¹ r e) r x

private lemma hasLineDerivAt_mul_inv_entry {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (hdet : ∀ x, (jacobian n T x).det ≠ 0)
    {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ 1 G)
    (x : Fin n → ℝ) (r e : Fin n) :
    HasLineDerivAt ℝ (fun y : Fin n → ℝ => G y * (jacobian n T y)⁻¹ r e)
      (lineDerivProduct (n := n) T G r e x) x (coordBasis n r) := by
  have hGline : HasLineDerivAt ℝ G (coordLineDeriv G r x) x (coordBasis n r) :=
    hasLineDerivAt_of_contDiff_one hG x r
  have hBline : HasLineDerivAt ℝ
      (fun y : Fin n → ℝ => (jacobian n T y)⁻¹ r e)
      (-∑ a : Fin n, ∑ b : Fin n,
        (jacobian n T x)⁻¹ r a * jacobianPart n T x r a b *
          (jacobian n T x)⁻¹ b e)
      x (coordBasis n r) :=
    hasLineDerivAt_inv_entry (T := T) hT hdet x r r e
  have h := lineDeriv_mul hGline hBline
  have hcoord := coordLineDeriv_inv_entry (T := T) hT hdet x r r e
  simpa [lineDerivProduct, hcoord] using h

private lemma continuous_lineDerivProduct {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : ContDiff ℝ 2 T)
    (hdet : ∀ x, (jacobian n T x).det ≠ 0)
    {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (r e : Fin n) :
    Continuous fun x : Fin n → ℝ => lineDerivProduct (n := n) T G r e x := by
  refine ((continuous_coordLineDeriv_of_contDiff hG r).mul
    (continuous_inv_entry hT hdet r e)).add ?_
  exact hG.continuous.mul (continuous_coordLineDeriv_inv_entry hT hdet r r e)

/-- General integration by parts in the pullback coordinate field. -/
theorem integral_pullbackLineDeriv_eq_neg_logJacobian {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {G φ : (Fin n → ℝ) → ℝ}
    (hT : ContDiff ℝ 2 T) (hdet : ∀ x, (jacobian n T x).det ≠ 0)
    (hG : ContDiff ℝ 1 G) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (e : Fin n) :
    (∫ x : Fin n → ℝ, pullbackLineDeriv n T e φ x * G x ∂(volume : Measure (Fin n → ℝ))) =
      -∫ x : Fin n → ℝ, φ x * (pullbackLineDeriv n T e G x -
        G x * pullbackLineDeriv n T e (fun y => Real.log |(jacobian n T y).det|) x)
        ∂(volume : Measure (Fin n → ℝ)) := by
  classical
  let vol : Measure (Fin n → ℝ) := volume
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ a b : ℝ, Bmul a b = a * b := by
    intro a b
    simp [Bmul]
  let B : Fin n → Fin n → (Fin n → ℝ) → ℝ :=
    fun i j x => (jacobian n T x)⁻¹ i j
  have hInt_f'g : ∀ r : Fin n,
      Integrable (fun x : Fin n → ℝ =>
        Bmul (lineDerivProduct (n := n) T G r e x) (φ x)) vol := by
    intro r
    have hcont : Continuous fun x : Fin n → ℝ =>
        lineDerivProduct (n := n) T G r e x * φ x :=
      (continuous_lineDerivProduct hT hdet hG r e).mul hφ.continuous
    have hcs : HasCompactSupport (fun x : Fin n → ℝ =>
        lineDerivProduct (n := n) T G r e x * φ x) :=
      HasCompactSupport.mul_left hφc
    have hint := hcont.integrable_of_hasCompactSupport (μ := vol) hcs
    have hfun : (fun x : Fin n → ℝ =>
        Bmul (lineDerivProduct (n := n) T G r e x) (φ x)) =
        fun x => lineDerivProduct (n := n) T G r e x * φ x := by
      funext x
      exact hBmul _ _
    rw [hfun]
    exact hint
  have hInt_fg' : ∀ r : Fin n,
      Integrable (fun x : Fin n → ℝ =>
        Bmul (G x * B r e x) (coordLineDeriv φ r x)) vol := by
    intro r
    have hcont_f : Continuous fun x : Fin n → ℝ => G x * B r e x :=
      hG.continuous.mul (continuous_inv_entry hT hdet r e)
    have hcont_g' : Continuous fun x : Fin n → ℝ => coordLineDeriv φ r x :=
      continuous_coordLineDeriv_of_contDiff hφ r
    have hcs_g' : HasCompactSupport (fun x : Fin n → ℝ => coordLineDeriv φ r x) :=
      hasCompactSupport_coordLineDeriv hφ hφc r
    have hcs : HasCompactSupport (fun x : Fin n → ℝ =>
        (G x * B r e x) * coordLineDeriv φ r x) :=
      HasCompactSupport.mul_left hcs_g'
    have hint := (hcont_f.mul hcont_g').integrable_of_hasCompactSupport (μ := vol) hcs
    have hfun : (fun x : Fin n → ℝ =>
        Bmul (G x * B r e x) (coordLineDeriv φ r x)) =
        fun x => (G x * B r e x) * coordLineDeriv φ r x := by
      funext x
      exact hBmul _ _
    rw [hfun]
    exact hint
  have hInt_fg : ∀ r : Fin n,
      Integrable (fun x : Fin n → ℝ => Bmul (G x * B r e x) (φ x)) vol := by
    intro r
    have hcont_f : Continuous fun x : Fin n → ℝ => G x * B r e x :=
      hG.continuous.mul (continuous_inv_entry hT hdet r e)
    have hcs : HasCompactSupport (fun x : Fin n → ℝ =>
        (G x * B r e x) * φ x) :=
      HasCompactSupport.mul_left hφc
    have hint := (hcont_f.mul hφ.continuous).integrable_of_hasCompactSupport (μ := vol) hcs
    have hfun : (fun x : Fin n → ℝ => Bmul (G x * B r e x) (φ x)) =
        fun x => (G x * B r e x) * φ x := by
      funext x
      exact hBmul _ _
    rw [hfun]
    exact hint
  have hIBP : ∀ r : Fin n,
      (∫ x : Fin n → ℝ, Bmul (G x * B r e x) (coordLineDeriv φ r x) ∂vol) =
        -∫ x : Fin n → ℝ,
          Bmul (lineDerivProduct (n := n) T G r e x) (φ x) ∂vol := by
    intro r
    exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := vol) (B := Bmul)
      (f := fun x : Fin n → ℝ => G x * B r e x)
      (f' := fun x : Fin n → ℝ => lineDerivProduct (n := n) T G r e x)
      (g := φ) (g' := fun x : Fin n → ℝ => coordLineDeriv φ r x)
      (v := coordBasis n r)
      (hInt_f'g r) (hInt_fg' r) (hInt_fg r)
      (fun x _ => hasLineDerivAt_mul_inv_entry (T := T) hT hdet hG x r e)
      (fun x _ => hasLineDerivAt_of_contDiff_one hφ x r)
  have hLHSfun : (fun x : Fin n → ℝ => pullbackLineDeriv n T e φ x * G x) =
      fun x => ∑ r : Fin n,
        Bmul (G x * B r e x) (coordLineDeriv φ r x) := by
    funext x
    rw [pullbackLineDeriv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hBmul]
    ring
  have hLHS : (∫ x : Fin n → ℝ, pullbackLineDeriv n T e φ x * G x ∂vol) =
      ∑ r : Fin n,
        ∫ x : Fin n → ℝ, Bmul (G x * B r e x) (coordLineDeriv φ r x) ∂vol := by
    rw [hLHSfun]
    exact integral_finsetSum Finset.univ (fun r _ => hInt_fg' r)
  have hPiolaSum : ∀ x : Fin n → ℝ,
      (∑ r : Fin n, lineDerivProduct (n := n) T G r e x) =
        pullbackLineDeriv n T e G x -
          G x * pullbackLineDeriv n T e
            (fun y => Real.log |(jacobian n T y).det|) x := by
    intro x
    have hp := piola_divergence_eq_neg_logJacobian hT x (hdet x) e
    calc (∑ r : Fin n, lineDerivProduct (n := n) T G r e x)
        = (∑ r : Fin n, coordLineDeriv G r x * B r e x) +
            ∑ r : Fin n, G x *
              coordLineDeriv (fun y : Fin n → ℝ => B r e y) r x := by
            simp [lineDerivProduct, Finset.sum_add_distrib, B]
      _ = (∑ r : Fin n, B r e x * coordLineDeriv G r x) +
            G x * ∑ r : Fin n,
              coordLineDeriv (fun y : Fin n → ℝ => B r e y) r x := by
            congr 1
            · refine Finset.sum_congr rfl fun r _ => ?_
              ring
            · rw [Finset.mul_sum]
      _ = pullbackLineDeriv n T e G x +
            G x * (-∑ r : Fin n,
              B r e x * coordLineDeriv
                (fun y => Real.log |(jacobian n T y).det|) r x) := by
            rw [hp]
            rfl
      _ = pullbackLineDeriv n T e G x -
            G x * pullbackLineDeriv n T e
              (fun y => Real.log |(jacobian n T y).det|) x := by
            simp [B, pullbackLineDeriv]
            ring
  have hSumFun : ∀ x : Fin n → ℝ,
      (∑ r : Fin n,
        Bmul (lineDerivProduct (n := n) T G r e x) (φ x)) =
        φ x * (pullbackLineDeriv n T e G x -
          G x * pullbackLineDeriv n T e
            (fun y => Real.log |(jacobian n T y).det|) x) := by
    intro x
    calc (∑ r : Fin n,
          Bmul (lineDerivProduct (n := n) T G r e x) (φ x))
        = ∑ r : Fin n, lineDerivProduct (n := n) T G r e x * φ x := by
            refine Finset.sum_congr rfl fun r _ => ?_
            exact hBmul _ _
      _ = (∑ r : Fin n, lineDerivProduct (n := n) T G r e x) * φ x := by
            rw [Finset.sum_mul]
      _ = φ x * (pullbackLineDeriv n T e G x -
            G x * pullbackLineDeriv n T e
              (fun y => Real.log |(jacobian n T y).det|) x) := by
            rw [hPiolaSum x]
            ring
  calc (∫ x : Fin n → ℝ, pullbackLineDeriv n T e φ x * G x ∂vol)
      = ∑ r : Fin n,
          ∫ x : Fin n → ℝ,
            Bmul (G x * B r e x) (coordLineDeriv φ r x) ∂vol := hLHS
    _ = ∑ r : Fin n,
          -∫ x : Fin n → ℝ,
            Bmul (lineDerivProduct (n := n) T G r e x) (φ x) ∂vol := by
          refine Finset.sum_congr rfl fun r _ => hIBP r
    _ = -∑ r : Fin n,
          ∫ x : Fin n → ℝ,
            Bmul (lineDerivProduct (n := n) T G r e x) (φ x) ∂vol := by
          rw [Finset.sum_neg_distrib]
    _ = -∫ x : Fin n → ℝ,
          ∑ r : Fin n,
            Bmul (lineDerivProduct (n := n) T G r e x) (φ x) ∂vol := by
          rw [integral_finsetSum Finset.univ (fun r _ => hInt_f'g r)]
    _ = -∫ x : Fin n → ℝ, φ x *
          (pullbackLineDeriv n T e G x -
            G x * pullbackLineDeriv n T e
              (fun y => Real.log |(jacobian n T y).det|) x) ∂vol := by
          congr 1
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun x => hSumFun x)

/-- The pullback line derivative is the ordinary directional derivative
along the inverse-Jacobian column. -/
theorem pullbackLineDeriv_eq_fderiv {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (e : Fin n) :
    pullbackLineDeriv n T e f x =
      fderiv ℝ f x (fun k : Fin n => (jacobian n T x)⁻¹ k e) := by
  have hc : ∀ k : Fin n,
      coordLineDeriv f k x = fderiv ℝ f x (coordBasis n k) := by
    intro k
    exact (hf.hasFDerivAt.hasLineDerivAt (coordBasis n k)).deriv
  let B : Fin n → ℝ := fun k => (jacobian n T x)⁻¹ k e
  calc pullbackLineDeriv n T e f x
      = ∑ k : Fin n, B k * fderiv ℝ f x (coordBasis n k) := by
          simp [pullbackLineDeriv, hc, B]
    _ = ∑ k : Fin n, fderiv ℝ f x (B k • coordBasis n k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul]
          simp [B]
    _ = fderiv ℝ f x (∑ k : Fin n, B k • coordBasis n k) := by
          rw [map_sum]
    _ = fderiv ℝ f x (fun k : Fin n => (jacobian n T x)⁻¹ k e) := by
          congr 1
          ext j
          simp [B, coordBasis, Pi.single_apply]

private lemma det_fderiv_eq_det_jacobian {n : ℕ}
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    (fderiv ℝ T x).det = (jacobian n T x).det := by
  have hmat : jacobian n T x =
      LinearMap.toMatrix' ((fderiv ℝ T x).toLinearMap) := by
    ext i j
    rfl
  rw [hmat, LinearMap.det_toMatrix']

/-- Change of variables for the full Jacobian map `T` on a set where it is
injective and has nonvanishing determinant. -/
theorem integral_image_eq_integral_abs_det_jacobian {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) (hT : ContDiff ℝ 1 T) (hinj : Set.InjOn T s)
    (F : (Fin n → ℝ) → ℝ) :
    (∫ y : Fin n → ℝ in T '' s, F y ∂(volume : Measure (Fin n → ℝ))) =
      ∫ x : Fin n → ℝ in s, F (T x) * |(jacobian n T x).det|
        ∂(volume : Measure (Fin n → ℝ)) := by
  have hTdiff : Differentiable ℝ T := hT.differentiable (by norm_num)
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt T (fderiv ℝ T x) s x :=
    fun x _ => (hTdiff x).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (Fin n → ℝ)) hs hderiv hinj F]
  refine setIntegral_congr_fun hs fun x _ => ?_
  rw [det_fderiv_eq_det_jacobian, smul_eq_mul]
  ring

end RieszChaos.ProofsB.S6
