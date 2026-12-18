module

public import CoulombCutoff.Long.S7Fluct.AdjointMild
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Infra.Potential.Hessian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Poisson estimates for the adjoint source, rev3 data (rev3 §7, B.7.1 support)

For a phase-space density `F = f_r` with `F, |∇F| ≤ C G`, `G ≤ K₀ ⟨v⟩^{-n}` a probability density
(`G = W ∘ φ_{0,r}`), and a spatially `α`-Hölder gradient (`VPBoundsLong.grad_f_holder`), the adjoint
source `A[g](x) = ∫ ⟨K(z'_x - x), ∇_w g(z')⟩ F(z') dz'` maps the `C²_b` ball of radius `Λ` to the
`C²_b` ball of radius `C_A Λ` (rev3 L2194-2200, R3.7.1). Port of `adjointSourceAux_C2b`
(`Short/S5Consequences/AdjointAux.lean`): the currents `j_e(y) = ∫ ∂_{w_e} g(y, w) F(y, w) dw` are
`C¹` (`vpLong_velocityIntegral_C1`), and `∇j_e` is `α`-Hölder after one integration by parts in
`w` (rev3 L2196-2199), so that `norm_iteratedFDeriv_two_kernelConv_le` applies.

Differs from the paper: none in substance.

Main declarations: `SourceWeight`, `SourceWeight.current_C1`, `SourceWeight.fderiv_current_holder`,
`kernelConv_current_C2b_long`, `sourceWeight_C2b`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Pointwise near/far split of `‖K(z'.1 - x)‖ g(z')` at radius one for `0 ≤ g ≤ D ⟨v⟩^{-n}`
(B.7.1 helper). -/
theorem norm_coulombKernel_mul_le_split {ω n D : ℝ} {g : Phase → ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hgle : ∀ z, g z ≤ D * angleBr z.2 ^ (-n)) (x : Pos) (z' : Phase) :
    ‖coulombKernel ω (z'.1 - x)‖ * g z' ≤
      ‖coulombKernel ω (z'.1 - x)‖ * (Metric.ball x 1).indicator 1 z'.1 *
        (D * angleBr z'.2 ^ (-n)) + |ω| * g z' := by
  have hf0 : 0 ≤ g z' := hg0 z'
  by_cases hy : z'.1 ∈ Metric.ball x 1
  · have h1 : g z' ≤ D * angleBr z'.2 ^ (-n) := hgle z'
    have h2 : 0 ≤ |ω| * g z' := mul_nonneg (abs_nonneg _) hf0
    simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (coulombKernel ω (z'.1 - x)))]
  · simp only [Set.indicator_of_notMem hy, mul_zero, zero_mul, zero_add]
    have hK : ‖coulombKernel ω (z'.1 - x)‖ ≤ |ω| := by
      rw [norm_coulombKernel_eq]
      have h1 : 1 ≤ ‖z'.1 - x‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy
      have : ‖z'.1 - x‖ ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      nlinarith [abs_nonneg ω]
    exact mul_le_mul_of_nonneg_right hK hf0

/-- The truncated kernel `y ↦ ‖K(y - x)‖ 1_{B(x,1)}(y)` is integrable (B.7.1 helper). -/
theorem integrable_norm_coulombKernel_near (ω : ℝ) (x : Pos) :
    Integrable (fun y : Pos => ‖coulombKernel ω (y - x)‖ * (Metric.ball x 1).indicator 1 y) := by
  refine (aux_near_int ω one_pos x).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [norm_coulombKernel_eq, norm_coulombKernel_eq, norm_sub_rev]

/-- `z' ↦ ‖K(z'.1 - x)‖ g(z')` is integrable for `0 ≤ g ≤ D ⟨v⟩^{-n}` integrable, `n > 3`
(near/far split at radius one, as `integrable_norm_coulombKernel_mul`; B.7.1 helper). -/
theorem integrable_norm_coulombKernel_mul_of_decay {ω n D : ℝ} (hn : 3 < n) {g : Phase → ℝ}
    (hg0 : ∀ z, 0 ≤ g z) (hgi : Integrable g) (hgle : ∀ z, g z ≤ D * angleBr z.2 ^ (-n))
    (x : Pos) : Integrable (fun z' : Phase => ‖coulombKernel ω (z'.1 - x)‖ * g z') := by
  have hprod : Integrable (fun z' : Phase =>
      (‖coulombKernel ω (z'.1 - x)‖ * (Metric.ball x 1).indicator 1 z'.1) *
        (D * angleBr z'.2 ^ (-n))) :=
    (integrable_norm_coulombKernel_near ω x).mul_prod
      ((vpLong_integrable_angleBr_rpow_neg hn).const_mul D)
  refine Integrable.mono' (hprod.add (hgi.const_mul |ω|)) ?_ ?_
  · exact ((measurable_coulombKernel ω).comp (measurable_fst.sub_const x)).norm.aestronglyMeasurable.mul
      hgi.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z' => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg0 z'))]
    exact norm_coulombKernel_mul_le_split hg0 hgle x z'

/-- Hypotheses on the density `F = f_r` for the Poisson estimates of the adjoint source (rev3
L2194-2200; B.7.1 helper): `F ∈ C¹`, `0 ≤ F ≤ C G`, `|∇F| ≤ C G`, `G` a continuous probability
density with `G ≤ K₀ ⟨v⟩^{-n}`, and the weighted spatial `C^α` bound on `∇F`. -/
structure SourceWeight (F G : Phase → ℝ) (C K₀ n α : ℝ) : Prop where
  /-- `F ∈ C¹`. -/
  contDiff : ContDiff ℝ 1 F
  /-- `F ≥ 0`. -/
  nonneg : ∀ z, 0 ≤ F z
  /-- `G ≥ 0`. -/
  G_nonneg : ∀ z, 0 ≤ G z
  /-- `G` is continuous. -/
  G_cont : Continuous G
  /-- `G` is integrable. -/
  G_int : Integrable G
  /-- `∫ G = 1`. -/
  G_integral : ∫ z, G z = 1
  /-- `G ≤ K₀ ⟨v⟩^{-n}`. -/
  G_le : ∀ z : Phase, G z ≤ K₀ * angleBr z.2 ^ (-n)
  /-- `F ≤ C G`. -/
  F_le : ∀ z, F z ≤ C * G z
  /-- `|∇F| ≤ C G`. -/
  grad_le : ∀ z, ‖fderiv ℝ F z‖ ≤ C * G z
  /-- Weighted spatial `C^α` bound on `∇F`. -/
  holder : ∀ x x' v : Pos, ‖x - x'‖ ≤ 1 →
    ‖fderiv ℝ F (x, v) - fderiv ℝ F (x', v)‖ ≤ C * ‖x - x'‖ ^ α * angleBr v ^ (-n)
  /-- `n > 3`. -/
  n_gt : 3 < n
  /-- `0 ≤ C`. -/
  C_nonneg : 0 ≤ C

namespace SourceWeight

variable {F G : Phase → ℝ} {C K₀ n α : ℝ}

/-- `∫ ⟨v⟩^{-n} dv ≥ 0` (B.7.1 helper). -/
theorem integral_angleBr_nonneg (n : ℝ) : 0 ≤ ∫ v : Pos, angleBr v ^ (-n) :=
  integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _

/-- `K₀ ≥ 0` (B.7.1 helper). -/
theorem K₀_nonneg (hW : SourceWeight F G C K₀ n α) : 0 ≤ K₀ := by
  have h1 := (hW.G_nonneg (0, 0)).trans (hW.G_le (0, 0))
  have h2 : 0 < angleBr (0 : Pos) ^ (-n) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by positivity)) _
  exact nonneg_of_mul_nonneg_left h1 h2

/-- The velocity slices of `G` are integrable (B.7.1 helper). -/
theorem G_slice_int (hW : SourceWeight F G C K₀ n α) (y : Pos) :
    Integrable (fun w : Pos => G (y, w)) :=
  ((vpLong_integrable_angleBr_rpow_neg hW.n_gt).const_mul K₀).mono'
    (hW.G_cont.comp (Continuous.prodMk_right y)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW.G_nonneg _)]; exact hW.G_le (y, w))

/-- `∫ G(y, w) dw ≤ K₀ ∫ ⟨w⟩^{-n}` (B.7.1 helper). -/
theorem G_slice_le (hW : SourceWeight F G C K₀ n α) (y : Pos) :
    ∫ w : Pos, G (y, w) ≤ K₀ * ∫ v : Pos, angleBr v ^ (-n) := by
  rw [← integral_const_mul]
  exact integral_mono (hW.G_slice_int y)
    ((vpLong_integrable_angleBr_rpow_neg hW.n_gt).const_mul K₀) fun w => hW.G_le (y, w)

/-- `∫ (∫ G(y, w) dw) dy = 1` (B.7.1 helper). -/
theorem G_iterated (hW : SourceWeight F G C K₀ n α) : ∫ y : Pos, ∫ w : Pos, G (y, w) = 1 := by
  have := hW.G_integral
  rwa [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod _ hW.G_int] at this

/-- The current integrand `u F` with `u = ∂_{(0,e)} g` (B.7.1 helper): `C¹`, `|u F| ≤ Λ C G`,
`|∇(u F)| ≤ 2 Λ C G`. -/
theorem current_integrand (hW : SourceWeight F G C K₀ n α) {g : Phase → ℝ} {Λ : ℝ}
    (hg : ContDiff ℝ 2 g) (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) :
    ContDiff ℝ 1 (fun z => fderiv ℝ g z (0, e) * F z) ∧
      (∀ z, |fderiv ℝ g z (0, e) * F z| ≤ Λ * C * G z) ∧
      (∀ z, ‖fderiv ℝ (fun z => fderiv ℝ g z (0, e) * F z) z‖ ≤ 2 * Λ * C * G z) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have he' : ‖((0 : Pos), e)‖ ≤ 1 := by simpa [Prod.norm_def] using he
  have hu : ContDiff ℝ 1 (fun z => fderiv ℝ g z (0, e)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hub : ∀ z, |fderiv ℝ g z (0, e)| ≤ Λ := fun z => by
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    nlinarith [hg1 z, norm_nonneg (fderiv ℝ g z), norm_nonneg ((0 : Pos), e)]
  refine ⟨hu.mul hW.contDiff, fun z => ?_, fun z => ?_⟩
  · rw [abs_mul, abs_of_nonneg (hW.nonneg z)]
    calc |fderiv ℝ g z (0, e)| * F z ≤ Λ * (C * G z) :=
          mul_le_mul (hub z) (hW.F_le z) (hW.nonneg z) hΛ
      _ = Λ * C * G z := by ring
  · have hdu : HasFDerivAt (fun z => fderiv ℝ g z (0, e))
        ((fderiv ℝ (fderiv ℝ g) z).flip (0, e)) z := by
      have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
        ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt
      have h2 := h1.clm_apply (hasFDerivAt_const ((0 : Pos), e) z)
      simpa using h2
    have hdF : HasFDerivAt F (fderiv ℝ F z) z :=
      (hW.contDiff.differentiable (by norm_num) z).hasFDerivAt
    have hm : HasFDerivAt (fun z => fderiv ℝ g z (0, e) * F z)
        (fderiv ℝ g z (0, e) • fderiv ℝ F z + F z • (fderiv ℝ (fderiv ℝ g) z).flip (0, e)) z :=
      hdu.mul hdF
    rw [hm.fderiv]
    have hflip : ‖(fderiv ℝ (fderiv ℝ g) z).flip (0, e)‖ ≤ Λ := by
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      rw [ContinuousLinearMap.opNorm_flip]
      nlinarith [hg2 z, norm_nonneg (fderiv ℝ (fderiv ℝ g) z)]
    calc ‖fderiv ℝ g z (0, e) • fderiv ℝ F z + F z • (fderiv ℝ (fderiv ℝ g) z).flip (0, e)‖
        ≤ |fderiv ℝ g z (0, e)| * ‖fderiv ℝ F z‖ +
            |F z| * ‖(fderiv ℝ (fderiv ℝ g) z).flip (0, e)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ Λ * (C * G z) + (C * G z) * Λ := by
          rw [abs_of_nonneg (hW.nonneg z)]
          exact add_le_add (mul_le_mul (hub z) (hW.grad_le z) (norm_nonneg _) hΛ)
            (mul_le_mul (hW.F_le z) hflip (norm_nonneg _)
              (mul_nonneg hW.C_nonneg (hW.G_nonneg z)))
      _ = 2 * Λ * C * G z := by ring

end SourceWeight

/-- `|L k| ≤ a b` for `‖L‖ ≤ a`, `‖k‖ ≤ b` (B.7.1 helper). -/
theorem abs_clm_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ)
    (k : E) {a b : ℝ} (hL : ‖L‖ ≤ a) (hk : ‖k‖ ≤ b) : |L k| ≤ a * b := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm k).trans (mul_le_mul hL hk (norm_nonneg _) ((norm_nonneg _).trans hL))

/-- `‖(h, 0)‖ = ‖h‖` and `‖(0, e)‖ = ‖e‖` in phase space (B.7.1 helper). -/
theorem norm_inl_phase (h : Pos) : ‖((h, (0 : Pos)) : Phase)‖ = ‖h‖ := by
  simp [Prod.norm_def]

/-- `‖(0, e)‖ = ‖e‖` in phase space (B.7.1 helper). -/
theorem norm_inr_phase (e : Pos) : ‖(((0 : Pos), e) : Phase)‖ = ‖e‖ := by
  simp [Prod.norm_def]

/-- `∇g` is `Λ`-Lipschitz in `x` for `‖∇²g‖ ≤ Λ` (B.7.1 helper). -/
theorem norm_fderiv_sub_le_of_C2 {g : Phase → ℝ} {Λ : ℝ} (hg : ContDiff ℝ 2 g)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) (y y' w : Pos) :
    ‖fderiv ℝ g (y, w) - fderiv ℝ g (y', w)‖ ≤ Λ * ‖y - y'‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g)
    (fun z _ => (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
    (fun z _ => hg2 z) (Set.mem_univ ((y', w) : Phase)) (Set.mem_univ ((y, w) : Phase))
  have hn : ‖((y, w) : Phase) - (y', w)‖ = ‖y - y'‖ := by simp [Prod.norm_def]
  rwa [hn] at this

namespace SourceWeight

variable {F G : Phase → ℝ} {C K₀ n α : ℝ}

/-- The derivative of the current integrand `u F`, `u = ∂_{(0,e)} g` (B.7.1 helper). -/
theorem fderiv_current_integrand_apply (hW : SourceWeight F G C K₀ n α) {g : Phase → ℝ}
    (hg : ContDiff ℝ 2 g) (e : Pos) (z k : Phase) :
    fderiv ℝ (fun z => fderiv ℝ g z (0, e) * F z) z k =
      fderiv ℝ g z (0, e) * fderiv ℝ F z k + F z * fderiv ℝ (fderiv ℝ g) z k (0, e) := by
  have hdu : HasFDerivAt (fun z => fderiv ℝ g z (0, e))
      ((fderiv ℝ (fderiv ℝ g) z).flip (0, e)) z := by
    have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt
    have h2 := h1.clm_apply (hasFDerivAt_const ((0 : Pos), e) z)
    simpa using h2
  have hdF : HasFDerivAt F (fderiv ℝ F z) z :=
    (hW.contDiff.differentiable (by norm_num) z).hasFDerivAt
  have hm : HasFDerivAt (fun z => fderiv ℝ g z (0, e) * F z)
      (fderiv ℝ g z (0, e) • fderiv ℝ F z + F z • (fderiv ℝ (fderiv ℝ g) z).flip (0, e)) z :=
    hdu.mul hdF
  rw [hm.fderiv]
  simp [smul_eq_mul]

/-- **The currents are `C¹`** (rev3 L2196; B.7.1 helper): for `g ∈ C²` with `‖∇g‖, ‖∇²g‖ ≤ Λ`
and `‖e‖ ≤ 1`, `j(y) = ∫ ∂_{(0,e)} g(y, w) F(y, w) dw` is `C¹`, `|j| ≤ Λ C K₀ I`,
`∫ |j| ≤ Λ C`, `‖∇j‖ ≤ 2 Λ C K₀ I`, `∫ ‖∇j‖ ≤ 2 Λ C` (`I = ∫ ⟨v⟩^{-n}`), with
`∇j(y) = ∫ ∇(u F)(y, w) ∘ inl dw`. -/
theorem current_C1 (hW : SourceWeight F G C K₀ n α) {g : Phase → ℝ} {Λ : ℝ}
    (hg : ContDiff ℝ 2 g) (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) :
    ContDiff ℝ 1 (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) ∧
      (∀ y, fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y =
        ∫ w, (fderiv ℝ (fun z => fderiv ℝ g z (0, e) * F z) (y, w)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos)) ∧
      (∀ y, |∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)| ≤
        Λ * C * (K₀ * ∫ v : Pos, angleBr v ^ (-n))) ∧
      Integrable (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) ∧
      ∫ y, |∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)| ≤ Λ * C ∧
      (∀ y, ‖fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y‖ ≤
        2 * Λ * C * (K₀ * ∫ v : Pos, angleBr v ^ (-n))) ∧
      Integrable (fun y => fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y) ∧
      ∫ y, ‖fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y‖ ≤ 2 * Λ * C := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hC := hW.C_nonneg
  have hK₀ := hW.K₀_nonneg
  obtain ⟨hΦ, hΦb, hΦd⟩ := hW.current_integrand hg hg1 hg2 he
  set Φ : Phase → ℝ := fun z => fderiv ℝ g z (0, e) * F z with hΦdef
  have hang := vpLong_integrable_angleBr_rpow_neg hW.n_gt
  have hint : ∀ y, Integrable fun w => Φ (y, w) := fun y =>
    ((hW.G_slice_int y).const_mul (Λ * C)).mono'
      (hΦ.continuous.comp (Continuous.prodMk_right y)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hΦb (y, w))
  have hgI : Integrable (fun w : Pos => 2 * Λ * C * K₀ * angleBr w ^ (-n)) :=
    hang.const_mul _
  have hgb : ∀ x v, ‖fderiv ℝ Φ (x, v)‖ ≤ 2 * Λ * C * K₀ * angleBr v ^ (-n) := fun x v => by
    refine (hΦd (x, v)).trans ?_
    have := mul_le_mul_of_nonneg_left (hW.G_le (x, v)) (by positivity : 0 ≤ 2 * Λ * C)
    linarith
  have hG : Integrable (fun z => 2 * Λ * C * G z) := hW.G_int.const_mul _
  have hGx : ∀ x, Integrable fun v => 2 * Λ * C * G (x, v) := fun x =>
    (hW.G_slice_int x).const_mul _
  obtain ⟨h1, h2, h3, h4, h5⟩ := vpLong_velocityIntegral_C1 hΦ hint hgI hgb hG hGx hΦd
  have hIv : ∫ v : Pos, 2 * Λ * C * K₀ * angleBr v ^ (-n) =
      2 * Λ * C * (K₀ * ∫ v : Pos, angleBr v ^ (-n)) := by
    rw [integral_const_mul]; ring
  have hjb : ∀ y, |∫ w, Φ (y, w)| ≤ Λ * C * ∫ w, G (y, w) := fun y => by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hint y).abs ((hW.G_slice_int y).const_mul _) fun w => hΦb (y, w))
  have hjb' : ∀ y, |∫ w, Φ (y, w)| ≤ Λ * C * (K₀ * ∫ v : Pos, angleBr v ^ (-n)) := fun y =>
    (hjb y).trans (mul_le_mul_of_nonneg_left (hW.G_slice_le y) (by positivity))
  have hGy : Integrable (fun y : Pos => ∫ w, G (y, w)) := hW.G_int.integral_prod_left
  have hjint : Integrable (fun y => ∫ w, Φ (y, w)) :=
    (hGy.const_mul (Λ * C)).mono' h1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hjb y)
  refine ⟨h1, h2, hjb', hjint, ?_, fun y => (h3 y).trans (le_of_eq hIv), h4, ?_⟩
  · calc ∫ y, |∫ w, Φ (y, w)| ≤ ∫ y, Λ * C * ∫ w, G (y, w) :=
          integral_mono hjint.abs (hGy.const_mul _) hjb
      _ = Λ * C := by rw [integral_const_mul, hW.G_iterated, mul_one]
  · refine h5.trans (le_of_eq ?_)
    rw [integral_const_mul, hW.G_integral, mul_one]

end SourceWeight

namespace SourceWeight

variable {F G : Phase → ℝ} {C K₀ n α : ℝ}

/-- A continuous velocity function bounded by `M G(y, ·)` is integrable (B.7.1 helper). -/
theorem integrable_of_le_G (hW : SourceWeight F G C K₀ n α) (y : Pos) {φ : Pos → ℝ}
    (hφ : Continuous φ) {M : ℝ} (hb : ∀ w, |φ w| ≤ M * G (y, w)) : Integrable φ :=
  ((hW.G_slice_int y).const_mul M).mono' hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hb w)

/-- **Integration by parts for the gradient of the current** (rev3 L2196-2199; B.7.1 helper):
`∇j(y) h = ∫ ∂_{(0,e)} g ∂_{(h,0)} F dw - ∫ ∂_{(0,e)} F ∂_{(h,0)} g dw`, which involves only first
derivatives of `g` and `F`. -/
theorem fderiv_current_apply (hW : SourceWeight F G C K₀ n α) {g : Phase → ℝ} {Λ : ℝ}
    (hg : ContDiff ℝ 2 g) (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) (y h : Pos) :
    fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y h =
      (∫ w, fderiv ℝ g (y, w) (0, e) * fderiv ℝ F (y, w) (h, 0)) -
        ∫ w, fderiv ℝ F (y, w) (0, e) * fderiv ℝ g (y, w) (h, 0) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hC := hW.C_nonneg
  obtain ⟨hΦ, -, hΦd⟩ := hW.current_integrand hg hg1 hg2 he
  obtain ⟨-, h2, -⟩ := hW.current_C1 hg hg1 hg2 he
  have he' : ‖(((0 : Pos), e) : Phase)‖ ≤ 1 := by rw [norm_inr_phase]; exact he
  have hh' : ‖((h, (0 : Pos)) : Phase)‖ ≤ ‖h‖ := le_of_eq (norm_inl_phase h)
  have hDg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hD2g : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hDF : Continuous (fderiv ℝ F) := hW.contDiff.continuous_fderiv (by norm_num)
  have hsl : Continuous (fun w : Pos => ((y, w) : Phase)) := Continuous.prodMk_right y
  have hLint : Integrable (fun w => (fderiv ℝ (fun z => fderiv ℝ g z (0, e) * F z) (y, w)).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)) := by
    refine ((hW.G_slice_int y).const_mul (2 * Λ * C)).mono'
      (((hΦ.continuous_fderiv (by norm_num)).comp hsl).clm_comp
        continuous_const).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ ‖fderiv ℝ (fun z => fderiv ℝ g z (0, e) * F z) (y, w)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
            (norm_nonneg _)
      _ ≤ 2 * Λ * C * G (y, w) := by rw [mul_one]; exact hΦd (y, w)
  rw [h2 y, ContinuousLinearMap.integral_apply hLint]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    hW.fderiv_current_integrand_apply hg e]
  have hGb : ∀ w, |F (y, w)| ≤ C * G (y, w) := fun w => by
    rw [abs_of_nonneg (hW.nonneg _)]; exact hW.F_le _
  have hA : Integrable (fun w => fderiv ℝ g (y, w) (0, e) * fderiv ℝ F (y, w) (h, 0)) := by
    refine hW.integrable_of_le_G y (((hDg.comp hsl).clm_apply continuous_const).mul
      ((hDF.comp hsl).clm_apply continuous_const)) (M := Λ * 1 * (C * ‖h‖)) fun w => ?_
    rw [abs_mul]
    calc |fderiv ℝ g (y, w) (0, e)| * |fderiv ℝ F (y, w) (h, 0)|
        ≤ (Λ * 1) * ((C * G (y, w)) * ‖h‖) :=
          mul_le_mul (abs_clm_apply_le _ _ (hg1 _) he')
            (abs_clm_apply_le _ _ (hW.grad_le _) hh') (abs_nonneg _) (by positivity)
      _ = Λ * 1 * (C * ‖h‖) * G (y, w) := by ring
  have hD2b : ∀ (z k1 k2 : Phase), |fderiv ℝ (fderiv ℝ g) z k1 k2| ≤ Λ * ‖k1‖ * ‖k2‖ := by
    intro z k1 k2
    refine abs_clm_apply_le _ _ ?_ le_rfl
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hg2 z) (norm_nonneg _))
  have hsymm : ∀ w : Pos, fderiv ℝ (fderiv ℝ g) (y, w) (h, 0) (0, e) =
      fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (h, 0) := fun w =>
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  -- the velocity slices and their directional derivatives
  set p : Pos → ℝ := fun w => fderiv ℝ g (y, w) (h, 0) with hp
  set q : Pos → ℝ := fun w => F (y, w) with hq
  have hpd : ∀ w, HasFDerivAt p (((fderiv ℝ (fderiv ℝ g) (y, w)).flip (h, 0)).comp
      (ContinuousLinearMap.inr ℝ Pos Pos)) w := fun w => by
    have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (y, w)) (y, w) :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _).hasFDerivAt
    have h3 : HasFDerivAt (fun z => fderiv ℝ g z (h, 0))
        ((fderiv ℝ (fderiv ℝ g) (y, w)).flip (h, 0)) (y, w) := by
      have h2 := h1.clm_apply (hasFDerivAt_const ((h, (0 : Pos)) : Phase) (y, w))
      simpa using h2
    exact h3.comp w (hasFDerivAt_prodMk_right y w)
  have hqd : ∀ w, HasFDerivAt q ((fderiv ℝ F (y, w)).comp (ContinuousLinearMap.inr ℝ Pos Pos))
      w := fun w =>
    (hW.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp w (hasFDerivAt_prodMk_right y w)
  have hp' : ∀ w, fderiv ℝ p w e = fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (h, 0) := fun w => by
    rw [(hpd w).fderiv]; rfl
  have hq' : ∀ w, fderiv ℝ q w e = fderiv ℝ F (y, w) (0, e) := fun w => by
    rw [(hqd w).fderiv]; rfl
  have hB : Integrable (fun w => F (y, w) * fderiv ℝ (fderiv ℝ g) (y, w) (h, 0) (0, e)) := by
    refine hW.integrable_of_le_G y ((hW.contDiff.continuous.comp hsl).mul
      (((hD2g.comp hsl).clm_apply continuous_const).clm_apply continuous_const))
      (M := C * (Λ * ‖h‖ * 1)) fun w => ?_
    rw [abs_mul]
    calc |F (y, w)| * |fderiv ℝ (fderiv ℝ g) (y, w) (h, 0) (0, e)|
        ≤ (C * G (y, w)) * (Λ * ‖h‖ * 1) := by
          refine mul_le_mul (hGb w) ((hD2b _ _ _).trans ?_) (abs_nonneg _)
            (mul_nonneg hC (hW.G_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hh' hΛ) he' (norm_nonneg _) (by positivity)
      _ = C * (Λ * ‖h‖ * 1) * G (y, w) := by ring
  have hf'g : Integrable (fun w => fderiv ℝ q w e * p w) := by
    simp only [hq', hp]
    refine hW.integrable_of_le_G y (((hDF.comp hsl).clm_apply continuous_const).mul
      ((hDg.comp hsl).clm_apply continuous_const)) (M := C * 1 * (Λ * ‖h‖)) fun w => ?_
    rw [abs_mul]
    calc |fderiv ℝ F (y, w) (0, e)| * |fderiv ℝ g (y, w) (h, 0)|
        ≤ (C * G (y, w) * 1) * (Λ * ‖h‖) :=
          mul_le_mul (abs_clm_apply_le _ _ (hW.grad_le _) he')
            (abs_clm_apply_le _ _ (hg1 _) hh') (abs_nonneg _)
            (mul_nonneg (mul_nonneg hC (hW.G_nonneg _)) zero_le_one)
      _ = C * 1 * (Λ * ‖h‖) * G (y, w) := by ring
  have hfg' : Integrable (fun w => q w * fderiv ℝ p w e) := by
    simp only [hp', hq]
    refine hB.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [hsymm w]
  have hfg : Integrable (fun w => q w * p w) := by
    refine hW.integrable_of_le_G y ((hW.contDiff.continuous.comp hsl).mul
      ((hDg.comp hsl).clm_apply continuous_const)) (M := C * (Λ * ‖h‖)) fun w => ?_
    rw [abs_mul]
    calc |q w| * |p w| ≤ (C * G (y, w)) * (Λ * ‖h‖) :=
          mul_le_mul (hGb w) (abs_clm_apply_le _ _ (hg1 _) hh') (abs_nonneg _)
            (mul_nonneg hC (hW.G_nonneg _))
      _ = C * (Λ * ‖h‖) * G (y, w) := by ring
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun w _ => (hqd w).differentiableAt) (fun w _ => (hpd w).differentiableAt)
  simp only [hp', hq'] at hIBP
  rw [integral_add hA hB, sub_eq_add_neg]
  congr 1
  calc ∫ w, F (y, w) * fderiv ℝ (fderiv ℝ g) (y, w) (h, 0) (0, e)
      = ∫ w, q w * fderiv ℝ (fderiv ℝ g) (y, w) (0, e) (h, 0) :=
        integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [hq, hsymm w])
    _ = _ := hIBP

end SourceWeight

/-- `|p₁ q₁ - p₂ q₂| ≤ |p₁ - p₂| |q₁| + |p₂| |q₁ - q₂|` (B.7.1 helper). -/
theorem abs_mul_sub_mul_le' (p₁ q₁ p₂ q₂ : ℝ) :
    |p₁ * q₁ - p₂ * q₂| ≤ |p₁ - p₂| * |q₁| + |p₂| * |q₁ - q₂| := by
  have : p₁ * q₁ - p₂ * q₂ = (p₁ - p₂) * q₁ + p₂ * (q₁ - q₂) := by ring
  rw [this, ← abs_mul, ← abs_mul]
  exact abs_add_le _ _

namespace SourceWeight

variable {F G : Phase → ℝ} {C K₀ n α : ℝ}

/-- **`∇j` is `α`-Hölder** (rev3 L2196-2199; B.7.1 helper): from the integrated-by-parts form
`fderiv_current_apply`, the Lipschitz bound of `∇g` and the weighted Hölder bound of `∇F`,
`‖∇j(y) - ∇j(y')‖ ≤ Λ H_c ‖y - y'‖^α` with `H_c = 2C(K₀+1)I + 4CK₀I`, `I = ∫ ⟨v⟩^{-n}`. -/
theorem fderiv_current_holder (hW : SourceWeight F G C K₀ n α) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {g : Phase → ℝ} {Λ : ℝ} (hg : ContDiff ℝ 2 g) (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ)
    (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) {e : Pos} (he : ‖e‖ ≤ 1) (y y' : Pos) :
    ‖fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y -
        fderiv ℝ (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w)) y'‖ ≤
      (Λ * (2 * C * (K₀ + 1) * (∫ v : Pos, angleBr v ^ (-n)) +
        4 * C * K₀ * (∫ v : Pos, angleBr v ^ (-n)))) * ‖y - y'‖ ^ α := by
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := integral_angleBr_nonneg n
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  have hC := hW.C_nonneg
  have hK₀ := hW.K₀_nonneg
  obtain ⟨-, -, -, -, -, hjD, -, -⟩ := hW.current_C1 hg hg1 hg2 he
  set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w) with hj
  set r := ‖y - y'‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hrα0 : 0 ≤ r ^ α := Real.rpow_nonneg hr0 _
  have hH0 : 0 ≤ 4 * C * K₀ * Iv := by positivity
  by_cases h1 : r ≤ 1
  · have hrα : r ≤ r ^ α := Real.self_le_rpow_of_le_one hr0 h1 hα.2.le
    have he' : ‖(((0 : Pos), e) : Phase)‖ ≤ 1 := by rw [norm_inr_phase]; exact he
    have hDg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    have hDF : Continuous (fderiv ℝ F) := hW.contDiff.continuous_fderiv (by norm_num)
    have hang := vpLong_integrable_angleBr_rpow_neg hW.n_gt
    have key : ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ Λ * (2 * C * (K₀ + 1) * Iv) * r ^ α := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      have hh' : ‖((h, (0 : Pos)) : Phase)‖ ≤ ‖h‖ := le_of_eq (norm_inl_phase h)
      rw [show (fderiv ℝ j y - fderiv ℝ j y') h = fderiv ℝ j y h - fderiv ℝ j y' h from rfl,
        hW.fderiv_current_apply hg hg1 hg2 he y h, hW.fderiv_current_apply hg hg1 hg2 he y' h]
      set A : Pos → Pos → ℝ := fun y w => fderiv ℝ g (y, w) (0, e) * fderiv ℝ F (y, w) (h, 0)
        with hA
      set B : Pos → Pos → ℝ := fun y w => fderiv ℝ F (y, w) (0, e) * fderiv ℝ g (y, w) (h, 0)
        with hB
      have hAi : ∀ y, Integrable (A y) := fun y => by
        refine hW.integrable_of_le_G y ((((hDg.comp (Continuous.prodMk_right y)).clm_apply
          continuous_const)).mul ((hDF.comp (Continuous.prodMk_right y)).clm_apply
          continuous_const)) (M := Λ * 1 * (C * ‖h‖)) fun w => ?_
        rw [hA, abs_mul]
        calc |fderiv ℝ g (y, w) (0, e)| * |fderiv ℝ F (y, w) (h, 0)|
            ≤ (Λ * 1) * ((C * G (y, w)) * ‖h‖) :=
              mul_le_mul (abs_clm_apply_le _ _ (hg1 _) he')
                (abs_clm_apply_le _ _ (hW.grad_le _) hh') (abs_nonneg _) (by positivity)
          _ = Λ * 1 * (C * ‖h‖) * G (y, w) := by ring
      have hBi : ∀ y, Integrable (B y) := fun y => by
        refine hW.integrable_of_le_G y ((((hDF.comp (Continuous.prodMk_right y)).clm_apply
          continuous_const)).mul ((hDg.comp (Continuous.prodMk_right y)).clm_apply
          continuous_const)) (M := C * 1 * (Λ * ‖h‖)) fun w => ?_
        rw [hB, abs_mul]
        calc |fderiv ℝ F (y, w) (0, e)| * |fderiv ℝ g (y, w) (h, 0)|
            ≤ (C * G (y, w) * 1) * (Λ * ‖h‖) :=
              mul_le_mul (abs_clm_apply_le _ _ (hW.grad_le _) he')
                (abs_clm_apply_le _ _ (hg1 _) hh') (abs_nonneg _)
                (mul_nonneg (mul_nonneg hC (hW.G_nonneg _)) zero_le_one)
          _ = C * 1 * (Λ * ‖h‖) * G (y, w) := by ring
      set bd : Pos → ℝ := fun w => Λ * C * ‖h‖ * r ^ α *
        (G (y, w) + G (y', w) + 2 * angleBr w ^ (-n)) with hbd
      have hbdi : Integrable bd :=
        (((hW.G_slice_int y).add (hW.G_slice_int y')).add (hang.const_mul 2)).const_mul _
      have hpt : ∀ w, |A y w - B y w - (A y' w - B y' w)| ≤ bd w := by
        intro w
        have hn0 : 0 ≤ angleBr w ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
        have hGy := hW.G_nonneg (y, w)
        have hGy' := hW.G_nonneg (y', w)
        have hdDg : ‖fderiv ℝ g (y, w) - fderiv ℝ g (y', w)‖ ≤ Λ * r :=
          norm_fderiv_sub_le_of_C2 hg hg2 y y' w
        have hdDF : ‖fderiv ℝ F (y, w) - fderiv ℝ F (y', w)‖ ≤ C * r ^ α * angleBr w ^ (-n) :=
          hW.holder y y' w h1
        have ha' : |fderiv ℝ g (y', w) (0, e)| ≤ Λ * 1 := abs_clm_apply_le _ _ (hg1 _) he'
        have hda : |fderiv ℝ g (y, w) (0, e) - fderiv ℝ g (y', w) (0, e)| ≤ (Λ * r) * 1 :=
          abs_clm_apply_le (fderiv ℝ g (y, w) - fderiv ℝ g (y', w)) _ hdDg he'
        have hc : |fderiv ℝ F (y, w) (h, 0)| ≤ (C * G (y, w)) * ‖h‖ :=
          abs_clm_apply_le _ _ (hW.grad_le _) hh'
        have hdc : |fderiv ℝ F (y, w) (h, 0) - fderiv ℝ F (y', w) (h, 0)| ≤
            (C * r ^ α * angleBr w ^ (-n)) * ‖h‖ :=
          abs_clm_apply_le (fderiv ℝ F (y, w) - fderiv ℝ F (y', w)) _ hdDF hh'
        have hbH : |fderiv ℝ g (y, w) (h, 0)| ≤ Λ * ‖h‖ := abs_clm_apply_le _ _ (hg1 _) hh'
        have hdbH : |fderiv ℝ g (y, w) (h, 0) - fderiv ℝ g (y', w) (h, 0)| ≤ (Λ * r) * ‖h‖ :=
          abs_clm_apply_le (fderiv ℝ g (y, w) - fderiv ℝ g (y', w)) _ hdDg hh'
        have hd' : |fderiv ℝ F (y', w) (0, e)| ≤ (C * G (y', w)) * 1 :=
          abs_clm_apply_le _ _ (hW.grad_le _) he'
        have hdd : |fderiv ℝ F (y, w) (0, e) - fderiv ℝ F (y', w) (0, e)| ≤
            (C * r ^ α * angleBr w ^ (-n)) * 1 :=
          abs_clm_apply_le (fderiv ℝ F (y, w) - fderiv ℝ F (y', w)) _ hdDF he'
        have hAd : |A y w - A y' w| ≤ Λ * C * ‖h‖ * r ^ α * (G (y, w) + angleBr w ^ (-n)) := by
          refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
          calc |fderiv ℝ g (y, w) (0, e) - fderiv ℝ g (y', w) (0, e)| *
                |fderiv ℝ F (y, w) (h, 0)| +
              |fderiv ℝ g (y', w) (0, e)| *
                |fderiv ℝ F (y, w) (h, 0) - fderiv ℝ F (y', w) (h, 0)|
              ≤ ((Λ * r) * 1) * ((C * G (y, w)) * ‖h‖) +
                  (Λ * 1) * ((C * r ^ α * angleBr w ^ (-n)) * ‖h‖) :=
                add_le_add (mul_le_mul hda hc (abs_nonneg _) (by positivity))
                  (mul_le_mul ha' hdc (abs_nonneg _) (by positivity))
            _ ≤ ((Λ * r ^ α) * 1) * ((C * G (y, w)) * ‖h‖) +
                  (Λ * 1) * ((C * r ^ α * angleBr w ^ (-n)) * ‖h‖) := by
                gcongr
            _ = _ := by ring
        have hBd : |B y w - B y' w| ≤ Λ * C * ‖h‖ * r ^ α * (angleBr w ^ (-n) + G (y', w)) := by
          refine (abs_mul_sub_mul_le' _ _ _ _).trans ?_
          calc |fderiv ℝ F (y, w) (0, e) - fderiv ℝ F (y', w) (0, e)| *
                |fderiv ℝ g (y, w) (h, 0)| +
              |fderiv ℝ F (y', w) (0, e)| *
                |fderiv ℝ g (y, w) (h, 0) - fderiv ℝ g (y', w) (h, 0)|
              ≤ ((C * r ^ α * angleBr w ^ (-n)) * 1) * (Λ * ‖h‖) +
                  ((C * G (y', w)) * 1) * ((Λ * r) * ‖h‖) :=
                add_le_add (mul_le_mul hdd hbH (abs_nonneg _) (by positivity))
                  (mul_le_mul hd' hdbH (abs_nonneg _) (by positivity))
            _ ≤ ((C * r ^ α * angleBr w ^ (-n)) * 1) * (Λ * ‖h‖) +
                  ((C * G (y', w)) * 1) * ((Λ * r ^ α) * ‖h‖) := by
                gcongr
            _ = _ := by ring
        have e1 : A y w - B y w - (A y' w - B y' w) = (A y w - A y' w) - (B y w - B y' w) := by
          ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        calc |A y w - A y' w| + |B y w - B y' w|
            ≤ Λ * C * ‖h‖ * r ^ α * (G (y, w) + angleBr w ^ (-n)) +
                Λ * C * ‖h‖ * r ^ α * (angleBr w ^ (-n) + G (y', w)) := add_le_add hAd hBd
          _ = bd w := by rw [hbd]; ring
      have hd1 : Integrable (fun a => A y a - B y a) := (hAi y).sub (hBi y)
      have hd2 : Integrable (fun a => A y' a - B y' a) := (hAi y').sub (hBi y')
      have hd3 : Integrable (fun a => A y a - B y a - (A y' a - B y' a)) := hd1.sub hd2
      rw [← integral_sub (hAi y) (hBi y), ← integral_sub (hAi y') (hBi y'),
        ← integral_sub hd1 hd2, Real.norm_eq_abs]
      refine (abs_integral_le_integral_abs).trans ((integral_mono hd3.abs hbdi hpt).trans ?_)
      have hbdI : ∫ w, bd w = Λ * C * ‖h‖ * r ^ α *
          ((∫ w, G (y, w)) + (∫ w, G (y', w)) + 2 * Iv) := by
        have i1 : Integrable (fun w => G (y, w) + G (y', w)) :=
          (hW.G_slice_int y).add (hW.G_slice_int y')
        have i2 : Integrable (fun w : Pos => 2 * angleBr w ^ (-n)) := hang.const_mul 2
        rw [hbd, integral_const_mul, integral_add i1 i2,
          integral_add (hW.G_slice_int y) (hW.G_slice_int y'), integral_const_mul]
      rw [hbdI]
      have hs := add_le_add (hW.G_slice_le y) (hW.G_slice_le y')
      calc Λ * C * ‖h‖ * r ^ α * ((∫ w, G (y, w)) + (∫ w, G (y', w)) + 2 * Iv)
          ≤ Λ * C * ‖h‖ * r ^ α * (K₀ * Iv + K₀ * Iv + 2 * Iv) := by gcongr
        _ = Λ * (2 * C * (K₀ + 1) * Iv) * r ^ α * ‖h‖ := by ring
    calc ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ Λ * (2 * C * (K₀ + 1) * Iv) * r ^ α := key
      _ ≤ (Λ * (2 * C * (K₀ + 1) * Iv + 4 * C * K₀ * Iv)) * r ^ α := by
          gcongr; linarith
  · have h2 : 1 ≤ r ^ α := Real.one_le_rpow (le_of_lt (not_le.1 h1)) hα.1.le
    calc ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ ‖fderiv ℝ j y‖ + ‖fderiv ℝ j y'‖ := norm_sub_le _ _
      _ ≤ 2 * Λ * C * (K₀ * Iv) + 2 * Λ * C * (K₀ * Iv) := add_le_add (hjD y) (hjD y')
      _ ≤ (Λ * (2 * C * (K₀ + 1) * Iv + 4 * C * K₀ * Iv)) * 1 := by
          have : 0 ≤ Λ * (2 * C * (K₀ + 1) * Iv) := by positivity
          nlinarith
      _ ≤ (Λ * (2 * C * (K₀ + 1) * Iv + 4 * C * K₀ * Iv)) * r ^ α :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

end SourceWeight

namespace SourceWeight

variable {F G : Phase → ℝ} {C K₀ n α : ℝ}

/-- `F` is integrable (B.7.1 helper). -/
theorem F_int (hW : SourceWeight F G C K₀ n α) : Integrable F :=
  (hW.G_int.const_mul C).mono' hW.contDiff.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW.nonneg z)]; exact hW.F_le z)

/-- `F ≤ C K₀ ⟨v⟩^{-n}` (B.7.1 helper). -/
theorem F_le_decay (hW : SourceWeight F G C K₀ n α) (z : Phase) :
    F z ≤ C * K₀ * angleBr z.2 ^ (-n) := by
  have := mul_le_mul_of_nonneg_left (hW.G_le z) hW.C_nonneg
  linarith [hW.F_le z]

/-- **Fubini form of the source** (port of `adjointSourceAux_eq`; B.7.1 helper): with `e_k` the
standard basis, `∫ ⟪K(z'.1 - x), ∇_v g(z')⟫ F(z') dz' = -∑_k ⟪e_k, (K ∗ j_k)(x)⟫`. -/
theorem source_eq (hW : SourceWeight F G C K₀ n α) (ω : ℝ) {g : Phase → ℝ} (hg : ContDiff ℝ 2 g)
    {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ) (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ)
    (x : Pos) :
    ∫ z', inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ g z')) * F z' =
      -∑ k, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k) (kernelConv ω
        (fun y => ∫ w, fderiv ℝ g (y, w) (0, EuclideanSpace.basisFun (Fin 3) ℝ k) * F (y, w))
        x) := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hbdef
  have hbn : ∀ k, ‖b k‖ ≤ 1 := fun k => (b.norm_eq_one k).le
  have hDgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hKm : Measurable (fun z' : Phase => coulombKernel ω (z'.1 - x)) :=
    (measurable_coulombKernel ω).comp (measurable_fst.sub_const x)
  have e1 : ∀ z' : Phase, inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ g z')) * F z' =
      ∑ k, inner ℝ (b k) (coulombKernel ω (z'.1 - x)) * (fderiv ℝ g z' (0, b k) * F z') :=
    fun z' => by
      rw [inner_velGrad_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k, Integrable (fun z' : Phase =>
      inner ℝ (b k) (coulombKernel ω (z'.1 - x)) * (fderiv ℝ g z' (0, b k) * F z')) := by
    intro k
    refine Integrable.mono' ((integrable_norm_coulombKernel_mul_of_decay (ω := ω) hW.n_gt
      hW.nonneg hW.F_int hW.F_le_decay x).const_mul Λ)
      ((measurable_const.inner hKm).aestronglyMeasurable.mul
        ((hDgc.clm_apply continuous_const).mul hW.contDiff.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z' => ?_)
    have h1 : |inner ℝ (b k) (coulombKernel ω (z'.1 - x))| ≤ ‖coulombKernel ω (z'.1 - x)‖ :=
      (abs_real_inner_le_norm _ _).trans
        (by nlinarith [hbn k, norm_nonneg (coulombKernel ω (z'.1 - x))])
    have h2 : |fderiv ℝ g z' (0, b k) * F z'| ≤ Λ * F z' := by
      rw [abs_mul, abs_of_nonneg (hW.nonneg z')]
      refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg z')
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have : ‖((0 : Pos), b k)‖ ≤ 1 := by simp [Prod.norm_def]
      nlinarith [hg1 z', norm_nonneg (fderiv ℝ g z'), norm_nonneg ((0 : Pos), b k)]
    rw [Real.norm_eq_abs]
    exact (abs_mul_le_of_abs_le h1 h2).trans (le_of_eq (by ring))
  simp_rw [e1]
  rw [integral_finsetSum _ fun k _ => hterm k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨-, -, hjb, hjint, -⟩ := hW.current_C1 hg hg1 hg2 (hbn k)
  set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ g (y, w) (0, b k) * F (y, w) with hj
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod _ (hterm k)]
  have e2 : ∀ y, ∫ w, inner ℝ (b k) (coulombKernel ω ((y, w).1 - x)) *
      (fderiv ℝ g (y, w) (0, b k) * F (y, w)) = -inner ℝ (b k) (j y • coulombKernel ω (x - y)) :=
    fun y => by
      simp only
      rw [integral_const_mul]
      have hK : coulombKernel ω (y - x) = -coulombKernel ω (x - y) := by
        rw [← neg_sub x y]; simp only [coulombKernel, norm_neg, smul_neg]
      rw [hK, inner_neg_right, inner_smul_right]
      ring
  simp_rw [e2]
  rw [integral_neg, integral_inner (integrable_kernelConv_integrand ω hjint hjb x)]
  rfl

end SourceWeight

/-- **Poisson estimates for one current, rev3 data** (port of `kernelConv_current_C2b`; B.7.1
helper): `K ∗ j_e ∈ C²` with `‖∇^m (K ∗ j_e)‖ ≤ K_b Λ` (`m ≤ 2`), `K_b` depending only on
`ω, C, K₀, n, α`. -/
theorem kernelConv_current_C2b_long (ω C K₀ n α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ F G : Phase → ℝ, SourceWeight F G C K₀ n α →
      ∀ (g : Phase → ℝ) (Λ : ℝ), ContDiff ℝ 2 g → (∀ z, ‖fderiv ℝ g z‖ ≤ Λ) →
      (∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ) → ∀ e : Pos, ‖e‖ ≤ 1 →
      ContDiff ℝ 2 (kernelConv ω (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w))) ∧
      ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m
        (kernelConv ω (fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w))) x‖ ≤ Kb * Λ := by
  obtain ⟨CH, hCH⟩ := norm_iteratedFDeriv_two_kernelConv_le hα.1 hα.2
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := SourceWeight.integral_angleBr_nonneg n
  set R0 := C * (K₀ * Iv) with hR0
  set R1 := 2 * C * (K₀ * Iv) with hR1
  set H := 2 * C * (K₀ + 1) * Iv + 4 * C * K₀ * Iv with hH
  set k0 := |ω| * (4 * Real.pi * R0 + C) with hk0
  set k1 := |ω| * (4 * Real.pi * R1 + 2 * C) with hk1
  set k2 := |CH| * |ω| * (R1 + H + 2 * C) with hk2
  refine ⟨|k0| + |k1| + |k2|, by positivity, fun F G hW g Λ hg hg1 hg2 e he => ?_⟩
  have hC0 : 0 ≤ C := hW.C_nonneg
  have hK₀ : 0 ≤ K₀ := hW.K₀_nonneg
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  obtain ⟨hj1, -, hjb, hjint, hjL1, hjD, hjDint, hjDL1⟩ := hW.current_C1 hg hg1 hg2 he
  set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ g (y, w) (0, e) * F (y, w) with hj
  have hjb' : ∀ y, |j y| ≤ Λ * R0 := fun y => (hjb y).trans (le_of_eq (by rw [hR0]; ring))
  have hjD' : ∀ y, ‖fderiv ℝ j y‖ ≤ Λ * R1 := fun y =>
    (hjD y).trans (le_of_eq (by rw [hR1]; ring))
  have hHold : ∀ y y', ‖fderiv ℝ j y - fderiv ℝ j y'‖ ≤ (Λ * H) * ‖y - y'‖ ^ α := fun y y' =>
    hW.fderiv_current_holder hα hg hg1 hg2 he y y'
  obtain ⟨hG2, hG2b⟩ := hCH ω j (Λ * R0) (Λ * R1) (Λ * H) hj1 hjint hjDint hjb' hjD' hHold
  refine ⟨hG2, fun m hm x => ?_⟩
  have hk0' : k0 * Λ ≤ (|k0| + |k1| + |k2|) * Λ :=
    mul_le_mul_of_nonneg_right
      ((le_abs_self k0).trans (by linarith [abs_nonneg k1, abs_nonneg k2])) hΛ
  have hk1' : k1 * Λ ≤ (|k0| + |k1| + |k2|) * Λ :=
    mul_le_mul_of_nonneg_right
      ((le_abs_self k1).trans (by linarith [abs_nonneg k0, abs_nonneg k2])) hΛ
  have hk2' : k2 * Λ ≤ (|k0| + |k1| + |k2|) * Λ :=
    mul_le_mul_of_nonneg_right
      ((le_abs_self k2).trans (by linarith [abs_nonneg k0, abs_nonneg k1])) hΛ
  interval_cases m
  · rw [norm_iteratedFDeriv_zero]
    refine (norm_kernelConv_le_one ω hjint hjb' x).trans (le_trans ?_ hk0')
    rw [hk0]
    have : 4 * Real.pi * (Λ * R0) + ∫ y, |j y| ≤ (4 * Real.pi * R0 + C) * Λ := by nlinarith
    calc |ω| * (4 * Real.pi * (Λ * R0) + ∫ y, |j y|) ≤ |ω| * ((4 * Real.pi * R0 + C) * Λ) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg ω)
      _ = |ω| * (4 * Real.pi * R0 + C) * Λ := by ring
  · rw [norm_iteratedFDeriv_one]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_).trans hk1'
    rw [fderiv_kernelConv_apply ω hj1 hjint hjDint hjb' hjD' x v]
    have hbv : ∀ y, |fderiv ℝ j y v| ≤ Λ * R1 * ‖v‖ := fun y => by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hjD' y) (norm_nonneg _))
    have hint_v := integrable_fderiv_apply hjDint v
    have hL1v : ∫ y, |fderiv ℝ j y v| ≤ ‖v‖ * (2 * Λ * C) := by
      refine (integral_mono hint_v.abs (hjDint.norm.mul_const ‖v‖) fun y => ?_).trans ?_
      · rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      · rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left hjDL1 (norm_nonneg _)
    refine (norm_kernelConv_le_one ω hint_v hbv x).trans ?_
    rw [hk1]
    have hv0 := norm_nonneg v
    have : 4 * Real.pi * (Λ * R1 * ‖v‖) + ∫ y, |fderiv ℝ j y v| ≤
        (4 * Real.pi * R1 + 2 * C) * Λ * ‖v‖ := by nlinarith
    calc |ω| * (4 * Real.pi * (Λ * R1 * ‖v‖) + ∫ y, |fderiv ℝ j y v|)
        ≤ |ω| * ((4 * Real.pi * R1 + 2 * C) * Λ * ‖v‖) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg ω)
      _ = |ω| * (4 * Real.pi * R1 + 2 * C) * Λ * ‖v‖ := by ring
  · refine (hG2b x).trans (le_trans ?_ hk2')
    rw [hk2]
    have hX : 0 ≤ Λ * R1 + Λ * H + ∫ z, ‖fderiv ℝ j z‖ := by
      have : 0 ≤ ∫ z, ‖fderiv ℝ j z‖ := integral_nonneg fun _ => norm_nonneg _
      have hR10 : 0 ≤ R1 := by rw [hR1]; positivity
      have hH0 : 0 ≤ H := by rw [hH]; positivity
      positivity
    calc CH * |ω| * (Λ * R1 + Λ * H + ∫ z, ‖fderiv ℝ j z‖)
        ≤ |CH| * |ω| * (Λ * R1 + Λ * H + ∫ z, ‖fderiv ℝ j z‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self CH) (abs_nonneg ω)) hX
      _ ≤ |CH| * |ω| * ((R1 + H + 2 * C) * Λ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = |CH| * |ω| * (R1 + H + 2 * C) * Λ := by ring

/-- **Poisson estimates for the adjoint source, rev3 data** (rev3 L2194-2200, R3.7.1; port of
`adjointSourceAux_C2b`; B.7.1): for `α ∈ (0,1)` there is `C_A`, depending only on
`ω, C, K₀, n, α`, such that for every `SourceWeight F G C K₀ n α` and `g ∈ C²_b(Λ)` the source
`A(x) = ∫ ⟪K(z'.1 - x), ∇_v g(z')⟫ F(z') dz'` is in `C²_b(C_A Λ)`. -/
theorem sourceWeight_C2b (ω C K₀ n α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ F G : Phase → ℝ, SourceWeight F G C K₀ n α →
      ∀ (g : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ g →
        IsC2Bounded (CA * Λ) (fun x => ∫ z', inner ℝ (coulombKernel ω (z'.1 - x))
          (velGrad (fderiv ℝ g z')) * F z') := by
  obtain ⟨Kb, hKb, hK⟩ := kernelConv_current_C2b_long ω C K₀ n α hα
  refine ⟨3 * Kb, by positivity, fun F G hW g Λ hgb => ?_⟩
  have hg := hgb.1
  have hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ := fun z => by
    simpa [norm_iteratedFDeriv_one] using hgb.2 1 (by norm_num) z
  have hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ := fun z => by
    have := hgb.2 2 le_rfl z
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hg1 0)
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hbdef
  set Gk : Fin 3 → Pos → Pos := fun k =>
    kernelConv ω (fun y => ∫ w, fderiv ℝ g (y, w) (0, b k) * F (y, w)) with hGdef
  have hG : ∀ k, ContDiff ℝ 2 (Gk k) ∧ ∀ m ≤ 2, ∀ x, ‖iteratedFDeriv ℝ m (Gk k) x‖ ≤ Kb * Λ :=
    fun k => hK F G hW g Λ hg hg1 hg2 (b k) (b.norm_eq_one k).le
  have hA : (fun x => ∫ z', inner ℝ (coulombKernel ω (z'.1 - x))
      (velGrad (fderiv ℝ g z')) * F z') = -(fun x => ∑ k, (innerSL ℝ (b k)) (Gk k x)) := by
    funext x
    rw [hW.source_eq ω hg hg1 hg2 x]
    simp only [hGdef, Pi.neg_apply, innerSL_apply_apply]
    rfl
  have hcomp : ∀ k, ContDiff ℝ 2 (fun x => (innerSL ℝ (b k)) (Gk k x)) := fun k =>
    (innerSL ℝ (b k)).contDiff.comp (hG k).1
  rw [hA]
  refine ⟨(ContDiff.sum fun k _ => hcomp k).neg, fun m hm x => ?_⟩
  rw [iteratedFDeriv_neg_apply, norm_neg,
    iteratedFDeriv_sum (fun k _ => (hcomp k).of_le (by exact_mod_cast hm)), Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖iteratedFDeriv ℝ m (fun x => (innerSL ℝ (b k)) (Gk k x)) x‖
      ≤ ∑ _k : Fin 3, Kb * Λ := Finset.sum_le_sum fun k _ => by
        refine ((innerSL ℝ (b k)).norm_iteratedFDeriv_comp_left (hG k).1.contDiffAt
          (by exact_mod_cast hm)).trans ?_
        rw [innerSL_apply_norm, b.norm_eq_one, one_mul]
        exact (hG k).2 m hm x
    _ = 3 * Kb * Λ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end CoulombCutoff
