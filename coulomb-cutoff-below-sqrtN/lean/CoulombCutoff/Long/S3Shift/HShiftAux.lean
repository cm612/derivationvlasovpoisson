module

public import CoulombCutoff.Long.S3Shift.InverseAux
public import CoulombCutoff.Long.S2Law.LogDerivativeCanon
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Auxiliary lemmas for `∫ h(z, y) dμ_t(z) = 0` (rev3 §3.3, L1035-1036)

Pieces of the proof of `hShift_integral_zero` (B.3.8): "`∫ h(z, y) dμ(z) = 0` by integration by
parts", with `h(z, y) = ψ_t(z)·d(z, y) + div_v d(z, y)` and `ψ_t g_t = ∇_v g_t`:

* `integral_mul_inner_gradLog_add_trace_eq_zero`: integration by parts in `v ∈ ℝ³` for a positive
  `C¹` integrable density `G` with bounded `∇ log G` against a bounded Lipschitz field `F`:
  `∫ G (∇ log G · F + div F) = 0` (`div F` is the trace of `fderiv`, which exists a.e. by
  Rademacher);
* `dPair_slice_lipschitz`: for fixed `x, y` the velocity slice `v ↦ d((x, v), y)` is Lipschitz and
  bounded (`K_ε` is only Lipschitz, so `d` need not be differentiable everywhere).

Differs from the paper: the integration by parts is for a Lipschitz (not `C¹`) field, the
divergence being the a.e. derivative; this is why Rademacher's theorem enters.

Main declarations: `integral_mul_inner_gradLog_add_trace_eq_zero`, `dPair_slice_lipschitz`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **One direction of the integration by parts** (rev3 L1035-1036): for a bounded Lipschitz
`f : ℝ³ → ℝ`, a positive `C¹` integrable `G` with `|DG(v) e| ≤ B_e G(v)` and a direction `e`,
`∫ (f ∂_e G + G ∂_e f) = 0`, with `∂_e f` the line derivative (it exists a.e.). Proof: cutoff
`ζ_n(v) = ζ(v/(n+1))` (`ContDiffBump`), `LipschitzWith.integral_lineDeriv_mul_eq` against the
compactly supported `C¹` function `G ζ_n`, and dominated convergence as `n → ∞`. -/
theorem integral_lipschitz_mul_fderiv_add_eq_zero {G : Pos → ℝ} (hG : ∀ v, 0 < G v)
    (hGd : ContDiff ℝ 1 G) (hGi : Integrable G) (e : Pos) {Be : ℝ}
    (hGe : ∀ v, |fderiv ℝ G v e| ≤ Be * G v)
    {f : Pos → ℝ} {Kf : NNReal} (hf : LipschitzWith Kf f) {Mf : ℝ} (hfb : ∀ v, |f v| ≤ Mf) :
    ∫ v, (f v * fderiv ℝ G v e + G v * lineDeriv ℝ f v e) = 0 := by
  have hGdiff : Differentiable ℝ G := hGd.differentiable (by norm_num)
  have hGc : Continuous G := hGd.continuous
  have hGdc : Continuous fun v => fderiv ℝ G v e :=
    (hGd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let ζ : ContDiffBump (0 : Pos) := ⟨1, 2, by norm_num, by norm_num⟩
  have hζd : ContDiff ℝ 1 (ζ : Pos → ℝ) := ζ.contDiff
  obtain ⟨Dζ, hDζ⟩ := (hζd.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (ζ.hasCompactSupport.fderiv ℝ)
  have hDζ0 : 0 ≤ Dζ := (norm_nonneg _).trans (hDζ 0)
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  set ζn : ℕ → Pos → ℝ := fun n x => ζ (c n • x) with hζn
  have hζnd : ∀ n, ContDiff ℝ 1 (ζn n) := fun n => hζd.comp (contDiff_const_smul _)
  have hζncs : ∀ n, HasCompactSupport (ζn n) := fun n =>
    ζ.hasCompactSupport.comp_smul (hc0 n).ne'
  have hζn01 : ∀ n x, 0 ≤ ζn n x ∧ ζn n x ≤ 1 := fun n x => ⟨ζ.nonneg, ζ.le_one⟩
  -- derivative of the cutoff
  have hζnD : ∀ n x, HasFDerivAt (ζn n) ((fderiv ℝ ζ (c n • x)).comp (c n • ContinuousLinearMap.id ℝ Pos)) x := by
    intro n x
    have h1 : HasFDerivAt (fun x : Pos => c n • x) (c n • ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).const_smul (c n)
    exact ((hζd.differentiable (by norm_num)) _).hasFDerivAt.comp x h1
  have hζnDb : ∀ n x, |fderiv ℝ (ζn n) x e| ≤ c n * Dζ * ‖e‖ := by
    intro n x
    rw [(hζnD n x).fderiv]
    have he : ((fderiv ℝ ζ (c n • x)).comp (c n • ContinuousLinearMap.id ℝ Pos)) e =
        c n * fderiv ℝ ζ (c n • x) e := by
      simp
    rw [he, abs_mul, abs_of_pos (hc0 n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc0 n).le
    exact (le_of_eq (Real.norm_eq_abs _).symm).trans
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDζ _) (norm_nonneg _)))
  have hζnc : ∀ n, Continuous fun x => fderiv ℝ (ζn n) x e := fun n =>
    ((hζnd n).continuous_fderiv (by norm_num)).clm_apply continuous_const
  -- the compactly supported test functions `G ζ_n`
  set gn : ℕ → Pos → ℝ := fun n x => G x * ζn n x with hgn
  have hgnd : ∀ n, ContDiff ℝ 1 (gn n) := fun n => hGd.mul (hζnd n)
  have hgncs : ∀ n, HasCompactSupport (gn n) := fun n => (hζncs n).mul_left
  have hgnL : ∀ n, ∃ D, LipschitzWith D (gn n) := fun n =>
    (hgnd n).lipschitzWith_of_hasCompactSupport (hgncs n) (by norm_num) |>.imp fun _ h => h
  have hlin : ∀ n x, lineDeriv ℝ (gn n) x (-e) =
      -(fderiv ℝ G x e * ζn n x + G x * fderiv ℝ (ζn n) x e) := by
    intro n x
    have hd1 : DifferentiableAt ℝ G x := hGdiff x
    have hd2 : DifferentiableAt ℝ (ζn n) x := ((hζnd n).differentiable (by norm_num)) x
    rw [((hgnd n).differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    have : gn n = G * ζn n := rfl
    rw [this, fderiv_mul hd1 hd2]
    simp
    ring
  have hibp : ∀ n, ∫ x, lineDeriv ℝ f x e * gn n x =
      ∫ x, -(fderiv ℝ G x e * ζn n x + G x * fderiv ℝ (ζn n) x e) * f x := by
    intro n
    obtain ⟨D, hD⟩ := hgnL n
    rw [LipschitzWith.integral_lineDeriv_mul_eq hf hD (hgncs n) e]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hlin n x])
  -- measurability and bounds
  have hfc : Continuous f := hf.continuous
  have hldm : AEStronglyMeasurable (fun x => lineDeriv ℝ f x e) volume :=
    aestronglyMeasurable_lineDeriv hfc volume
  have hldb : ∀ x, |lineDeriv ℝ f x e| ≤ Kf * ‖e‖ := fun x => by
    rw [← Real.norm_eq_abs]; exact norm_lineDeriv_le_of_lipschitz ℝ hf
  have hζlim : ∀ x, Filter.Tendsto (fun n => ζn n x) Filter.atTop (nhds 1) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖x‖
    refine Filter.eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
    symm
    refine ζ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 n)]
    rw [hc, inv_mul_le_iff₀ (by positivity), mul_one]
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hclim : Filter.Tendsto c Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by simp [hc]
  have hDlim : ∀ x, Filter.Tendsto (fun n => fderiv ℝ (ζn n) x e) Filter.atTop (nhds 0) := by
    intro x
    have h0 : Filter.Tendsto (fun n => c n * Dζ * ‖e‖) Filter.atTop (nhds 0) := by
      simpa using (hclim.mul_const Dζ).mul_const ‖e‖
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hζnDb n x) h0
  -- limit of the left side
  have hL : Filter.Tendsto (fun n => ∫ x, lineDeriv ℝ f x e * gn n x) Filter.atTop
      (nhds (∫ x, lineDeriv ℝ f x e * G x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Kf * ‖e‖ * G x)
      (fun n => hldm.mul ((hGc.mul (hζnd n).continuous).aestronglyMeasurable))
      (hGi.const_mul _) (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, hgn]
      simp only []
      rw [abs_mul, abs_of_pos (hG x), abs_of_nonneg (hζn01 n x).1]
      have := hζn01 n x
      calc |lineDeriv ℝ f x e| * (G x * ζn n x) ≤ (Kf * ‖e‖) * (G x * 1) :=
            mul_le_mul (hldb x) (mul_le_mul_of_nonneg_left this.2 (hG x).le)
              (mul_nonneg (hG x).le this.1) (by positivity)
        _ = _ := by ring
    · have := ((hζlim x).const_mul (G x)).const_mul (lineDeriv ℝ f x e)
      simpa [hgn] using this
  -- limit of the right side
  have hR : Filter.Tendsto (fun n => ∫ x, -(fderiv ℝ G x e * ζn n x + G x * fderiv ℝ (ζn n) x e) *
      f x) Filter.atTop (nhds (∫ x, -(fderiv ℝ G x e * 1 + G x * 0) * f x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (|Be| + Dζ * ‖e‖) * |Mf| * G x)
      (fun n => (((hGdc.mul (hζnd n).continuous).add (hGc.mul (hζnc n))).neg.mul
        hfc).aestronglyMeasurable)
      (hGi.const_mul _) (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · have h1 := hGe x
      have h2 := hζnDb n x
      have h3 := hζn01 n x
      have h4 := hfb x
      have hMf : |f x| ≤ |Mf| := h4.trans (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      refine (mul_le_mul_of_nonneg_left hMf (abs_nonneg _)).trans ?_
      have h5 : |fderiv ℝ G x e * ζn n x + G x * fderiv ℝ (ζn n) x e| ≤
          (|Be| + Dζ * ‖e‖) * G x := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h3.1, abs_of_pos (hG x)]
        have h6 : |fderiv ℝ G x e| * ζn n x ≤ |Be| * G x :=
          (mul_le_of_le_one_right (abs_nonneg _) h3.2).trans
            (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hG x).le))
        have h7 : G x * |fderiv ℝ (ζn n) x e| ≤ Dζ * ‖e‖ * G x := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right (h2.trans ?_) (hG x).le
          calc c n * Dζ * ‖e‖ ≤ 1 * Dζ * ‖e‖ := by gcongr; exact hc1 n
            _ = _ := by ring
        linarith
      calc |fderiv ℝ G x e * ζn n x + G x * fderiv ℝ (ζn n) x e| * |Mf| ≤
            ((|Be| + Dζ * ‖e‖) * G x) * |Mf| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
        _ = _ := by ring
    · exact ((((hζlim x).const_mul (fderiv ℝ G x e)).add
        ((hDlim x).const_mul (G x))).neg.mul_const (f x))
  have hlim := tendsto_nhds_unique hL ((Filter.tendsto_congr hibp).2 hR)
  -- conclude
  have hI1 : Integrable fun x => f x * fderiv ℝ G x e := by
    refine Integrable.mono' ((hGi.const_mul (|Mf| * |Be|))) (hfc.mul hGdc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := (hfb x).trans (le_abs_self Mf)
    have h2 := (hGe x).trans (mul_le_mul_of_nonneg_right (le_abs_self Be) (hG x).le)
    calc |f x| * |fderiv ℝ G x e| ≤ |Mf| * (|Be| * G x) :=
          mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
      _ = _ := by ring
  have hI2 : Integrable fun x => G x * lineDeriv ℝ f x e := by
    refine Integrable.mono' (hGi.mul_const (Kf * ‖e‖)) (hGc.aestronglyMeasurable.mul hldm)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hG x)]
    exact mul_le_mul_of_nonneg_left (hldb x) (hG x).le
  rw [integral_add hI1 hI2]
  have e1 : ∫ x, G x * lineDeriv ℝ f x e = ∫ x, lineDeriv ℝ f x e * G x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have e2 : ∫ x, -(fderiv ℝ G x e * 1 + G x * 0) * f x = -∫ x, f x * fderiv ℝ G x e := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [e1, hlim, e2]
  ring

/-- **Integration by parts against a Lipschitz field** (rev3 L1035-1036): for `G > 0`, `C¹`,
integrable, with `|∇ log G| ≤ B`, and `F : ℝ³ → ℝ³` bounded and Lipschitz,
`∫ G (∇ log G · F + tr DF) dv = 0`.

Informal proof: `G ∇ log G = ∇G`, so the integrand is `∑_j (F_j ∂_j G + G ∂_j F_j)` a.e. (Rademacher,
`LipschitzWith.ae_differentiableAt`; `LinearMap.trace` in the standard orthonormal basis). For each
`j` and a cutoff `ζ_n(v) = ζ(v/n)` (`ζ` a `ContDiffBump`), `integral_lineDeriv_mul_eq` (Lipschitz `F_j`,
compactly supported `C¹` hence Lipschitz `G ζ_n`) gives
`∫ ∂_j F_j · G ζ_n = -∫ F_j (∂_j G ζ_n + G ∂_j ζ_n)`; let `n → ∞` by dominated convergence
(dominations `K G`, `B M G`, `M ‖Dζ‖_∞ G`; `ζ_n → 1`, `Dζ_n → 0` pointwise). -/
theorem integral_mul_inner_gradLog_add_trace_eq_zero {G : Pos → ℝ} (hG : ∀ v, 0 < G v)
    (hGd : ContDiff ℝ 1 G) (hGi : Integrable G) {B : ℝ}
    (hψ : ∀ v, ‖gradient (fun w => Real.log (G w)) v‖ ≤ B)
    {F : Pos → Pos} {K : NNReal} (hF : LipschitzWith K F) {MF : ℝ} (hFb : ∀ v, ‖F v‖ ≤ MF) :
    ∫ v, G v • (inner ℝ (gradient (fun w => Real.log (G w)) v) (F v) +
      LinearMap.trace ℝ Pos (fderiv ℝ F v).toLinearMap) = 0 := by
  classical
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hb
  have hGdiff : Differentiable ℝ G := hGd.differentiable (by norm_num)
  have hGc : Continuous G := hGd.continuous
  have hgrad : ∀ v w, G v * inner ℝ (gradient (fun w => Real.log (G w)) v) w =
      fderiv ℝ G v w := by
    intro v w
    have hl : DifferentiableAt ℝ (fun w => Real.log (G w)) v := (hGdiff v).log (hG v).ne'
    have h1 : HasFDerivAt G (G v • fderiv ℝ (fun w => Real.log (G w)) v) v := by
      have := hl.hasFDerivAt.exp
      have e : (fun w => Real.exp (Real.log (G w))) = G := funext fun w => Real.exp_log (hG w)
      rw [e, Real.exp_log (hG v)] at this
      exact this
    rw [h1.fderiv]
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
    simp
  have hGe : ∀ j v, |fderiv ℝ G v (b j)| ≤ B * G v := by
    intro j v
    rw [← hgrad, abs_mul, abs_of_pos (hG v), mul_comm B]
    refine mul_le_mul_of_nonneg_left ?_ (hG v).le
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one j, mul_one]
    exact hψ v
  set Fj : Fin 3 → Pos → ℝ := fun j v => inner ℝ (b j) (F v) with hFj
  have hFjL : ∀ j, LipschitzWith (‖innerSL ℝ (b j)‖₊ * K) (Fj j) := fun j =>
    (innerSL ℝ (b j)).lipschitzWith.comp hF
  have hFjb : ∀ j v, |Fj j v| ≤ MF := fun j v => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.norm_eq_one j, one_mul]
    exact hFb v
  have hj : ∀ j, ∫ v, (Fj j v * fderiv ℝ G v (b j) + G v * lineDeriv ℝ (Fj j) v (b j)) = 0 :=
    fun j => integral_lipschitz_mul_fderiv_add_eq_zero hG hGd hGi (b j) (hGe j) (hFjL j) (hFjb j)
  have hint : ∀ j, Integrable fun v =>
      Fj j v * fderiv ℝ G v (b j) + G v * lineDeriv ℝ (Fj j) v (b j) := by
    intro j
    have hfc : Continuous (Fj j) := (hFjL j).continuous
    have hGdc : Continuous fun v => fderiv ℝ G v (b j) :=
      (hGd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    refine Integrable.mono' (hGi.const_mul (|MF| * |B| + ↑(‖innerSL ℝ (b j)‖₊ * K) * ‖b j‖))
      ((hfc.mul hGdc).aestronglyMeasurable.add
        (hGc.aestronglyMeasurable.mul (aestronglyMeasurable_lineDeriv hfc volume)))
      (Filter.Eventually.of_forall fun v => ?_)
    have h1 : |Fj j v| ≤ |MF| := (hFjb j v).trans (le_abs_self _)
    have h2 : |fderiv ℝ G v (b j)| ≤ |B| * G v :=
      (hGe j v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hG v).le)
    have h3 : |lineDeriv ℝ (Fj j) v (b j)| ≤ ↑(‖innerSL ℝ (b j)‖₊ * K) * ‖b j‖ := by
      rw [← Real.norm_eq_abs]; exact norm_lineDeriv_le_of_lipschitz ℝ (hFjL j)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hG v)]
    have h4 : |Fj j v| * |fderiv ℝ G v (b j)| ≤ |MF| * (|B| * G v) :=
      mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
    have h5 : G v * |lineDeriv ℝ (Fj j) v (b j)| ≤
        G v * (↑(‖innerSL ℝ (b j)‖₊ * K) * ‖b j‖) := mul_le_mul_of_nonneg_left h3 (hG v).le
    nlinarith
  have hae : ∀ᵐ v ∂(volume : Measure Pos),
      G v • (inner ℝ (gradient (fun w => Real.log (G w)) v) (F v) +
        LinearMap.trace ℝ Pos (fderiv ℝ F v).toLinearMap) =
      ∑ j, (Fj j v * fderiv ℝ G v (b j) + G v * lineDeriv ℝ (Fj j) v (b j)) := by
    filter_upwards [hF.ae_differentiableAt] with v hv
    rw [smul_eq_mul, mul_add, hgrad, LinearMap.trace_eq_sum_inner _ b, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · conv_lhs => rw [← b.sum_repr' (F v)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have : HasFDerivAt (Fj j) ((innerSL ℝ (b j)).comp (fderiv ℝ F v)) v :=
        (innerSL ℝ (b j)).hasFDerivAt.comp v hv.hasFDerivAt
      rw [(this.hasLineDerivAt (b j)).lineDeriv]
      simp
  rw [integral_congr_ae hae, integral_finsetSum _ fun j _ => hint j]
  exact Finset.sum_eq_zero fun j _ => hj j

/-- **Velocity slices of `d` are Lipschitz and bounded** (B.3.8): for `N ≥ 2`, `t ∈ [0, T]` and fixed
`x, y`, `v ↦ d((x, v), y)` is Lipschitz and bounded.

Informal proof: bounded: `|K^m| ≤ |K_ε| ≤ max(C₀, 1) ε^{-2}` (`K_ε` odd, so `K_ε(0) = 0`, Lipschitz
with constant `C₀ ε^{-3}` inside `B_ε`, `= K` outside), `0 ≤ χ ≤ 1` on `[0, ∞)`, so
`|d| ≤ (m/N) max(C₀, 1) ε^{-2}`. Lipschitz: `m ≤ 1` (`m = L^{-e}`, `L ≥ 1`), so `t - s ∈ [-1, T]`
for `s ∈ [0, m]`, where `‖∇ₓE‖ ≤ C₁` (`vp_bounds_long`); Gronwall for the phase-space field
`(v, E)` (`dist_le_of_trajectories_ODE`, run backwards in time) gives
`|x_{-s}(x, v) - x_{-s}(x, v')| ≤ e^{(1 + C₁) m} |v - v'|`; `K^m = χ(|·|/m) K_ε` is Lipschitz
(product of bounded Lipschitz functions, `χ'` bounded); integrate over `s ∈ [0, m]`
(`dist_le_of_trajectories_ODE_of_mem` for the time-reversed field on `[0, m]`). -/
theorem dPair_slice_lipschitz :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ∀ y : Phase,
      (∃ K : NNReal, LipschitzWith K (fun v : Pos =>
          (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t
            (x, v) y)) ∧
        ∃ M : ℝ, ∀ v : Pos,
          ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t
            (x, v) y‖ ≤ M := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN Kε hK t ht x y
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  obtain ⟨Lχ, hLχ0, hLχ⟩ := profile_lipschitz hχ
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hchar : IsVlasovCharacteristic cx.ω cx.f cx.φ := hsol.characteristic
  obtain ⟨hε, -, hm, hm1⟩ := bjR_scales hD.beta_mem hD.kappa_mem (N := N) (by omega)
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set Cm : ℝ := max 1 |C₀| with hCm
  have hCm0 : 0 < Cm := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hχc : IsCutoffProfile cx.χ := hχ
  -- `K_ε` and `K^m` are bounded
  have hKε : ∀ a : Pos, ‖Kε a‖ ≤ 4 * Cm * ε ^ (-(2 : ℝ)) := fun a =>
    (cutoffKernel_norm_le_s3 hK hω hε a).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num))
      (by positivity))
  have hKb : ∀ a : Pos, ‖cx.shiftK Kε m a‖ ≤ 4 * Cm * ε ^ (-(2 : ℝ)) := by
    intro a
    unfold AvgCtx.shiftK
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχc.zero_le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχc.le_one _)).trans (hKε a)
  -- `K^m` is Lipschitz
  set LK : ℝ := Lχ / m * (4 * Cm * ε ^ (-(2 : ℝ))) + |C₀| * (ε ^ 3)⁻¹ with hLK
  have hLK0 : 0 ≤ LK := by positivity
  have hKlip : ∀ a b : Pos, ‖cx.shiftK Kε m a - cx.shiftK Kε m b‖ ≤ LK * ‖a - b‖ := by
    intro a b
    have e : cx.shiftK Kε m a - cx.shiftK Kε m b =
        (cx.χ (‖a‖ / m) - cx.χ (‖b‖ / m)) • Kε a + cx.χ (‖b‖ / m) • (Kε a - Kε b) := by
      simp only [AvgCtx.shiftK, sub_smul, smul_sub]; abel
    have hχd : |cx.χ (‖a‖ / m) - cx.χ (‖b‖ / m)| ≤ Lχ / m * ‖a - b‖ := by
      refine (hLχ _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hm, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) hm.le) hLχ0
    have hKab : ‖Kε a - Kε b‖ ≤ |C₀| * (ε ^ 3)⁻¹ * ‖a - b‖ :=
      (hK.lipschitz a b).trans (by gcongr; exact le_abs_self _)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hχc.zero_le (‖b‖ / m))]
    calc |cx.χ (‖a‖ / m) - cx.χ (‖b‖ / m)| * ‖Kε a‖ + cx.χ (‖b‖ / m) * ‖Kε a - Kε b‖
        ≤ (Lχ / m * ‖a - b‖) * (4 * Cm * ε ^ (-(2 : ℝ))) +
            1 * (|C₀| * (ε ^ 3)⁻¹ * ‖a - b‖) :=
          add_le_add (mul_le_mul hχd (hKε a) (norm_nonneg _) (by positivity))
            (mul_le_mul (hχc.le_one _) hKab (norm_nonneg _) zero_le_one)
      _ = LK * ‖a - b‖ := by rw [hLK]; ring
  have hKcont : Continuous (cx.shiftK Kε m) :=
    (LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLK0]; exact hKlip a b :
      LipschitzWith (Real.toNNReal LK) (cx.shiftK Kε m)).continuous
  -- the velocity Lipschitz bound of the backward characteristics (Gronwall)
  set Lf : ℝ := |C1| with hLf
  have hLip : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ p q : Pos,
      ‖selfField cx.ω cx.f r p - selfField cx.ω cx.f r q‖ ≤ Lf * ‖p - q‖ := by
    intro r hr p q
    have hd : Differentiable ℝ (selfField ω f r) :=
      (hVB.field_contDiff _ hr).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f r)
      (s := Set.univ) (C := Lf) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le _ hr x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  set Kg : NNReal := Real.toNNReal (max 1 Lf) with hKg
  have hKg' : (Kg : ℝ) = max 1 Lf := Real.coe_toNNReal _ (by positivity)
  set F : ℝ → Phase → Phase := fun τ z => -(z.2, selfField cx.ω cx.f (t - τ) z.1) with hF
  have hFlip : ∀ τ ∈ Set.Ico (0 : ℝ) m, LipschitzOnWith Kg (F τ) Set.univ := by
    intro τ hτ
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun z z' => ?_)
    have hmem : t - τ ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hτ.2], by linarith [ht.2, hτ.1]⟩
    have hE := hLip (t - τ) hmem z.1 z'.1
    rw [hKg']
    simp only [hF, dist_neg_neg, Prod.dist_eq]
    rw [← dist_eq_norm, ← dist_eq_norm] at hE
    apply max_le
    · calc dist z.2 z'.2 ≤ max (dist z.1 z'.1) (dist z.2 z'.2) := le_max_right _ _
        _ ≤ max 1 Lf * max (dist z.1 z'.1) (dist z.2 z'.2) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    · calc dist (selfField cx.ω cx.f (t - τ) z.1) (selfField cx.ω cx.f (t - τ) z'.1)
          ≤ Lf * dist z.1 z'.1 := hE
        _ ≤ max 1 Lf * max (dist z.1 z'.1) (dist z.2 z'.2) :=
          mul_le_mul (le_max_right _ _) (le_max_left _ _) dist_nonneg (by positivity)
  have hder : ∀ (w : Phase) (τ : ℝ),
      HasDerivAt (fun τ => cx.pathAt t (-τ) w) (F τ (cx.pathAt t (-τ) w)) τ := by
    intro w τ
    have h1 := (AvgCtx.pathAt_hasDerivAt_char hchar t w (-τ)).1
    have h2 := (AvgCtx.pathAt_hasDerivAt_char hchar t w (-τ)).2
    have h0 : HasDerivAt (fun s => cx.pathAt t s w) ((cx.pathAt t (-τ) w).2,
        selfField cx.ω cx.f (t + -τ) (cx.pathAt t (-τ) w).1) (-τ) := h1.prodMk h2
    refine (h0.scomp τ (hasDerivAt_neg τ)).congr_deriv ?_
    simp [hF, sub_eq_add_neg]
  have hpath0 : ∀ w : Phase, cx.pathAt t 0 w = w := fun w => by
    simp only [AvgCtx.pathAt, add_zero]; exact hchar.self t w
  have hpath : ∀ v v' : Pos, ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖(cx.pathAt t (-s) (x, v)).1 - (cx.pathAt t (-s) (x, v')).1‖ ≤
        Real.exp (max 1 Lf) * ‖v - v'‖ := by
    intro v v' s hs
    have hG := dist_le_of_trajectories_ODE_of_mem (v := F) (s := fun _ => Set.univ) (K := Kg)
      (f := fun τ => cx.pathAt t (-τ) (x, v)) (g := fun τ => cx.pathAt t (-τ) (x, v'))
      (a := 0) (b := m) (δ := ‖v - v'‖) hFlip
      (fun τ _ => (hder _ τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hder _ τ).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (fun τ _ => (hder _ τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hder _ τ).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
      (by simp [hpath0, dist_eq_norm]) s hs
    rw [hKg', sub_zero] at hG
    have hexp : Real.exp (max 1 Lf * s) ≤ Real.exp (max 1 Lf) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ max 1 Lf := by positivity
      nlinarith [hs.2, hm1]
    have hfst : ‖(cx.pathAt t (-s) (x, v)).1 - (cx.pathAt t (-s) (x, v')).1‖ ≤
        dist (cx.pathAt t (-s) (x, v)) (cx.pathAt t (-s) (x, v')) := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
    calc _ ≤ dist (cx.pathAt t (-s) (x, v)) (cx.pathAt t (-s) (x, v')) := hfst
      _ ≤ ‖v - v'‖ * Real.exp (max 1 Lf * s) := hG
      _ ≤ ‖v - v'‖ * Real.exp (max 1 Lf) := by gcongr
      _ = Real.exp (max 1 Lf) * ‖v - v'‖ := mul_comm _ _
  -- the integrands
  have hcontI : ∀ z : Phase, Continuous fun s : ℝ =>
      (1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) z y) := fun z =>
    (continuous_const.sub (continuous_id.div_const m)).smul
      (hKcont.comp (shiftCtx_relPos_neg_continuous hsol.characteristic χ _ t z y))
  have hw : ∀ s ∈ Set.uIoc (0 : ℝ) m, 0 ≤ 1 - s / m ∧ 1 - s / m ≤ 1 := by
    intro s hs
    rw [Set.uIoc_of_le hm.le] at hs
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one hm]; exact hs.2
    · have : 0 ≤ s / m := div_nonneg hs.1.le hm.le
      linarith
  have hNi : ‖-((N : ℝ)⁻¹)‖ = (N : ℝ)⁻¹ := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨⟨Real.toNNReal ((N : ℝ)⁻¹ * (LK * Real.exp (max 1 Lf) * m)),
    LipschitzWith.of_dist_le_mul fun v v' => ?_⟩,
    (N : ℝ)⁻¹ * (4 * Cm * ε ^ (-(2 : ℝ)) * m), fun v => ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    unfold AvgCtx.dPair
    rw [← smul_sub, ← intervalIntegral.integral_sub ((hcontI _).intervalIntegrable _ _)
      ((hcontI _).intervalIntegrable _ _), norm_smul, hNi]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) m,
        ‖(1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) (x, v) y) -
          (1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) (x, v') y)‖ ≤
        LK * Real.exp (max 1 Lf) * ‖v - v'‖ := by
      intro s hs
      obtain ⟨h0, h1⟩ := hw s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) m := by
        rw [Set.uIoc_of_le hm.le] at hs; exact ⟨hs.1.le, hs.2⟩
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      have hR : cx.relPos t (-s) (x, v) y - cx.relPos t (-s) (x, v') y =
          (cx.pathAt t (-s) (x, v)).1 - (cx.pathAt t (-s) (x, v')).1 := by
        simp only [AvgCtx.relPos]; abel
      calc (1 - s / m) * ‖cx.shiftK Kε m (cx.relPos t (-s) (x, v) y) -
            cx.shiftK Kε m (cx.relPos t (-s) (x, v') y)‖
          ≤ 1 * (LK * ‖cx.relPos t (-s) (x, v) y - cx.relPos t (-s) (x, v') y‖) :=
            mul_le_mul h1 (hKlip _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (LK * (Real.exp (max 1 Lf) * ‖v - v'‖)) := by
            rw [hR]; gcongr; exact hpath v v' s hs'
        _ = LK * Real.exp (max 1 Lf) * ‖v - v'‖ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos hm] at this
    calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..m, ((1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) (x, v) y) -
          (1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) (x, v') y))‖
        ≤ (N : ℝ)⁻¹ * (LK * Real.exp (max 1 Lf) * ‖v - v'‖ * m) := by gcongr
      _ = (N : ℝ)⁻¹ * (LK * Real.exp (max 1 Lf) * m) * ‖v - v'‖ := by ring
  · unfold AvgCtx.dPair
    rw [norm_smul, hNi]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) m,
        ‖(1 - s / m) • cx.shiftK Kε m (cx.relPos t (-s) (x, v) y)‖ ≤ 4 * Cm * ε ^ (-(2 : ℝ)) := by
      intro s hs
      obtain ⟨h0, h1⟩ := hw s hs
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hKb _)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_pos hm] at this
    gcongr

end CoulombCutoff
