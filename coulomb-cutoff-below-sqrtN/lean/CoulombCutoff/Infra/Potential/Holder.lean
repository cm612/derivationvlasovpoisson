module

public import CoulombCutoff.Infra.Potential.Derivative
public import CoulombCutoff.Infra.Potential.Regularisation
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Hölder estimate for `∇E`

Infrastructure I3, node A.I3.5 (PLAN §3). Realises "Poisson estimates give a bounded Hölder
gradient of the field" (rev4 L279-295; Gilbarg--Trudinger Lemma 4.4): if `ρ` is bounded, integrable
and `α`-Hölder, `0 < α < 1`, then `E = K ∗ ρ` is `C¹` and `∇E` is `α`-Hölder.
Here `∇E` is a singular integral of `ρ` (kernel `∇K` has zero spherical mean), so no derivative of
`ρ` is assumed. Not valid for `α = 1` (logarithmic loss) or `α = 0`.
Lean form: `∃ C` depending only on `α` (quantifier order), with the dependence on `ρ` explicit and
linear: `C |ω| (‖ρ‖∞ + [ρ]_α + ‖ρ‖₁)`; the global estimate holds since for `‖x - y‖ ≥ 1` it follows
from the sup bound on `∇E`.

The regularisation `exists_regularisation` is assembled from `Regularisation.lean` (convolution
estimates) and `RegularisationKernel.lean` (kernel bounds, zero mean), with `ε_n = 1/(n+1)`.

Main declarations: `holder_fderiv_kernelConv`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.5, core estimate (Gilbarg--Trudinger Lemma 4.4), in regularised form.
For `α ∈ (0,1)` there is `C` such that for every `ω`, `ρ ∈ L¹` with `|ρ| ≤ R` and
`|ρ(x) - ρ(y)| ≤ H |x-y|^α` there are `C¹` fields `E n` (the potentials `K_{ε_n} ∗ ρ` with a smooth
cutoff kernel `K_ε = (1 - χ(·/ε)) K`, `ε_n → 0`) with gradients `G n` such that
* `E n → K ∗ ρ` pointwise (`‖K ∗ ρ - K_ε ∗ ρ‖ ≤ R ∫_{B_{2ε}} |K| = 8π |ω| ε R`);
* `G n = (∇K_ε) ∗ ρ` is continuous (dominated convergence, `∇K_ε` bounded, `ρ ∈ L¹`);
* `G n` is uniformly Cauchy: `‖(∇K_ε - ∇K_δ) ∗ ρ‖ ≲ |ω| (R + H) max(ε,δ)^α`, using that `∇K` has
  zero mean on spherical shells so `∫ (∇K_ε - ∇K_δ)(z) ρ(x - z) dz = ∫ (∇K_ε - ∇K_δ)(z)
  (ρ(x - z) - ρ(x)) dz`;
* `‖G n x - G n y‖ ≤ C |ω| (R + H + ‖ρ‖₁) ‖x - y‖^α` uniformly in `n` (split at `r = 2‖x - y‖`:
  near part `≲ H r^α`, far part by the mean value theorem for `∇K_ε`, `|∇²K| ≲ |z|⁻⁴`, and
  `‖x - y‖ ≥ 1` handled by the sup bound `|∇K_ε| ≲ |z|⁻³` away from the origin). -/
theorem exists_regularisation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) →
      ∃ (E : ℕ → Pos → Pos) (G : ℕ → Pos → Pos →L[ℝ] Pos) (G' : Pos → Pos →L[ℝ] Pos),
        (∀ n x, HasFDerivAt (E n) (G n x) x) ∧
        (∀ x, Filter.Tendsto (fun n => E n x) Filter.atTop (nhds (kernelConv ω ρ x))) ∧
        (∀ n, Continuous (G n)) ∧ TendstoUniformly G G' Filter.atTop ∧
        (∀ n x y, ‖G n x - G n y‖ ≤ C * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α) := by
  obtain ⟨K, hK0, hK⟩ := exists_regGrad_holder hα0 hα1
  obtain ⟨A, hA0, hA⟩ := exists_regGrad_cauchy hα0
  refine ⟨K, fun ω ρ R H hint hR hH => ?_⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hH0 : 0 ≤ H := holder_const_nonneg hH
  -- the scales `ε_n = 1/(n+1)`
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n : ℕ => 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have he0 : ∀ n, 0 < e n := fun n => by rw [he]; positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    rw [he]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
  have hemono : ∀ n m, n ≤ m → e m ≤ e n := fun n m hnm => by
    rw [he]
    have : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have he_lim : Filter.Tendsto e Filter.atTop (nhds 0) :=
    he ▸ tendsto_one_div_add_atTop_nhds_zero_nat
  -- (c) the gradients are uniformly Cauchy
  have hUC : UniformCauchySeqOn (fun n x => regGrad (e n) ρ x) Filter.atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro η hη
    have hlim : Filter.Tendsto (fun n => A * H * e n ^ α) Filter.atTop (nhds 0) := by
      have := (he_lim.rpow_const (Or.inr hα0.le)).const_mul (A * H)
      rwa [Real.zero_rpow hα0.ne', mul_zero] at this
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
    have hb : ∀ m n, N ≤ m → m ≤ n → ∀ x, ‖regGrad (e n) ρ x - regGrad (e m) ρ x‖ < η :=
      fun m n hm hmn x =>
        calc ‖regGrad (e n) ρ x - regGrad (e m) ρ x‖ ≤ A * H * e m ^ α :=
              hA ρ R H hint hR hH (e n) (e m) (he0 n) (hemono m n hmn) x
          _ ≤ A * H * e N ^ α := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (he0 m).le (hemono N m hm) hα0.le) (by positivity)
          _ < η := hN N le_rfl
    refine ⟨N, fun m hm n hn x _ => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hmn
    · rw [norm_sub_rev]
      exact hb m n hm hmn x
    · exact hb n m hn hmn x
  have hlimG : ∀ x, ∃ L, Filter.Tendsto (fun n => regGrad (e n) ρ x) Filter.atTop (nhds L) :=
    fun x => cauchySeq_tendsto_of_complete (hUC.cauchySeq (Set.mem_univ x))
  choose L hL using hlimG
  have hTU : TendstoUniformly (fun n x => regGrad (e n) ρ x) L Filter.atTop :=
    tendstoUniformlyOn_univ.mp (hUC.tendstoUniformlyOn_of_tendsto fun x _ => hL x)
  refine ⟨fun n x => ω • regPot (e n) ρ x, fun n x => ω • regGrad (e n) ρ x, fun x => ω • L x,
    fun n x => ?_, fun x => ?_, fun n => ?_, ?_, fun n x y => ?_⟩
  · exact (hasFDerivAt_regPot (he0 n) hint x).const_smul ω
  · -- (e) `K_ε ∗ ρ → K ∗ ρ`
    have hk : kernelConv ω ρ x = ω • kernelConv 1 ρ x := by
      unfold kernelConv
      rw [← integral_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [coulombKernel, smul_smul]
      congr 1
      ring
    rw [hk]
    refine Filter.Tendsto.const_smul ?_ ω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun n => 8 * Real.pi * R * e n) Filter.atTop (nhds 0) := by
      have := he_lim.const_mul (8 * Real.pi * R)
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    rw [norm_sub_rev]
    exact norm_kernelConv_sub_regPot_le (he0 n) hint hR x
  · exact (continuous_regGrad (he0 n) hint).const_smul ω
  · exact (uniformContinuous_const_smul ω).comp_tendstoUniformly hTU
  · -- (d) uniform Hölder bound
    have e1 : ω • regGrad (e n) ρ x - ω • regGrad (e n) ρ y =
        ω • (regGrad (e n) ρ x - regGrad (e n) ρ y) := (smul_sub _ _ _).symm
    show ‖ω • regGrad (e n) ρ x - ω • regGrad (e n) ρ y‖ ≤ _
    rw [e1, norm_smul, Real.norm_eq_abs]
    have h1 := hK ρ R H hint hR hH (e n) (he0 n) (he1 n) x y
    have ht : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : K * (H + ∫ z, |ρ z|) * ‖x - y‖ ^ α ≤ K * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK0) ht
    calc |ω| * ‖regGrad (e n) ρ x - regGrad (e n) ρ y‖
        ≤ |ω| * (K * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg ω)
      _ = K * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α := by ring

/-- A.I3.5 (I3, Hölder estimate for `∇E`): for `α ∈ (0,1)` there is `C` such that for every
`ω`, every integrable `ρ` with `|ρ| ≤ R` and `|ρ(x) - ρ(y)| ≤ H |x - y|^α`, `K ∗ ρ` is `C¹` and
`‖∇(K∗ρ)(x) - ∇(K∗ρ)(y)‖ ≤ C |ω| (R + H + ‖ρ‖₁) ‖x - y‖^α`. -/
theorem holder_fderiv_kernelConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) →
      ContDiff ℝ 1 (kernelConv ω ρ) ∧
      ∀ x y : Pos, ‖fderiv ℝ (kernelConv ω ρ) x - fderiv ℝ (kernelConv ω ρ) y‖ ≤
        C * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC⟩ := exists_regularisation hα0 hα1
  refine ⟨C, fun ω ρ R H hint hR hH => ?_⟩
  obtain ⟨E, G, G', hE, hlim, hGc, hunif, hbd⟩ := hC ω ρ R H hint hR hH
  have hder : ∀ x, HasFDerivAt (kernelConv ω ρ) (G' x) x := fun x =>
    hasFDerivAt_of_tendstoUniformly hunif hE hlim x
  have hfd : fderiv ℝ (kernelConv ω ρ) = G' := funext fun x => (hder x).fderiv
  have hG'c : Continuous G' := hunif.continuous (Filter.Frequently.of_forall hGc)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt, hfd ▸ hG'c⟩, fun x y => ?_⟩
  rw [hfd]
  have h1 : Filter.Tendsto (fun n => ‖G n x - G n y‖) Filter.atTop (nhds ‖G' x - G' y‖) :=
    ((hunif.tendsto_at x).sub (hunif.tendsto_at y)).norm
  exact le_of_tendsto' h1 fun n => hbd n x y

end CoulombCutoff
