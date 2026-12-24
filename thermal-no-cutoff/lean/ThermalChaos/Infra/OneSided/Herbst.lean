module
public import ThermalChaos.Infra.OneSided.EntropyProxy
public import ThermalChaos.Infra.OneSidedDefs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set Filter Topology
open scoped ENNReal

universe u

/-! ## OG2. Real-analysis comparison -/

theorem og_ode_comparison (Φ : ℝ → ℝ) (hΦ : Differentiable ℝ Φ) (h0 : Φ 0 = 0) (hm : 0 ≤ deriv Φ 0)
    (c A : ℝ) (hc : 0 ≤ c) (hA : 0 < A) (hcA : c * A ≤ 1 / 2)
    (hode : ∀ s, 0 < s → s ≤ A → s * deriv Φ s - Φ s ≤ c * s ^ 2 * deriv Φ s) :
    Φ A ≤ 2 * A * deriv Φ 0 := by
  have hderiv : ∀ s, 0 < s → HasDerivAt (fun t => Φ t / t - c * Φ t)
      ((deriv Φ s * s - Φ s * 1) / s ^ 2 - c * deriv Φ s) s := fun s hs =>
    ((hΦ s).hasDerivAt.div (hasDerivAt_id' s) hs.ne').sub ((hΦ s).hasDerivAt.const_mul c)
  have hanti : AntitoneOn (fun t => Φ t / t - c * Φ t) (Ioc 0 A) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 A) ?_ ?_ ?_
    · exact fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun s hs => (hderiv s hs.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hderiv x hx.1).deriv]
      have hx2 : 0 < x ^ 2 := pow_pos hx.1 2
      have h := hode x hx.1 hx.2.le
      have key : (deriv Φ x * x - Φ x * 1) / x ^ 2 ≤ c * deriv Φ x := by
        rw [div_le_iff₀ hx2]; nlinarith [h]
      linarith
  have hslope := hasDerivAt_iff_tendsto_slope.1 (hΦ 0).hasDerivAt
  have h1 : Tendsto (slope Φ 0) (𝓝[>] 0) (𝓝 (deriv Φ 0)) :=
    hslope.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => ne_of_gt hx))
  have hc0 : Tendsto (fun t => c * Φ t) (𝓝[>] 0) (𝓝 0) := by
    have := ((hΦ.continuous.tendsto 0).const_mul c)
    rw [h0, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => slope Φ 0 t - c * Φ t) (𝓝[>] 0) (𝓝 (deriv Φ 0)) := by
    have := h1.sub hc0
    rwa [sub_zero] at this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ A / A - c * Φ A ≤ slope Φ 0 t - c * Φ t := by
    filter_upwards [Ioo_mem_nhdsGT hA] with t ht
    have := hanti ⟨ht.1, ht.2.le⟩ ⟨hA, le_rfl⟩ ht.2.le
    simp only at this
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact this
  have hfin : Φ A / A - c * Φ A ≤ deriv Φ 0 := ge_of_tendsto h2 hev
  have e : (Φ A / A - c * Φ A) * A = Φ A * (1 - c * A) := by
    field_simp
  have hX : Φ A * (1 - c * A) ≤ deriv Φ 0 * A := by
    have := mul_le_mul_of_nonneg_right hfin hA.le
    rw [e] at this; linarith
  rcases le_total (Φ A) 0 with hp | hp
  · nlinarith [mul_nonneg hm hA.le]
  · nlinarith [hX, hp, mul_nonneg hm hA.le]

/-! ## OG1. Log-moment generating function -/

theorem og_bound_exp {α : Type u} [MeasurableSpace α] (F : α → ℝ) (M : ℝ) (hM : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (s : ℝ) (x : α) : |Real.exp (s * F x)| ≤ Real.exp (|s| * |M|) := by
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.2
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_nonneg (hM x).1]
  exact mul_le_mul_of_nonneg_left ((hM x).2.trans (le_abs_self M)) (abs_nonneg s)

theorem og_mgf_pos {α : Type u} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (F : α → ℝ) (hF : Measurable F) (M : ℝ) (hM : ∀ x, 0 ≤ F x ∧ F x ≤ M) (s : ℝ) :
    0 < ∫ x, Real.exp (s * F x) ∂P := by
  have hlow : ∀ x, Real.exp (-(|s| * |M|)) ≤ Real.exp (s * F x) := fun x => by
    apply Real.exp_le_exp.2
    have h1 : -|s| * F x ≤ s * F x := by nlinarith [neg_abs_le s, (hM x).1]
    have h2 : |s| * F x ≤ |s| * |M| := mul_le_mul_of_nonneg_left
      ((hM x).2.trans (le_abs_self M)) (abs_nonneg s)
    nlinarith [h1, h2]
  have hint : Integrable (fun x => Real.exp (s * F x)) P :=
    of_int_bdd P (Real.measurable_exp.comp (hF.const_mul s)) _ (og_bound_exp F M hM s)
  have h := integral_mono (integrable_const (Real.exp (-(|s| * |M|)))) hint hlow
  simp only [integral_const, probReal_univ, one_smul] at h
  exact lt_of_lt_of_le (Real.exp_pos _) h

theorem og_logmgf {α : Type u} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] (F : α → ℝ)
    (hF : Measurable F) (M : ℝ) (hM : ∀ x, 0 ≤ F x ∧ F x ≤ M) :
    (∀ s, HasDerivAt (fun s => Real.log (∫ x, Real.exp (s * F x) ∂P))
        ((∫ x, F x * Real.exp (s * F x) ∂P) / ∫ x, Real.exp (s * F x) ∂P) s) ∧
      (∀ s, entropyFunctional P (fun x => Real.exp (s * F x)) =
        (∫ x, Real.exp (s * F x) ∂P) * (s * ((∫ x, F x * Real.exp (s * F x) ∂P) / ∫ x, Real.exp (s * F x) ∂P) -
          Real.log (∫ x, Real.exp (s * F x) ∂P))) := by
  have hmeas : ∀ s : ℝ, Measurable (fun x => Real.exp (s * F x)) :=
    fun s => Real.measurable_exp.comp (hF.const_mul s)
  have hZd : ∀ s0 : ℝ, HasDerivAt (fun s => ∫ x, Real.exp (s * F x) ∂P)
      (∫ x, F x * Real.exp (s0 * F x) ∂P) s0 := by
    intro s0
    have hbnd : ∀ᵐ a ∂P, ∀ x ∈ Metric.ball s0 1,
        ‖(fun s x => F x * Real.exp (s * F x)) x a‖ ≤ (fun _ => |M| * Real.exp ((|s0| + 1) * |M|)) a := by
      refine Filter.Eventually.of_forall fun a x hx => ?_
      show ‖F a * Real.exp (x * F a)‖ ≤ |M| * Real.exp ((|s0| + 1) * |M|)
      have hxs : |x| ≤ |s0| + 1 := by
        have h1 : |x - s0| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hx
        have h2 : |x| ≤ |s0| + |x - s0| := by
          calc |x| = |s0 + (x - s0)| := by ring_nf
            _ ≤ |s0| + |x - s0| := abs_add_le _ _
        linarith
      have hxF : x * F a ≤ (|s0| + 1) * |M| := by
        have h3 : x * F a ≤ |x| * F a := mul_le_mul_of_nonneg_right (le_abs_self x) (hM a).1
        have h4 : |x| * F a ≤ |x| * |M| :=
          mul_le_mul_of_nonneg_left ((hM a).2.trans (le_abs_self M)) (abs_nonneg x)
        have h5 : |x| * |M| ≤ (|s0| + 1) * |M| := mul_le_mul_of_nonneg_right hxs (abs_nonneg M)
        linarith
      have hexp : Real.exp (x * F a) ≤ Real.exp ((|s0| + 1) * |M|) := Real.exp_le_exp.2 hxF
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hM a).1 (Real.exp_nonneg _))]
      exact mul_le_mul ((hM a).2.trans (le_abs_self M)) hexp (Real.exp_nonneg _) (abs_nonneg M)
    have hdiff : ∀ᵐ a ∂P, ∀ x ∈ Metric.ball s0 1,
        HasDerivAt (fun x => (fun s x => Real.exp (s * F x)) x a) ((fun s x => F x * Real.exp (s * F x)) x a) x := by
      refine Filter.Eventually.of_forall fun a x _ => ?_
      have h := ((hasDerivAt_id' x).mul_const (F a)).exp
      convert h using 1
      show F a * Real.exp (x * F a) = Real.exp (x * F a) * (1 * F a)
      ring
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
      (F := fun s x => Real.exp (s * F x)) (F' := fun s x => F x * Real.exp (s * F x)) (x₀ := s0)
      (s := Metric.ball s0 1) (bound := fun _ => |M| * Real.exp ((|s0| + 1) * |M|))
      (Metric.ball_mem_nhds s0 one_pos)
      (Filter.Eventually.of_forall fun s => (hmeas s).aestronglyMeasurable)
      (of_int_bdd P (hmeas s0) _ (og_bound_exp F M hM s0))
      ((hF.mul (hmeas s0)).aestronglyMeasurable) hbnd (integrable_const _) hdiff
    exact hmain.2
  have hD : ∀ s, HasDerivAt (fun s => Real.log (∫ x, Real.exp (s * F x) ∂P))
      ((∫ x, F x * Real.exp (s * F x) ∂P) / ∫ x, Real.exp (s * F x) ∂P) s := fun s =>
    (hZd s).log (og_mgf_pos P F hF M hM s).ne'
  refine ⟨hD, fun s => ?_⟩
  have hI : ∫ x, Real.exp (s * F x) * Real.log (Real.exp (s * F x)) ∂P =
      s * ∫ x, F x * Real.exp (s * F x) ∂P := by
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [Real.log_exp]
    ring
  simp only [entropyFunctional]
  rw [hI]
  have hZ := (og_mgf_pos P F hF M hM s).ne'
  field_simp

/-! ## Replacement proxy: measurability and nonnegativity -/

theorem of_rp_meas {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) : Measurable (replacementProxy ν F) := by
  unfold replacementProxy
  refine Finset.measurable_sum Finset.univ (fun i _ => ?_)
  have hg : Measurable (fun q : (Fin n → α) × α =>
      (max (F q.1 - F (Function.update q.1 i q.2)) 0) ^ 2) := by
    have h1 : Measurable (fun q : (Fin n → α) × α => F q.1) := hFm.comp measurable_fst
    have h2 : Measurable (fun q : (Fin n → α) × α => F (Function.update q.1 i q.2)) :=
      hFm.comp (of_update_meas i)
    exact ((h1.sub h2).max measurable_const).pow_const 2
  exact of_marg_snd_meas ν _ hg

theorem of_rp_nonneg {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (X : Fin n → α) : 0 ≤ replacementProxy ν F X := by
  unfold replacementProxy
  exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun y => sq_nonneg _))

/-! ## Herbst bound (frozen conclusion of `selfBounding_exponential`) -/

theorem selfBounding_exponential_proof {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M c A : ℝ)
    (hc : 0 ≤ c) (hA : 0 < A) (hsmall : c*A ≤ 1/2)
    (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M)
    (hproxy : ∀ X, replacementProxy ν F X ≤ c*F X) :
    Real.log (∫ X, Real.exp (A*F X) ∂(Measure.pi fun _ : Fin n => ν)) ≤
      2*A*(∫ X, F X ∂(Measure.pi fun _ : Fin n => ν)) := by
  obtain ⟨hd, -⟩ := og_logmgf (Measure.pi fun _ : Fin n => ν) F hFm M hF
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun s =>
      Real.log (∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) := ⟨_, rfl⟩
  have hdΦ : ∀ s, HasDerivAt Φ ((∫ X, F X * Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) /
      ∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) s := fun s => by
    rw [hΦ]; exact hd s
  have hΦval : ∀ s, Φ s = Real.log (∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) :=
    fun s => by rw [hΦ]
  have hdiff : Differentiable ℝ Φ := fun s => (hdΦ s).differentiableAt
  have h0 : Φ 0 = 0 := by rw [hΦval]; simp
  have hdz : deriv Φ 0 = ∫ X, F X ∂(Measure.pi fun _ : Fin n => ν) := by
    rw [(hdΦ 0).deriv]; simp
  have hm : 0 ≤ deriv Φ 0 := by
    rw [hdz]; exact integral_nonneg (fun X => (hF X).1)
  have hode : ∀ s, 0 < s → s ≤ A → s * deriv Φ s - Φ s ≤ c * s ^ 2 * deriv Φ s := by
    intro s hs _
    have hZ0 := og_mgf_pos (Measure.pi fun _ : Fin n => ν) F hFm M hF s
    have hent_s := (og_logmgf (Measure.pi fun _ : Fin n => ν) F hFm M hF).2 s
    have hp := entropy_proxy_proof ν n F hFm M hF s hs
    have hRPm := of_rp_meas ν n F hFm
    have hRPb : ∀ X, |replacementProxy ν F X| ≤ c * |M| := fun X => by
      rw [abs_of_nonneg (of_rp_nonneg ν n F X)]
      exact (hproxy X).trans (mul_le_mul_of_nonneg_left ((hF X).2.trans (le_abs_self M)) hc)
    have hI1 : Integrable (fun X => Real.exp (s * F X) * replacementProxy ν F X)
        (Measure.pi fun _ : Fin n => ν) :=
      of_int_bdd _ ((Real.measurable_exp.comp (hFm.const_mul s)).mul hRPm)
        (Real.exp (|s| * |M|) * (c * |M|))
        (fun X => of_mul_bd (og_bound_exp F M hF s X) (hRPb X) (Real.exp_pos _).le)
    have hI2 : Integrable (fun X => Real.exp (s * F X) * (c * F X))
        (Measure.pi fun _ : Fin n => ν) := by
      refine of_int_bdd _ ((Real.measurable_exp.comp (hFm.const_mul s)).mul (hFm.const_mul c))
        (Real.exp (|s| * |M|) * (c * |M|)) (fun X => of_mul_bd (og_bound_exp F M hF s X) ?_ (Real.exp_pos _).le)
      rw [abs_of_nonneg (mul_nonneg hc (hF X).1)]
      exact mul_le_mul_of_nonneg_left ((hF X).2.trans (le_abs_self M)) hc
    have hle : ∫ X, Real.exp (s * F X) * replacementProxy ν F X ∂(Measure.pi fun _ : Fin n => ν) ≤
        ∫ X, Real.exp (s * F X) * (c * F X) ∂(Measure.pi fun _ : Fin n => ν) :=
      integral_mono hI1 hI2 (fun X => mul_le_mul_of_nonneg_left (hproxy X) (Real.exp_nonneg _))
    have hcI : ∫ X, Real.exp (s * F X) * (c * F X) ∂(Measure.pi fun _ : Fin n => ν) =
        c * ∫ X, F X * Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν) := by
      rw [← integral_const_mul]; congr 1; funext X; ring
    have hEnt := hp.trans (mul_le_mul_of_nonneg_left (hle.trans (le_of_eq hcI)) (sq_nonneg s))
    rw [hent_s] at hEnt
    rw [(hdΦ s).deriv, hΦval s]
    have hZ0' := hZ0.ne'
    have key : (∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) *
        (s * ((∫ X, F X * Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) /
          ∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) -
          Real.log (∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν))) ≤
        (∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) *
          (c * s ^ 2 * ((∫ X, F X * Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν)) /
            ∫ X, Real.exp (s * F X) ∂(Measure.pi fun _ : Fin n => ν))) := by
      refine hEnt.trans (le_of_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left key hZ0
  have key := og_ode_comparison Φ hdiff h0 hm c A hc hA hsmall hode
  rw [hdz, hΦval A] at key
  exact key

end ThermalChaos.OneSidedProofs
