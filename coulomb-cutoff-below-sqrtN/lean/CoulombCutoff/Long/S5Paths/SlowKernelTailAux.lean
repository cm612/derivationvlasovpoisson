module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- Layer cake with a constant bound below one and an integrable power bound above one. -/
theorem slowKernel_lintegral_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F : α → ℝ} (hF : Measurable F) (hn : ∀ x, 0 ≤ F x)
    {A q : ℝ} (hA : 0 ≤ A) (hq : q < -1)
    (hsmall : ∀ t ∈ Ioc (0 : ℝ) 1, μ {x | t ≤ F x} ≤ ENNReal.ofReal A)
    (hlarge : ∀ t ∈ Ioi (1 : ℝ), μ {x | t ≤ F x} ≤ ENNReal.ofReal (A * t ^ q)) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (A + A * (-(q + 1)⁻¹)) := by
  rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall hn) hF.aemeasurable]
  have hs : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 1 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · linarith
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    refine disjoint_left.2 ?_
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  rw [hs, lintegral_union measurableSet_Ioi hd]
  have h₁ : (∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t ≤ F x}) ≤ ENNReal.ofReal A := by
    calc
      _ ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal A := by
        exact lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hsmall)
      _ = _ := by simp
  have h₂ : (∫⁻ t in Ioi (1 : ℝ), μ {x | t ≤ F x}) ≤ ENNReal.ofReal (A * (-(q + 1)⁻¹)) := by
    have hi : IntegrableOn (fun t : ℝ => A * t ^ q) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).const_mul A
    calc
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (A * t ^ q) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hlarge)
      _ = ENNReal.ofReal (∫ t in Ioi (1 : ℝ), A * t ^ q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi]
        exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
          mul_nonneg hA (Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) _))
      _ = _ := by
        congr 1
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hq zero_lt_one]
        simp [div_eq_mul_inv]
  exact (add_le_add h₁ h₂).trans (by rw [ENNReal.ofReal_add hA (mul_nonneg hA (neg_nonneg.mpr (inv_nonpos.mpr (by linarith))))])

/-- A ball-mass estimate with exponent `k` integrates an inverse power `p < k`.
The argument receives the mass estimate only inside the support of the kernel. -/
theorem slowKernel_inverse_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) {d : α → ℝ} (hd : Measurable d)
    (hd0 : ∀ x, 0 < d x) {R A p k : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hp : 0 < p) (hpk : p < k) (hmass : μ E ≤ ENNReal.ofReal A)
    (hball : ∀ r ∈ Ioc (0 : ℝ) 1,
      μ (E ∩ {x | d x ≤ R * r}) ≤ ENNReal.ofReal (A * r ^ k)) :
    (∫⁻ x, ENNReal.ofReal (E.indicator (fun x => (R / d x) ^ p) x) ∂μ) ≤
      ENNReal.ofReal (A + A * (-(-k / p + 1)⁻¹)) := by
  let F := E.indicator (fun x => (R / d x) ^ p)
  have hF : Measurable F :=
    ((measurable_const.div hd).pow_const _).indicator hE
  have hn : ∀ x, 0 ≤ F x := by
    intro x
    change 0 ≤ E.indicator (fun x => (R / d x) ^ p) x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact Real.rpow_nonneg (div_nonneg hR.le (hd0 x).le) _
    · rw [indicator_of_notMem hx]
  have hq : -k / p < -1 := (div_lt_iff₀ hp).2 (by linarith)
  have hsub {t : ℝ} (ht : 0 < t) : {x | t ≤ F x} ⊆ E := by
    intro x hx
    by_contra hnE
    have := (show t ≤ F x from hx)
    simp [F, indicator_of_notMem hnE, not_le_of_gt ht] at this
  refine slowKernel_lintegral_tail μ hF hn hA hq
    (fun t ht => (measure_mono (hsub ht.1)).trans hmass) ?_
  intro t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  let r := t ^ (-p⁻¹)
  have hr0 : 0 < r := Real.rpow_pos_of_pos ht0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
  have hsub' : {x | t ≤ F x} ⊆ E ∩ {x | d x ≤ R * r} := by
    intro x hx
    have hxE := hsub ht0 hx
    refine ⟨hxE, ?_⟩
    have hx' : t ≤ (R / d x) ^ p := by simpa [F, indicator_of_mem hxE] using hx
    have ht_eq : (t ^ p⁻¹) ^ p = t := by
      rw [← Real.rpow_mul ht0.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    rw [← ht_eq] at hx'
    have h := (Real.rpow_le_rpow_iff (Real.rpow_nonneg ht0.le _)
      (div_nonneg hR.le (hd0 x).le) hp).1 hx'
    change d x ≤ R * t ^ (-p⁻¹)
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)]
    exact (mul_comm (d x) _).le.trans ((le_div_iff₀ (hd0 x)).1 h)
  refine (measure_mono hsub').trans ((hball r ⟨hr0, hr1⟩).trans ?_)
  rw [show r ^ k = t ^ (-k / p) by
    dsimp [r]
    rw [← Real.rpow_mul ht0.le]
    congr 1
    ring]

/-- Unnormalized version of `slowKernel_inverse_moment`. -/
theorem slowKernel_inverse_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Set α} (hE : MeasurableSet E) {d : α → ℝ} (hd : Measurable d)
    (hd0 : ∀ x, 0 < d x) {R A p k : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hp : 0 < p) (hpk : p < k) (hmass : μ E ≤ ENNReal.ofReal A)
    (hball : ∀ r ∈ Ioc (0 : ℝ) 1,
      μ (E ∩ {x | d x ≤ R * r}) ≤ ENNReal.ofReal (A * r ^ k)) :
    (∫⁻ x, ENNReal.ofReal (E.indicator (fun x => d x ^ (-p)) x) ∂μ) ≤
      ENNReal.ofReal (R ^ (-p) * (A + A * (-(-k / p + 1)⁻¹))) := by
  have he (x : α) : E.indicator (fun x => d x ^ (-p)) x =
      R ^ (-p) * E.indicator (fun x => (R / d x) ^ p) x := by
    by_cases hx : x ∈ E
    · simp only [indicator_of_mem hx]
      rw [Real.div_rpow hR.le (hd0 x).le, Real.rpow_neg hR.le, Real.rpow_neg (hd0 x).le]
      have h := (Real.rpow_pos_of_pos hR p).ne'
      field_simp
    · simp [indicator_of_notMem hx]
  simp_rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact slowKernel_inverse_moment μ hE hd hd0 hR hA hp hpk hmass hball

/-- The spatial part of the kernel is integrable against a cubic ball-mass estimate, uniformly
in its positive regularization parameter. -/
theorem slowKernel_spatial_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {d : α → ℝ} (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    {a R A : ℝ} (ha : 0 < a) (hR : 0 < R) (hA : 0 ≤ A)
    (hball : ∀ r ≥ 0, μ {x | d x ≤ r} ≤ ENNReal.ofReal (A * r ^ 3)) :
    (∫⁻ x, ENNReal.ofReal (({y | d y ≤ R} : Set α).indicator
      (fun y => (a + d y) ^ (-(2 : ℝ))) x) ∂μ) ≤ ENNReal.ofReal (3 * A * R) := by
  let E : Set α := {x | d x ≤ R}
  have hE : MeasurableSet E := measurableSet_le hd measurable_const
  have haD : ∀ x, 0 < a + d x := fun x => add_pos_of_pos_of_nonneg ha (hd0 x)
  have hm : μ E ≤ ENNReal.ofReal (A * R ^ (3 : ℝ)) := by
    rw [show R ^ (3 : ℝ) = R ^ (3 : ℕ) by norm_num]
    exact hball R hR.le
  have hh (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      μ (E ∩ {x | a + d x ≤ R * r}) ≤ ENNReal.ofReal ((A * R ^ (3 : ℝ)) * r ^ (3 : ℝ)) := by
    refine (measure_mono (show E ∩ {x | a + d x ≤ R * r} ⊆ {x | d x ≤ R * r} from
      fun x hx => (le_add_of_nonneg_left ha.le).trans hx.2)).trans ?_
    rw [show R ^ (3 : ℝ) = R ^ (3 : ℕ) by norm_num,
      show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_num, mul_assoc, ← mul_pow]
    exact hball (R * r) (mul_nonneg hR.le hr.1.le)
  have hi := slowKernel_inverse_lintegral_le μ hE (measurable_const.add hd) haD hR
    (show 0 ≤ A * R ^ (3 : ℝ) by positivity) (p := 2) (by norm_num) (by norm_num) hm hh
  refine hi.trans_eq ?_
  congr 1
  norm_num [Real.rpow_neg, hR.le, Real.rpow_two, Real.rpow_natCast]
  field_simp
  <;> ring

end CoulombCutoff
