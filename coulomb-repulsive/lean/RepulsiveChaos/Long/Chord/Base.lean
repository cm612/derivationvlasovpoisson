module

public import RepulsiveChaos.Long.ChordLength
public import RepulsiveChaos.Long.Chord.Traversal
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Affine change of variables `u = t + h y` for an integrand vanishing off `[t-h,t+h]`. -/
theorem chord_affine_integral (G : ℝ → ℝ) (t h : ℝ) (hh : 0 < h)
    (hG : ∀ u, u ∉ Icc (t-h) (t+h) → G u = 0) :
    ∫ u, G u = h * ∫ y in Icc (-1:ℝ) 1, G (t + h*y) := by
  have hc := intervalIntegral.integral_comp_mul_add (a := (-1:ℝ)) (b := 1) G hh.ne' t
  have e1 : h * (-1) + t = t - h := by ring
  have e2 : h * 1 + t = t + h := by ring
  rw [e1, e2] at hc
  have hc' : ∫ x in t-h..t+h, G x = h * ∫ x in (-1:ℝ)..1, G (h*x+t) := by
    rw [hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : t - h ≤ t + h), hc',
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  congr 1
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [mul_comm h x, add_comm t]

/-- L2: the negative tent budget in the affine variable `y`, with the factor `a₀ = ell h²`. -/
theorem tent_budget_affine {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (H s rho : ℝ) (hbud : negativeTentBudget p a full H s rho)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j) (he : retainedExcursion a H s rho i j e)
    (hl : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2)
    (hh : 0 < tentHeight p a H s t i) :
    ∫ y in Icc (-1:ℝ) 1, (1-|y|) * (ell p H * tentHeight p a H s t i ^ 2 *
      prefixFullM p a full H s (t + tentHeight p a H s t i * y) i) ≤ negativeLimit p := by
  set h := tentHeight p a H s t i with hhdef
  have hb := hbud i j e hij he hl t ht
  have hG : ∀ u, u ∉ Icc (t-h) (t+h) → tent t h u * prefixFullM p a full H s u i = 0 := by
    intro u hu
    have hlt : h < |u-t| := by
      by_contra hc
      push Not at hc
      apply hu
      rw [abs_le] at hc
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have : tent t h u = 0 := by
      unfold tent
      exact (max_eq_left (by linarith)).trans rfl
    rw [this, zero_mul]
  have key := chord_affine_integral (fun u => tent t h u * prefixFullM p a full H s u i) t h hh hG
  have hpt : ∀ y ∈ Icc (-1:ℝ) 1, tent t h (t + h*y) = h*(1-|y|) := by
    intro y hy
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    unfold tent
    have e1 : t + h*y - t = h*y := by ring
    rw [e1, abs_mul, abs_of_pos hh]
    rw [max_eq_right (by nlinarith [mul_nonneg hh.le (sub_nonneg.2 hy1)] : (0:ℝ) ≤ h - h*|y|)]
    ring
  have hint : ∫ y in Icc (-1:ℝ) 1, (1-|y|) * (ell p H * h^2 *
      prefixFullM p a full H s (t + h*y) i) =
      ell p H * h * ∫ y in Icc (-1:ℝ) 1, tent t h (t + h*y) *
        prefixFullM p a full H s (t + h*y) i := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun y hy => ?_)
    rw [hpt y hy]
    ring
  rw [hint]
  rw [key] at hb
  calc ell p H * h * ∫ y in Icc (-1:ℝ) 1, tent t h (t + h*y) *
        prefixFullM p a full H s (t + h*y) i
      = ell p H * (h * ∫ y in Icc (-1:ℝ) 1, tent t h (t + h*y) *
        prefixFullM p a full H s (t + h*y) i) := by ring
    _ ≤ negativeLimit p := hb

/-- Change of variables `τ = t + h y` for lower Lebesgue integrals. -/
theorem lint_affine_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) {t h : ℝ} (hh : 0 < h) :
    ∫⁻ τ, f τ = ENNReal.ofReal h * ∫⁻ y, f (t + h*y) := by
  have hφ : Measurable (fun y : ℝ => t + h*y) := by fun_prop
  have hT : Measure.map (fun x : ℝ => t + x) volume = volume := map_add_left_eq_self volume t
  have hmap : Measure.map (fun y : ℝ => t + h*y) volume = ENNReal.ofReal h⁻¹ • volume := by
    have hcomp : (fun y : ℝ => t + h*y) = (fun x : ℝ => t + x) ∘ (fun y : ℝ => h*y) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => t + x)
      (by fun_prop : Measurable fun y : ℝ => h*y), Real.map_volume_mul_left hh.ne',
      Measure.map_smul, hT, abs_of_pos (inv_pos.2 hh)]
    exact (by fun_prop : Measurable fun x : ℝ => t + x).aemeasurable
  have h1 : ∫⁻ y, f (t + h*y) = ENNReal.ofReal h⁻¹ * ∫⁻ τ, f τ := by
    rw [← lintegral_map hf hφ, hmap, lintegral_smul_measure, smul_eq_mul]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hh.le, mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one,
    one_mul]

/-- The observation mass of a union of measurable fibres `{z | z.1 ∈ C z.2}` as a sum over labels. -/
theorem observations_fiber_sum {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n)
    (C : Fin n → Set ℝ) (hC : ∀ k, MeasurableSet (C k)) :
    observations p a H s t i {z | z.1 ∈ C z.2} =
      ∑ k, ∫⁻ τ, (C k).indicator (fun τ => ENNReal.ofReal (observationDensity p a H s t i (τ, k))) τ := by
  have hS : MeasurableSet {z : ℝ × Fin n | z.1 ∈ C z.2} := by
    have : {z : ℝ × Fin n | z.1 ∈ C z.2} = ⋃ k, C k ×ˢ ({k} : Set (Fin n)) := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_singleton_iff]
      constructor
      · intro hz; exact ⟨z.2, hz, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact hk
    rw [this]
    exact MeasurableSet.iUnion fun k => (hC k).prod (measurableSet_singleton k)
  have hD : Measurable (fun z : ℝ × Fin n => ENNReal.ofReal (observationDensity p a H s t i z)) := by
    apply measurable_from_prod_countable_left
    intro k
    exact (observationDensity_section_measurable p a ha H s t hH hs i k).ennreal_ofReal
  have hg : Measurable ({z : ℝ × Fin n | z.1 ∈ C z.2}.indicator
      (fun z => ENNReal.ofReal (observationDensity p a H s t i z))) := hD.indicator hS
  unfold observations
  rw [withDensity_apply _ hS, ← lintegral_indicator hS]
  unfold observationBase
  rw [lintegral_prod _ hg.aemeasurable]
  simp_rw [lintegral_count, tsum_fintype]
  have hmeas : ∀ k : Fin n, Measurable (fun x : ℝ =>
      ({z : ℝ × Fin n | z.1 ∈ C z.2}.indicator
        (fun z => ENNReal.ofReal (observationDensity p a H s t i z))) (x, k)) :=
    fun k => hg.comp (measurable_id.prodMk measurable_const)
  refine (lintegral_finsetSum' Finset.univ (fun k _ => (hmeas k).aemeasurable)).trans ?_
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1

/-- L1 (formula in the affine variable): the mass of fibres `{z | z.1 ∈ C z.2}` with
`C k ⊆ [t-h,t+h]` (`h` the tent height), as a sum over labels of lower integrals over `y`. -/
theorem observations_affine_formula {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n)
    (hh : 0 < tentHeight p a H s t i) (C : Fin n → Set ℝ) (hC : ∀ k, MeasurableSet (C k))
    (hCs : ∀ k, C k ⊆ Icc (t-tentHeight p a H s t i) (t+tentHeight p a H s t i)) :
    observations p a H s t i {z | z.1 ∈ C z.2} =
      ∑ k, ENNReal.ofReal (tentHeight p a H s t i) * ∫⁻ y, ((fun y : ℝ => t + tentHeight p a H s t i * y) ⁻¹' C k).indicator
        (fun y => ENNReal.ofReal (observationDensity p a H s t i (t + tentHeight p a H s t i * y, k))) y := by
  rw [observations_fiber_sum p a ha H s t hH hs i C hC]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hmeas : Measurable (fun τ : ℝ => (C k).indicator
      (fun τ => ENNReal.ofReal (observationDensity p a H s t i (τ, k))) τ) :=
    ((observationDensity_section_measurable p a ha H s t hH hs i k).ennreal_ofReal).indicator
      (hC k)
  rw [lint_affine_eq hmeas hh]
  rfl

/-- L1: the observations of the complement of the strip `[t-h,t+h]` vanish. -/
theorem observations_outside_strip {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    observations p a H s t i {z | z.1 ∈ (Icc (t-tentHeight p a H s t i) (t+tentHeight p a H s t i))ᶜ} = 0 := by
  rw [observations_fiber_sum p a ha H s t hH hs i
    (fun _ => (Icc (t-tentHeight p a H s t i) (t+tentHeight p a H s t i))ᶜ)
    (fun _ => measurableSet_Icc.compl)]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  have hzero : ((Icc (t-tentHeight p a H s t i) (t+tentHeight p a H s t i))ᶜ).indicator
      (fun τ => ENNReal.ofReal (observationDensity p a H s t i (τ, k))) = fun _ => 0 := by
    funext τ
    by_cases hτ : τ ∈ (Icc (t-tentHeight p a H s t i) (t+tentHeight p a H s t i))ᶜ
    · rw [indicator_of_mem hτ]
      have hτI : τ ∉ Icc (t-tentHeight p a H s t i) (t+tentHeight p a H s t i) := hτ
      have ht : tent t (tentHeight p a H s t i) τ = 0 := by
        unfold tent
        have hlt : tentHeight p a H s t i < |τ-t| := by
          by_contra hc
          push Not at hc
          apply hτI
          rw [abs_le] at hc
          exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
        exact max_eq_left (by linarith)
      unfold observationDensity
      simp [ht]
    · rw [indicator_of_notMem hτ]
  rw [hzero]
  simp

/-- L1 (density on the strip): for `k ≠ i` and `|y| ≤ 1`, the tent height times the
observation density is the affine weight `ell h² η⁻¹ (1-|y|) (1+r)^{-3}`. -/
theorem density_affine_label {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t : ℝ) (i k : Fin n) (hk : k ≠ i) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1)
    (hτ : t + tentHeight p a H s t i * y ∈ Icc 0 (H*s)) (hh : 0 ≤ tentHeight p a H s t i) :
    ENNReal.ofReal (tentHeight p a H s t i) *
      ENNReal.ofReal (observationDensity p a H s t i (t + tentHeight p a H s t i * y, k)) =
    ENNReal.ofReal (ell p H * tentHeight p a H s t i ^ 2 / tentEta p * (1 - |y|) *
      (1 + scaledR a H (t + tentHeight p a H s t i * y) i k) ^ (-3:ℝ)) := by
  set h := tentHeight p a H s t i with hdef
  have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
  have htent : tent t h (t + h*y) = h*(1-|y|) := by
    unfold tent
    have e1 : t + h*y - t = h*y := by ring
    rw [e1, abs_mul, abs_of_nonneg hh]
    rw [max_eq_right (by nlinarith [mul_nonneg hh (sub_nonneg.2 hy1)] : (0:ℝ) ≤ h - h*|y|)]
    ring
  have hobs : observationDensity p a H s t i (t + h*y, k) =
      ell p H / tentEta p * (h*(1-|y|)) * (1 + scaledR a H (t + h*y) i k) ^ (-3:ℝ) := by
    unfold observationDensity
    rw [if_pos ⟨hτ, hk⟩, htent]
  rw [hobs, ← ENNReal.ofReal_mul hh]
  congr 1
  ring

/-- C² criterion (L3, generic): if `x' = v` and `v' = A` on an open set with `A` continuous
there, then `x` is C² there with second derivative `A`. -/
theorem contDiffOn_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v A : ℝ → E} {U : Set ℝ} (hU : IsOpen U)
    (hx : ∀ u ∈ U, HasDerivAt x (v u) u) (hv : ∀ u ∈ U, HasDerivAt v (A u) u)
    (hA : ContinuousOn A U) :
    ContDiffOn ℝ 2 x U ∧ ∀ u ∈ U, deriv (deriv x) u = A u := by
  have hdx : EqOn (deriv x) v U := fun u hu => (hx u hu).deriv
  have hdv : EqOn (deriv v) A U := fun u hu => (hv u hu).deriv
  have hdiffx : DifferentiableOn ℝ x U :=
    fun u hu => (hx u hu).differentiableAt.differentiableWithinAt
  have hdiffv : DifferentiableOn ℝ v U :=
    fun u hu => (hv u hu).differentiableAt.differentiableWithinAt
  have hC1v : ContDiffOn ℝ 1 v U :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (0 : WithTop ℕ∞)) (f := v) hU).2
      ⟨hdiffv, fun h => absurd h (by simp), contDiffOn_zero.2 (hA.congr hdv)⟩
  have hC2 : ContDiffOn ℝ 2 x U :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : WithTop ℕ∞)) (f := x) hU).2
      ⟨hdiffx, fun h => absurd h (by simp), hC1v.congr hdx⟩
  refine ⟨hC2, fun u hu => ?_⟩
  have hev : deriv x =ᶠ[nhds u] v := Filter.eventually_of_mem (hU.mem_nhds hu) hdx
  rw [hev.deriv_eq]
  exact (hv u hu).deriv

/-- Global C² extension (L3, generic): a function that is C² on an open interval `(a,b)`
containing `[-1,1]` agrees with a globally C² function near every point of `[-1,1]`. -/
theorem exists_contDiff_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Z : ℝ → E) {a b : ℝ} (ha : a < -1) (hb : 1 < b) (hZ : ContDiffOn ℝ 2 Z (Ioo a b)) :
    ∃ X : ℝ → E, ContDiff ℝ 2 X ∧ ∀ y ∈ Icc (-1:ℝ) 1, X =ᶠ[nhds y] Z := by
  set ε : ℝ := min (-1-a) (b-1) / 2 with hε
  have hm1 : 0 < min (-1-a) (b-1) := lt_min (by linarith) (by linarith)
  have hεpos : 0 < ε := half_pos hm1
  have hεa : ε < -1-a := by
    have := min_le_left (-1-a) (b-1); rw [hε]; linarith
  have hεb : ε < b-1 := by
    have := min_le_right (-1-a) (b-1); rw [hε]; linarith
  let f : ContDiffBump (0:ℝ) := ⟨1+ε/3, 1+2*ε/3, by positivity, by linarith⟩
  refine ⟨fun y => f y • Z y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 1+ε
    · have hyI : y ∈ Ioo a b := by
        rw [Real.norm_eq_abs, abs_lt] at hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h1 : ContDiffAt ℝ 2 Z y := hZ.contDiffAt (isOpen_Ioo.mem_nhds hyI)
      exact f.contDiffAt.smul h1
    · have hzero : (fun z => f z • Z z) =ᶠ[nhds y] fun _ => (0:E) := by
        have hopen : IsOpen {z : ℝ | 1+2*ε/3 < ‖z‖} := isOpen_lt continuous_const continuous_norm
        have hyO : y ∈ {z : ℝ | 1+2*ε/3 < ‖z‖} := by
          show 1+2*ε/3 < ‖y‖
          push Not at hy; linarith
        filter_upwards [hopen.mem_nhds hyO] with z hz
        have hf0 : f z = 0 := by
          by_contra hne
          have hmem : z ∈ Function.support f := hne
          rw [f.support_eq, Metric.mem_ball, dist_zero_right] at hmem
          change ‖z‖ < 1+2*ε/3 at hmem
          have : 1+2*ε/3 < ‖z‖ := hz
          linarith
        simp [hf0]
      exact (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq hzero
  · intro y hy
    have hyn : ‖y‖ < 1+ε/3 := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have hopen : IsOpen {z : ℝ | ‖z‖ < 1+ε/3} := isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hyn] with z hz
    have hf1 : f z = 1 := by
      apply f.one_of_mem_closedBall
      show z ∈ Metric.closedBall (0:ℝ) (1+ε/3)
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.le
    simp [hf1]

/-- L3 (chord acceleration, C² form): for a pair of labels `i, l` of a valid full system, the
scaled relative position `τ ↦ x_i(τ/H) - x_l(τ/H)` is C² on `(0, Hs)` with second derivative
`(H²)⁻¹ (dimAccel_i - dimAccel_l)(τ/H)`; after the affine change `τ = t + h y` and a global C²
extension this gives a C² function `X` on `ℝ` equal to the chord near `[-1,1]`, with
`X'' (y) = h² (scaledAccel_i - scaledAccel_l)(t + h y)`. -/
theorem chord_C2_extension {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s t h : ℝ) (hH : 0 < H)
    (hs : s ∈ Icc 0 p.T) (hh : 0 < h) (hbase : Icc (t-h) (t+h) ⊆ Ioo 0 (H*s)) (i l : Fin n) :
    ∃ X : ℝ → Pos, ContDiff ℝ 2 X ∧ ∀ y ∈ Icc (-1:ℝ) 1,
      X y = full.paths.x ((t+h*y)/H) (full.embed i) - full.paths.x ((t+h*y)/H) (full.embed l) ∧
      deriv (deriv X) y = (h*h) • (scaledAccel p a H (t+h*y) i - scaledAccel p a H (t+h*y) l) := by
  obtain ⟨-, -, -, -, -, hσ, -, -, -⟩ := ha.valid
  set F := full.paths with hF
  set U : Set ℝ := Ioo 0 (H*s) with hU
  have hT : ∀ τ ∈ U, τ/H ∈ Ioo 0 p.T := by
    intro τ hτ
    refine ⟨div_pos hτ.1 hH, ?_⟩
    rw [div_lt_iff₀ hH]
    have := hτ.2
    nlinarith [hs.2]
  have hIcc : ∀ τ ∈ U, τ/H ∈ Icc 0 p.T := fun τ hτ => Ioo_subset_Icc_self (hT τ hτ)
  have hf : ∀ t ∈ Icc 0 p.T, ∀ k, F.f t k = 0 := fun t ht k => ((hfull.2 t ht).2.1 k).1
  have hxc : ∀ k, ContinuousOn (fun t => F.x t k) (Icc 0 p.T) := fun k => (hfull.1 k).1
  have hd : ∀ t ∈ Icc 0 p.T, ∀ k j : Fin p.N, k ≠ j → 0 < relR F t k j :=
    fun t ht k j hkj => (hfull.2 t ht).1 k j hkj
  have hv : ∀ t ∈ Icc 0 p.T, ∀ k, F.v t k = F.v 0 k + ∫ u in Icc 0 t, dimAccel p F u k :=
    fun t ht k => ((hfull.2 t ht).2.1 k).2.2
  have hdx : ∀ k : Fin p.N, ∀ u ∈ Ioo 0 p.T, HasDerivAt (fun w => F.x w k) (F.v u k) u := by
    intro k u hu
    have hW := ((hfull.2 u (Ioo_subset_Icc_self hu)).2.1 k).2.1
    exact hW.hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hvd : ∀ k : Fin p.N, ∀ u ∈ Ioo 0 p.T,
      HasDerivAt (fun w => F.v w k) (dimAccel p F u k) u :=
    fun k u hu => vel_hasDerivAt p hσ F k u hu hf hxc hd (fun t ht => hv t ht k)
  have hH2 : ∀ d1 d2 : Pos, H⁻¹ • (H⁻¹ • d1) - H⁻¹ • (H⁻¹ • d2) = (H^2)⁻¹ • (d1 - d2) := by
    intro d1 d2
    rw [← smul_sub, ← smul_sub, smul_smul, sq, mul_inv]
  have hacc : ∀ τ ∈ U, ∀ k : Fin n,
      scaledAccel p a H τ k = (H^2)⁻¹ • dimAccel p F (τ/H) (full.embed k) := by
    intro τ hτ k
    have ht := hIcc τ hτ
    unfold scaledAccel
    rw [dimAccel_prefix_eq p a F full.embed (τ/H) k
      (fun k' => ((hfull.2 (τ/H) ht).2.2 k').1)
      ((hfull.2 (τ/H) ht).2.2 k).2.2 ((hfull.2 (τ/H) ht).2.1 (full.embed k)).1]
  have hZx_d : ∀ τ ∈ U, HasDerivAt (fun w => F.x (w/H) (full.embed i) - F.x (w/H) (full.embed l))
      (H⁻¹ • (F.v (τ/H) (full.embed i) - F.v (τ/H) (full.embed l))) τ := by
    intro τ hτ
    have h2 : HasDerivAt (fun w : ℝ => w/H) H⁻¹ τ := by
      simpa [div_eq_inv_mul] using (hasDerivAt_id τ).div_const H
    have hk : ∀ k : Fin p.N, HasDerivAt (fun w => F.x (w/H) k) (H⁻¹ • F.v (τ/H) k) τ :=
      fun k => by
        have hc := HasDerivAt.scomp τ (hdx k (τ/H) (hT τ hτ)) h2
        exact hc
    rw [smul_sub]
    exact (hk (full.embed i)).sub (hk (full.embed l))
  have hZv_d : ∀ τ ∈ U, HasDerivAt (fun w => H⁻¹ • (F.v (w/H) (full.embed i) - F.v (w/H) (full.embed l)))
      ((H^2)⁻¹ • (dimAccel p F (τ/H) (full.embed i) - dimAccel p F (τ/H) (full.embed l))) τ := by
    intro τ hτ
    have h2 : HasDerivAt (fun w : ℝ => w/H) H⁻¹ τ := by
      simpa [div_eq_inv_mul] using (hasDerivAt_id τ).div_const H
    have hk : ∀ k : Fin p.N, HasDerivAt (fun w => H⁻¹ • F.v (w/H) k)
        (H⁻¹ • (H⁻¹ • dimAccel p F (τ/H) k)) τ :=
      fun k => by
        have hc := HasDerivAt.scomp τ (hvd k (τ/H) (hT τ hτ)) h2
        exact hc.const_smul H⁻¹
    have hfun : (fun w => H⁻¹ • (F.v (w/H) (full.embed i) - F.v (w/H) (full.embed l))) =
        (fun w => H⁻¹ • F.v (w/H) (full.embed i) - H⁻¹ • F.v (w/H) (full.embed l)) := by
      funext w; rw [smul_sub]
    rw [hfun, ← hH2]
    exact (hk (full.embed i)).sub (hk (full.embed l))
  have hdc : ∀ k : Fin p.N, ContinuousOn (fun τ => dimAccel p F (τ/H) k) U := fun k =>
    (dimAccel_continuousOn p hσ F hf hxc hd k).comp (continuousOn_id.div_const H)
      (fun τ hτ => Ioo_subset_Icc_self (hT τ hτ))
  have hAc : ContinuousOn (fun τ => (H^2)⁻¹ • (dimAccel p F (τ/H) (full.embed i) -
      dimAccel p F (τ/H) (full.embed l))) U :=
    by
      have hc := ((hdc (full.embed i)).sub (hdc (full.embed l))).const_smul ((H^2)⁻¹)
      exact hc
  obtain ⟨lo, hi, hlo, hhi⟩ : ∃ lo hi : ℝ, lo = (0-t)/h ∧ hi = (H*s-t)/h := ⟨_, _, rfl, rfl⟩
  have hlo1 : lo < -1 := by
    have hpos := (hbase ⟨le_refl (t-h), by linarith⟩).1
    rw [hlo, div_lt_iff₀ hh]; linarith
  have hhi1 : 1 < hi := by
    have hlt := (hbase ⟨by linarith, le_refl (t+h)⟩).2
    rw [hhi, lt_div_iff₀ hh]; linarith
  have hmap : ∀ y ∈ Ioo lo hi, t + h*y ∈ U := by
    intro y hy
    have h1 : (0-t)/h < y := hlo ▸ hy.1
    have h2 : y < (H*s-t)/h := hhi ▸ hy.2
    rw [div_lt_iff₀ hh] at h1
    rw [lt_div_iff₀ hh] at h2
    exact ⟨by linarith [mul_comm h y], by linarith [mul_comm h y]⟩
  have haff : ∀ y : ℝ, HasDerivAt (fun y => t + h*y) h y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul h).const_add t
  have hYx : ∀ y ∈ Ioo lo hi, HasDerivAt
      (fun y => F.x ((t+h*y)/H) (full.embed i) - F.x ((t+h*y)/H) (full.embed l))
      (h • (H⁻¹ • (F.v ((t+h*y)/H) (full.embed i) - F.v ((t+h*y)/H) (full.embed l)))) y := by
    intro y hy
    exact HasDerivAt.scomp y (hZx_d (t+h*y) (hmap y hy)) (haff y)
  have hYv : ∀ y ∈ Ioo lo hi, HasDerivAt
      (fun y => h • (H⁻¹ • (F.v ((t+h*y)/H) (full.embed i) - F.v ((t+h*y)/H) (full.embed l))))
      ((h*h) • ((H^2)⁻¹ • (dimAccel p F ((t+h*y)/H) (full.embed i) -
        dimAccel p F ((t+h*y)/H) (full.embed l)))) y := by
    intro y hy
    have h3 := HasDerivAt.const_smul h (HasDerivAt.scomp y (hZv_d (t+h*y) (hmap y hy)) (haff y))
    rw [smul_smul] at h3
    exact h3
  have hYA : ContinuousOn (fun y => (h*h) • ((H^2)⁻¹ • (dimAccel p F ((t+h*y)/H) (full.embed i) -
        dimAccel p F ((t+h*y)/H) (full.embed l)))) (Ioo lo hi) := by
    have hcomp : ContinuousOn (fun y : ℝ => t + h*y) (Ioo lo hi) :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hc := (hAc.comp hcomp (fun y hy => hmap y hy)).const_smul ((h*h))
    exact hc
  obtain ⟨hYC, hYd2⟩ := contDiffOn_two_of_hasDerivAt isOpen_Ioo hYx hYv hYA
  obtain ⟨X, hXC, hXeq⟩ := exists_contDiff_extension
    (fun y => F.x ((t+h*y)/H) (full.embed i) - F.x ((t+h*y)/H) (full.embed l)) hlo1 hhi1 hYC
  refine ⟨X, hXC, fun y hy => ⟨(hXeq y hy).self_of_nhds, ?_⟩⟩
  have hyI : y ∈ Ioo lo hi := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [((hXeq y hy).deriv).deriv_eq, hYd2 y hyI, hacc _ (hmap y hyI) i, hacc _ (hmap y hyI) l,
    smul_sub]

/-- The prefix mass of the full system is continuous on `[0, Hs]` (only continuity of the full
positions and distinctness, both part of `FullStress.Valid`, are used). -/
theorem prefixFullM_continuousOn {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (hfull : full.Valid p a) (H s : ℝ) (hH : 0 < H)
    (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ContinuousOn (fun τ => prefixFullM p a full H s τ i) (Icc 0 (H*s)) := by
  have hmaps : MapsTo (fun u : ℝ => u / H) (Icc 0 (H*s)) (Icc 0 p.T) := by
    intro u hu
    refine ⟨div_nonneg hu.1 hH.le, ?_⟩
    have h1 : u / H ≤ s := by
      rw [div_le_iff₀ hH]
      linarith [hu.2, mul_comm H s]
    exact h1.trans hs.2
  have hxk : ∀ k : Fin p.N, ContinuousOn (fun u : ℝ => full.paths.x (u/H) k) (Icc 0 (H*s)) :=
    fun k => ((hfull.1 k).1).comp (continuous_id.div_const H).continuousOn hmaps
  have hsc : ∀ j : Fin p.N, ContinuousOn (fun u => scaledR full.paths H u (full.embed i) j)
      (Icc 0 (H*s)) := by
    intro j
    unfold scaledR relR relX
    exact ((hxk (full.embed i)).sub (hxk j)).norm
  have hlc : ContinuousOn (fun u => localCountM full.paths H u (full.embed i)) (Icc 0 (H*s)) := by
    unfold localCountM
    refine contOn_finset_sum_gen _ (fun j u => (1 + scaledR full.paths H u (full.embed i) j) ^ (-3:ℝ)) _ ?_
    intro j
    have hc : ContinuousOn (fun u => 1 + scaledR full.paths H u (full.embed i) j) (Icc 0 (H*s)) :=
      continuousOn_const.add (hsc j)
    exact hc.rpow_const (fun u _ => Or.inl (ne_of_gt (by
      linarith [scaledR_nonneg full.paths H u (full.embed i) j])))
  refine hlc.congr (fun τ hτ => ?_)
  unfold prefixFullM
  rw [if_pos hτ]

/-- L3 (pointwise acceleration bound): where the labelled radius is at most `1/4`, the second
derivative of the chord is at most `C` times the prefix mass, in the affine variable. -/
theorem chord_accel_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s t h : ℝ) (hH : 0 < H)
    (hs : s ∈ Icc 0 p.T) (hh : 0 < h) (hbase : Icc (t-h) (t+h) ⊆ Ioo 0 (H*s)) (i l : Fin n)
    (C : ℝ)
    (hCb : ∀ H s τ, speedScale p H → s ∈ Icc 0 p.T → τ ∈ Icc 0 (H*s) →
      ∀ i j, scaledR a H τ i j ≤ 1/4 →
        ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖ ≤ C*ell p H*prefixFullM p a full H s τ i)
    (hspeed : speedScale p H) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1)
    (hr : scaledR a H (t+h*y) i l ≤ 1/4) :
    ‖(h*h) • (scaledAccel p a H (t+h*y) i - scaledAccel p a H (t+h*y) l)‖ ≤
      C * (ell p H * h^2) * prefixFullM p a full H s (t+h*y) i := by
  have hτ : t + h*y ∈ Icc 0 (H*s) := by
    have hI : t + h*y ∈ Icc (t-h) (t+h) := by
      constructor <;> nlinarith [hy.1, hy.2]
    exact (Ioo_subset_Icc_self (hbase hI))
  have hb := hCb H s (t+h*y) hspeed hs hτ i l hr
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hC' : 0 ≤ h*h := by positivity
  calc h*h * ‖scaledAccel p a H (t+h*y) i - scaledAccel p a H (t+h*y) l‖
      ≤ h*h * (C*ell p H*prefixFullM p a full H s (t+h*y) i) := mul_le_mul_of_nonneg_left hb hC'
    _ = C * (ell p H * h^2) * prefixFullM p a full H s (t+h*y) i := by ring

/-- L3 hint (generic): if `‖X''‖ ≤ K M` on `[b,d] ⊆ [-1,1]` and `∫_{[-1,1]} (1-|y|) M ≤ δ₀`,
then the weighted integral of `‖X''‖` over `[b,d]` is at most `K δ₀`. -/
theorem chord_hint_bound {X : ℝ → Pos} (hX : ContDiff ℝ 2 X) {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc (-1:ℝ) 1)) (hM0 : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ M y)
    {K δ0 b d : ℝ} (hK : 0 ≤ K)
    (hb : -1 ≤ b) (hbd : b < d) (hd : d ≤ 1)
    (hbound : ∀ y ∈ Icc b d, ‖deriv (deriv X) y‖ ≤ K * M y)
    (hbud : ∫ y in Icc (-1:ℝ) 1, (1-|y|) * M y ≤ δ0) :
    ∫ y in Icc b d, (1-|y|) * ‖deriv (deriv X) y‖ ≤ K * δ0 := by
  have hdd : Continuous (deriv (deriv X)) := by
    have h1 : ContDiff ℝ 1 (deriv X) := by
      have := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1+1) X from hX)).2.2
      exact this
    exact h1.continuous_deriv le_rfl
  have hcont1 : Continuous (fun y : ℝ => (1-|y|) * ‖deriv (deriv X) y‖) := by
    fun_prop
  have hI1 : IntegrableOn (fun y : ℝ => (1-|y|) * ‖deriv (deriv X) y‖) (Icc b d) :=
    hcont1.integrableOn_Icc
  have hMsub : IntegrableOn (fun y : ℝ => (1-|y|) * M y) (Icc (-1:ℝ) 1) :=
    ((continuous_const.sub continuous_abs).continuousOn.mul hM).integrableOn_compact isCompact_Icc
  have hsub : Icc b d ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc hb hd
  have hMsub' : IntegrableOn (fun y : ℝ => (1-|y|) * M y) (Icc b d) := hMsub.mono_set hsub
  calc ∫ y in Icc b d, (1-|y|) * ‖deriv (deriv X) y‖
      ≤ ∫ y in Icc b d, K * ((1-|y|) * M y) := by
        refine setIntegral_mono_on hI1 (hMsub'.const_mul K) measurableSet_Icc (fun y hy => ?_)
        have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1, hb], hy.2.trans hd⟩
        have hw : 0 ≤ 1 - |y| := by linarith
        calc (1-|y|) * ‖deriv (deriv X) y‖ ≤ (1-|y|) * (K * M y) :=
              mul_le_mul_of_nonneg_left (hbound y hy) hw
          _ = K * ((1-|y|) * M y) := by ring
    _ = K * ∫ y in Icc b d, (1-|y|) * M y := integral_const_mul K _
    _ ≤ K * ∫ y in Icc (-1:ℝ) 1, (1-|y|) * M y := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hMsub ?_ ?_) hK
        · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun y hy => ?_))
          have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hy.1], hy.2⟩
          have hw : 0 ≤ 1 - |y| := by linarith
          exact mul_nonneg hw (hM0 y hy)
        · exact Filter.Eventually.of_forall (fun y hy => hsub hy)
    _ ≤ K * δ0 := mul_le_mul_of_nonneg_left hbud hK

end RepulsiveChaos
