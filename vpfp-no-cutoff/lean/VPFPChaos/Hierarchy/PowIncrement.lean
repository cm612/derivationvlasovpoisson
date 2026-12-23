module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Group E1: the pointwise power increment (`pow_increment_le`)

Chain inequality behind `energy_inequality` (blueprint `HIERARCHY.md`, E1). If `a ≥ 0` is bounded measurable with
`a t - a s ≤ ∫_s^t F` for `s ≤ t` (`F` bounded measurable) and `ϖ > 0` is `C¹`, then
`a(t)^p ϖ(t) - a(s)^p ϖ(s) ≤ ∫_s^t (p a^{p-1} F ϖ + a^p ϖ')` for `p ≥ 1`.

Proof: a mesh `t_m = s + m h` gives a telescoping sum; each step is bounded by the tangent inequality for `x ↦ x^p`
(`rpow_tangent_le`). The mesh integrand `meshInt` is evaluated at the right endpoint in the `a`, `ϖ`, `F`
factors and at the left endpoint in the `a^p ϖ'` factor. As the mesh is refined, the integrand converges at every
continuity point of `a`; `a` has at most countably many discontinuities (`ae_continuousAt_of_inc`), so dominated
convergence applies.

Main declarations: `rpow_tangent_le`, `piece_le`, `ae_continuousAt_of_inc`, `meshInt`, `pow_increment_le`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open MeasureTheory Filter Topology Set

/-- Tangent-line inequality for `x ↦ x ^ p` on `[0, ∞)` with `p ≥ 1`: `A ^ p - B ^ p ≤ p A^{p-1} (A - B)`. -/
theorem rpow_tangent_le {p A B : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ p - B ^ p ≤ p * A ^ (p - 1) * (A - B) := by
  rcases hA.eq_or_lt with h0 | hpos
  · subst h0
    rcases hp.eq_or_lt with h1 | h1
    · subst h1
      norm_num
    · have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
      have h0q : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith)
      rw [h0p, h0q]
      have := Real.rpow_nonneg hB p
      nlinarith
  · have hs : (-1 : ℝ) ≤ B / A - 1 := by
      have := div_nonneg hB hpos.le
      linarith
    have key := one_add_mul_self_le_rpow_one_add hs hp
    have e1 : (1 + (B / A - 1) : ℝ) = B / A := by ring
    rw [e1, Real.div_rpow hB hpos.le] at key
    have hq : 0 < A ^ p := Real.rpow_pos_of_pos hpos p
    have key2 : (1 + p * (B / A - 1)) * A ^ p ≤ B ^ p := (le_div_iff₀ hq).1 key
    rw [Real.rpow_sub_one hpos.ne' p]
    have e2 : p * (A ^ p / A) * (A - B) = -(A ^ p * (p * (B / A - 1))) := by
      field_simp
      ring
    rw [e2]
    nlinarith

/-- One mesh step of the chain inequality: `A^p P - B^p Q ≤ p A^{p-1} P ΔF + B^p (P - Q)` when `A - B ≤ ΔF`. -/
theorem piece_le {p A B P Q ΔF : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hΔ : A - B ≤ ΔF) :
    A ^ p * P - B ^ p * Q ≤ p * A ^ (p - 1) * P * ΔF + B ^ p * (P - Q) := by
  have ht := rpow_tangent_le hp hA hB
  have hp0 : 0 ≤ p := by linarith
  have hnn : 0 ≤ p * A ^ (p - 1) * P := mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hA _)) hP
  have h1 : (A ^ p - B ^ p) * P ≤ (p * A ^ (p - 1) * (A - B)) * P := mul_le_mul_of_nonneg_right ht hP
  have h2 : (p * A ^ (p - 1) * P) * (A - B) ≤ (p * A ^ (p - 1) * P) * ΔF :=
    mul_le_mul_of_nonneg_left hΔ hnn
  nlinarith [h1, h2]

/-- A measurable function bounded by `C` on `(a, b]`, with `a ≤ b`, is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_of_bdd_Ioc {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ x ∈ Ioc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff, uIoc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact ae_of_all _ fun x hx => by
    rw [Real.norm_eq_abs]
    exact hC x hx

/-- A measurable function bounded by `C` everywhere is interval integrable on every interval. -/
theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) (by simp [uIoc]) hf.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hC x

/-- If `a(t) - a(s) ≤ ∫_s^t F` for `s ≤ t` and `F` is bounded measurable, then `a` is continuous almost everywhere.
The function `t ↦ a t - ∫_0^t F` is antitone, so its negative is monotone and has countably many discontinuities. -/
theorem ae_continuousAt_of_inc {a F : ℝ → ℝ} (hFm : Measurable F) {CF : ℝ} (hFb : ∀ t, |F t| ≤ CF)
    (hinc : ∀ s t, s ≤ t → a t - a s ≤ ∫ u in s..t, F u) :
    ∀ᵐ u ∂(volume : Measure ℝ), ContinuousAt a u := by
  have hFi : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y => intervalIntegrable_of_bdd hFm hFb x y
  have hanti : Antitone (fun t => a t - ∫ u in (0 : ℝ)..t, F u) := by
    intro x y hxy
    have h1 := hinc x y hxy
    have h2 := intervalIntegral.integral_interval_sub_left (hFi 0 y) (hFi 0 x) (μ := volume) (f := F)
    simp only
    linarith
  have hmono : Monotone (fun t => -(a t - ∫ u in (0 : ℝ)..t, F u)) := fun x y hxy => neg_le_neg (hanti hxy)
  have hcount := hmono.countable_not_continuousAt
  have hI : Continuous (fun t => ∫ u in (0 : ℝ)..t, F u) := intervalIntegral.continuous_primitive hFi 0
  filter_upwards [hcount.ae_notMem volume] with u hu
  have hc : ContinuousAt (fun t => -(a t - ∫ u in (0 : ℝ)..t, F u)) u := by
    by_contra h
    exact hu h
  have hc2 : ContinuousAt (fun t => -(-(a t - ∫ u in (0 : ℝ)..t, F u)) + ∫ u in (0 : ℝ)..t, F u) u :=
    hc.neg.add hI.continuousAt
  convert hc2 using 1
  funext t
  ring

/-- Right mesh point `s + m h`. -/
noncomputable def meshPt (s h : ℝ) (m : ℕ) : ℝ := s + h * m

/-- The right mesh point of `u` for the step `h`: `s + h ⌈(u - s)/h⌉`. -/
noncomputable def ceilPt (s h u : ℝ) : ℝ := s + h * ((⌈(u - s) / h⌉ : ℤ) : ℝ)

/-- Mesh integrand: on each mesh interval `(t_m, t_{m+1}]` it uses the right endpoint `t_{m+1}` in the factors
`p a^{p-1} ϖ`, and the left endpoint `t_m` in `a^p`, so that its integral over the interval is at least the mesh step. -/
noncomputable def meshInt (p : ℝ) (a F ϖ : ℝ → ℝ) (s h u : ℝ) : ℝ :=
  p * a (ceilPt s h u) ^ (p - 1) * ϖ (ceilPt s h u) * F u + a (ceilPt s h u - h) ^ p * deriv ϖ u

theorem meshPt_mono {s h : ℝ} (hh : 0 ≤ h) : Monotone (meshPt s h) := by
  intro m m' hmm
  unfold meshPt
  have : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have := mul_le_mul_of_nonneg_left this hh
  linarith

theorem ceilPt_bounds {s h : ℝ} (hh : 0 < h) (u : ℝ) : u ≤ ceilPt s h u ∧ ceilPt s h u < u + h := by
  unfold ceilPt
  have h1 : (u - s) / h ≤ ((⌈(u - s) / h⌉ : ℤ) : ℝ) := Int.le_ceil _
  have h2 : ((⌈(u - s) / h⌉ : ℤ) : ℝ) < (u - s) / h + 1 := Int.ceil_lt_add_one _
  have e : (u - s) / h * h = u - s := div_mul_cancel₀ _ hh.ne'
  have h1' := (div_le_iff₀ hh).1 h1
  have h2' := mul_lt_mul_of_pos_right h2 hh
  constructor
  · linarith
  · linarith

theorem ceil_of_piece {s h u : ℝ} (hh : 0 < h) (m : ℕ) (hu : u ∈ Ioc (meshPt s h m) (meshPt s h (m + 1))) :
    ⌈(u - s) / h⌉ = (m : ℤ) + 1 := by
  obtain ⟨hu1, hu2⟩ := hu
  unfold meshPt at hu1 hu2
  push_cast at hu2
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ hh]
    linarith
  · rw [div_le_iff₀ hh]
    linarith

theorem ceilPt_of_piece {s h u : ℝ} (hh : 0 < h) (m : ℕ) (hu : u ∈ Ioc (meshPt s h m) (meshPt s h (m + 1))) :
    ceilPt s h u = meshPt s h (m + 1) := by
  unfold ceilPt meshPt
  rw [ceil_of_piece hh m hu]
  push_cast
  ring

theorem ceil_range {s t h u : ℝ} {n : ℕ} (hh : 0 < h) (hN : h * ((n : ℝ) + 1) = t - s) (hu : u ∈ Ioc s t) :
    1 ≤ ⌈(u - s) / h⌉ ∧ ⌈(u - s) / h⌉ ≤ (n : ℤ) + 1 := by
  obtain ⟨hu1, hu2⟩ := hu
  have hpos : 0 < ⌈(u - s) / h⌉ := Int.ceil_pos.2 (div_pos (by linarith) hh)
  have hle : ⌈(u - s) / h⌉ ≤ (n : ℤ) + 1 := by
    rw [Int.ceil_le]
    push_cast
    rw [div_le_iff₀ hh]
    linarith
  exact ⟨by omega, hle⟩

theorem ceilPt_mem {s t h u : ℝ} {n : ℕ} (hh : 0 < h) (hN : h * ((n : ℝ) + 1) = t - s) (hu : u ∈ Ioc s t) :
    s ≤ ceilPt s h u - h ∧ ceilPt s h u ≤ t := by
  obtain ⟨h1, h2⟩ := ceil_range (n := n) hh hN hu
  have h1' : (1 : ℝ) ≤ ((⌈(u - s) / h⌉ : ℤ) : ℝ) := by exact_mod_cast h1
  have h2' : ((⌈(u - s) / h⌉ : ℤ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2
  unfold ceilPt
  have m1 := mul_nonneg hh.le (sub_nonneg.2 h1')
  have m2 := mul_le_mul_of_nonneg_left h2' hh.le
  constructor
  · linarith
  · linarith

theorem measurable_meshInt {p : ℝ} {a F ϖ : ℝ → ℝ} (haM : Measurable a) (hFm : Measurable F)
    (hϖ : ContDiff ℝ 1 ϖ) (s h : ℝ) : Measurable (meshInt p a F ϖ s h) := by
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := Measurable.of_discrete
  have hc : Measurable (fun u : ℝ => ceilPt s h u) := by
    unfold ceilPt
    exact measurable_const.add
      (measurable_const.mul (hcast.comp (Int.measurable_ceil.comp ((measurable_id.sub_const s).div_const h))))
  have hdc : Continuous (deriv ϖ) := hϖ.continuous_deriv (by norm_num)
  have hϖc : Continuous ϖ := hϖ.continuous
  unfold meshInt
  exact (((measurable_const.mul ((haM.comp hc).pow_const (p - 1))).mul (hϖc.measurable.comp hc)).mul hFm).add
    (((haM.comp (hc.sub_const h)).pow_const p).mul hdc.measurable)

/-- On the mesh interval `(t_m, t_{m+1}]` the mesh integral is computed explicitly. -/
theorem integral_meshInt_piece {p : ℝ} {a F ϖ : ℝ → ℝ} (hϖ : ContDiff ℝ 1 ϖ) (hFm : Measurable F) {CF : ℝ}
    (hFb : ∀ t, |F t| ≤ CF) {s h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∫ u in meshPt s h m..meshPt s h (m + 1), meshInt p a F ϖ s h u =
      p * a (meshPt s h (m + 1)) ^ (p - 1) * ϖ (meshPt s h (m + 1)) * (∫ u in meshPt s h m..meshPt s h (m + 1), F u)
        + a (meshPt s h m) ^ p * (ϖ (meshPt s h (m + 1)) - ϖ (meshPt s h m)) := by
  have hdc : Continuous (deriv ϖ) := hϖ.continuous_deriv (by norm_num)
  have hdϖ : ∀ x, HasDerivAt ϖ (deriv ϖ x) x := fun x => ((hϖ.differentiable (by norm_num)) x).hasDerivAt
  have hle : meshPt s h m ≤ meshPt s h (m + 1) := meshPt_mono hh.le (Nat.le_succ m)
  have hshift : meshPt s h (m + 1) - h = meshPt s h m := by
    unfold meshPt
    push_cast
    ring
  have hcongr : ∫ u in meshPt s h m..meshPt s h (m + 1), meshInt p a F ϖ s h u =
      ∫ u in meshPt s h m..meshPt s h (m + 1),
        ((p * a (meshPt s h (m + 1)) ^ (p - 1) * ϖ (meshPt s h (m + 1))) * F u
          + a (meshPt s h m) ^ p * deriv ϖ u) := by
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le hle] at hu
    unfold meshInt
    rw [ceilPt_of_piece hh m hu, hshift]
  rw [hcongr, intervalIntegral.integral_add
    ((intervalIntegrable_of_bdd hFm hFb _ _).const_mul (p * a (meshPt s h (m + 1)) ^ (p - 1) * ϖ (meshPt s h (m + 1))))
    ((hdc.intervalIntegrable _ _).const_mul (a (meshPt s h m) ^ p))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdϖ x) (hdc.intervalIntegrable _ _)]

/-- Pointwise bound of the mesh integrand on `(s, t]`. -/
theorem abs_meshInt_le {p : ℝ} (hp : 1 ≤ p) {a F ϖ : ℝ → ℝ} (ha0 : ∀ t, 0 ≤ a t) {Ca : ℝ} (hab : ∀ t, a t ≤ Ca)
    {CF : ℝ} (hFb : ∀ t, |F t| ≤ CF) {Bϖ Bd s t : ℝ} (hBϖ : ∀ x ∈ Icc s t, |ϖ x| ≤ Bϖ)
    (hBd : ∀ x ∈ Icc s t, |deriv ϖ x| ≤ Bd) {h : ℝ} {n : ℕ} (hh : 0 < h) (hN : h * ((n : ℝ) + 1) = t - s)
    {u : ℝ} (hu : u ∈ Ioc s t) :
    |meshInt p a F ϖ s h u| ≤ p * |Ca| ^ (p - 1) * Bϖ * CF + |Ca| ^ p * Bd := by
  obtain ⟨hX1, hX2⟩ := ceilPt_mem (n := n) hh hN hu
  have hX : ceilPt s h u ∈ Icc s t := ⟨by linarith, hX2⟩
  have hY : ceilPt s h u - h ∈ Icc s t := ⟨hX1, by linarith⟩
  have hp0 : 0 ≤ p := by linarith
  have hK : 0 ≤ |Ca| := abs_nonneg Ca
  have e1 : |a (ceilPt s h u) ^ (p - 1)| ≤ |Ca| ^ (p - 1) := by
    rw [abs_of_nonneg (Real.rpow_nonneg (ha0 _) _)]
    exact Real.rpow_le_rpow (ha0 _) (le_trans (hab _) (le_abs_self _)) (by linarith)
  have e2 : |ϖ (ceilPt s h u)| ≤ Bϖ := hBϖ _ hX
  have e3 : |F u| ≤ CF := hFb u
  have f1 : |p * a (ceilPt s h u) ^ (p - 1) * ϖ (ceilPt s h u) * F u| ≤ p * |Ca| ^ (p - 1) * Bϖ * CF := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0]
    have L1 : p * |a (ceilPt s h u) ^ (p - 1)| ≤ p * |Ca| ^ (p - 1) := mul_le_mul_of_nonneg_left e1 hp0
    have L2 : p * |a (ceilPt s h u) ^ (p - 1)| * |ϖ (ceilPt s h u)| ≤ p * |Ca| ^ (p - 1) * Bϖ :=
      mul_le_mul L1 e2 (abs_nonneg _) (mul_nonneg hp0 (Real.rpow_nonneg hK _))
    exact mul_le_mul L2 e3 (abs_nonneg _) (mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hK _)) (le_trans (abs_nonneg _) e2))
  have f2 : |a (ceilPt s h u - h) ^ p * deriv ϖ u| ≤ |Ca| ^ p * Bd := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (ha0 _) _)]
    have : a (ceilPt s h u - h) ^ p ≤ |Ca| ^ p :=
      Real.rpow_le_rpow (ha0 _) (le_trans (hab _) (le_abs_self _)) (by linarith)
    exact mul_le_mul this (hBd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) (Real.rpow_nonneg hK _)
  unfold meshInt
  exact le_trans (abs_add_le _ _) (add_le_add f1 f2)

/-- Pointwise convergence of the mesh integrand at a continuity point of `a`. -/
theorem tendsto_meshInt {p : ℝ} (hp : 1 ≤ p) {a F ϖ : ℝ → ℝ} (hϖ : ContDiff ℝ 1 ϖ) {s t : ℝ} (hst : s < t)
    {u : ℝ} (hcont : ContinuousAt a u) :
    Tendsto (fun n : ℕ => meshInt p a F ϖ s ((t - s) / ((n : ℝ) + 1)) u) atTop
      (𝓝 (p * a u ^ (p - 1) * F u * ϖ u + a u ^ p * deriv ϖ u)) := by
  have hh : ∀ n : ℕ, 0 < (t - s) / ((n : ℝ) + 1) := fun n => div_pos (sub_pos.2 hst) (by positivity)
  have hn : Tendsto (fun n : ℕ => (t - s) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t - s)
    rw [mul_zero] at h
    exact Tendsto.congr (fun n => by ring) h
  have hX : Tendsto (fun n : ℕ => ceilPt s ((t - s) / ((n : ℝ) + 1)) u) atTop (𝓝 u) := by
    have hup : Tendsto (fun n : ℕ => u + (t - s) / ((n : ℝ) + 1)) atTop (𝓝 u) := by
      have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)).add hn
      rw [add_zero] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (ceilPt_bounds (s := s) (hh n) u).1) (fun n => (ceilPt_bounds (s := s) (hh n) u).2.le)
  have hY : Tendsto (fun n : ℕ => ceilPt s ((t - s) / ((n : ℝ) + 1)) u - (t - s) / ((n : ℝ) + 1)) atTop (𝓝 u) := by
    have hlo : Tendsto (fun n : ℕ => u - (t - s) / ((n : ℝ) + 1)) atTop (𝓝 u) := by
      have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u)).sub hn
      rw [sub_zero] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => show u - (t - s) / ((n : ℝ) + 1) ≤ ceilPt s ((t - s) / ((n : ℝ) + 1)) u - (t - s) / ((n : ℝ) + 1) by
        linarith [(ceilPt_bounds (s := s) (hh n) u).1])
      (fun n => show ceilPt s ((t - s) / ((n : ℝ) + 1)) u - (t - s) / ((n : ℝ) + 1) ≤ u by
        linarith [(ceilPt_bounds (s := s) (hh n) u).2])
  have hϖc : ContinuousAt ϖ u := hϖ.continuous.continuousAt
  have hg1 : ContinuousAt (fun x => p * a x ^ (p - 1) * ϖ x) u :=
    (continuousAt_const.mul ((Real.continuousAt_rpow_const (a u) (p - 1) (Or.inr (by linarith))).comp hcont)).mul
      hϖc
  have hg2 : ContinuousAt (fun x => a x ^ p) u :=
    (Real.continuousAt_rpow_const (a u) p (Or.inr (by linarith))).comp hcont
  have T := ((hg1.tendsto.comp hX).mul_const (F u)).add ((hg2.tendsto.comp hY).mul_const (deriv ϖ u))
  have hlim : (p * a u ^ (p - 1) * ϖ u) * F u + a u ^ p * deriv ϖ u
      = p * a u ^ (p - 1) * F u * ϖ u + a u ^ p * deriv ϖ u := by ring
  rw [← hlim]
  exact T

/-- The telescoping mesh inequality for the uniform mesh with `n + 1` steps. -/
theorem mesh_ineq {p : ℝ} (hp : 1 ≤ p) {a F ϖ : ℝ → ℝ} (ha0 : ∀ t, 0 ≤ a t) {Ca : ℝ} (hab : ∀ t, a t ≤ Ca)
    {CF : ℝ} (hFm : Measurable F) (hFb : ∀ t, |F t| ≤ CF) (haM : Measurable a)
    (hinc : ∀ s t, s ≤ t → a t - a s ≤ ∫ u in s..t, F u) (hϖ : ContDiff ℝ 1 ϖ) (hϖ0 : ∀ t, 0 < ϖ t)
    {s t : ℝ} (hst : s < t) {Bϖ Bd : ℝ} (hBϖ : ∀ x ∈ Icc s t, |ϖ x| ≤ Bϖ)
    (hBd : ∀ x ∈ Icc s t, |deriv ϖ x| ≤ Bd) (n : ℕ) :
    a t ^ p * ϖ t - a s ^ p * ϖ s ≤ ∫ u in s..t, meshInt p a F ϖ s ((t - s) / ((n : ℝ) + 1)) u := by
  set h := (t - s) / ((n : ℝ) + 1) with hhdef
  have hh : 0 < h := div_pos (sub_pos.2 hst) (by positivity)
  have hN : h * ((n : ℝ) + 1) = t - s := by
    rw [hhdef]
    field_simp
  have hend : meshPt s h (n + 1) = t := by
    unfold meshPt
    push_cast
    linarith
  have hzero : meshPt s h 0 = s := by simp [meshPt]
  have hs_le : ∀ k, s ≤ meshPt s h k := fun k => by
    unfold meshPt
    have : (0 : ℝ) ≤ h * k := mul_nonneg hh.le (Nat.cast_nonneg k)
    linarith
  have ht_ge : ∀ k ≤ n + 1, meshPt s h k ≤ t := fun k hk => by
    rw [← hend]
    exact meshPt_mono hh.le hk
  have hbound : ∀ x ∈ Ioc s t, |meshInt p a F ϖ s h x| ≤ p * |Ca| ^ (p - 1) * Bϖ * CF + |Ca| ^ p * Bd :=
    fun x hx => abs_meshInt_le hp ha0 hab hFb hBϖ hBd hh hN hx
  have hpiece : ∀ m ∈ Finset.range (n + 1),
      a (meshPt s h (m + 1)) ^ p * ϖ (meshPt s h (m + 1)) - a (meshPt s h m) ^ p * ϖ (meshPt s h m)
        ≤ ∫ u in meshPt s h m..meshPt s h (m + 1), meshInt p a F ϖ s h u := by
    intro m _
    rw [integral_meshInt_piece hϖ hFm hFb hh m]
    exact piece_le hp (ha0 _) (ha0 _) (hϖ0 _).le (hinc _ _ (meshPt_mono hh.le (Nat.le_succ m)))
  have hsumle := Finset.sum_le_sum hpiece
  have hsum : ∑ m ∈ Finset.range (n + 1),
      (a (meshPt s h (m + 1)) ^ p * ϖ (meshPt s h (m + 1)) - a (meshPt s h m) ^ p * ϖ (meshPt s h m))
        = a (meshPt s h (n + 1)) ^ p * ϖ (meshPt s h (n + 1)) - a (meshPt s h 0) ^ p * ϖ (meshPt s h 0) :=
    Finset.sum_range_sub (fun m => a (meshPt s h m) ^ p * ϖ (meshPt s h m)) (n + 1)
  have hMI : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable (meshInt p a F ϖ s h) volume (meshPt s h k) (meshPt s h (k + 1)) := by
    intro k hk
    have hk' : k + 1 ≤ n + 1 := Finset.mem_range.1 hk
    exact intervalIntegrable_of_bdd_Ioc (measurable_meshInt haM hFm hϖ s h) (meshPt_mono hh.le (Nat.le_succ k))
      (fun x hx => hbound x ⟨lt_of_le_of_lt (hs_le k) hx.1, le_trans hx.2 (ht_ge (k + 1) hk')⟩)
  have hint := intervalIntegral.sum_integral_adjacent_intervals (f := meshInt p a F ϖ s h)
    (a := meshPt s h) (n := n + 1) (fun k hk => hMI k (Finset.mem_range.2 hk))
  rw [hzero, hend] at hint
  rw [hend, hzero] at hsum
  linarith [hsumle, hsum, hint]

/-- The mesh integrals converge to the integral of the chain-rule integrand (dominated convergence). -/
theorem tendsto_integral_meshInt {p : ℝ} (hp : 1 ≤ p) {a F ϖ : ℝ → ℝ} (ha0 : ∀ t, 0 ≤ a t)
    (haM : Measurable a) {Ca : ℝ} (hab : ∀ t, a t ≤ Ca) {CF : ℝ} (hFm : Measurable F) (hFb : ∀ t, |F t| ≤ CF)
    (hϖ : ContDiff ℝ 1 ϖ) {s t : ℝ} (hst : s < t) {Bϖ Bd : ℝ} (hBϖ : ∀ x ∈ Icc s t, |ϖ x| ≤ Bϖ)
    (hBd : ∀ x ∈ Icc s t, |deriv ϖ x| ≤ Bd) (hae : ∀ᵐ u ∂(volume : Measure ℝ), ContinuousAt a u) :
    Tendsto (fun n : ℕ => ∫ u in s..t, meshInt p a F ϖ s ((t - s) / ((n : ℝ) + 1)) u) atTop
      (𝓝 (∫ u in s..t, (p * a u ^ (p - 1) * F u * ϖ u + a u ^ p * deriv ϖ u))) := by
  simp only [intervalIntegral.integral_of_le hst.le]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => p * |Ca| ^ (p - 1) * Bϖ * CF + |Ca| ^ p * Bd) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (measurable_meshInt haM hFm hϖ s _).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    rw [Real.norm_eq_abs]
    exact abs_meshInt_le hp ha0 hab hFb hBϖ hBd (div_pos (sub_pos.2 hst) (by positivity)) (n := n)
      (div_mul_cancel₀ (t - s) (by positivity)) hu
  · exact integrableOn_const
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with u hcont
    exact fun _ => tendsto_meshInt hp hϖ hst hcont

/-- **Chain inequality for the `p`-th power** (blueprint E1, `pow_increment_le`). -/
theorem pow_increment_le (p : ℝ) (hp : 1 ≤ p) {a F : ℝ → ℝ} (ha0 : ∀ t, 0 ≤ a t) (haM : Measurable a)
    {Ca : ℝ} (hab : ∀ t, a t ≤ Ca) (hFm : Measurable F) {CF : ℝ} (hFb : ∀ t, |F t| ≤ CF)
    (hinc : ∀ s t, s ≤ t → a t - a s ≤ ∫ u in s..t, F u) {ϖ : ℝ → ℝ} (hϖ : ContDiff ℝ 1 ϖ) (hϖ0 : ∀ t, 0 < ϖ t) (s t : ℝ)
    (hst : s ≤ t) :
    a t ^ p * ϖ t - a s ^ p * ϖ s ≤ ∫ u in s..t, (p * a u ^ (p - 1) * F u * ϖ u + a u ^ p * deriv ϖ u) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hϖc : Continuous ϖ := hϖ.continuous
  have hdc : Continuous (deriv ϖ) := hϖ.continuous_deriv (by norm_num)
  obtain ⟨Bϖ, hBϖc⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn hϖc.continuousOn
  obtain ⟨Bd, hBdc⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn hdc.continuousOn
  have hBϖ : ∀ x ∈ Icc s t, |ϖ x| ≤ Bϖ := fun x hx => by simpa [Real.norm_eq_abs] using hBϖc x hx
  have hBd : ∀ x ∈ Icc s t, |deriv ϖ x| ≤ Bd := fun x hx => by simpa [Real.norm_eq_abs] using hBdc x hx
  have hae := ae_continuousAt_of_inc hFm hFb hinc
  have hmesh := mesh_ineq hp ha0 hab hFm hFb haM hinc hϖ hϖ0 hlt hBϖ hBd
  have hlim := tendsto_integral_meshInt hp ha0 haM hab hFm hFb hϖ hlt hBϖ hBd hae
  exact ge_of_tendsto hlim (Eventually.of_forall fun n => hmesh n)

end VPFPChaos.Hierarchy
end
