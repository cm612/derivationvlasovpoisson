module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Generic absolutely continuous calculus (part A of `STRESS-CHORD.md`)

Vector-valued absolute continuity from an integral representation, Lebesgue differentiation,
absolute continuity of `C¹` functions of an absolutely continuous curve, and the fundamental
theorem of calculus / integration by parts with explicit a.e. derivatives. Only Mathlib is used. -/

@[expose] public section
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

/-- If `f` is interval integrable on `[α, β]` (with `α ≤ β`), then `t ↦ ∫_α^t f` is absolutely continuous
(used through its real part `‖f‖`). -/
theorem integral_sub_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {α β x y : ℝ} (hγ : IntervalIntegrable γ volume α β) (hx : x ∈ uIcc α β)
    (hy : y ∈ uIcc α β) :
    (∫ s in α..x, γ s) - (∫ s in α..y, γ s) = ∫ s in y..x, γ s :=
  intervalIntegral.integral_interval_sub_left
    (hγ.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
    (hγ.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))

/-- (A1) A function with an integral representation `g t = g α + ∫_α^t γ` is absolutely continuous
(vector valued; `‖g x - g y‖ ≤ |G x - G y|` with `G = ∫ ‖γ‖` and `G` real AC). -/
theorem ac_of_integral_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g γ : ℝ → E} {α β : ℝ} (hαβ : α ≤ β) (hγ : IntervalIntegrable γ volume α β)
    (hg : ∀ t ∈ Icc α β, g t = g α + ∫ s in α..t, γ s) :
    AbsolutelyContinuousOnInterval g α β := by
  have hγn : IntervalIntegrable (fun s => ‖γ s‖) volume α β := hγ.norm
  have hGac := hγn.absolutelyContinuousOnInterval_intervalIntegral (c := α) left_mem_uIcc
  have hu : uIcc α β = Icc α β := uIcc_of_le hαβ
  have hdiff : ∀ x ∈ uIcc α β, ∀ y ∈ uIcc α β, g x - g y = ∫ s in y..x, γ s := by
    intro x hx y hy
    rw [hu] at hx hy
    rw [hg x hx, hg y hy, add_sub_add_left_eq_sub, integral_sub_interval hγ (by rw [hu]; exact hx)
      (by rw [hu]; exact hy)]
  have hdistG : ∀ x ∈ uIcc α β, ∀ y ∈ uIcc α β,
      dist (g x) (g y) ≤ dist (∫ s in α..x, ‖γ s‖) (∫ s in α..y, ‖γ s‖) := by
    intro x hx y hy
    have hGd : (∫ s in α..x, ‖γ s‖) - (∫ s in α..y, ‖γ s‖) = ∫ s in y..x, ‖γ s‖ :=
      integral_sub_interval hγn hx hy
    rw [dist_eq_norm, hdiff x hx y hy, Real.dist_eq, hGd]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  rw [absolutelyContinuousOnInterval_iff] at hGac ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hGac ε hε
  refine ⟨δ, hδ, fun E hE hsum => ?_⟩
  have hE1 : ∀ i ∈ Finset.range E.1, (E.2 i).1 ∈ uIcc α β ∧ (E.2 i).2 ∈ uIcc α β := hE.1
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (h E hE hsum)
  exact hdistG _ (hE1 i hi).1 _ (hE1 i hi).2

/-- (A2) Same hypotheses: `g' = γ` almost everywhere in the interior (Lebesgue differentiation,
`IntervalIntegrable.ae_hasDerivAt_integral`, and `g` agrees with the integral near interior points). -/
theorem hasDerivAt_ae_of_integral_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g γ : ℝ → E} {α β : ℝ} (hγ : IntervalIntegrable γ volume α β)
    (hg : ∀ t ∈ Icc α β, g t = g α + ∫ s in α..t, γ s) :
    ∀ᵐ t, t ∈ Ioo α β → HasDerivAt g (γ t) t := by
  filter_upwards [hγ.ae_hasDerivAt_integral] with t ht ht'
  have hmem : t ∈ uIcc α β := by
    rw [mem_uIcc]
    exact Or.inl ⟨ht'.1.le, ht'.2.le⟩
  have hd := ht hmem α left_mem_uIcc
  have hev : g =ᶠ[nhds t] fun x => g α + ∫ s in α..x, γ s := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with x hx
    exact hg x (Ioo_subset_Icc_self hx)
  exact (hd.const_add (g α)).congr_of_eventuallyEq hev

/-- (A3) `C¹` function of an AC curve with values in the open set where it is `C¹`: AC
(`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact` on the compact image, then
`LipschitzOnWith.comp_absolutelyContinuousOnInterval`). -/
theorem ac_comp_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {g : ℝ → E} {α β : ℝ} (hαβ : α ≤ β)
    (hg : AbsolutelyContinuousOnInterval g α β) (hmaps : ∀ t ∈ Icc α β, g t ∈ U) :
    AbsolutelyContinuousOnInterval (f ∘ g) α β := by
  have hu : uIcc α β = Icc α β := uIcc_of_le hαβ
  have hgc : ContinuousOn g (Icc α β) := by
    have := hg.continuousOn
    rwa [hu] at this
  have hK : IsCompact (g '' Icc α β) := isCompact_Icc.image_of_continuousOn hgc
  have hKU : g '' Icc α β ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmaps t ht
  have hloc : LocallyLipschitzOn U f := by
    intro x hx
    obtain ⟨K, t, ht, hL⟩ := ((hf x hx).contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := (hloc.mono hKU).exists_lipschitzOnWith_of_compact hK
  refine hL.comp_absolutelyContinuousOnInterval ?_ hg
  intro t ht
  rw [hu] at ht
  exact ⟨t, ht, rfl⟩

/-- Almost everywhere on `(α, β]`, the derivative of `f` is the given `u` when `f` has derivative `u`
on the interior. -/
theorem deriv_ae_eq_of_hasDerivAt {f u : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt f (u t) t) :
    ∀ᵐ t, t ∈ uIoc α β → deriv f t = u t := by
  filter_upwards [hd, Measure.ae_ne volume β] with t h1 h2 ht
  rw [uIoc_of_le hαβ] at ht
  exact (h1 ⟨ht.1, lt_of_le_of_ne ht.2 h2⟩).deriv

/-- (A4) FTC with an explicit a.e. derivative (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
and `deriv f = f'` a.e.). -/
theorem ac_ftc {f f' : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : AbsolutelyContinuousOnInterval f α β)
    (hd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt f (f' t) t) :
    IntervalIntegrable f' volume α β ∧ ∫ t in α..β, f' t = f β - f α := by
  have hcongr := deriv_ae_eq_of_hasDerivAt hαβ hd
  have hint : IntervalIntegrable f' volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).1 hf.intervalIntegrable_deriv
    refine h0.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hcongr] with t ht hI
    rw [uIoc_of_le hαβ] at ht
    exact ht hI
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_congr_ae hcongr]
  exact hf.integral_deriv_eq_sub

/-- (A5) Integration by parts for two AC functions with explicit a.e. derivatives. -/
theorem ac_ibp {f g f' g' : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : AbsolutelyContinuousOnInterval f α β) (hg : AbsolutelyContinuousOnInterval g α β)
    (hfd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt f (f' t) t)
    (hgd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt g (g' t) t) :
    IntervalIntegrable f' volume α β ∧ IntervalIntegrable g' volume α β ∧
      ∫ t in α..β, f t * g' t = f β * g β - f α * g α - ∫ t in α..β, f' t * g t := by
  obtain ⟨hfi, -⟩ := ac_ftc hαβ hf hfd
  obtain ⟨hgi, -⟩ := ac_ftc hαβ hg hgd
  refine ⟨hfi, hgi, ?_⟩
  have h1 : ∫ t in α..β, f t * g' t = ∫ t in α..β, f t * deriv g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [deriv_ae_eq_of_hasDerivAt hαβ hgd] with t ht hI
    rw [ht hI]
  have h2 : ∫ t in α..β, f' t * g t = ∫ t in α..β, deriv f t * g t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [deriv_ae_eq_of_hasDerivAt hαβ hfd] with t ht hI
    rw [ht hI]
  rw [h1, h2, hf.integral_mul_deriv_eq_deriv_mul hg]

/-- Integrability of a product `g · f · h` with `g` interval integrable and `f`, `h` continuous. -/
theorem intervalIntegrable_mid {f g h : ℝ → ℝ} {α β : ℝ} (hg : IntervalIntegrable g volume α β)
    (hf : ContinuousOn f (uIcc α β)) (hh : ContinuousOn h (uIcc α β)) :
    IntervalIntegrable (fun t => f t * g t * h t) volume α β :=
  (hg.continuousOn_mul (hf.mul hh)).congr (fun x _ => by simp only [Pi.mul_apply]; ring)

/-- Integrability of a product `g · f · h` with `g` interval integrable in the first slot. -/
theorem intervalIntegrable_left {f g h : ℝ → ℝ} {α β : ℝ} (hg : IntervalIntegrable g volume α β)
    (hf : ContinuousOn f (uIcc α β)) (hh : ContinuousOn h (uIcc α β)) :
    IntervalIntegrable (fun t => g t * f t * h t) volume α β :=
  (hg.mul_continuousOn (hf.mul hh)).congr (fun x _ => by simp only [Pi.mul_apply]; ring)

/-- (A6) The double integration by parts of TeX L1586: `m = μ`, `D` the weight, `z` the gap.
`∫ m D z'' = [m D z' - m' D z] + ∫ (m'' D z + m' D' z - m D' z')`. -/
theorem double_ibp {m m1 m2 D D1 z z1 z2 : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hm : AbsolutelyContinuousOnInterval m α β) (hm1 : AbsolutelyContinuousOnInterval m1 α β)
    (hD : AbsolutelyContinuousOnInterval D α β) (hz : AbsolutelyContinuousOnInterval z α β)
    (hz1 : AbsolutelyContinuousOnInterval z1 α β)
    (hmd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt m (m1 t) t)
    (hm1d : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt m1 (m2 t) t)
    (hDd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt D (D1 t) t)
    (hzd : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt z (z1 t) t)
    (hz1d : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt z1 (z2 t) t) :
    ∫ t in α..β, m t * D t * z2 t =
      (m β * D β * z1 β - m α * D α * z1 α) - (m1 β * D β * z β - m1 α * D α * z α)
        + ∫ t in α..β, (m2 t * D t * z t + m1 t * D1 t * z t - m t * D1 t * z1 t) := by
  have hmD : AbsolutelyContinuousOnInterval (fun t => m t * D t) α β := hm.mul hD
  have hm1D : AbsolutelyContinuousOnInterval (fun t => m1 t * D t) α β := hm1.mul hD
  have hd1 : ∀ᵐ t, t ∈ Ioo α β → HasDerivAt (fun t => m t * D t) (m1 t * D t + m t * D1 t) t := by
    filter_upwards [hmd, hDd] with t h1 h2 ht
    exact (h1 ht).mul (h2 ht)
  have hd2 : ∀ᵐ t, t ∈ Ioo α β →
      HasDerivAt (fun t => m1 t * D t) (m2 t * D t + m1 t * D1 t) t := by
    filter_upwards [hm1d, hDd] with t h1 h2 ht
    exact (h1 ht).mul (h2 ht)
  have E1 : ∫ t in α..β, m t * D t * z2 t =
      (m β * D β * z1 β - m α * D α * z1 α) - ∫ t in α..β, (m1 t * D t + m t * D1 t) * z1 t :=
    (ac_ibp hαβ hmD hz1 hd1 hz1d).2.2
  have E2 : ∫ t in α..β, m1 t * D t * z1 t =
      (m1 β * D β * z β - m1 α * D α * z α) - ∫ t in α..β, (m2 t * D t + m1 t * D1 t) * z t :=
    (ac_ibp hαβ hm1D hz hd2 hzd).2.2
  have cm : ContinuousOn m (uIcc α β) := hm.continuousOn
  have cm1 : ContinuousOn m1 (uIcc α β) := hm1.continuousOn
  have cD : ContinuousOn D (uIcc α β) := hD.continuousOn
  have cz : ContinuousOn z (uIcc α β) := hz.continuousOn
  have cz1 : ContinuousOn z1 (uIcc α β) := hz1.continuousOn
  have hD1 : IntervalIntegrable D1 volume α β := (ac_ftc hαβ hD hDd).1
  have hm2 : IntervalIntegrable m2 volume α β := (ac_ftc hαβ hm1 hm1d).1
  have i1 : IntervalIntegrable (fun t => m1 t * D t * z1 t) volume α β :=
    ((cm1.mul cD).mul cz1).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => m t * D1 t * z1 t) volume α β :=
    intervalIntegrable_mid hD1 cm cz1
  have i3 : IntervalIntegrable (fun t => m1 t * D1 t * z t) volume α β :=
    intervalIntegrable_mid hD1 cm1 cz
  have i4 : IntervalIntegrable (fun t => m2 t * D t * z t) volume α β :=
    intervalIntegrable_left hm2 cD cz
  have S1 : ∫ t in α..β, (m1 t * D t + m t * D1 t) * z1 t =
      (∫ t in α..β, m1 t * D t * z1 t) + ∫ t in α..β, m t * D1 t * z1 t := by
    simp_rw [add_mul]
    exact intervalIntegral.integral_add i1 i2
  have S2 : ∫ t in α..β, (m2 t * D t + m1 t * D1 t) * z t =
      (∫ t in α..β, m2 t * D t * z t) + ∫ t in α..β, m1 t * D1 t * z t := by
    simp_rw [add_mul]
    exact intervalIntegral.integral_add i4 i3
  have S3 : ∫ t in α..β, (m2 t * D t * z t + m1 t * D1 t * z t - m t * D1 t * z1 t) =
      (∫ t in α..β, m2 t * D t * z t) + (∫ t in α..β, m1 t * D1 t * z t)
        - ∫ t in α..β, m t * D1 t * z1 t := by
    rw [intervalIntegral.integral_sub (i4.add i3) i2, intervalIntegral.integral_add i4 i3]
  rw [E1, S1, E2, S2, S3]
  ring

end RepulsiveChaos.StressChord
