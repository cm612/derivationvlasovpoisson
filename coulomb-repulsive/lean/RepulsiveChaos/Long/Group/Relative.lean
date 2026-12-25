module
public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.Chord.Assemble
public import RepulsiveChaos.Stress.Chord.Paths
public import RepulsiveChaos.Long.Pure.Scales

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped Topology

/-- (GM1a) Residence side: a passage of duration `≥ θ h` with `h ≥ U` and `t ∈ [e1,e2]` contains a side of `t` of length `≥ θ U/2`.
Pure real: `inc_height_ge_unit`, `inc_longPassage_len`; one of `t - e1`, `e2 - t` is `≥ (e2-e1)/2`. -/
theorem residence_side {e1 e2 t U h : ℝ} (hU : 0 < U) (hUh : U ≤ h) (ht : t ∈ Icc e1 e2)
    (hdur : longTheta * h ≤ e2 - e1) :
    longTheta * U / 2 ≤ t - e1 ∨ longTheta * U / 2 ≤ e2 - t := by
  have hθ : 0 ≤ longTheta := by unfold longTheta; norm_num
  have hθU : longTheta * U ≤ longTheta * h := mul_le_mul_of_nonneg_left hUh hθ
  obtain ⟨ht1, ht2⟩ := ht
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [not_le] at h1 h2
  linarith

/-- Generic mean value bound (integral form) for `g = f'` with `f` and `g` differentiable on the open interval. -/
theorem mean_bound_core {α β : ℝ} (hαβ : α < β) (f g g' : ℝ → Pos)
    (hfc : ContinuousOn f (Icc α β)) (hfd : ∀ x ∈ Ioo α β, HasDerivAt f (g x) x)
    (hgc : ContinuousOn g (Icc α β)) (hgd : ∀ x ∈ Ioo α β, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Icc α β)) (h2 : ‖f β - f α‖ ≤ 2) {u : ℝ} (hu : u ∈ Icc α β) :
    ‖g u‖ ≤ 2 / (β - α) + ∫ x in Icc α β, ‖g' x‖ := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hUI : UniqueDiffOn ℝ (Icc α β) := uniqueDiffOn_Icc hαβ
  have hgint : IntervalIntegrable g volume α β := hgc.intervalIntegrable_of_Icc hαβ.le
  have hfint : ∫ x in α..β, g x = f β - f α :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ.le hfc
      (fun x hx => hfd x hx) hgint
  have hg'int : IntervalIntegrable (fun t => ‖g' t‖) volume α β :=
    (hg'c.norm).intervalIntegrable_of_Icc hαβ.le
  have hK : ∫ t in α..β, ‖g' t‖ = ∫ x in Icc α β, ‖g' x‖ := by
    rw [intervalIntegral.integral_of_le hαβ.le, integral_Icc_eq_integral_Ioc]
  have key : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, x ≤ y → ‖g y - g x‖ ≤ ∫ t in α..β, ‖g' t‖ := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc α β := Icc_subset_Icc hx.1 hy.2
    have hFTC : ∫ t in x..y, g' t = g y - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy (hgc.mono hsub)
        (fun t ht => hgd t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
        ((hg'c.mono hsub).intervalIntegrable_of_Icc hxy)
    rw [← hFTC]
    calc ‖∫ t in x..y, g' t‖ ≤ ∫ t in x..y, ‖g' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxy
      _ ≤ ∫ t in α..β, ‖g' t‖ :=
          intervalIntegral.integral_mono_interval hx.1 hxy hy.2
            (Filter.Eventually.of_forall fun t => norm_nonneg _) hg'int
  have hpair : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, ‖g y - g x‖ ≤ ∫ t in α..β, ‖g' t‖ := by
    intro x hx y hy
    rcases le_total x y with h | h
    · exact key x hx y hy h
    · rw [norm_sub_rev]
      exact key y hy x hx h
  have hgu : g u = (β - α)⁻¹ • (f β - f α) + (β - α)⁻¹ • (∫ x in α..β, (g u - g x)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hgint, intervalIntegral.integral_const, hfint]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hβα.ne', one_smul]
    abel
  have hnorm_f : ‖(β - α)⁻¹ • (f β - f α)‖ ≤ 2 / (β - α) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβα)]
    calc (β - α)⁻¹ * ‖f β - f α‖ ≤ (β - α)⁻¹ * 2 := by gcongr
      _ = 2 / (β - α) := by ring
  have hint_bound : ‖∫ x in α..β, (g u - g x)‖ ≤ (β - α) * ∫ t in α..β, ‖g' t‖ := by
    calc ‖∫ x in α..β, (g u - g x)‖ ≤ ∫ x in α..β, ‖g u - g x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hαβ.le
      _ ≤ ∫ x in α..β, ∫ t in α..β, ‖g' t‖ :=
          intervalIntegral.integral_mono_on hαβ.le
            ((continuousOn_const.sub hgc).norm.intervalIntegrable_of_Icc hαβ.le)
            intervalIntegrable_const
            (fun x hx => hpair x hx u hu)
      _ = (β - α) * ∫ t in α..β, ‖g' t‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hnorm_int : ‖(β - α)⁻¹ • (∫ x in α..β, (g u - g x))‖ ≤ ∫ t in α..β, ‖g' t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβα)]
    calc (β - α)⁻¹ * ‖∫ x in α..β, (g u - g x)‖ ≤ (β - α)⁻¹ * ((β - α) * ∫ t in α..β, ‖g' t‖) := by
          gcongr
      _ = ∫ t in α..β, ‖g' t‖ := by rw [← mul_assoc, inv_mul_cancel₀ hβα.ne', one_mul]
  calc ‖g u‖ = ‖(β - α)⁻¹ • (f β - f α) + (β - α)⁻¹ • (∫ x in α..β, (g u - g x))‖ :=
        congrArg (fun z => ‖z‖) hgu
    _ ≤ ‖(β - α)⁻¹ • (f β - f α)‖ + ‖(β - α)⁻¹ • (∫ x in α..β, (g u - g x))‖ := norm_add_le _ _
    _ ≤ 2 / (β - α) + ∫ t in α..β, ‖g' t‖ := add_le_add hnorm_f hnorm_int
    _ = 2 / (β - α) + ∫ x in Icc α β, ‖g' x‖ := by rw [hK]



/-- (GM1b) Mean value for a `C²` vector function: if `‖f β - f α‖ ≤ 2` then `‖f' u‖ ≤ 2/(β-α) + ∫_α^β ‖f''‖` for `u ∈ [α,β]`.
Used with `f = relX` scaled (so `‖f‖ = r ≤ 1`), `f' = W`, `f'' = ` relative acceleration. -/
theorem derivative_mean_bound {α β : ℝ} (hαβ : α < β) (f : ℝ → Pos) (hf : ContDiffOn ℝ 2 f (Icc α β))
    (h2 : ‖f β - f α‖ ≤ 2) {u : ℝ} (hu : u ∈ Icc α β) :
    ‖derivWithin f (Icc α β) u‖ ≤ 2 / (β - α) +
      ∫ x in Icc α β, ‖derivWithin (derivWithin f (Icc α β)) (Icc α β) x‖ := by
  have hUI : UniqueDiffOn ℝ (Icc α β) := uniqueDiffOn_Icc hαβ
  have hgC : ContDiffOn ℝ 1 (derivWithin f (Icc α β)) (Icc α β) := hf.derivWithin hUI (by norm_num)
  have hfd : ∀ x ∈ Ioo α β, HasDerivAt f (derivWithin f (Icc α β) x) x := by
    intro x hx
    have hn : Icc α β ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hda : DifferentiableAt ℝ f x := (hf.differentiableOn (by norm_num)).differentiableAt hn
    have he : deriv f x = derivWithin f (Icc α β) x := (derivWithin_of_mem_nhds hn).symm
    have h := hda.hasDerivAt
    rwa [he] at h
  have hgd : ∀ x ∈ Ioo α β, HasDerivAt (derivWithin f (Icc α β))
      (derivWithin (derivWithin f (Icc α β)) (Icc α β) x) x := by
    intro x hx
    have hn : Icc α β ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hda : DifferentiableAt ℝ (derivWithin f (Icc α β)) x :=
      (hgC.differentiableOn (by norm_num)).differentiableAt hn
    have he : deriv (derivWithin f (Icc α β)) x = derivWithin (derivWithin f (Icc α β)) (Icc α β) x :=
      (derivWithin_of_mem_nhds hn).symm
    have h := hda.hasDerivAt
    rwa [he] at h
  exact mean_bound_core hαβ f (derivWithin f (Icc α β)) (derivWithin (derivWithin f (Icc α β)) (Icc α β))
    hf.continuousOn hfd hgC.continuousOn hgd (hgC.continuousOn_derivWithin hUI le_rfl) h2 hu


/-- Integrability of `u ↦ tent t h u · prefixFullM(u)`: continuous on `[0,Hs]` and zero outside. -/
theorem tentM_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (hfull : full.Valid p a) (H s t h : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    Integrable (fun u => tent t h u * prefixFullM p a full H s u i) := by
  have hcont : ContinuousOn (fun u => tent t h u * prefixFullM p a full H s u i) (Icc 0 (H*s)) := by
    refine ContinuousOn.mul ?_ (prefixFullM_continuousOn p a full hfull H s hH hs i)
    unfold tent
    fun_prop
  have hIO : IntegrableOn (fun u => tent t h u * prefixFullM p a full H s u i) (Icc 0 (H*s)) :=
    ContinuousOn.integrableOn_compact isCompact_Icc hcont
  have hind : (fun u => tent t h u * prefixFullM p a full H s u i) =
      (Icc 0 (H*s)).indicator (fun u => tent t h u * prefixFullM p a full H s u i) := by
    funext u
    by_cases hu : u ∈ Icc 0 (H*s)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      unfold prefixFullM
      simp [hu]
  rw [hind]
  exact (integrable_indicator_iff measurableSet_Icc).2 hIO

/-- FTC bound: `‖g b - g a‖ ≤ ∫_{[a,b]} ‖g'‖` when `g` is differentiable on `(a,b)` with continuous derivative. -/
theorem norm_sub_le_int {g : ℝ → Pos} {g' : ℝ → Pos} {a b : ℝ} (hab : a ≤ b)
    (hgc : ContinuousOn g (Icc a b)) (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hg'c : ContinuousOn g' (Icc a b)) :
    ‖g b - g a‖ ≤ ∫ x in Icc a b, ‖g' x‖ := by
  have hint : IntervalIntegrable g' volume a b := hg'c.intervalIntegrable_of_Icc hab
  have hFTC : ∫ x in a..b, g' x = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hgc (fun x hx => hgd x hx) hint
  rw [← hFTC, intervalIntegral.integral_of_le hab]
  calc ‖∫ x in Ioc a b, g' x‖ ≤ ∫ x in Ioc a b, ‖g' x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in Icc a b, ‖g' x‖ := integral_Icc_eq_integral_Ioc.symm

/-- Regularity of a relative position on a window `[t-h,t+h]` inside the open time domain: continuity, derivative `scaledW`,
second derivative the scaled acceleration difference (from `chord_C2_extension` and `path_regularity`). -/
theorem relX_chord_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s t h : ℝ) (hspeed : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hh : 0 < h) (hbase : Icc (t-h) (t+h) ⊆ Ioo 0 (H*s)) (i j : Fin n) :
    ContinuousOn (fun τ => relX a (τ/H) i j) (Icc (t-h) (t+h)) ∧
    (∀ τ ∈ Ioo (t-h) (t+h), HasDerivAt (fun τ => relX a (τ/H) i j) (scaledW a H τ i j) τ) ∧
    (∀ τ ∈ Ioo (t-h) (t+h),
      HasDerivAt (fun τ => scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) τ) ∧
    ContinuousOn (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) (Icc (t-h) (t+h)) := by
  have hH : 0 < H := StressChord.speedScale_pos hspeed
  obtain ⟨X, hXC, hXeq⟩ := chord_C2_extension p a ha full hfull H s t h hH hs hh hbase i j
  set φ : ℝ → ℝ := fun τ => (τ - t)/h with hφdef
  have hφc : Continuous φ := by rw [hφdef]; fun_prop
  have hmemφ : ∀ τ ∈ Icc (t-h) (t+h), φ τ ∈ Icc (-1:ℝ) 1 := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rw [hφdef]
      show -1 ≤ (τ - t)/h
      rw [le_div_iff₀ hh]; linarith [hτ.1]
    · rw [hφdef]
      show (τ - t)/h ≤ 1
      rw [div_le_iff₀ hh]; linarith [hτ.2]
  have hφt : ∀ τ, t + h * φ τ = τ := by
    intro τ
    rw [hφdef]
    field_simp
    ring
  have hτeq : ∀ τ ∈ Icc (t-h) (t+h), relX a (τ/H) i j = X (φ τ) := by
    intro τ hτ
    have hT : τ / H ∈ Icc 0 p.T := by
      have hτs := hbase hτ
      refine ⟨div_nonneg hτs.1.le hH.le, ?_⟩
      have h1 : τ / H ≤ s := by
        rw [div_le_iff₀ hH]; nlinarith [hτs.2]
      exact h1.trans hs.2
    obtain ⟨hX1, -⟩ := hXeq (φ τ) (hmemφ τ hτ)
    rw [hX1, hφt τ]
    have hx := (hfull.2 (τ/H) hT).2.2
    unfold relX
    rw [(hx i).1, (hx j).1]
  have hregs := StressChord.path_regularity p a ha hspeed hs
  have hXd : ∀ y, HasDerivAt X (deriv X y) y := fun y =>
    ((hXC.differentiable (by norm_num)) y).hasDerivAt
  have hD1 : ContDiff ℝ 1 (deriv X) := ContDiff.deriv' (n := 1) (by exact_mod_cast hXC)
  have hDd : Differentiable ℝ (deriv X) := hXC.differentiable_deriv_two
  have hDc : Continuous (deriv (deriv X)) := hD1.continuous_deriv le_rfl
  have hφd : ∀ τ, HasDerivAt φ (1/h) τ := by
    intro τ
    have := ((hasDerivAt_id τ).sub_const t).div_const h
    simpa [hφdef] using this
  have hBd : ∀ τ ∈ Ioo (t-h) (t+h), HasDerivAt (fun τ => relX a (τ/H) i j) (scaledW a H τ i j) τ := by
    intro τ hτ
    have h0 : τ ∈ Ioo 0 (H*s) := hbase ⟨hτ.1.le, hτ.2.le⟩
    have hxi := (hregs i).2.2.2.1 τ h0
    have hxj := (hregs j).2.2.2.1 τ h0
    have := hxi.sub hxj
    unfold relX scaledW
    exact this
  have hWgen : ∀ τ ∈ Ioo (t-h) (t+h),
      scaledW a H τ i j = (1/h) • deriv X (φ τ) := by
    intro τ hτ
    have hfX : HasDerivAt (fun τ => X (φ τ)) ((1/h) • deriv X (φ τ)) τ :=
      (hXd (φ τ)).scomp τ (hφd τ)
    have hfE : (fun τ => relX a (τ/H) i j) =ᶠ[nhds τ] (fun τ => X (φ τ)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ)
        (fun τ' hτ' => hτeq τ' ⟨hτ'.1.le, hτ'.2.le⟩)
    exact (hBd τ hτ).unique (hfX.congr_of_eventuallyEq hfE)
  have hacc : ∀ τ ∈ Icc (t-h) (t+h),
      deriv (deriv X) (φ τ) = (h*h) • (scaledAccel p a H τ i - scaledAccel p a H τ j) := by
    intro τ hτ
    have := (hXeq (φ τ) (hmemφ τ hτ)).2
    rw [hφt τ] at this
    exact this
  refine ⟨?_, hBd, ?_, ?_⟩
  · exact (hXC.continuous.comp hφc).continuousOn.congr (fun τ hτ => hτeq τ hτ)
  · intro τ hτ
    have hWE : (fun τ => scaledW a H τ i j) =ᶠ[nhds τ] (fun τ' => (1/h) • deriv X (φ τ')) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) (fun τ' hτ' => hWgen τ' hτ')
    have hcomp : HasDerivAt (fun τ' => deriv X (φ τ')) ((1/h) • deriv (deriv X) (φ τ)) τ :=
      (hDd (φ τ)).hasDerivAt.scomp τ (hφd τ)
    have hcomp2 : HasDerivAt (fun τ' => (1/h) • deriv X (φ τ')) ((1/h) • ((1/h) • deriv (deriv X) (φ τ))) τ :=
      HasDerivAt.const_smul (1/h) hcomp
    have hder := hcomp2.congr_of_eventuallyEq hWE
    have hτI : τ ∈ Icc (t-h) (t+h) := ⟨hτ.1.le, hτ.2.le⟩
    rw [hacc τ hτI, smul_smul, smul_smul] at hder
    have hc : (1/h) * (1/h) * (h*h) = (1:ℝ) := by field_simp
    rw [hc, one_smul] at hder
    exact hder
  · have hc1 : Continuous (fun τ : ℝ => (h*h)⁻¹ • deriv (deriv X) (φ τ)) :=
      (hDc.comp hφc).const_smul ((h*h)⁻¹)
    have hcont : ContinuousOn (fun τ => (h*h)⁻¹ • deriv (deriv X) (φ τ)) (Icc (t-h) (t+h)) :=
      hc1.continuousOn
    refine hcont.congr ?_
    intro τ hτ
    simp only
    rw [hacc τ hτ, inv_smul_smul₀ (mul_self_ne_zero.2 hh.ne')]

/-- Integral of the scaled relative acceleration over a subinterval of the tent: with `tent ≥ U/2` there and the tent
budget `ell ∫ tent·M ≤ negativeLimit`, `∫ ‖acc‖ ≤ Cf · (2/U) · negativeLimit`. -/
theorem acc_integral_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (hfull : full.Valid p a) (H s c0 hh0 U Cf lo hi : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n)
    (hell : 0 < ell p H) (hU : 0 < U) (hCf : 0 < Cf) (hlohi : lo ≤ hi)
    (htent : ∀ τ ∈ Icc lo hi, U/2 ≤ tent c0 hh0 τ)
    (hcont : ContinuousOn (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) (Icc lo hi))
    (hforce : ∀ τ ∈ Icc lo hi,
      ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖ ≤ Cf * ell p H * prefixFullM p a full H s τ i)
    (hbud : ell p H * (∫ u, tent c0 hh0 u * prefixFullM p a full H s u i) ≤ negativeLimit p) :
    ∫ x in Icc lo hi, ‖scaledAccel p a H x i - scaledAccel p a H x j‖ ≤ Cf * (2/U) * negativeLimit p := by
  have hint := tentM_integrable p a full hfull H s c0 hh0 hH hs i
  have hMnn : ∀ u, 0 ≤ tent c0 hh0 u * prefixFullM p a full H s u i := fun u =>
    mul_nonneg (le_max_left _ _) (prefixFullM_nonneg p a full H s u i)
  have hc : 0 ≤ Cf * ell p H * (2/U) := by positivity
  have hstep : ∀ τ ∈ Icc lo hi, ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖ ≤
      (Cf * ell p H * (2/U)) * (tent c0 hh0 τ * prefixFullM p a full H s τ i) := by
    intro τ hτ
    have hP : 0 ≤ prefixFullM p a full H s τ i := prefixFullM_nonneg p a full H s τ i
    have h2 : (U/2) * prefixFullM p a full H s τ i ≤ tent c0 hh0 τ * prefixFullM p a full H s τ i :=
      mul_le_mul_of_nonneg_right (htent τ hτ) hP
    have h3 : prefixFullM p a full H s τ i ≤ (2/U) * (tent c0 hh0 τ * prefixFullM p a full H s τ i) := by
      have hUne : U ≠ 0 := hU.ne'
      calc prefixFullM p a full H s τ i = (2/U) * ((U/2) * prefixFullM p a full H s τ i) := by
            field_simp
        _ ≤ (2/U) * (tent c0 hh0 τ * prefixFullM p a full H s τ i) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    calc ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖
        ≤ Cf * ell p H * prefixFullM p a full H s τ i := hforce τ hτ
      _ ≤ Cf * ell p H * ((2/U) * (tent c0 hh0 τ * prefixFullM p a full H s τ i)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (Cf * ell p H * (2/U)) * (tent c0 hh0 τ * prefixFullM p a full H s τ i) := by ring
  have hI1 : ∫ x in Icc lo hi, ‖scaledAccel p a H x i - scaledAccel p a H x j‖ ≤
      ∫ x in Icc lo hi, (Cf * ell p H * (2/U)) * (tent c0 hh0 x * prefixFullM p a full H s x i) :=
    setIntegral_mono_on (ContinuousOn.integrableOn_compact isCompact_Icc hcont.norm)
      (hint.const_mul _).integrableOn measurableSet_Icc (fun x hx => hstep x hx)
  have hI2 : ∫ x in Icc lo hi, (Cf * ell p H * (2/U)) * (tent c0 hh0 x * prefixFullM p a full H s x i) ≤
      ∫ x, (Cf * ell p H * (2/U)) * (tent c0 hh0 x * prefixFullM p a full H s x i) :=
    setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun x => mul_nonneg hc (hMnn x))
  have hI3 : ∫ x, (Cf * ell p H * (2/U)) * (tent c0 hh0 x * prefixFullM p a full H s x i) =
      (Cf * (2/U)) * (ell p H * ∫ x, tent c0 hh0 x * prefixFullM p a full H s x i) := by
    rw [integral_const_mul]
    ring
  have hfin : (Cf * (2/U)) * (ell p H * ∫ x, tent c0 hh0 x * prefixFullM p a full H s x i) ≤
      Cf * (2/U) * negativeLimit p :=
    mul_le_mul_of_nonneg_left hbud (by positivity)
  linarith

/-- Residence bound for the relative velocity: on an interval `[α,β]` inside the chord window with `scaledR ≤ 1` at both
ends, `‖scaledW u‖ ≤ 2/(β-α) + ∫_{[α,β]} ‖acc‖` (the mean value bound, GM1b). -/
theorem residence_W_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s t h : ℝ) (hspeed : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hh : 0 < h) (hbase : Icc (t-h) (t+h) ⊆ Ioo 0 (H*s)) (i j : Fin n)
    (α β : ℝ) (hαβ : α < β) (hsub : Icc α β ⊆ Ioo (t-h) (t+h))
    (hα : scaledR a H α i j ≤ 1) (hβ : scaledR a H β i j ≤ 1) {u : ℝ} (hu : u ∈ Icc α β) :
    ‖scaledW a H u i j‖ ≤ 2/(β - α) +
      ∫ x in Icc α β, ‖scaledAccel p a H x i - scaledAccel p a H x j‖ := by
  obtain ⟨hC, hD, hDD, hAc⟩ := relX_chord_facts p a ha full hfull H s t h hspeed hs hh hbase i j
  have hfc : ContinuousOn (fun τ => relX a (τ/H) i j) (Icc α β) :=
    hC.mono (fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩)
  have hfd : ∀ x ∈ Ioo α β, HasDerivAt (fun τ => relX a (τ/H) i j) (scaledW a H x i j) x :=
    fun x hx => hD x (hsub ⟨hx.1.le, hx.2.le⟩ |> fun h1 => ⟨h1.1, h1.2⟩)
  have hgc : ContinuousOn (fun τ => scaledW a H τ i j) (Icc α β) := by
    intro x hx
    exact (hDD x (by
      obtain ⟨h1, h2⟩ := hsub hx
      exact ⟨h1, h2⟩)).continuousAt.continuousWithinAt
  have hgd : ∀ x ∈ Ioo α β, HasDerivAt (fun τ => scaledW a H τ i j)
      (scaledAccel p a H x i - scaledAccel p a H x j) x :=
    fun x hx => hDD x ⟨(hsub ⟨hx.1.le, hx.2.le⟩).1, (hsub ⟨hx.1.le, hx.2.le⟩).2⟩
  have hg'c : ContinuousOn (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) (Icc α β) :=
    hAc.mono (fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩)
  have hn : ‖relX a (β/H) i j - relX a (α/H) i j‖ ≤ 2 := by
    have hb : ‖relX a (β/H) i j‖ ≤ 1 := hβ
    have hA : ‖relX a (α/H) i j‖ ≤ 1 := hα
    exact (norm_sub_le _ _).trans (by linarith)
  exact mean_bound_core hαβ (fun τ => relX a (τ/H) i j) (fun τ => scaledW a H τ i j)
    (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) hfc hfd hgc hgd hg'c hn hu

/-- The chord window `[t-U/200, t+U/200]` lies inside `(0,Hs)` when the cell extension does (cell length `U/12800`). -/
theorem cell_margin {U t Hs : ℝ} (hU : 0 < U)
    (hE : longCellExtended U (longCellIndex U t) ⊆ Icc 0 Hs) :
    Icc (t - U/200) (t + U/200) ⊆ Ioo 0 Hs := by
  set c := longCellIndex U t with hc
  have hL : 0 < cellLength U := by unfold cellLength longTheta; positivity
  have hfl1 : (c:ℝ) ≤ t / cellLength U := by
    rw [hc]; unfold longCellIndex; exact Int.floor_le _
  have hfl2 : t / cellLength U < (c:ℝ) + 1 := by
    rw [hc]; unfold longCellIndex; exact Int.lt_floor_add_one _
  have hcL1 : (c:ℝ) * cellLength U ≤ t := by
    have := mul_le_mul_of_nonneg_right hfl1 hL.le
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have hcL2 : t < ((c:ℝ) + 1) * cellLength U := by
    have := mul_lt_mul_of_pos_right hfl2 hL
    rwa [div_mul_cancel₀ _ hL.ne'] at this
  have hlo : (c:ℝ) * cellLength U - 3 * U ∈ Icc 0 Hs := by
    apply hE
    unfold longCellExtended
    constructor
    · exact le_refl _
    · have : (c:ℝ) * cellLength U - 3 * U ≤ ((c:ℝ) + 1) * cellLength U + 3 * U := by
        nlinarith
      exact this
  have hhi : ((c:ℝ) + 1) * cellLength U + 3 * U ∈ Icc 0 Hs := by
    apply hE
    unfold longCellExtended
    constructor
    · have : (c:ℝ) * cellLength U - 3 * U ≤ ((c:ℝ) + 1) * cellLength U + 3 * U := by
        nlinarith
      exact this
    · exact le_refl _
  have hlo0 : 0 ≤ (c:ℝ) * cellLength U - 3 * U := hlo.1
  have hhiS : ((c:ℝ) + 1) * cellLength U + 3 * U ≤ Hs := hhi.2
  have hcell : cellLength U = longTheta * U / 64 := rfl
  unfold longTheta at hcell
  intro x hx
  constructor
  · linarith [hx.1]
  · linarith [hx.2]

/-- On a deep excursion the relative distance is at most `ρ ≤ 1` and the times lie in `[0,T]`. -/
theorem excursion_le {r : ℝ → ℝ} {T ρ : ℝ} {e : ℝ × ℝ} (hD : DeepExcursion r T ρ e) (hρ : ρ ≤ 1) :
    ∀ τ ∈ Icc e.1 e.2, r τ ≤ 1 ∧ τ ∈ Icc 0 T := by
  obtain ⟨h0, hlt, hT, hr1, hr2, hint, -⟩ := hD
  intro τ hτ
  refine ⟨?_, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  rcases eq_or_lt_of_le hτ.1 with h1 | h1
  · rw [← h1, hr1]; exact hρ
  · rcases eq_or_lt_of_le hτ.2 with h2 | h2
    · rw [h2, hr2]; exact hρ
    · exact (hint τ ⟨h1, h2⟩).le.trans hρ

/-- A residence interval of length `longTheta U/2` containing `t` inside the excursion (GM1a). -/
theorem residence_interval {U t e1 e2 h : ℝ} (hU : 0 < U) (hUh : U ≤ h) (ht : t ∈ Icc e1 e2)
    (hdur : longTheta * h ≤ e2 - e1) :
    ∃ α β : ℝ, α < β ∧ t ∈ Icc α β ∧ Icc α β ⊆ Icc e1 e2 ∧ β - α = longTheta * U / 2 := by
  have hd : 0 < longTheta * U / 2 := by unfold longTheta; positivity
  rcases residence_side hU hUh ht hdur with h1 | h1
  · refine ⟨t - longTheta * U / 2, t, by linarith, ⟨by linarith, le_refl _⟩, ?_, by ring⟩
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
  · refine ⟨t, t + longTheta * U / 2, by linarith, ⟨le_refl _, by linarith⟩, ?_, by ring⟩
    intro x hx
    exact ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩

/-- (GM1d) Relative position and velocity at a centre and in a window of width `θU/128` around it. -/
theorem relative_bounds_at_centre (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho : ℝ,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧ rho ∈ Icc (1/2:ℝ) 1 ∧
      negativeTentBudget p a full H s rho) →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
    cleanLong p a H s i j e → ∀ t ∈ Icc e.1 e.2,
      let U := heightUnit (heightIndex (tentHeight p a H s t i))
      ∀ t' ∈ Icc (t - longTheta * U / 128) (t + longTheta * U / 128),
        scaledR a H t' i j + U * ‖scaledW a H t' i j‖ ≤ C := by
  obtain ⟨Cf, hCf, hforceAll⟩ := full_relative_force 4 (by norm_num)
  refine ⟨806, by norm_num, ⌈Real.exp Cf⌉₊, ?_⟩
  intro n p a hfix hN full H s rho hL i j e hij hret hl hclean t ht U t' ht'
  obtain ⟨hsd, hfv, hspeed, hs, hrho, hNTB⟩ := hL
  have hH : 0 < H := StressChord.speedScale_pos hspeed
  have hρ1 : rho ≤ 1 := hrho.2
  -- constants: the tent budget term is at most `1/Cf` once N is large
  have hNr : Real.exp Cf ≤ (p.N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hlogC : Cf ≤ logScale p.N := by
    unfold logScale
    rw [← Real.log_exp Cf]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [hNr, (Nat.cast_nonneg p.N : (0:ℝ) ≤ p.N)])
  have hLpos : 0 < logScale p.N := lt_of_lt_of_le hCf hlogC
  have hL1 : Cf * negativeLimit p ≤ 1 := by
    unfold negativeLimit
    calc Cf * (logScale p.N)⁻¹ ≤ logScale p.N * (logScale p.N)⁻¹ :=
          mul_le_mul_of_nonneg_right hlogC (inv_nonneg.2 hLpos.le)
      _ = 1 := mul_inv_cancel₀ hLpos.ne'
  have hLnn : 0 ≤ negativeLimit p := by unfold negativeLimit; exact inv_nonneg.2 hLpos.le
  obtain ⟨-, hk1, -, -, -, -, -, hlam, -⟩ := hsd.valid
  have hkpos : (0:ℝ) < p.k := by
    have : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
    linarith
  have hell : 0 < ell p H := by unfold ell; exact div_pos hlam (by positivity)
  -- tent heights, dyadic unit and residence
  have hlip := (tent_height_facts p a hsd H s hspeed hs i).1
  have hpos_ht : 0 < tentHeight p a H s t i := by
    refine lt_of_lt_of_le ?_ ((tent_height_facts p a hsd H s hspeed hs i).2 t).1
    apply Real.sqrt_pos.2
    apply div_pos
    · unfold tentEta; exact Real.rpow_pos_of_pos hLpos _
    · exact mul_pos hkpos hell
  have hUpos : 0 < U := by
    show 0 < heightUnit (heightIndex (tentHeight p a H s t i))
    unfold heightUnit; exact zpow_pos (by norm_num) _
  have hUh : U ≤ tentHeight p a H s t i := inc_height_ge_unit hpos_ht rfl
  have hdur : longTheta * tentHeight p a H s t i ≤ e.2 - e.1 := by
    have := inc_longPassage_len hlip hl t ht
    unfold longTheta; linarith
  obtain ⟨α, β, hαβ, htαβ, hsubE, hlen⟩ := residence_interval hUpos hUh ht hdur
  have hd_ : β - α = U / 400 := by rw [hlen]; unfold longTheta; ring
  -- chord window around t of half-width U/200 inside the time domain
  have hE : longCellExtended U (longCellIndex U t) ⊆ Icc 0 (H*s) := by
    obtain ⟨-, hcl⟩ := hclean
    exact (hcl t ht).1
  have hbase : Icc (t - U/200) (t + U/200) ⊆ Ioo 0 (H*s) := cell_margin hUpos hE
  have hh : 0 < U/200 := by positivity
  have hRC := relX_chord_facts p a hsd full hfv H s t (U/200) hspeed hs hh hbase i j
  have hret' := hret
  obtain ⟨hDeep, -, -⟩ := hret
  have hrle : ∀ τ ∈ Icc e.1 e.2, scaledR a H τ i j ≤ 1 ∧ τ ∈ Icc 0 (H*s) :=
    excursion_le hDeep hρ1
  -- window parameters
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = longTheta * U / 128 := ⟨_, rfl⟩
  rw [← hw] at ht'
  have hwU : w ≤ U / 400 := by rw [hw]; unfold longTheta; linarith
  have hwlt : w < U / 200 := by rw [hw]; unfold longTheta; linarith
  have hw0 : 0 < w := by rw [hw]; unfold longTheta; positivity
  have hwin_chord : ∀ z ∈ Icc (t - w) (t + w), z ∈ Icc (t - U/200) (t + U/200) :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hwin_open : ∀ z ∈ Icc (t - w) (t + w), z ∈ Ioo (t - U/200) (t + U/200) :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- constants K0 (acceleration integral), Kb (velocity bound)
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = Cf * (2/U) * negativeLimit p := ⟨_, rfl⟩
  have hK0nn : 0 ≤ K0 := by
    rw [hK0]; exact mul_nonneg (mul_nonneg hCf.le (by positivity)) hLnn
  have hUK0 : U * K0 ≤ 2 := by
    have e1 : U * (Cf * (2/U) * negativeLimit p) = 2 * (Cf * negativeLimit p) := by
      field_simp
    rw [hK0, e1]; linarith [hL1]
  have hKbnn : 0 ≤ 800/U + 2*K0 := by
    have : 0 < 800/U := by positivity
    linarith
  have hKw : (800/U + 2*K0) * w ≤ 1 := by
    have e2 : (800/U + 2*K0) * w = (800 + 2*(U*K0)) / 25600 := by
      rw [hw]; unfold longTheta; field_simp; ring
    rw [e2]
    linarith [hUK0]
  -- residence bound at the centre
  have hsubC : Icc α β ⊆ Ioo (t - U/200) (t + U/200) := by
    intro x hx
    exact ⟨by linarith [hx.1, htαβ.1, htαβ.2, hd_], by linarith [hx.2, htαβ.1, htαβ.2, hd_]⟩
  have hαr : scaledR a H α i j ≤ 1 := (hrle α (hsubE ⟨le_refl _, hαβ.le⟩)).1
  have hβr : scaledR a H β i j ≤ 1 := (hrle β (hsubE ⟨hαβ.le, le_refl _⟩)).1
  have hWt := residence_W_bound p a hsd full hfv H s t (U/200) hspeed hs hh hbase i j α β hαβ
    hsubC hαr hβr htαβ
  have h800 : 2 / (β - α) = 800 / U := by rw [hd_]; field_simp; ring
  have htent : ∀ τ ∈ Icc α β, U/2 ≤ tent t (tentHeight p a H s t i) τ := by
    intro τ hτ
    have habs : |τ - t| ≤ U/400 := abs_le.2 ⟨by linarith [hτ.1, htαβ.1, htαβ.2, hτ.2],
      by linarith [hτ.1, htαβ.1, htαβ.2, hτ.2]⟩
    unfold tent
    exact le_max_of_le_right (by linarith [le_abs_self (τ - t), neg_abs_le (τ - t)])
  have hcont : ContinuousOn (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) (Icc α β) :=
    hRC.2.2.2.mono (fun x hx => ⟨(hsubC hx).1.le, (hsubC hx).2.le⟩)
  have hforce : ∀ τ ∈ Icc α β,
      ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖ ≤ Cf * ell p H * prefixFullM p a full H s τ i :=
    fun τ hτ => hforceAll p a hsd full hfv H s τ hspeed hs (hrle τ (hsubE hτ)).2 i j
      (by linarith [(hrle τ (hsubE hτ)).1])
  have hbud := hNTB i j e hij hret' hl t ht
  have hIntα : ∫ x in Icc α β, ‖scaledAccel p a H x i - scaledAccel p a H x j‖ ≤ K0 := by
    rw [hK0]
    exact acc_integral_bound p a full hfv H s t (tentHeight p a H s t i) U Cf α β hH hs i j hell hUpos
      hCf hαβ.le htent hcont hforce hbud
  have hWt0 : ‖scaledW a H t i j‖ ≤ 800/U + K0 := by linarith [hWt, hIntα, h800]
  -- acceleration integral on any window subinterval
  have hacc_seg : ∀ a' b' : ℝ, a' ≤ b' → Icc a' b' ⊆ Icc (t - w) (t + w) →
      (∀ z ∈ Icc a' b', scaledR a H z i j ≤ 4) →
      ∫ x in Icc a' b', ‖scaledAccel p a H x i - scaledAccel p a H x j‖ ≤ K0 := by
    intro a' b' hab hsubw hr4
    rw [hK0]
    refine acc_integral_bound p a full hfv H s t (tentHeight p a H s t i) U Cf a' b' hH hs i j hell
      hUpos hCf hab ?_ ?_ ?_ hbud
    · intro τ hτ
      have hτw := hsubw hτ
      have habs : |τ - t| ≤ U/400 := abs_le.2 ⟨by linarith [hτw.1, hτw.2], by linarith [hτw.1, hτw.2]⟩
      unfold tent
      exact le_max_of_le_right (by linarith [le_abs_self (τ - t), neg_abs_le (τ - t)])
    · exact hRC.2.2.2.mono (fun x hx => hwin_chord x (hsubw hx))
    · intro τ hτ
      exact hforceAll p a hsd full hfv H s τ hspeed hs
        (⟨(hbase (hwin_chord τ (hsubw hτ))).1.le, (hbase (hwin_chord τ (hsubw hτ))).2.le⟩) i j
        (by linarith [hr4 τ hτ])
  -- velocity difference along a window subinterval
  have hK2 : ∀ a' b' : ℝ, a' ≤ b' → Icc a' b' ⊆ Icc (t - w) (t + w) →
      (∀ z ∈ Icc a' b', scaledR a H z i j ≤ 4) →
      ‖scaledW a H b' i j - scaledW a H a' i j‖ ≤ K0 := by
    intro a' b' hab hsubw hr4
    have hgc : ContinuousOn (fun τ => scaledW a H τ i j) (Icc a' b') :=
      fun x hx => (hRC.2.2.1 x (hwin_open x (hsubw hx))).continuousAt.continuousWithinAt
    have hgd : ∀ x ∈ Ioo a' b', HasDerivAt (fun τ => scaledW a H τ i j)
        (scaledAccel p a H x i - scaledAccel p a H x j) x :=
      fun x hx => hRC.2.2.1 x (hwin_open x (hsubw ⟨hx.1.le, hx.2.le⟩))
    have hg'c : ContinuousOn (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) (Icc a' b') :=
      hRC.2.2.2.mono (fun x hx => hwin_chord x (hsubw hx))
    have := norm_sub_le_int (g := fun τ => scaledW a H τ i j)
      (g' := fun τ => scaledAccel p a H τ i - scaledAccel p a H τ j) hab hgc hgd hg'c
    exact this.trans (hacc_seg a' b' hab hsubw hr4)
  -- velocity bound on a window subinterval containing the centre
  have hI : ∀ a' b' : ℝ, t ∈ Icc a' b' → Icc a' b' ⊆ Icc (t - w) (t + w) →
      (∀ z ∈ Icc a' b', scaledR a H z i j ≤ 4) →
      ∀ y ∈ Icc a' b', ‖scaledW a H y i j‖ ≤ 800/U + 2*K0 := by
    intro a' b' htab hsubw hr4 y hy
    have hsub1 : Icc (min t y) (max t y) ⊆ Icc a' b' :=
      Icc_subset_Icc (le_min htab.1 hy.1) (max_le htab.2 hy.2)
    have hr4' : ∀ z ∈ Icc (min t y) (max t y), scaledR a H z i j ≤ 4 :=
      fun z hz => hr4 z (hsub1 hz)
    have hsubw' : Icc (min t y) (max t y) ⊆ Icc (t - w) (t + w) :=
      fun z hz => hsubw (hsub1 hz)
    have hdiff : ‖scaledW a H y i j - scaledW a H t i j‖ ≤ K0 := by
      rcases le_total t y with hty | hyt
      · have h1 := hK2 t y hty (fun z hz => hsubw ⟨le_trans htab.1 hz.1, le_trans hz.2 hy.2⟩)
          (fun z hz => hr4 z ⟨le_trans htab.1 hz.1, le_trans hz.2 hy.2⟩)
        exact h1
      · have h1 := hK2 y t hyt (fun z hz => hsubw ⟨le_trans hy.1 hz.1, le_trans hz.2 htab.2⟩)
          (fun z hz => hr4 z ⟨le_trans hy.1 hz.1, le_trans hz.2 htab.2⟩)
        rw [norm_sub_rev]
        exact h1
    have htri := norm_sub_norm_le (scaledW a H y i j) (scaledW a H t i j)
    linarith
  -- length of relative distance growth along a window subinterval
  have hF : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (t - w) (t + w) →
      (∀ x ∈ Icc c d, ‖scaledW a H x i j‖ ≤ 800/U + 2*K0) →
      ‖relX a (d/H) i j - relX a (c/H) i j‖ ≤ (800/U + 2*K0) * (d - c) := by
    intro c d hcd hsubw hWb
    have hfc : ContinuousOn (fun τ => relX a (τ/H) i j) (Icc c d) :=
      hRC.1.mono (fun x hx => hwin_chord x (hsubw hx))
    have hfd : ∀ x ∈ Ioo c d, HasDerivAt (fun τ => relX a (τ/H) i j) (scaledW a H x i j) x :=
      fun x hx => hRC.2.1 x (hwin_open x (hsubw ⟨hx.1.le, hx.2.le⟩))
    have hWc : ContinuousOn (fun τ => scaledW a H τ i j) (Icc c d) :=
      fun x hx => (hRC.2.2.1 x (hwin_open x (hsubw hx))).continuousAt.continuousWithinAt
    have h1 := norm_sub_le_int (g := fun τ => relX a (τ/H) i j)
      (g' := fun τ => scaledW a H τ i j) hcd hfc hfd hWc
    calc ‖relX a (d/H) i j - relX a (c/H) i j‖ ≤ ∫ x in Icc c d, ‖scaledW a H x i j‖ := h1
      _ ≤ ∫ x in Icc c d, (800/U + 2*K0) :=
          setIntegral_mono_on (ContinuousOn.integrableOn_compact isCompact_Icc hWc.norm)
            (ContinuousOn.integrableOn_compact isCompact_Icc continuousOn_const)
            measurableSet_Icc hWb
      _ = (800/U + 2*K0) * (d - c) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
            smul_eq_mul]
          ring
  -- the relative distance stays below 2 on any window subinterval containing the centre
  have hIII : ∀ a' b' : ℝ, t ∈ Icc a' b' → Icc a' b' ⊆ Icc (t - w) (t + w) →
      (∀ z ∈ Icc a' b', scaledR a H z i j ≤ 4) → ∀ z ∈ Icc a' b', scaledR a H z i j ≤ 2 := by
    intro a' b' htab hsubw hr4 z hz
    show ‖relX a (z/H) i j‖ ≤ 2
    have hscal : ‖relX a (t/H) i j‖ ≤ 1 := (hrle t ht).1
    rcases le_total t z with htz | hzt
    · have hd := hF t z htz (fun x hx => hsubw ⟨le_trans htab.1 hx.1, le_trans hx.2 hz.2⟩)
        (fun x hx => hI a' b' htab hsubw hr4 x ⟨le_trans htab.1 hx.1, le_trans hx.2 hz.2⟩)
      have hzw : z - t ≤ w := by linarith [(hsubw hz).2]
      have hm := mul_le_mul_of_nonneg_left hzw hKbnn
      have hn := norm_sub_norm_le (relX a (z/H) i j) (relX a (t/H) i j)
      linarith
    · have hd := hF z t hzt (fun x hx => ⟨le_trans (hsubw hz).1 hx.1, by linarith [hx.2, hw0, htab.2]⟩)
        (fun x hx => hI a' b' htab hsubw hr4 x ⟨le_trans hz.1 hx.1, le_trans hx.2 htab.2⟩)
      have hzw : t - z ≤ w := by linarith [(hsubw hz).1]
      have hm := mul_le_mul_of_nonneg_left hzw hKbnn
      have hn := norm_sub_norm_le (relX a (z/H) i j) (relX a (t/H) i j)
      have hd' : ‖relX a (z/H) i j - relX a (t/H) i j‖ ≤ (800/U + 2*K0) * (t - z) := by
        rw [norm_sub_rev]; exact hd
      linarith
  -- bootstrap on the right and on the left of the centre (`continuity_bootstrap`, `C0 = 1`, `R0 = 4`)
  have hgw : ContinuousOn (fun τ => relX a (τ/H) i j) (Icc (t-w) (t+w)) :=
    hRC.1.mono (fun z hz => hwin_chord z hz)
  have hcontR : ContinuousOn (fun x => scaledR a H (t + x) i j) (Icc 0 w) := by
    have hmap : MapsTo (fun x : ℝ => t + x) (Icc 0 w) (Icc (t - w) (t + w)) :=
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hf : ContinuousOn (fun x : ℝ => t + x) (Icc 0 w) :=
      (continuous_const.add continuous_id).continuousOn
    exact (hgw.comp hf hmap).norm
  have hcontL : ContinuousOn (fun x => scaledR a H (t - x) i j) (Icc 0 w) := by
    have hmap : MapsTo (fun x : ℝ => t - x) (Icc 0 w) (Icc (t - w) (t + w)) :=
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hf : ContinuousOn (fun x : ℝ => t - x) (Icc 0 w) :=
      (continuous_const.sub continuous_id).continuousOn
    exact (hgw.comp hf hmap).norm
  have hstepR : ∀ u ∈ Icc (0:ℝ) w, (∀ x ∈ Icc (0:ℝ) u, scaledR a H (t + x) i j ≤ 4) →
      scaledR a H (t + u) i j ≤ 1 + 1 := by
    intro u hu hyp
    have htab : t ∈ Icc t (t + u) := ⟨le_refl _, by linarith [hu.1]⟩
    have hsubw : Icc t (t + u) ⊆ Icc (t - w) (t + w) :=
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2, hu.2]⟩
    have hr4 : ∀ z ∈ Icc t (t + u), scaledR a H z i j ≤ 4 := by
      intro z hz
      have h1 := hyp (z - t) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have e : t + (z - t) = z := by ring
      simp only [e] at h1
      exact h1
    have h2 := hIII t (t + u) htab hsubw hr4 (t + u) ⟨by linarith [hu.1], le_refl _⟩
    linarith
  have hstepL : ∀ u ∈ Icc (0:ℝ) w, (∀ x ∈ Icc (0:ℝ) u, scaledR a H (t - x) i j ≤ 4) →
      scaledR a H (t - u) i j ≤ 1 + 1 := by
    intro u hu hyp
    have htab : t ∈ Icc (t - u) t := ⟨by linarith [hu.1], le_refl _⟩
    have hsubw : Icc (t - u) t ⊆ Icc (t - w) (t + w) :=
      fun z hz => ⟨by linarith [hz.1, hu.2], by linarith [hz.2]⟩
    have hr4 : ∀ z ∈ Icc (t - u) t, scaledR a H z i j ≤ 4 := by
      intro z hz
      have h1 := hyp (t - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have e : t - (t - z) = z := by ring
      simp only [e] at h1
      exact h1
    have h2 := hIII (t - u) t htab hsubw hr4 (t - u) ⟨le_refl _, by linarith [hu.1]⟩
    linarith
  have h0R : scaledR a H (t + 0) i j ≤ 1 := by simp only [add_zero]; exact (hrle t ht).1
  have h0L : scaledR a H (t - 0) i j ≤ 1 := by simp only [sub_zero]; exact (hrle t ht).1
  have hright := continuity_bootstrap (t0 := 0) (t1 := w) (C0 := 1) (R0 := 4)
    (fun x => scaledR a H (t + x) i j) hcontR h0R (by norm_num) hstepR
  have hleft := continuity_bootstrap (t0 := 0) (t1 := w) (C0 := 1) (R0 := 4)
    (fun x => scaledR a H (t - x) i j) hcontL h0L (by norm_num) hstepL
  have hwin2 : ∀ z ∈ Icc (t - w) (t + w), scaledR a H z i j ≤ 2 := by
    intro z hz
    rcases le_total t z with hzt | hzt
    · have h1 := hright (z - t) ⟨by linarith, by linarith [hz.2]⟩
      have e : t + (z - t) = z := by ring
      simp only [e] at h1
      linarith
    · have h1 := hleft (t - z) ⟨by linarith, by linarith [hz.1]⟩
      have e : t - (t - z) = z := by ring
      simp only [e] at h1
      linarith
  -- conclusion at the given window point
  have hWt' : ‖scaledW a H t' i j‖ ≤ 800/U + 2*K0 := by
    have hmin : t - w ≤ min t t' := le_min (by linarith) ht'.1
    have hmax : max t t' ≤ t + w := max_le (by linarith) ht'.2
    have hsub : Icc (min t t') (max t t') ⊆ Icc (t - w) (t + w) := Icc_subset_Icc hmin hmax
    exact hI (min t t') (max t t') ⟨min_le_left _ _, le_max_left _ _⟩ hsub
      (fun z hz => by linarith [hwin2 z (hsub hz)]) t' ⟨min_le_right _ _, le_max_right _ _⟩
  have hr' := hwin2 t' ht'
  have hUW : U * ‖scaledW a H t' i j‖ ≤ U * (800/U + 2*K0) :=
    mul_le_mul_of_nonneg_left hWt' hUpos.le
  have hexp : U * (800/U + 2*K0) = 800 + 2*(U*K0) := by
    field_simp
  show scaledR a H t' i j + U * ‖scaledW a H t' i j‖ ≤ 806
  linarith [hr', hUW, hexp, hUK0]

end RepulsiveChaos
