module

public import RepulsiveChaos.Stress.Chord.Defs
public import RepulsiveChaos.Stress.Chord.Calculus
public import RepulsiveChaos.Stress.Chord.Weights

/-! # Part C. Regularity of the scaled paths (blueprint items C1 to C6). -/

@[expose] public section
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

/-- The speed scale is positive. -/
theorem speedScale_pos {p : StressParams} {H : ℝ} (hH : speedScale p H) : 0 < H := by
  obtain ⟨j, -, h1, -⟩ := hH
  linarith

/-- The integral over `Icc 0 t` equals the interval integral for `0 ≤ t`. -/
theorem integral_Icc_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Icc 0 t, g u = ∫ u in (0:ℝ)..t, g u := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]

/-- A constant multiple of an interval integrable function is interval integrable. -/
theorem intervalIntegrable_const_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (c : ℝ) (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => c • f x) volume a b :=
  ⟨Integrable.smul c h.1, Integrable.smul c h.2⟩

/-- The force law `r ↦ dimForce p r` is continuous on `(0, ∞)`. -/
theorem dimForce_continuousOn (p : StressParams) :
    ContinuousOn (fun r => dimForce p r) (Ioi 0) := by
  unfold dimForce
  refine continuousOn_const.mul (Continuous.comp_continuousOn continuous_min
    (ContinuousOn.prodMk ?_ ?_))
  · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt (mem_Ioi.mp hx)))
  · exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt (mem_Ioi.mp hx)))

/-- The non-self force terms of `dimAccel` are continuous on `[0, s] ⊆ [0, T]`, and the external
force is integrable, so `t ↦ dimAccel p a t i` is interval integrable on `[0, s]`. -/
theorem dimAccel_intervalIntegrable {n : ℕ} {p : StressParams} {a : StressPaths n}
    (ha : StressData p a) {s : ℝ} (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    IntervalIntegrable (fun t => dimAccel p a t i) volume 0 s := by
  have hs0 : 0 ≤ s := hs.1
  have hsT : Icc 0 s ⊆ Icc 0 p.T := Icc_subset_Icc le_rfl hs.2
  have hu : uIcc 0 s = Icc 0 s := uIcc_of_le hs0
  have hpair : ∀ j : Fin n, i ≠ j →
      ContinuousOn (fun t => dimForce p (relR a t i j) • relN a t i j) (Icc 0 s) := by
    intro j hij
    have hxi : ContinuousOn (fun t => relX a t i j) (Icc 0 s) :=
      ((ha.continuous_x i).sub (ha.continuous_x j)).mono hsT
    have hRpos : ∀ t ∈ Icc 0 s, 0 < relR a t i j := fun t ht => ha.distinct t (hsT ht) i j hij
    have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 s) := hxi.norm
    have hRinv : ContinuousOn (fun t => (relR a t i j)⁻¹) (Icc 0 s) :=
      hR.inv₀ (fun t ht => (hRpos t ht).ne')
    have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 s) := hRinv.smul hxi
    have hF : ContinuousOn (fun t => dimForce p (relR a t i j)) (Icc 0 s) :=
      (dimForce_continuousOn p).comp hR (fun t ht => mem_Ioi.mpr (hRpos t ht))
    exact hF.smul hN
  have hsum : ContinuousOn
      (fun t => ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
        dimForce p (relR a t i j) • relN a t i j) (Icc 0 s) :=
    continuousOn_finsetSum _ (fun j hj => hpair j (Finset.mem_filter.mp hj).2)
  have hf : IntervalIntegrable (fun t => a.f t i) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr ((ha.ext_int i).mono_set hsT)
  have htot : IntervalIntegrable
      (fun t => (∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
        dimForce p (relR a t i j) • relN a t i j) + a.f t i) volume 0 s :=
    (ContinuousOn.intervalIntegrable (by rw [hu]; exact hsum)).add hf
  exact htot

/-- (C1) The scaled acceleration is interval integrable on `[0, H s]` (`‖dimAccel‖ ≤ n λ + ‖f‖`,
measurability from continuity of the positions and `ext_meas`). Here `n ≤ k` finite sums. -/
theorem scaledAccel_intervalIntegrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    IntervalIntegrable (fun τ => scaledAccel p a H τ i) volume 0 (H * s) := by
  have hH0 := speedScale_pos hH
  have h1 := dimAccel_intervalIntegrable ha hs i
  have h2 : IntervalIntegrable (fun x => dimAccel p a (H⁻¹ * x) i) volume (0 / H⁻¹) (s / H⁻¹) :=
    h1.comp_mul_left
  have e1 : (0:ℝ) / H⁻¹ = 0 := zero_div _
  have e2 : s / H⁻¹ = H * s := by rw [div_inv_eq_mul]; ring
  rw [e1, e2] at h2
  have h3 : IntervalIntegrable (fun τ => dimAccel p a (τ / H) i) volume 0 (H * s) := by
    simpa [div_eq_inv_mul] using h2
  have h4 := intervalIntegrable_const_smul_real (H^2)⁻¹ h3
  exact h4

/-- (C2) Integral representation in the scaled time (`vel_ode` and `integral_comp_div`). -/
theorem scaledV_repr {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ∀ τ ∈ Icc 0 (H * s),
      scaledV a H τ i = scaledV a H 0 i + ∫ σ in (0 : ℝ)..τ, scaledAccel p a H σ i := by
  intro τ hτ
  have hH0 := speedScale_pos hH
  have hτs : τ / H ≤ s := (div_le_iff₀ hH0).mpr (by nlinarith [hτ.2])
  have hτ0 : 0 ≤ τ / H := div_nonneg hτ.1 hH0.le
  have hτH : τ / H ∈ Icc 0 p.T := ⟨hτ0, le_trans hτs hs.2⟩
  have hv := ha.vel_ode i (τ / H) hτH
  rw [integral_Icc_zero_eq _ hτ0] at hv
  have hc : ∫ σ in (0:ℝ)..τ, dimAccel p a (σ / H) i
      = H • ∫ u in (0:ℝ)..τ / H, dimAccel p a u i := by
    have := intervalIntegral.integral_comp_div (f := fun x => dimAccel p a x i)
      (a := 0) (b := τ) hH0.ne'
    simpa [zero_div] using this
  have hk : (H^2)⁻¹ • (H • ∫ u in (0:ℝ)..τ / H, dimAccel p a u i)
      = H⁻¹ • ∫ u in (0:ℝ)..τ / H, dimAccel p a u i := by
    rw [smul_smul]
    congr 1
    field_simp
  unfold scaledV scaledAccel
  simp only [zero_div]
  rw [intervalIntegral.integral_smul, hc, hk, hv, smul_add]

/-- (C3) `scaledV` is AC, with a.e. derivative `scaledAccel` (A1, A2, C1, C2); `scaledX τ = x(τ/H)` is
`C¹` in the interior with derivative `scaledV` and Lipschitz (hence AC) on `[0, H s]`. -/
theorem path_regularity {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun τ => scaledV a H τ i) 0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => scaledV a H τ i) (scaledAccel p a H τ i) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => a.x (τ / H) i) 0 (H * s) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => a.x (τ / H) i) (scaledV a H τ i) τ) ∧
    ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H * s)) := by
  have hH0 := speedScale_pos hH
  have hs0 : 0 ≤ s := hs.1
  have hHs0 : 0 ≤ H * s := mul_nonneg hH0.le hs0
  have hγ := scaledAccel_intervalIntegrable p a ha hH hs i
  have hg : ∀ t ∈ Icc 0 (H * s),
      scaledV a H t i = scaledV a H 0 i + ∫ σ in (0:ℝ)..t, scaledAccel p a H σ i :=
    fun t ht => scaledV_repr p a ha hH hs i t ht
  have hVc : ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H * s)) := by
    have hprim : ContinuousOn
        (fun τ => scaledV a H 0 i + ∫ σ in (0:ℝ)..τ, scaledAccel p a H σ i) (Icc 0 (H * s)) := by
      refine continuousOn_const.add ?_
      have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := 0) hγ
        left_mem_uIcc
      rwa [uIcc_of_le hHs0] at this
    exact hprim.congr (fun τ hτ => hg τ hτ)
  have hvInt : IntervalIntegrable (fun τ => scaledV a H τ i) volume 0 (H * s) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hHs0]
    exact hVc
  have hmapT : ∀ τ ∈ Icc 0 (H * s), τ / H ∈ Icc 0 p.T := by
    intro τ hτ
    refine ⟨div_nonneg hτ.1 hH0.le, ?_⟩
    have h1 : τ / H ≤ s := (div_le_iff₀ hH0).mpr (by linarith [hτ.2])
    exact le_trans h1 hs.2
  have hxd : ∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => a.x (τ / H) i) (scaledV a H τ i) τ := by
    intro τ hτ
    have hτs : τ / H < s := (div_lt_iff₀ hH0).mpr (by linarith [hτ.2])
    have hτ0 : 0 < τ / H := div_pos hτ.1 hH0
    have hτT : τ / H < p.T := lt_of_lt_of_le hτs hs.2
    have hx : HasDerivAt (fun u => a.x u i) (a.v (τ / H) i) (τ / H) :=
      (ha.pos_ode i (τ / H) ⟨hτ0.le, hτT.le⟩).hasDerivAt (Icc_mem_nhds hτ0 hτT)
    have hdiv : HasDerivAt (fun u : ℝ => u / H) (1 / H) τ := (hasDerivAt_id' τ).div_const H
    have hcomp := hx.scomp τ hdiv
    have hfun : (fun τ => a.x (τ / H) i) = (fun u => a.x u i) ∘ (fun u : ℝ => u / H) := rfl
    have hder : scaledV a H τ i = (1 / H) • a.v (τ / H) i := by
      simp [scaledV, one_div]
    rw [hfun, hder]
    exact hcomp
  have hxrepr : ∀ t ∈ Icc 0 (H * s),
      a.x (t / H) i = a.x (0 / H) i + ∫ u in (0:ℝ)..t, scaledV a H u i := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hsub : Icc 0 t ⊆ Icc 0 (H * s) := Icc_subset_Icc le_rfl ht.2
    have hcont : ContinuousOn (fun τ => a.x (τ / H) i) (Icc 0 t) :=
      ContinuousOn.comp (ha.continuous_x i)
        ((continuousOn_id).div_const H)
        (fun τ hτ => hmapT τ (hsub hτ))
    have hint : IntervalIntegrable (fun u => scaledV a H u i) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht0]
      exact hVc.mono hsub
    have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hcont
      (f' := fun τ => scaledV a H τ i)
      (fun τ hτ => hxd τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩) hint
    have hftc : ∫ u in (0:ℝ)..t, scaledV a H u i = a.x (t / H) i - a.x (0 / H) i := hftc0
    rw [hftc]
    abel
  refine ⟨?_, ?_, ?_, hxd, hVc⟩
  · exact ac_of_integral_repr hHs0 hγ (fun t ht => hg t ht)
  · exact hasDerivAt_ae_of_integral_repr hγ (fun t ht => hg t ht)
  · exact ac_of_integral_repr hHs0 hvInt (fun t ht => hxrepr t ht)

/-- The norm of a nonvanishing differentiable path has derivative `⟨N, W⟩` with `N = ‖X‖⁻¹ X`. -/
theorem pair_norm_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X W : ℝ → E} {L : ℝ} (hX0 : ∀ τ ∈ Icc 0 L, X τ ≠ 0)
    (hXd : ∀ τ ∈ Ioo 0 L, HasDerivAt X (W τ) τ) :
    ∀ τ ∈ Ioo 0 L, HasDerivAt (fun τ => ‖X τ‖) (inner ℝ (‖X τ‖⁻¹ • X τ) (W τ)) τ := by
  intro τ hτ
  have hne : X τ ≠ 0 := hX0 τ ⟨hτ.1.le, hτ.2.le⟩
  have hnpos : 0 < ‖X τ‖ := norm_pos_iff.mpr hne
  have hsq' := (hXd τ hτ).norm_sq.sqrt (pow_ne_zero 2 hnpos.ne')
  have hfun : (fun τ => ‖X τ‖) = fun y => Real.sqrt (‖X y‖ ^ 2) :=
    funext fun y => (Real.sqrt_sq (norm_nonneg _)).symm
  have hval : (2 * inner ℝ (X τ) (W τ)) / (2 * Real.sqrt (‖X τ‖ ^ 2))
      = inner ℝ (‖X τ‖⁻¹ • X τ) (W τ) := by
    rw [Real.sqrt_sq (norm_nonneg _), real_inner_smul_left]
    field_simp
  rw [hfun, ← hval]
  exact hsq'

/-- The inner product `q = ⟨N, W⟩` is absolutely continuous. -/
theorem pair_q_ac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X W : ℝ → E} {L : ℝ} (hL : 0 ≤ L)
    (hX0 : ∀ τ ∈ Icc 0 L, X τ ≠ 0) (hXac : AbsolutelyContinuousOnInterval X 0 L)
    (hWac : AbsolutelyContinuousOnInterval W 0 L) :
    AbsolutelyContinuousOnInterval (fun τ => inner ℝ (‖X τ‖⁻¹ • X τ) (W τ)) 0 L := by
  have hrAC : AbsolutelyContinuousOnInterval (fun τ => ‖X τ‖) 0 L :=
    ac_comp_contDiffOn (f := fun x : E => ‖x‖) (U := {0}ᶜ) isOpen_compl_singleton
      (fun x hx => (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun x : E => ‖x‖) x).contDiffWithinAt)
      hL hXac (fun τ hτ => mem_compl_singleton_iff.mpr (hX0 τ hτ))
  have hr_ne : ∀ τ ∈ Icc 0 L, ‖X τ‖ ∈ ({0}ᶜ : Set ℝ) := fun τ hτ =>
    mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mpr (hX0 τ hτ))
  have hinvAC : AbsolutelyContinuousOnInterval (fun τ => (‖X τ‖)⁻¹) 0 L :=
    ac_comp_contDiffOn isOpen_compl_singleton (contDiffOn_inv ℝ) hL hrAC hr_ne
  have hnsq : ∀ {g : ℝ → E}, AbsolutelyContinuousOnInterval g 0 L →
      AbsolutelyContinuousOnInterval (fun τ => ‖g τ‖ ^ 2) 0 L := fun {g} hg =>
    ac_comp_contDiffOn (f := fun x : E => ‖x‖ ^ 2) isOpen_univ (contDiff_norm_sq ℝ).contDiffOn
      hL hg (fun t _ => mem_univ _)
  have hip_eq : (fun τ => inner ℝ (X τ) (W τ))
      = fun τ => (1 / 2 : ℝ) * ((‖X τ + W τ‖ ^ 2 - ‖X τ‖ ^ 2) - ‖W τ‖ ^ 2) := by
    funext τ
    rw [norm_add_sq_real]
    ring
  have hip : AbsolutelyContinuousOnInterval (fun τ => inner ℝ (X τ) (W τ)) 0 L := by
    rw [hip_eq]
    exact (((hnsq (hXac.add hWac)).sub (hnsq hXac)).sub (hnsq hWac)).const_mul (1 / 2)
  have heq : (fun τ => inner ℝ (‖X τ‖⁻¹ • X τ) (W τ))
      = fun τ => inner ℝ (X τ) (W τ) * (‖X τ‖)⁻¹ := by
    funext τ
    rw [real_inner_smul_left]
    ring
  rw [heq]
  exact hip.mul hinvAC

/-- The a.e. derivative of `q = ⟨N, W⟩`. -/
theorem pair_q_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X W A : ℝ → E} {L : ℝ} (hX0 : ∀ τ ∈ Icc 0 L, X τ ≠ 0)
    (hXd : ∀ τ ∈ Ioo 0 L, HasDerivAt X (W τ) τ)
    (hWd : ∀ᵐ τ, τ ∈ Ioo 0 L → HasDerivAt W (A τ) τ) :
    ∀ᵐ τ, τ ∈ Ioo 0 L → HasDerivAt (fun τ => inner ℝ (‖X τ‖⁻¹ • X τ) (W τ))
      ((‖W τ‖ ^ 2 - inner ℝ (‖X τ‖⁻¹ • X τ) (W τ) ^ 2) / ‖X τ‖ +
        inner ℝ (‖X τ‖⁻¹ • X τ) (A τ)) τ := by
  have hr := pair_norm_deriv hX0 hXd
  filter_upwards [hWd] with τ hτA
  intro hτ
  have hne : X τ ≠ 0 := hX0 τ ⟨hτ.1.le, hτ.2.le⟩
  have hnpos : 0 < ‖X τ‖ := norm_pos_iff.mpr hne
  have hipd := HasDerivAt.inner ℝ (hXd τ hτ) (hτA hτ)
  have hinvd := (hr τ hτ).inv hnpos.ne'
  have hprod := hipd.mul hinvd
  have heq : (fun τ => inner ℝ (‖X τ‖⁻¹ • X τ) (W τ))
      = fun τ => inner ℝ (X τ) (W τ) * (‖X τ‖)⁻¹ := by
    funext τ
    rw [real_inner_smul_left]
    ring
  rw [heq]
  convert hprod using 1
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, Pi.inv_apply]
  try dsimp only
  field_simp
  ring

/-- The a.e.-free derivative of the scaled direction `N = ‖X‖⁻¹ X`. -/
theorem pair_N_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X W : ℝ → E} {L : ℝ} (hX0 : ∀ τ ∈ Icc 0 L, X τ ≠ 0)
    (hXd : ∀ τ ∈ Ioo 0 L, HasDerivAt X (W τ) τ) :
    ∀ τ ∈ Ioo 0 L, HasDerivAt (fun τ => ‖X τ‖⁻¹ • X τ)
      (‖X τ‖⁻¹ • (W τ - inner ℝ (‖X τ‖⁻¹ • X τ) (W τ) • (‖X τ‖⁻¹ • X τ))) τ := by
  intro τ hτ
  have hne : X τ ≠ 0 := hX0 τ ⟨hτ.1.le, hτ.2.le⟩
  have hnpos : 0 < ‖X τ‖ := norm_pos_iff.mpr hne
  have hinvd := (pair_norm_deriv hX0 hXd τ hτ).inv hnpos.ne'
  have hs := hinvd.smul (hXd τ hτ)
  convert hs using 1
  simp only [real_inner_smul_left]
  module

/-- (C4) The pair radius: `C¹` with `r' = ⟨n, W⟩`, `r' ` AC with a.e. derivative
`(‖W‖² - ⟨n,W⟩²)/r + ⟨n, W'⟩`, hence `r |r''| ≤ ‖W‖² + r ‖W'‖`; `n' = W^⊥ / r`. -/
theorem pair_radius_regularity {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    (∀ τ ∈ Icc 0 (H * s), 0 < scaledR a H τ i j) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => scaledR a H τ i j)
      (inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
          scaledR a H τ i j +
        inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)) τ) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => scaledN a H τ i j)
      ((scaledR a H τ i j)⁻¹ • (scaledW a H τ i j -
        inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j)) τ) := by
  have hH0 := speedScale_pos hH
  have hHs0 : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hmapT : ∀ τ ∈ Icc 0 (H * s), τ / H ∈ Icc 0 p.T := by
    intro τ hτ
    refine ⟨div_nonneg hτ.1 hH0.le, ?_⟩
    have h1 : τ / H ≤ s := (div_le_iff₀ hH0).mpr (by linarith [hτ.2])
    exact le_trans h1 hs.2
  have hxi := path_regularity p a ha hH hs i
  have hxj := path_regularity p a ha hH hs j
  have hX0 : ∀ τ ∈ Icc 0 (H * s), relX a (τ / H) i j ≠ 0 := fun τ hτ =>
    norm_pos_iff.mp (ha.distinct (τ / H) (hmapT τ hτ) i j hij)
  have hXac : AbsolutelyContinuousOnInterval (fun τ => relX a (τ / H) i j) 0 (H * s) :=
    hxi.2.2.1.sub hxj.2.2.1
  have hXd : ∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => relX a (τ / H) i j)
      (scaledW a H τ i j) τ := fun τ hτ => (hxi.2.2.2.1 τ hτ).sub (hxj.2.2.2.1 τ hτ)
  have hWac : AbsolutelyContinuousOnInterval (fun τ => scaledW a H τ i j) 0 (H * s) :=
    hxi.1.sub hxj.1
  have hWd : ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => scaledW a H τ i j)
      (scaledAccel p a H τ i - scaledAccel p a H τ j) τ := by
    filter_upwards [hxi.2.1, hxj.2.1] with τ h1 h2 hτ
    exact (h1 hτ).sub (h2 hτ)
  refine ⟨fun τ hτ => ha.distinct (τ / H) (hmapT τ hτ) i j hij, ?_, ?_, ?_, ?_⟩
  · exact pair_norm_deriv hX0 hXd
  · exact pair_q_ac hHs0 hX0 hXac hWac
  · exact pair_q_deriv hX0 hXd hWd
  · exact pair_N_deriv hX0 hXd

/-! ## Part C'. Weights along the paths (item (2)) -/

/-- `V_u = (1-u) V_j + u V_i`. -/
noncomputable def Vu {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) (u : ℝ) : Pos :=
  chord u (scaledV a H τ i) (scaledV a H τ j)

/-- `χ_u = χ(V_u - b)`. -/
noncomputable def chiU {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  velocityWeight (Vu a H τ i j u - frameVec b)

/-- `|V_i'| + |V_j'|`. -/
noncomputable def accelSum {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  ‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖

/-- Indicator of `‖W‖ ≤ 11` (the support of `ψ` and of its derivative). -/
noncomputable def ind11 {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  if ‖scaledW a H τ i j‖ ≤ 11 then 1 else 0

/-- The weight `μ ψ χ_u`. -/
noncomputable def pairWt {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) * chiU a H b i j u τ

/-- The majorant weight `μ 1_{‖W‖≤11} χ_u`. -/
noncomputable def pairInd {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ

/-- The norm of an absolutely continuous path that avoids zero is absolutely continuous. -/
theorem norm_ac_of_ac {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ℝ → E} {L : ℝ} (hL : 0 ≤ L) (hX0 : ∀ τ ∈ Icc 0 L, X τ ≠ 0)
    (hXac : AbsolutelyContinuousOnInterval X 0 L) :
    AbsolutelyContinuousOnInterval (fun τ => ‖X τ‖) 0 L :=
  ac_comp_contDiffOn (f := fun x : E => ‖x‖) (U := {0}ᶜ) isOpen_compl_singleton
    (fun x hx => (contDiffAt_norm ℝ hx : ContDiffAt ℝ 1 (fun x : E => ‖x‖) x).contDiffWithinAt)
    hL hXac (fun τ hτ => mem_compl_singleton_iff.mpr (hX0 τ hτ))

/-- The standing hypotheses of the pair calculus, in terms of `relX` and the scaled data. -/
theorem pair_hyps {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    (∀ τ ∈ Icc 0 (H * s), relX a (τ / H) i j ≠ 0) ∧
    AbsolutelyContinuousOnInterval (fun τ => relX a (τ / H) i j) 0 (H * s) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => relX a (τ / H) i j) (scaledW a H τ i j) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => scaledW a H τ i j) 0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) τ) := by
  have hH0 := speedScale_pos hH
  have hmapT : ∀ τ ∈ Icc 0 (H * s), τ / H ∈ Icc 0 p.T := by
    intro τ hτ
    refine ⟨div_nonneg hτ.1 hH0.le, ?_⟩
    have h1 : τ / H ≤ s := (div_le_iff₀ hH0).mpr (by linarith [hτ.2])
    exact le_trans h1 hs.2
  have hxi := path_regularity p a ha hH hs i
  have hxj := path_regularity p a ha hH hs j
  refine ⟨fun τ hτ => norm_pos_iff.mp (ha.distinct (τ / H) (hmapT τ hτ) i j hij),
    hxi.2.2.1.sub hxj.2.2.1, fun τ hτ => (hxi.2.2.2.1 τ hτ).sub (hxj.2.2.2.1 τ hτ),
    hxi.1.sub hxj.1, ?_⟩
  filter_upwards [hxi.2.1, hxj.2.1] with τ h1 h2 hτ
  exact (h1 hτ).sub (h2 hτ)

/-- Scalar bounds for the mollified inverse `μ` along the pair radius. -/
theorem mu_scalar_bounds {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r : ℝ, 0 ≤ r → (r ≤ 1 → stressMu r = 1 ∧ deriv stressMu r = 0 ∧
      deriv (deriv stressMu) r = 0) ∧ 1 / (1 + r) ≤ stressMu r ∧ r * stressMu r ≤ 2 ∧
      |deriv stressMu r| ≤ C * stressMu r ^ 2 ∧ |deriv (deriv stressMu) r| ≤ C * stressMu r ^ 3)
    {r : ℝ} (hr : 0 < r) :
    r * |deriv stressMu r| ≤ 2 * C * stressMu r ∧
    r * |deriv (deriv stressMu) r| ≤ 2 * C * stressMu r ^ 2 ∧ 0 ≤ stressMu r := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hC r hr.le
  have hm0 : 0 ≤ stressMu r := le_trans (by positivity) h1
  refine ⟨?_, ?_, hm0⟩
  · calc r * |deriv stressMu r| ≤ r * (C * stressMu r ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hr.le
      _ = C * stressMu r * (r * stressMu r) := by ring
      _ ≤ C * stressMu r * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 hm0)
      _ = 2 * C * stressMu r := by ring
  · calc r * |deriv (deriv stressMu) r| ≤ r * (C * stressMu r ^ 3) :=
          mul_le_mul_of_nonneg_left h4 hr.le
      _ = C * stressMu r ^ 2 * (r * stressMu r) := by ring
      _ ≤ C * stressMu r ^ 2 * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0 (sq_nonneg _))
      _ = 2 * C * stressMu r ^ 2 := by ring

/-- The scalar second-order bound used for `m'' ` in (C5). -/
theorem mu_second_scalar {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ r : ℝ, 0 ≤ r → (r ≤ 1 → stressMu r = 1 ∧ deriv stressMu r = 0 ∧
      deriv (deriv stressMu) r = 0) ∧ 1 / (1 + r) ≤ stressMu r ∧ r * stressMu r ≤ 2 ∧
      |deriv stressMu r| ≤ C * stressMu r ^ 2 ∧ |deriv (deriv stressMu) r| ≤ C * stressMu r ^ 3)
    {rr : ℝ} (hr : 0 < rr) {q Wn A e : ℝ} (hWn : 0 ≤ Wn) (hA : 0 ≤ A)
    (hq : |q| ≤ Wn) (he : |e| ≤ A) :
    |rr * (deriv (deriv stressMu) rr * q ^ 2 +
        deriv stressMu rr * ((Wn ^ 2 - q ^ 2) / rr + e))|
      ≤ 5 * C * ((if 1 ≤ rr then stressMu rr ^ 2 * Wn ^ 2 else 0) + stressMu rr * A) := by
  obtain ⟨hsw, h1, h2, h3, h4⟩ := hC rr hr.le
  have hm0 : 0 ≤ stressMu rr := le_trans (by positivity) h1
  have hq0 : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2 : q ^ 2 ≤ Wn ^ 2 := by nlinarith [abs_nonneg q, sq_abs q]
  have hrne : rr ≠ 0 := hr.ne'
  have hDabs : |(Wn ^ 2 - q ^ 2) / rr + e| ≤ Wn ^ 2 / rr + A := by
    have ha1 : |(Wn ^ 2 - q ^ 2) / rr| ≤ Wn ^ 2 / rr := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) hr.le
    calc |(Wn ^ 2 - q ^ 2) / rr + e| ≤ |(Wn ^ 2 - q ^ 2) / rr| + |e| := abs_add_le _ _
      _ ≤ Wn ^ 2 / rr + A := add_le_add ha1 he
  by_cases h1' : 1 ≤ rr
  · simp only [h1', if_true]
    have hL : |rr * (deriv (deriv stressMu) rr * q ^ 2 +
        deriv stressMu rr * ((Wn ^ 2 - q ^ 2) / rr + e))|
        ≤ rr * (|deriv (deriv stressMu) rr| * q ^ 2 +
          |deriv stressMu rr| * |(Wn ^ 2 - q ^ 2) / rr + e|) := by
      rw [abs_mul, abs_of_pos hr]
      apply mul_le_mul_of_nonneg_left _ hr.le
      calc |deriv (deriv stressMu) rr * q ^ 2 +
            deriv stressMu rr * ((Wn ^ 2 - q ^ 2) / rr + e)|
          ≤ |deriv (deriv stressMu) rr * q ^ 2| +
            |deriv stressMu rr * ((Wn ^ 2 - q ^ 2) / rr + e)| := abs_add_le _ _
        _ = |deriv (deriv stressMu) rr| * q ^ 2 +
            |deriv stressMu rr| * |(Wn ^ 2 - q ^ 2) / rr + e| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    have T1 : rr * (|deriv (deriv stressMu) rr| * q ^ 2) ≤ 2 * C * stressMu rr ^ 2 * Wn ^ 2 := by
      calc rr * (|deriv (deriv stressMu) rr| * q ^ 2)
          ≤ rr * ((C * stressMu rr ^ 3) * Wn ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h4 hq2 hq0
              (mul_nonneg hC0 (pow_nonneg hm0 3))) hr.le
        _ = (C * stressMu rr ^ 2 * Wn ^ 2) * (rr * stressMu rr) := by ring
        _ ≤ (C * stressMu rr ^ 2 * Wn ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (sq_nonneg _))
        _ = 2 * C * stressMu rr ^ 2 * Wn ^ 2 := by ring
    have T2 : rr * (|deriv stressMu rr| * |(Wn ^ 2 - q ^ 2) / rr + e|)
        ≤ C * stressMu rr ^ 2 * Wn ^ 2 + 2 * C * stressMu rr * A := by
      calc rr * (|deriv stressMu rr| * |(Wn ^ 2 - q ^ 2) / rr + e|)
          ≤ rr * ((C * stressMu rr ^ 2) * (Wn ^ 2 / rr + A)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h3 hDabs (abs_nonneg _)
              (mul_nonneg hC0 (sq_nonneg _))) hr.le
        _ = C * stressMu rr ^ 2 * Wn ^ 2 + (C * stressMu rr * A) * (rr * stressMu rr) := by
          field_simp
        _ ≤ C * stressMu rr ^ 2 * Wn ^ 2 + (C * stressMu rr * A) * 2 :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h2
            (mul_nonneg (mul_nonneg hC0 hm0) hA))
        _ = C * stressMu rr ^ 2 * Wn ^ 2 + 2 * C * stressMu rr * A := by ring
    have k1 : 0 ≤ C * stressMu rr ^ 2 * Wn ^ 2 :=
      mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (sq_nonneg _)
    have k2 : 0 ≤ C * stressMu rr * A := mul_nonneg (mul_nonneg hC0 hm0) hA
    nlinarith [hL, T1, T2, k1, k2]
  · have hr1 : rr ≤ 1 := le_of_lt (not_le.mp h1')
    obtain ⟨-, hd1, hd2⟩ := hsw hr1
    have hRHS : 0 ≤ 5 * C * ((if 1 ≤ rr then stressMu rr ^ 2 * Wn ^ 2 else 0) + stressMu rr * A) := by
      simp only [h1', if_false]
      have : 0 ≤ C * stressMu rr * A := mul_nonneg (mul_nonneg hC0 hm0) hA
      nlinarith
    rw [hd1, hd2]
    simp only [zero_mul, mul_zero, add_zero, zero_add, abs_zero]
    exact hRHS

/-- (C5) Along a pair: `m = μ(r)` is `C¹`/AC with `m' = μ'(r) r'`, `m'` is AC with the explicit a.e.
derivative `m''`, and `r |m'| ≤ C μ ‖W‖`, `r |m''| ≤ C (1_{r ≥ 1} μ² ‖W‖² + μ ‖W'‖)`. -/
theorem mu_path :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ {i j : Fin n}, i ≠ j →
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun τ => stressMu (scaledR a H τ i j))
      (deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => stressMu (scaledR a H τ i j)) 0 (H * s) ∧
    AbsolutelyContinuousOnInterval
      (fun τ => deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt
      (fun τ => deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j))
      (deriv (deriv stressMu) (scaledR a H τ i j) *
          inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2 +
        deriv stressMu (scaledR a H τ i j) *
          ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
              scaledR a H τ i j +
            inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))) τ) ∧
    (∀ τ ∈ Ioo 0 (H * s), scaledR a H τ i j *
        |deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤
      C * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖) ∧
    (∀ τ ∈ Ioo 0 (H * s), scaledR a H τ i j *
        |deriv (deriv stressMu) (scaledR a H τ i j) *
            inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2 +
          deriv stressMu (scaledR a H τ i j) *
            ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
                scaledR a H τ i j +
              inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))| ≤
      C * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2
            else 0) + stressMu (scaledR a H τ i j) * accelSum p a H τ i j)) := by
  obtain ⟨hμc, C, hC0, hC⟩ := stressMu_facts
  refine ⟨5 * C, by linarith, ?_⟩
  intro n p a ha H s hH hs i j hij
  obtain ⟨hX0, hXac, hXd, hWac, hWd⟩ := pair_hyps p a ha hH hs hij
  have hH0 := speedScale_pos hH
  have hHs0 : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  obtain ⟨hpos, hrd, hqac, hqd, -⟩ := pair_radius_regularity p a ha hH hs hij
  have hrAC : AbsolutelyContinuousOnInterval (fun τ => scaledR a H τ i j) 0 (H * s) :=
    norm_ac_of_ac hHs0 hX0 hXac
  have hμd : ∀ x : ℝ, HasDerivAt stressMu (deriv stressMu x) x := fun x =>
    ((hμc.differentiable (by simp)) x).hasDerivAt
  have hμ'c : ContDiff ℝ (⊤ : ℕ∞) (deriv stressMu) := (contDiff_infty_iff_deriv.1 hμc).2
  have hμ'd : ∀ x : ℝ, HasDerivAt (deriv stressMu) (deriv (deriv stressMu) x) x := fun x =>
    ((hμ'c.differentiable (by simp)) x).hasDerivAt
  have hm : AbsolutelyContinuousOnInterval (fun τ => stressMu (scaledR a H τ i j)) 0 (H * s) :=
    ac_comp_contDiffOn isOpen_univ (hμc.of_le (by simp)).contDiffOn hHs0 hrAC
      (fun _ _ => mem_univ _)
  have hdm : AbsolutelyContinuousOnInterval
      (fun τ => deriv stressMu (scaledR a H τ i j)) 0 (H * s) :=
    ac_comp_contDiffOn isOpen_univ (hμ'c.of_le (by simp)).contDiffOn hHs0 hrAC
      (fun _ _ => mem_univ _)
  refine ⟨?_, hm, hdm.mul hqac, ?_, ?_, ?_⟩
  · intro τ hτ
    have h1 : HasDerivAt (stressMu ∘ fun τ => scaledR a H τ i j)
        (deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ :=
      HasDerivAt.comp τ (hμd (scaledR a H τ i j)) (hrd τ hτ)
    exact h1
  · filter_upwards [hqd] with τ hτq
    intro hτ
    have h1 : HasDerivAt (deriv stressMu ∘ fun τ => scaledR a H τ i j)
        (deriv (deriv stressMu) (scaledR a H τ i j) *
          inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) τ :=
      HasDerivAt.comp τ (hμ'd (scaledR a H τ i j)) (hrd τ hτ)
    refine (h1.mul (hτq hτ)).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  · intro τ hτ
    have hr0 : 0 < scaledR a H τ i j := hpos τ (Ioo_subset_Icc_self hτ)
    obtain ⟨hb1, -, hm0⟩ := mu_scalar_bounds hC0 hC hr0
    have hN1 : ‖scaledN a H τ i j‖ = 1 :=
      norm_relN_eq_one a (τ / H) i j hr0.ne'
    have hqW : |inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤ ‖scaledW a H τ i j‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hN1, one_mul]
    calc scaledR a H τ i j *
          |deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)|
        = (scaledR a H τ i j * |deriv stressMu (scaledR a H τ i j)|) *
            |inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| := by
          rw [abs_mul]
          ring
      _ ≤ (2 * C * stressMu (scaledR a H τ i j)) * ‖scaledW a H τ i j‖ :=
          mul_le_mul hb1 hqW (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hC0) hm0)
      _ ≤ 5 * C * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          have : 0 ≤ C * stressMu (scaledR a H τ i j) := mul_nonneg hC0 hm0
          linarith
  · intro τ hτ
    have hr0 : 0 < scaledR a H τ i j := hpos τ (Ioo_subset_Icc_self hτ)
    obtain ⟨-, hb2, -⟩ := mu_scalar_bounds hC0 hC hr0
    have hN1 : ‖scaledN a H τ i j‖ = 1 :=
      norm_relN_eq_one a (τ / H) i j hr0.ne'
    have hqW : |inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤ ‖scaledW a H τ i j‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hN1, one_mul]
    have heA : |inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)|
        ≤ accelSum p a H τ i j := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hN1, one_mul]
      exact norm_sub_le _ _
    have key := mu_second_scalar hC0 hC hr0 (norm_nonneg (scaledW a H τ i j))
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hqW heA
    rw [abs_mul, abs_of_pos hr0] at key
    exact key

/-- (C6) The weight `D_u = ψ(W) χ_u` along a pair: AC with a.e. derivative
`D' = ψ'(W)[W'] χ_u + ψ(W) χ'(V_u - b)[V_u']`, and `|D'| ≤ C 1_{‖W‖≤11} χ_u (|V_i'|+|V_j'|)`. -/
theorem weight_path :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
    ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ (b : Frame) (i j : Fin n), ∀ u ∈ Icc (0 : ℝ) 1,
    AbsolutelyContinuousOnInterval (fun τ => stressPsi (scaledW a H τ i j) * chiU a H b i j u τ)
      0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt
      (fun τ => stressPsi (scaledW a H τ i j) * chiU a H b i j u τ)
      (fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
          chiU a H b i j u τ +
        stressPsi (scaledW a H τ i j) *
          fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
            (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))) τ) ∧
    (∀ τ, |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
          chiU a H b i j u τ +
        stressPsi (scaledW a H τ i j) *
          fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
            (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| ≤
      C * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j) := by
  obtain ⟨hψc, hψb, -, hψ0, hψfd0, Cψ, hCψ0, hCψ⟩ := stressPsi_facts
  obtain ⟨hvc, hvb, hvd, -, -⟩ := velocityWeight_facts
  refine ⟨Cψ + 1, by linarith, ?_⟩
  intro n p a ha H s hH hs b i j u hu
  have hH0 := speedScale_pos hH
  have hHs0 : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hVi := path_regularity p a ha hH hs i
  have hVj := path_regularity p a ha hH hs j
  have hWac : AbsolutelyContinuousOnInterval (fun τ => scaledW a H τ i j) 0 (H * s) :=
    hVi.1.sub hVj.1
  have hWd : ∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) τ := by
    filter_upwards [hVi.2.1, hVj.2.1] with τ h1 h2 hτ
    exact (h1 hτ).sub (h2 hτ)
  have hVuAC : AbsolutelyContinuousOnInterval (fun τ => Vu a H τ i j u) 0 (H * s) :=
    (hVj.1.const_smul (1 - u)).add (hVi.1.const_smul u)
  have hVud : ∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun τ => Vu a H τ i j u) (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) τ := by
    filter_upwards [hVi.2.1, hVj.2.1] with τ h1 h2 hτ
    exact ((h2 hτ).const_smul (1 - u)).add ((h1 hτ).const_smul u)
  have hψAC : AbsolutelyContinuousOnInterval (fun τ => stressPsi (scaledW a H τ i j)) 0 (H * s) :=
    ac_comp_contDiffOn isOpen_univ (hψc.of_le (by simp)).contDiffOn hHs0 hWac
      (fun _ _ => mem_univ _)
  have hsm : ContDiff ℝ 1 (fun x : Pos => velocityWeight (x - frameVec b)) :=
    (hvc.of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hχAC : AbsolutelyContinuousOnInterval (fun τ => chiU a H b i j u τ) 0 (H * s) :=
    ac_comp_contDiffOn isOpen_univ hsm.contDiffOn hHs0 hVuAC (fun _ _ => mem_univ _)
  refine ⟨hψAC.mul hχAC, ?_, ?_⟩
  · filter_upwards [hWd, hVud] with τ hWτ hVτ
    intro hτ
    have hψd : HasFDerivAt stressPsi (fderiv ℝ stressPsi (scaledW a H τ i j))
        (scaledW a H τ i j) :=
      ((hψc.differentiable (by simp)) _).hasFDerivAt
    have hψcomp : HasDerivAt (stressPsi ∘ fun τ => scaledW a H τ i j)
        (fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)) τ :=
      hψd.comp_hasDerivAt_of_eq τ (hWτ hτ) rfl
    have hvd_at : HasFDerivAt velocityWeight
        (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)) (Vu a H τ i j u - frameVec b) :=
      ((hvc.differentiable (by simp)) _).hasFDerivAt
    have hVb : HasDerivAt (fun τ => Vu a H τ i j u - frameVec b)
        (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)) τ :=
      (hVτ hτ).sub_const _
    have hχcomp : HasDerivAt (fun τ => chiU a H b i j u τ)
        (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
          (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))) τ :=
      hvd_at.comp_hasDerivAt_of_eq τ hVb rfl
    exact hψcomp.mul hχcomp
  · intro τ
    have hχpos : 0 ≤ chiU a H b i j u τ := (hvb _).1.le
    have hψ0' : 0 ≤ stressPsi (scaledW a H τ i j) := (hψb _).1
    have hind0 : 0 ≤ ind11 a H τ i j := by
      unfold ind11
      split_ifs <;> norm_num
    have hψle : stressPsi (scaledW a H τ i j) ≤ ind11 a H τ i j := by
      unfold ind11
      by_cases hw : ‖scaledW a H τ i j‖ ≤ 11
      · simp only [hw, ↓reduceIte]
        exact (hψb _).2
      · simp only [hw, ↓reduceIte]
        exact le_of_eq (hψ0 _ (le_of_lt (not_le.mp hw)))
    have hA : ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖ ≤ accelSum p a H τ i j :=
      norm_sub_le _ _
    have hc : ‖chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j)‖ ≤ accelSum p a H τ i j := by
      unfold chord accelSum
      calc ‖(1 - u) • scaledAccel p a H τ j + u • scaledAccel p a H τ i‖
          ≤ ‖(1 - u) • scaledAccel p a H τ j‖ + ‖u • scaledAccel p a H τ i‖ := norm_add_le _ _
        _ = (1 - u) * ‖scaledAccel p a H τ j‖ + u * ‖scaledAccel p a H τ i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hu.2]),
            Real.norm_of_nonneg hu.1]
        _ ≤ ‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖ := by
          nlinarith [norm_nonneg (scaledAccel p a H τ i), norm_nonneg (scaledAccel p a H τ j),
            hu.1, hu.2]
    have hT1 : |fderiv ℝ stressPsi (scaledW a H τ i j)
        (scaledAccel p a H τ i - scaledAccel p a H τ j)| ≤
        Cψ * ind11 a H τ i j * accelSum p a H τ i j := by
      by_cases hw : ‖scaledW a H τ i j‖ ≤ 11
      · have hind : ind11 a H τ i j = 1 := by
          unfold ind11
          simp only [hw, ↓reduceIte]
        rw [hind, mul_one]
        calc |fderiv ℝ stressPsi (scaledW a H τ i j)
              (scaledAccel p a H τ i - scaledAccel p a H τ j)|
            ≤ ‖fderiv ℝ stressPsi (scaledW a H τ i j)‖ *
                ‖scaledAccel p a H τ i - scaledAccel p a H τ j‖ := by
              rw [← Real.norm_eq_abs]
              exact (fderiv ℝ stressPsi (scaledW a H τ i j)).le_opNorm _
          _ ≤ Cψ * accelSum p a H τ i j :=
              mul_le_mul (hCψ _) hA (norm_nonneg _) hCψ0
      · have hw11 : 11 ≤ ‖scaledW a H τ i j‖ := le_of_lt (not_le.mp hw)
        have hind : ind11 a H τ i j = 0 := by
          unfold ind11
          simp only [hw, ↓reduceIte]
        rw [hind, hψfd0 _ hw11]
        simp
    have hT2 : |stressPsi (scaledW a H τ i j) *
        fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
          (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| ≤
        ind11 a H τ i j * (chiU a H b i j u τ * accelSum p a H τ i j) := by
      rw [abs_mul, abs_of_nonneg hψ0']
      have hvd' : ‖fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)‖ ≤
          chiU a H b i j u τ := hvd _
      have hfc : |fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
          (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| ≤
          chiU a H b i j u τ * accelSum p a H τ i j := by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)).le_opNorm _).trans ?_
        exact mul_le_mul hvd' hc (norm_nonneg _) hχpos
      exact mul_le_mul hψle hfc (abs_nonneg _) hind0
    have hX : |fderiv ℝ stressPsi (scaledW a H τ i j)
        (scaledAccel p a H τ i - scaledAccel p a H τ j) * chiU a H b i j u τ| =
        |fderiv ℝ stressPsi (scaledW a H τ i j)
          (scaledAccel p a H τ i - scaledAccel p a H τ j)| * chiU a H b i j u τ := by
      rw [abs_mul, abs_of_nonneg hχpos]
    calc |fderiv ℝ stressPsi (scaledW a H τ i j)
          (scaledAccel p a H τ i - scaledAccel p a H τ j) * chiU a H b i j u τ +
        stressPsi (scaledW a H τ i j) *
          fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
            (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))|
        ≤ |fderiv ℝ stressPsi (scaledW a H τ i j)
            (scaledAccel p a H τ i - scaledAccel p a H τ j) * chiU a H b i j u τ| +
          |stressPsi (scaledW a H τ i j) *
            fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
              (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| := abs_add_le _ _
      _ = |fderiv ℝ stressPsi (scaledW a H τ i j)
            (scaledAccel p a H τ i - scaledAccel p a H τ j)| * chiU a H b i j u τ +
          |stressPsi (scaledW a H τ i j) *
            fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
              (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| := by rw [hX]
      _ ≤ (Cψ * ind11 a H τ i j * accelSum p a H τ i j) * chiU a H b i j u τ +
          ind11 a H τ i j * (chiU a H b i j u τ * accelSum p a H τ i j) :=
          add_le_add (mul_le_mul_of_nonneg_right hT1 hχpos) hT2
      _ = (Cψ + 1) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j := by ring

end RepulsiveChaos.StressChord
