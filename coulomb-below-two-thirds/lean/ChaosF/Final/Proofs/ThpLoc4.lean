module

public import ChaosF.Final.Proofs.ThpLoc2

/-! # Job T2d, part 1: the class `IsLEClass'` (tail version of Part A `LocalClass`)

Copies of the Part A declarations `IsLEClass.tail_const_pos`, `le_exp_norm`, `integrable_slice`,
`continuous_selfField`, `selfField_bounds`, `continuous_fderiv_selfField`, `exists_flow`, with
`IsLEClass` ↦ `IsLEClass'`. The only change in the proofs: the Hölder constant of the density is
`H₀ Cw + 2 Cκ A` (`IsLEClass'.density_bounds'`) instead of `(2 + H₀ e^{H₀}) Cκ A`. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- The tail constant of a class member is positive (`0 < f ≤ A e^{…}`). -/
theorem IsLEClass'.tail_const_pos' {δ A c H₀ α : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsLEClass' δ A c H₀ α f) : 0 < A := by
  have h1 := hf.pos 0 0
  have h2 := hf.le_exp 0 0
  have h3 := Real.exp_pos (-(c * max 0 (‖(0 : Phase).2‖ - 1)))
  by_contra h
  push Not at h
  nlinarith

/-- The tail of a class member in integrable form: `f_t(x, v) ≤ A e^c e^{-c|v|}`. -/
theorem IsLEClass'.le_exp_norm' {δ A c H₀ α : ℝ} {f : ℝ → Phase → ℝ} (hf : IsLEClass' δ A c H₀ α f)
    (hc : 0 < c) (t : ℝ) (z : Phase) :
    f t z ≤ A * Real.exp c * Real.exp (-(c * ‖z.2‖)) := by
  refine (hf.le_exp t z).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.tail_const_pos'.le
  have := le_max_right 0 (‖z.2‖ - 1)
  nlinarith

/-- Velocity slices of a class member are integrable. -/
theorem IsLEClass'.integrable_slice' {δ A c H₀ α : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsLEClass' δ A c H₀ α f) (hc : 0 < c) (t : ℝ) (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) := by
  refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul (A * Real.exp c)) ?_
    (Filter.Eventually.of_forall fun v => ?_)
  · have : Continuous fun v : Pos => f t (x, v) :=
      hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact this.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (hf.pos t _)]
    exact hf.le_exp_norm' hc t (x, v)

/-- The self field of a class member is jointly continuous (P3, M, ~120 lines). Hint:
`‖E_t x - E_s y‖ ≤ ‖E_t x - E_t y‖ + ‖K ∗ (ρ_t - ρ_s)‖_∞`; the first term by the log-Lipschitz
bound (`selfField_bounds'`); the second by `norm_kernelConv_le` with any `r > 0`:
`≤ 4π r · 2 Cκ A + r⁻² ‖ρ_t - ρ_s‖₁` and `‖ρ_t - ρ_s‖₁ ≤ ‖f_t - f_s‖_{L¹}` → 0 as `s → t` by
Scheffé: `∫ |f_t - f_s| = 2 ∫ (f_t - f_s)⁺` (equal masses), `(f_t - f_s)⁺ ≤ f_t`, pointwise
convergence from `continuous`, dominated convergence (`tendsto_integral_filter_of_dominated_convergence`). -/
theorem IsLEClass'.continuous_selfField' {ω δ A c H₀ α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {f : ℝ → Phase → ℝ} (hf : IsLEClass' δ A c H₀ α f) :
    Continuous (fun p : ℝ × Pos => selfField ω f p.1 p.2) := by
  obtain ⟨Cκ, Cw, hCκ, hCw, hD⟩ := IsLEClass'.density_bounds' hc
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  set ρ : ℝ → Pos → ℝ := spatialDensity f with hρ
  set M := Cκ * A with hM
  have hDt := fun t => hD δ A H₀ α f hf hα t
  have hM0 : 0 ≤ M := mul_nonneg hCκ hf.tail_const_pos'.le
  have hρabs : ∀ t x, |ρ t x| ≤ M := fun t x => by
    rw [abs_of_nonneg ((hDt t).1 x).1]; exact ((hDt t).1 x).2
  have hρint : ∀ t, Integrable (ρ t) := fun t => (hDt t).2.1
  have hρ1 : ∀ t, ∫ x, |ρ t x| = 1 := fun t => by
    rw [← (hDt t).2.2.1]
    exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg ((hDt t).1 x).1)
  have hEc : ∀ t, Continuous (selfField ω f t) := fun t => by
    rw [selfField_eq_kernelConv]
    refine continuous_of_logLipschitz (L := C₁ * |ω| * (M + 1)) fun x y => ?_
    have := hC₁ ω (ρ t) M (hρint t) (hρabs t) x y
    rwa [hρ1 t] at this
  have hptw : ∀ t₀ x, Tendsto (fun t => ρ t x) (𝓝 t₀) (𝓝 (ρ t₀ x)) := by
    intro t₀ x
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => A * Real.exp c * Real.exp (-(c * ‖v‖))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t => (hf.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_of_pos (hf.pos _ _)]; exact hf.le_exp_norm' hc t (x, v)
    · exact (integrable_exp_neg_const_mul_norm hc).const_mul _
    · exact ae_of_all _ fun v => (hf.continuous.tendsto (t₀, (x, v))).comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hL1 : ∀ t₀, Tendsto (fun t => ∫ x, |ρ t x - ρ t₀ x|) (𝓝 t₀) (𝓝 0) := fun t₀ =>
    tendsto_integral_abs_sub_of_tendsto hρint (hρint t₀) (fun t x => ((hDt t).1 x).1)
      (fun t => by rw [(hDt t).2.2.1, (hDt t₀).2.2.1]) (hptw t₀)
  have hdiff : ∀ t s x, selfField ω f t x - selfField ω f s x =
      kernelConv ω (fun y => ρ t y - ρ s y) x := by
    intro t s x
    rw [selfField_eq_kernelConv, selfField_eq_kernelConv]
    unfold kernelConv
    rw [← integral_sub (integrable_kernelConv_integrand ω (hρint t) (hρabs t) x)
      (integrable_kernelConv_integrand ω (hρint s) (hρabs s) x)]
    congr 1; funext y; rw [sub_smul]
  have hsub : ∀ t s x, |ρ t x - ρ s x| ≤ M := fun t s x => by
    rw [abs_sub_le_iff]
    constructor <;> linarith [((hDt t).1 x).1, ((hDt t).1 x).2, ((hDt s).1 x).1, ((hDt s).1 x).2]
  have hunif : ∀ t₀, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x,
      ‖selfField ω f t x - selfField ω f t₀ x‖ < ε := by
    intro t₀ ε hε
    set K := |ω| * (4 * Real.pi * M) with hK
    have hK0 : 0 ≤ K := by positivity
    set r := ε / (4 * (K + 1)) with hr_def
    have hr : 0 < r := by positivity
    set η := ε * r ^ 2 / (4 * (|ω| + 1)) with hη_def
    have hη : 0 < η := by positivity
    filter_upwards [(hL1 t₀).eventually (gt_mem_nhds hη)] with t ht x
    rw [hdiff]
    have hb := norm_kernelConv_le ω (ρ := fun y => ρ t y - ρ t₀ y) ((hρint t).sub (hρint t₀))
      (hsub t t₀) hr x
    set I := ∫ y, |ρ t y - ρ t₀ y| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    have h1 : K * r ≤ ε / 4 := by
      rw [hr_def, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : |ω| * ((r ^ 2)⁻¹ * I) ≤ ε / 4 := by
      have hr2 : 0 < r ^ 2 := by positivity
      have : (r ^ 2)⁻¹ * I ≤ (r ^ 2)⁻¹ * η := mul_le_mul_of_nonneg_left ht.le (by positivity)
      have e : (r ^ 2)⁻¹ * η = ε / (4 * (|ω| + 1)) := by
        rw [hη_def]; field_simp
      rw [e] at this
      have h3 : |ω| * (ε / (4 * (|ω| + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg ω]
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans h3
    calc _ ≤ |ω| * (4 * Real.pi * r * M + (r ^ 2)⁻¹ * I) := hb
      _ = K * r + |ω| * ((r ^ 2)⁻¹ * I) := by rw [hK]; ring
      _ < ε := by linarith
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have hU : TendstoUniformly (fun p : ℝ × Pos => selfField ω f p.1) (selfField ω f t₀)
      (𝓝 (t₀, x₀)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(continuous_fst.tendsto (t₀, x₀)).eventually (hunif t₀ ε hε)] with p hp x
    rw [dist_eq_norm, norm_sub_rev]; exact hp x
  exact hU.tendsto_comp (hEc t₀).continuousAt (continuous_snd.tendsto _)

/-- Field bounds in the class (P4, L, ~60 lines). `R`, `L₀` depend only on `ω, A, c`; `K₁` also on
`α, H₀`. Hint: `selfField_eq_kernelConv`; `norm_kernelConv_le_one` (A.I3.2),
`kernelConv_logLipschitz` (A.I3.3), `kernelConv_C1_holder` (A.I3.5), all with
`density_bounds'` (`R = |ω| (4π Cκ A + 1)`, `L₀ = C₁ |ω| (Cκ A + 1)`,
`K₁ = C₆ |ω| (Cκ A + (H₀ Cw + 2 Cκ A) + 1)`). -/
theorem IsLEClass'.selfField_bounds' {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ R L₀ : ℝ, 0 < R ∧ 0 ≤ L₀ ∧ ∀ α H₀ : ℝ, 0 < α → α < 1 → ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ (δ : ℝ) (f : ℝ → Phase → ℝ), IsLEClass' δ A c H₀ α f → ∀ t,
        (∀ x, ‖selfField ω f t x‖ ≤ R) ∧
        (∀ x y, ‖selfField ω f t x - selfField ω f t y‖ ≤
          L₀ * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) ∧
        ContDiff ℝ 1 (selfField ω f t) ∧ (∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ K₁) ∧
        ∀ x y, ‖fderiv ℝ (selfField ω f t) x - fderiv ℝ (selfField ω f t) y‖ ≤
          K₁ * ‖x - y‖ ^ α := by
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  obtain ⟨Cκ, Cw, hCκ, hCw, hD⟩ := IsLEClass'.density_bounds' hc
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  set M := Cκ * |A| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨|ω| * (4 * Real.pi * M + 1), |C₁| * |ω| * (M + 1), by rw [hω1]; positivity,
    by positivity, fun α H₀ hα0 hα1 => ?_⟩
  obtain ⟨C, hC0, hC⟩ := kernelConv_C1_holder hα0 hα1
  set Hρ := |H₀ * Cw| + 2 * M with hHρ
  refine ⟨C * |ω| * (M + Hρ + 1), by positivity, fun δ f hf t => ?_⟩
  obtain ⟨hρb, hρi, hρ1, hρH⟩ := hD δ A H₀ α f hf hα0 t
  have hMA : Cκ * A = M := by rw [hM, abs_of_pos hf.tail_const_pos']
  rw [hMA] at hρb hρH
  have hρabs : ∀ x, |spatialDensity f t x| ≤ M := fun x => by
    rw [abs_of_nonneg (hρb x).1]; exact (hρb x).2
  have hI : ∫ x, |spatialDensity f t x| = 1 := by
    rw [← hρ1]
    exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hρb x).1)
  have hHρ' : ∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ Hρ * ‖x - y‖ ^ α :=
    fun x y => by
      rw [hHρ]
      exact (hρH x y).trans (mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self (H₀ * Cw)]) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨h1, h2, h3⟩ := hC ω (spatialDensity f t) M Hρ hρi hρabs hHρ'
  rw [hI] at h2 h3
  rw [selfField_eq_kernelConv]
  refine ⟨fun x => ?_, fun x y => ?_, h1, h2, h3⟩
  · have := norm_kernelConv_le_one ω hρi hρabs x
    rwa [hI] at this
  · have := hC₁ ω _ M hρi hρabs x y
    rw [hI] at this
    refine this.trans ?_
    have h0 : 0 ≤ |ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by positivity
    calc C₁ * |ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)
        = C₁ * (|ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) := by ring
      _ ≤ |C₁| * (|ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = |C₁| * |ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by ring

/-- `∇ₓE` of a class member is jointly continuous (P5, L, ~40 lines). Hint:
`continuousOn_fderiv_of_holder` (FieldTools) on `Icc (-δ) δ ×ˢ univ` with `continuous_selfField'`
and the uniform Hölder bound of `selfField_bounds'`; outside `[-δ, δ]` the field is that at
`clampLE δ t` (`clamp`), and `clampLE δ` is continuous. -/
theorem IsLEClass'.continuous_fderiv_selfField' {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {δ A c H₀ α : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → Phase → ℝ} (hf : IsLEClass' δ A c H₀ α f) :
    Continuous (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2) := by
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  obtain ⟨K₁, -, hK⟩ := hB α H₀ hα0 hα1
  have hcont := hf.continuous_selfField' (ω := ω) hc hα0
  have hon := continuousOn_fderiv_of_holder (G := selfField ω f) (a := -δ) (b := δ) (H := K₁) hα0
    hcont.continuousOn (fun τ _ => ((hK δ f hf τ).2.2.1).differentiable one_ne_zero)
    (fun τ _ => (hK δ f hf τ).2.2.2.2)
  have hclamp : ∀ t, selfField ω f t = selfField ω f (clampLE δ t) := fun t => by
    funext x; unfold selfField spatialDensity; rw [← hf.clamp t]
  have hmap : Continuous fun p : ℝ × Pos => (clampLE δ p.1, p.2) := by
    unfold clampLE; fun_prop
  have hmem : ∀ p : ℝ × Pos, (clampLE δ p.1, p.2) ∈ Icc (-δ) δ ×ˢ (univ : Set Pos) := fun p =>
    ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, mem_univ _⟩
  refine (hon.comp_continuous hmap hmem).congr fun p => ?_
  simp only [Function.comp]
  rw [← hclamp]

/-- The characteristics of a class member (P6, L, ~40 lines): a global flow, with group law,
joint continuity and Liouville. Hint: `E_t` is `K₁`-Lipschitz (`selfField_bounds'`,
`Convex.lipschitzOnWith_of_nnNorm_fderiv_le` on `univ`) and jointly continuous
(`continuous_selfField'`); `lipschitzWith_vlasovField`, `exists_flow_of_lipschitz_timedep`,
`isVlasovCharacteristic_iff`, `timedepFlow_comp`, `IsTimeDepFlow.continuous_joint`,
`vlasovFlow_measurePreserving`. -/
theorem IsLEClass'.exists_flow' {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → Phase → ℝ} (hf : IsLEClass' δ A c H₀ α f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ ∧
      (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass'.selfField_bounds' hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  have hcont := hf.continuous_selfField' (ω := ω) hc hα0
  set K : NNReal := ⟨K₁, hK₁0⟩ with hKdef
  have hLip : ∀ t, LipschitzWith K (selfField ω f t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le ((hK δ f hf t).2.2.1.differentiable one_ne_zero)
      fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hK δ f hf t).2.2.2.1 x
  have hFc : Continuous (Function.uncurry (vlasovField (selfField ω f))) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hcont.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFL := lipschitzWith_vlasovField hLip
  obtain ⟨φ, hφ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  exact ⟨φ, (isVlasovCharacteristic_iff ω f φ).2 hφ,
    fun s t r z => (timedepFlow_comp hFc hFL hφ s t r z).symm, hφ.continuous_joint hFL,
    fun s t => vlasovFlow_measurePreserving hcont hLip hφ s t⟩

end CoulombCutoff.Thp
