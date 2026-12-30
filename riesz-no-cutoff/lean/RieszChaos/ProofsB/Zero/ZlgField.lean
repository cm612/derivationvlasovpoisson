module

public import RieszChaos.ProofsB.Zero.ZlgDisp

/-! # Z5: the Riesz field of the mixture differs from the field of `f_t` by `O(η)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace ENNReal

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

/-- The one-variable weight `W(y) = (1+|y|²)^{-4}`. -/
noncomputable def zlgW (y : Pos) : ℝ := (1 + ‖y‖ ^ 2) ^ (-(4 : ℝ))

theorem zlgW_nonneg (y : Pos) : 0 ≤ zlgW y :=
  Real.rpow_nonneg (by positivity) _

theorem zlgW_integrable : Integrable (fun v : Pos => zlgW v) (volume : Measure Pos) :=
  integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)

theorem zlgW_eq_inv (y : Pos) : zlgW y = ((1 + ‖y‖ ^ 2) ^ 4)⁻¹ := by
  unfold zlgW
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem zlgP_eq (z : Phase) : zlgP z = zlgW z.1 * zlgW z.2 := by
  unfold zlgP
  rw [zlgW_eq_inv, zlgW_eq_inv, mul_inv]

/-- Velocity integrals of a pointwise dominated nonnegative continuous function. -/
theorem zlg_int_bound {u : Phase → ℝ} {c : ℝ} (hu_cont : Continuous u)
    (hu0 : ∀ z, 0 ≤ u z) (hu : ∀ z, u z ≤ c * zlgP z) (hc : 0 ≤ c) (y : Pos) :
    Integrable (fun v : Pos => u (y, v)) ∧
      ∫ v : Pos, u (y, v) ≤ c * (∫ v : Pos, zlgW v) * zlgW y := by
  have hmaj : Integrable (fun v : Pos => c * zlgW y * zlgW v) :=
    zlgW_integrable.const_mul _
  have hbd : ∀ v : Pos, u (y, v) ≤ c * zlgW y * zlgW v := fun v => by
    have := hu (y, v)
    rw [zlgP_eq] at this
    simp only at this
    linarith [show c * (zlgW y * zlgW v) = c * zlgW y * zlgW v by ring]
  have hint : Integrable (fun v : Pos => u (y, v)) := by
    refine Integrable.mono' hmaj ?_ ?_
    · exact (hu_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (hu0 _)]
        exact hbd v
  refine ⟨hint, ?_⟩
  calc ∫ v : Pos, u (y, v) ≤ ∫ v : Pos, c * zlgW y * zlgW v :=
        integral_mono hint hmaj hbd
    _ = c * zlgW y * ∫ v : Pos, zlgW v := integral_const_mul _ _
    _ = c * (∫ v : Pos, zlgW v) * zlgW y := by ring

/-- Velocity-integral bound for the difference `η (q - p)`. -/
theorem zlg_vint_diff {p q : Phase → ℝ} {η cp cq : ℝ} (hp : Continuous p) (hq : Continuous q)
    (hp0 : ∀ z, 0 ≤ p z) (hq0 : ∀ z, 0 ≤ q z) (hp1 : ∀ z, p z ≤ cp * zlgP z)
    (hq1 : ∀ z, q z ≤ cq * zlgP z) (hcp : 0 ≤ cp) (hcq : 0 ≤ cq) (hη : 0 ≤ η) (y : Pos) :
    ‖∫ v : Pos, η * (q (y, v) - p (y, v))‖ ≤
      η * (cq + cp) * (∫ v : Pos, zlgW v) * zlgW y := by
  obtain ⟨hpi, hpb⟩ := zlg_int_bound hp hp0 hp1 hcp y
  obtain ⟨hqi, hqb⟩ := zlg_int_bound hq hq0 hq1 hcq y
  have hdiff : Integrable (fun v : Pos => η * (q (y, v) - p (y, v))) := (hqi.sub hpi).const_mul η
  have hpt : ∀ v : Pos, ‖η * (q (y, v) - p (y, v))‖ ≤ η * (q (y, v) + p (y, v)) := by
    intro v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη]
    apply mul_le_mul_of_nonneg_left _ hη
    rw [abs_le]
    constructor <;> linarith [hp0 (y, v), hq0 (y, v)]
  calc ‖∫ v : Pos, η * (q (y, v) - p (y, v))‖ ≤ ∫ v : Pos, ‖η * (q (y, v) - p (y, v))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, η * (q (y, v) + p (y, v)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
          ((hqi.add hpi).const_mul η) (Eventually.of_forall hpt)
    _ = η * ((∫ v : Pos, q (y, v)) + ∫ v : Pos, p (y, v)) := by
        rw [integral_const_mul, integral_add hqi hpi]
    _ ≤ η * ((cq * (∫ v : Pos, zlgW v) * zlgW y) + (cp * (∫ v : Pos, zlgW v) * zlgW y)) :=
        mul_le_mul_of_nonneg_left (add_le_add hqb hpb) hη
    _ = η * (cq + cp) * (∫ v : Pos, zlgW v) * zlgW y := by ring

theorem zlg_rho_meas {u : Phase → ℝ} (hu : Continuous u) :
    StronglyMeasurable (fun y : Pos => ∫ v : Pos, u (y, v)) :=
  hu.stronglyMeasurable.integral_prod_right'

theorem zlg_W_kint {α : ℝ} (hα : IsRieszExponent α) (x : Pos) :
    Integrable (fun y : Pos => zlgW y * ‖rieszKernel α (x - y)‖) := by
  have h := (integrable_kernel_decay hα x).comp_sub_left x
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp [zlgW, sub_sub_cancel]

theorem zlg_kint {α : ℝ} (hα : IsRieszExponent α) {ρ : Pos → ℝ} (hρm : StronglyMeasurable ρ)
    {c : ℝ} (hρ : ∀ y, ‖ρ y‖ ≤ c * zlgW y) (x : Pos) :
    Integrable (fun y : Pos => ρ y • rieszKernel α (x - y)) := by
  refine Integrable.mono' ((zlg_W_kint hα x).const_mul c) ?_ ?_
  · exact hρm.aestronglyMeasurable.smul
      ((measurable_rieszKernel α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [norm_smul]
      calc ‖ρ y‖ * ‖rieszKernel α (x - y)‖ ≤ (c * zlgW y) * ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg _)
        _ = c * (zlgW y * ‖rieszKernel α (x - y)‖) := by ring

/-- **Z5**: the Riesz field of the mixture `zlgF η t` is `O(η)` away from the field of `f_t`. -/
theorem zlg_field {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α (zlgF hα h g0 η) t x - rieszField α f t x‖ ≤ C * η := by
  obtain ⟨Cf, hCf0, hCf⟩ := zlg_f_decay h
  obtain ⟨Cg, hCg0, hCg⟩ := zlg_G_decay hα h hE
  have hIB0 : 0 ≤ ∫ v : Pos, zlgW v := integral_nonneg fun v => zlgW_nonneg v
  obtain ⟨Kb, hKb0, hKbJ⟩ : ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ x : Pos,
      ∫ y : Pos, zlgW y * ‖rieszKernel α (x - y)‖ ≤ Kb := by
    have hnn : 0 ≤ ∫ z : Pos, (1 + ‖(0 : Pos) - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ :=
      integral_nonneg fun z => mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
    refine ⟨(∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)) +
      ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ)), hnn.trans (integral_kernel_decay_le hα 0), ?_⟩
    intro x
    calc ∫ y : Pos, zlgW y * ‖rieszKernel α (x - y)‖
        = ∫ y : Pos, (1 + ‖x - (x - y)‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α (x - y)‖ := by
          simp [zlgW, sub_sub_cancel]
      _ = ∫ z : Pos, (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ :=
          integral_sub_left_eq_self (μ := volume)
            (fun z : Pos => (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) x
      _ ≤ _ := integral_kernel_decay_le hα x
  refine ⟨(Cg + Cf) * (∫ v : Pos, zlgW v) * Kb,
    mul_nonneg (mul_nonneg (by linarith) hIB0) hKb0, fun η hη t ht x => ?_⟩
  have hη0 : 0 < η := hη.1
  have h1η : (0 : ℝ) ≤ 1 - η := by linarith [hη.2]
  have hft : Continuous (f t) := (h.schwartz.contDiff t ht).continuous
  have hGc : Continuous (zlgG hα h g0 t) := (zlgG_contDiff hα h hE ht).continuous
  have hFc : Continuous (zlgF hα h g0 η t) :=
    (continuous_const.mul hft).add (continuous_const.mul hGc)
  have hf0 : ∀ z : Phase, 0 ≤ f t z := fun z => h.nonnegative t ht z
  have hG0 : ∀ z : Phase, 0 ≤ zlgG hα h g0 t z := fun z => (zlgG_pos hα h hE t z).le
  have hF0 : ∀ z : Phase, 0 ≤ zlgF hα h g0 η t z := fun z =>
    add_nonneg (mul_nonneg h1η (hf0 z)) (mul_nonneg hη0.le (hG0 z))
  have hFle : ∀ z : Phase, zlgF hα h g0 η t z ≤ (Cf + Cg) * zlgP z := by
    intro z
    have hP : 0 ≤ zlgP z := by unfold zlgP; positivity
    have a1 := mul_le_mul_of_nonneg_left (hCf t ht z) h1η
    have a2 := mul_le_mul_of_nonneg_left (hCg t ht z) hη0.le
    unfold zlgF
    nlinarith [mul_nonneg (mul_nonneg hη0.le hCf0) hP, mul_nonneg h1η (mul_nonneg hCg0 hP)]
  have hfle : ∀ z : Phase, f t z ≤ Cf * zlgP z := fun z => hCf t ht z
  have hGle : ∀ z : Phase, zlgG hα h g0 t z ≤ Cg * zlgP z := fun z => hCg t ht z
  -- density difference is an η-weighted velocity integral of `G - f`
  have hD : ∀ y : Pos, spatialDensity (zlgF hα h g0 η) t y - spatialDensity f t y =
      ∫ v : Pos, η * (zlgG hα h g0 t (y, v) - f t (y, v)) := by
    intro y
    have hi := (zlg_int_bound hFc hF0 hFle (by linarith : (0 : ℝ) ≤ Cf + Cg) y).1
    have hj := (zlg_int_bound hft hf0 hfle hCf0 y).1
    have hpt : (fun v : Pos => zlgF hα h g0 η t (y, v) - f t (y, v)) =
        fun v => η * (zlgG hα h g0 t (y, v) - f t (y, v)) := by
      funext v
      unfold zlgF
      ring
    unfold spatialDensity
    rw [← integral_sub hi hj, hpt]
  have hDy := fun y : Pos => zlg_vint_diff hft hGc hf0 hG0 hfle hGle hCf0 hCg0 hη0.le y
  have hρFb : ∀ y : Pos, ‖spatialDensity (zlgF hα h g0 η) t y‖ ≤
      (Cf + Cg) * (∫ v : Pos, zlgW v) * zlgW y := by
    intro y
    unfold spatialDensity
    rw [Real.norm_of_nonneg (integral_nonneg fun v => hF0 (y, v))]
    exact (zlg_int_bound hFc hF0 hFle (by linarith) y).2
  have hρfb : ∀ y : Pos, ‖spatialDensity f t y‖ ≤ Cf * (∫ v : Pos, zlgW v) * zlgW y := by
    intro y
    unfold spatialDensity
    rw [Real.norm_of_nonneg (integral_nonneg fun v => hf0 (y, v))]
    exact (zlg_int_bound hft hf0 hfle hCf0 y).2
  have hintF : Integrable (fun y : Pos => spatialDensity (zlgF hα h g0 η) t y •
      rieszKernel α (x - y)) := zlg_kint hα (zlg_rho_meas hFc) hρFb x
  have hintf : Integrable (fun y : Pos => spatialDensity f t y • rieszKernel α (x - y)) :=
    zlg_kint hα (zlg_rho_meas hft) hρfb x
  have hsub : rieszField α (zlgF hα h g0 η) t x - rieszField α f t x =
      ∫ y : Pos, (spatialDensity (zlgF hα h g0 η) t y - spatialDensity f t y) •
        rieszKernel α (x - y) := by
    unfold rieszField
    rw [← integral_sub hintF hintf]
    congr 1
    funext y
    rw [sub_smul]
  have hbd : ∀ y : Pos, ‖(spatialDensity (zlgF hα h g0 η) t y - spatialDensity f t y) •
      rieszKernel α (x - y)‖ ≤
        η * ((Cg + Cf) * (∫ v : Pos, zlgW v)) * (zlgW y * ‖rieszKernel α (x - y)‖) := by
    intro y
    rw [norm_smul, hD y]
    have h2 := mul_le_mul_of_nonneg_right (hDy y) (norm_nonneg (rieszKernel α (x - y)))
    exact h2.trans (le_of_eq (by ring))
  have hbdint : Integrable (fun y : Pos =>
      η * ((Cg + Cf) * (∫ v : Pos, zlgW v)) * (zlgW y * ‖rieszKernel α (x - y)‖)) :=
    (zlg_W_kint hα x).const_mul _
  rw [hsub]
  calc ‖∫ y : Pos, (spatialDensity (zlgF hα h g0 η) t y - spatialDensity f t y) •
        rieszKernel α (x - y)‖
      ≤ ∫ y : Pos, ‖(spatialDensity (zlgF hα h g0 η) t y - spatialDensity f t y) •
        rieszKernel α (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, η * ((Cg + Cf) * (∫ v : Pos, zlgW v)) * (zlgW y * ‖rieszKernel α (x - y)‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hbdint
          (Eventually.of_forall hbd)
    _ = η * ((Cg + Cf) * (∫ v : Pos, zlgW v)) *
          ∫ y : Pos, zlgW y * ‖rieszKernel α (x - y)‖ := integral_const_mul _ _
    _ ≤ η * ((Cg + Cf) * (∫ v : Pos, zlgW v)) * Kb :=
        mul_le_mul_of_nonneg_left (hKbJ x) (by have := hIB0; positivity)
    _ = (Cg + Cf) * (∫ v : Pos, zlgW v) * Kb * η := by ring

end RieszChaos
