module
public import RepulsiveChaos.Step.Shapes.Walks
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical

lemma pos_finrank : (Module.finrank ℝ Pos : ℝ) < 4 := by
  simp [Pos]
  norm_num

/-- Exponential decay of `exp(-b‖x‖)` on the position space. -/
lemma expNorm_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Pos => Real.exp (-b * ‖x‖)) := by
  have hint : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4:ℝ))) :=
    integrable_one_add_norm pos_finrank
  refine Integrable.mono' (hint.const_mul (8 * (1 + 24 / b ^ 4))) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Filter.Eventually.of_forall fun x => ?_
    have hy0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hby : 0 ≤ b * ‖x‖ := mul_nonneg hb.le hy0
    have h1 : (b * ‖x‖) ^ 4 / 24 ≤ Real.exp (b * ‖x‖) := by
      have := Real.pow_div_factorial_le_exp (b * ‖x‖) hby 4
      simpa [Nat.factorial] using this
    have h2 : ‖x‖ ^ 4 ≤ 24 * Real.exp (b * ‖x‖) / b ^ 4 := by
      have hb4 : 0 < b ^ 4 := by positivity
      rw [le_div_iff₀ hb4]
      have : (b * ‖x‖) ^ 4 = ‖x‖ ^ 4 * b ^ 4 := by ring
      nlinarith [this, h1]
    have h3 : 1 ≤ Real.exp (b * ‖x‖) := Real.one_le_exp hby
    have e1 : (1 + ‖x‖) ^ 4 ≤ 8 * (1 + ‖x‖ ^ 4) := by
      nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1), sq_nonneg ‖x‖,
        pow_nonneg hy0 3, pow_nonneg hy0 2, mul_nonneg hy0 (pow_nonneg hy0 3)]
    have e3 : (24:ℝ) * Real.exp (b * ‖x‖) / b ^ 4 = 24 / b ^ 4 * Real.exp (b * ‖x‖) := by ring
    have h4 : (1 + ‖x‖) ^ 4 ≤ 8 * (1 + 24 / b ^ 4) * Real.exp (b * ‖x‖) := by
      have : 8 * (1 + ‖x‖ ^ 4) ≤ 8 * (1 + 24 / b ^ 4 * Real.exp (b * ‖x‖)) := by
        have := h2; rw [e3] at this; nlinarith [this]
      nlinarith [this, h3, e1]
    have hpos : 0 < (1 + ‖x‖) ^ 4 := by positivity
    have key : Real.exp (-(b * ‖x‖)) * (1 + ‖x‖) ^ 4 ≤ 8 * (1 + 24 / b ^ 4) := by
      have hexp : Real.exp (-(b * ‖x‖)) * Real.exp (b * ‖x‖) = 1 := by
        rw [← Real.exp_add]; simp
      have hE := Real.exp_pos (-(b * ‖x‖))
      calc Real.exp (-(b * ‖x‖)) * (1 + ‖x‖) ^ 4
          ≤ Real.exp (-(b * ‖x‖)) * (8 * (1 + 24 / b ^ 4) * Real.exp (b * ‖x‖)) :=
            mul_le_mul_of_nonneg_left h4 hE.le
        _ = 8 * (1 + 24 / b ^ 4) * (Real.exp (-(b * ‖x‖)) * Real.exp (b * ‖x‖)) := by ring
        _ = 8 * (1 + 24 / b ^ 4) := by rw [hexp, mul_one]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [show (-(4:ℝ)) = -((4:ℕ):ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    have := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hpos.le)
    calc Real.exp (-b * ‖x‖) = Real.exp (-(b * ‖x‖)) * (1 + ‖x‖) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]; ring_nf
      _ ≤ _ := by
          exact this

lemma closedCube_eq (d : ℝ) (c : GridCell) : closedCube d c = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
    Icc (fun k => d * (c k : ℝ)) (fun k => d * ((c k : ℝ) + 1)) := by
  ext x
  simp only [closedCube, mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def]
  exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩

lemma closedCube_measurableSet (d : ℝ) (c : GridCell) : MeasurableSet (closedCube d c) := by
  rw [closedCube_eq]
  exact measurableSet_Icc.preimage (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable

/-- The closed cube of side `d` has Lebesgue measure `d^3`. -/
lemma volume_closedCube {d : ℝ} (hd : 0 < d) (c : GridCell) :
    volume (closedCube d c) = ENNReal.ofReal (d ^ 3) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hset : closedCube d c = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      Icc (fun k => d * (c k : ℝ)) (fun k => d * ((c k : ℝ) + 1)) := by
    ext x
    simp only [closedCube, mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def]
    exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩
  rw [hset, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have : ∀ k : Fin 3, d * ((c k : ℝ) + 1) - d * (c k : ℝ) = d := fun k => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hd.le]

/-- The density is positive and bounded by the decay envelope. -/
lemma density_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 < f t z ∧ f t z ≤ Cd * Real.exp (-cd * (‖z.1‖ + ‖z.2‖)) := by
  refine ⟨hf.positive t ht z, ?_⟩
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  exact h

/-- The density is continuous in the phase variable. -/
lemma density_continuous {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h1 : ContinuousOn (fun z : Phase => f t z) univ := by
    have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ univ) :=
      hf.smooth.continuousOn
    have hmap : ContinuousOn (fun z : Phase => (t, z)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hc.comp hmap (fun z _ => ⟨ht, mem_univ z⟩))
  exact continuousOn_univ.mp h1

/-- Pointwise bound on `exp ψ · f` for weights of linear growth in the velocity. -/
lemma weight_density_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) (z : Phase) :
    Real.exp (ψ z) * f t z ≤
      Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) := by
  obtain ⟨_, hbd⟩ := density_bound hf ht z
  have hexp : Real.exp (ψ z) ≤ Real.exp L₀ * Real.exp (cd / 2 * ‖z.2‖) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hψ z)
  have hfpos := (density_bound hf ht z).1
  calc Real.exp (ψ z) * f t z
      ≤ (Real.exp L₀ * Real.exp (cd / 2 * ‖z.2‖)) * (Cd * Real.exp (-cd * (‖z.1‖ + ‖z.2‖))) :=
        mul_le_mul hexp hbd hfpos.le (by positivity)
    _ = Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) := by
        have key : Real.exp (-cd * (‖z.1‖ + ‖z.2‖)) * Real.exp (cd / 2 * ‖z.2‖) =
            Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← key]; ring

/-- Integrability of `exp ψ · f` for weights with linear growth in the velocity. -/
lemma weight_integrable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) :
    Integrable (fun z => Real.exp (ψ z) * f t z) := by
  have hcd : 0 < cd := hf.c_pos
  have hbd : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  refine Integrable.mono' hbd ?_ ?_
  · have hc := density_continuous hf ht
    exact ((Real.measurable_exp.comp hψm).mul hc.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have h0 : 0 ≤ Real.exp (ψ z) * f t z := mul_nonneg (Real.exp_pos _).le (hf.positive t ht z).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact weight_density_bound hf ht hψ z

/-- Moment bound: `∫ e^ψ f ≤ K` with `K` depending only on the data and `L₀`. -/
lemma weight_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) :
    ∫ z, Real.exp (ψ z) * f t z ≤
      Cd * Real.exp L₀ * ((∫ x : Pos, Real.exp (-cd * ‖x‖)) *
        ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) := by
  have hcd : 0 < cd := hf.c_pos
  have hint := weight_integrable hf ht hψm hψ
  have hbd_int : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  calc ∫ z, Real.exp (ψ z) * f t z
      ≤ ∫ z, Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) :=
        integral_mono hint hbd_int (fun z => weight_density_bound hf ht hψ z)
    _ = Cd * Real.exp L₀ * ((∫ x : Pos, Real.exp (-cd * ‖x‖)) *
          ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) := by
        rw [integral_const_mul]
        congr 1
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (fun x : Pos => Real.exp (-cd * ‖x‖))
          (fun v : Pos => Real.exp (-(cd / 2) * ‖v‖))

/-- Cube bound: `∫_{cube c} e^ψ f ≤ K d³`, with `K` independent of `c`, `d`, `N`. -/
lemma cube_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖)
    {d : ℝ} (hd : 0 < d) (c : GridCell) :
    ∫ z : Phase, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 * (Real.exp (ψ z) * f t z) ≤
      (Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3 := by
  have hcd : 0 < cd := hf.c_pos
  have hcube : MeasurableSet (closedCube d c) := closedCube_measurableSet d c
  have hg_int : Integrable (fun v : Pos => Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖v‖)) :=
    (expNorm_integrable (half_pos hcd)).const_mul _
  have hprod_int : Integrable (fun z : Phase =>
      (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 *
        (Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    refine Integrable.mul_prod ?_ hg_int
    exact (integrable_indicator_iff hcube).2 (integrableOn_const (by
      rw [volume_closedCube hd]; exact ENNReal.ofReal_ne_top))
  have hpt : ∀ z : Phase, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 *
      (Real.exp (ψ z) * f t z) ≤ (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 *
      (Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖z.2‖)) := by
    intro z
    have hind : 0 ≤ (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    apply mul_le_mul_of_nonneg_left _ hind
    have hw := weight_density_bound hf ht hψ z
    have hx : Real.exp (-cd * ‖z.1‖) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg z.1])
    have hC : 0 ≤ Cd * Real.exp L₀ := mul_nonneg hf.C_pos.le (Real.exp_pos _).le
    calc Real.exp (ψ z) * f t z ≤ Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) *
          Real.exp (-(cd / 2) * ‖z.2‖)) := hw
      _ ≤ Cd * Real.exp L₀ * (1 * Real.exp (-(cd / 2) * ‖z.2‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le) hC
      _ = Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖z.2‖) := by ring
  have hLint : Integrable (fun z : Phase => (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 *
      (Real.exp (ψ z) * f t z)) := by
    refine Integrable.mono' hprod_int ?_ ?_
    · have hc := density_continuous hf ht
      refine Measurable.aestronglyMeasurable ?_
      exact ((measurable_const.indicator hcube).comp measurable_fst).mul
        ((Real.measurable_exp.comp hψm).mul hc.measurable)
    · refine Filter.Eventually.of_forall fun z => ?_
      have h0 : 0 ≤ Real.exp (ψ z) * f t z :=
        mul_nonneg (Real.exp_pos _).le (hf.positive t ht z).le
      have hind : 0 ≤ (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hind h0)]
      exact hpt z
  calc ∫ z : Phase, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 * (Real.exp (ψ z) * f t z)
      ≤ ∫ z : Phase, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 *
          (Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖z.2‖)) :=
        integral_mono hLint hprod_int hpt
    _ = (Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) *
          (volume (closedCube d c)).toReal := by
        have hprodEq : ∫ z : Phase, (closedCube d c).indicator (fun _ => (1:ℝ)) z.1 *
            (Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖z.2‖)) ∂(volume.prod volume) =
            (∫ x : Pos, (closedCube d c).indicator (fun _ => (1:ℝ)) x) *
              ∫ v : Pos, Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖v‖) :=
          integral_prod_mul (fun x : Pos => (closedCube d c).indicator (fun _ => (1:ℝ)) x)
            (fun v : Pos => Cd * Real.exp L₀ * Real.exp (-(cd / 2) * ‖v‖))
        rw [Measure.volume_eq_prod, hprodEq, integral_indicator_const _ hcube, smul_eq_mul,
          mul_one, integral_const_mul, measureReal_def]
        ring
    _ = (Cd * Real.exp L₀ * ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) * d ^ 3 := by
        rw [volume_closedCube hd, ENNReal.toReal_ofReal (pow_nonneg hd.le 3)]

end RepulsiveChaos
