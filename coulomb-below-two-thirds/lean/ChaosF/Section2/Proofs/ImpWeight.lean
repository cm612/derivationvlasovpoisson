module

public import ChaosF.Section2.Proofs.ImpNear
public import ChaosF.Section2.Proofs.ImpBias

/-! # Part F, Section 2: the time-integrated near weights for the omitted-rows lemma (file ImpWeight)

Helper prefix `in_`.  For an interval `(c, e)` (time integrals over `uIoc c e`, with the time clamped to `uIcc c e` so that the
integrand is jointly continuous), a scale `y`, a step `h` and a charge `q`, the weight
`U(z,z') = (∫_I q y⁻² ψ_y(X_u z - X_u z') du) / (h (y + q y⁻²))` takes values in `[0,1]` and satisfies `∫ U dμ_a ≤ 64 ρ ballVol q`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The time clamped to the interval `uIcc c e`. -/
noncomputable def in_clamp (c e u : ℝ) : ℝ := max (min c e) (min u (max c e))

/-- The time-integrated cut-off integrand. -/
noncomputable def in_g (φ : ℝ → ℝ → Phase → Phase) (a c e y : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  in_psi y ((φ (in_clamp c e u) a z).1 - (φ (in_clamp c e u) a z').1)

/-- The weight `U_{c,e}^{y}` normalised by the step `h`. -/
noncomputable def in_U (φ : ℝ → ℝ → Phase → Phase) (a c e h y q : ℝ) (z z' : Phase) : ℝ :=
  (∫ u in uIoc c e, q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u) / (h * (y + q * (y ^ 2)⁻¹))

lemma in_clamp_mem {T pad : ℝ} {c e : ℝ} (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (u : ℝ) :
    in_clamp c e u ∈ paddedWindow T pad :=
  ib_uIcc_sub hc he (ib_clamp_mem c e u)

lemma in_clamp_id {c e u : ℝ} (hu : u ∈ uIcc c e) : in_clamp c e u = u :=
  ib_clamp_id hu

/-- The clamped integrand is jointly continuous in the time and the two marks. -/
lemma in_g_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (y : ℝ) :
    Continuous (fun x : (Phase × Phase) × ℝ =>
      in_psi y ((φ (in_clamp c e x.2) a x.1.1).1 - (φ (in_clamp c e x.2) a x.1.2).1)) := by
  have hclamp : Continuous (fun u : ℝ => in_clamp c e u) := by
    unfold in_clamp
    exact continuous_const.max (continuous_id.min continuous_const)
  have hJ : Continuous (fun x : (Phase × Phase) × ℝ => φ (in_clamp c e x.2) a x.1.1) := by
    have hG : Continuous (fun x : (Phase × Phase) × ℝ => ((in_clamp c e x.2, a, x.1.1) : ℝ × ℝ × Phase)) :=
      (hclamp.comp continuous_snd).prodMk (continuous_const.prodMk (continuous_fst.comp continuous_fst))
    exact hφ.joint_continuous.comp_continuous hG (fun x => ⟨in_clamp_mem hc he x.2, ha, mem_univ _⟩)
  have hJ' : Continuous (fun x : (Phase × Phase) × ℝ => φ (in_clamp c e x.2) a x.1.2) := by
    have hG : Continuous (fun x : (Phase × Phase) × ℝ => ((in_clamp c e x.2, a, x.1.2) : ℝ × ℝ × Phase)) :=
      (hclamp.comp continuous_snd).prodMk (continuous_const.prodMk (continuous_snd.comp continuous_fst))
    exact hφ.joint_continuous.comp_continuous hG (fun x => ⟨in_clamp_mem hc he x.2, ha, mem_univ _⟩)
  exact (in_psi_cont y).comp ((continuous_fst.comp hJ).sub (continuous_fst.comp hJ'))

/-- The numerator of `in_U` is measurable in the two marks. -/
lemma in_num_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (q y : ℝ) :
    Measurable (fun p : Phase × Phase => ∫ u in uIoc c e, q * (y ^ 2)⁻¹ * in_g φ a c e y p.1 p.2 u) := by
  have hc' : Continuous (fun x : (Phase × Phase) × ℝ => q * (y ^ 2)⁻¹ *
      in_psi y ((φ (in_clamp c e x.2) a x.1.1).1 - (φ (in_clamp c e x.2) a x.1.2).1)) :=
    continuous_const.mul (in_g_cont hφ ha hc he y)
  exact (hc'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (uIoc c e))).measurable

/-- The weight is measurable on `Phase × Phase`. -/
lemma in_U_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (h q y : ℝ) : Measurable (Function.uncurry (in_U φ a c e h y q)) := by
  unfold in_U
  exact (in_num_meas hφ ha hc he q y).div_const _

/-- The integrand of `in_U` lies in `[0, q y⁻²]`. -/
lemma in_g_bounds (φ : ℝ → ℝ → Phase → Phase) (a c e y : ℝ) (z z' : Phase) (u : ℝ) (hy : 0 < y)
    {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u ∧ q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u ≤ q * (y ^ 2)⁻¹ := by
  have h0 : 0 ≤ q * (y ^ 2)⁻¹ := mul_nonneg hq (inv_nonneg.2 (sq_nonneg _))
  have hg0 : 0 ≤ in_g φ a c e y z z' u := in_psi_nonneg _ _
  have hg1 : in_g φ a c e y z z' u ≤ 1 := in_psi_le_one _ _
  exact ⟨mul_nonneg h0 hg0, mul_le_of_le_one_right h0 hg1⟩

/-- The weight takes values in `[0, 1]` when the step is at least the length `|e - c|`. -/
lemma in_U_bounds (φ : ℝ → ℝ → Phase → Phase) (a c e h y q : ℝ) (hh : 0 < h) (hy : 0 < y) (hq : 0 ≤ q)
    (hlen : |e - c| ≤ h) (z z' : Phase) : 0 ≤ in_U φ a c e h y q z z' ∧ in_U φ a c e h y q z z' ≤ 1 := by
  have hden : 0 < h * (y + q * (y ^ 2)⁻¹) := mul_pos hh (by have := mul_nonneg hq (inv_nonneg.2 (sq_nonneg y)); linarith)
  have hnum0 : 0 ≤ ∫ u in uIoc c e, q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u :=
    setIntegral_nonneg measurableSet_uIoc fun u _ => (in_g_bounds φ a c e y z z' u hy hq).1
  have hbd : ∀ u ∈ uIoc c e, ‖q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u‖ ≤ q * (y ^ 2)⁻¹ := fun u _ => by
    rw [Real.norm_of_nonneg (in_g_bounds φ a c e y z z' u hy hq).1]
    exact (in_g_bounds φ a c e y z z' u hy hq).2
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hmass := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_uIoc_lt_top) hbd
  have hreal : volume.real (uIoc c e) = |e - c| := by
    rw [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hreal] at hmass
  rw [Real.norm_of_nonneg hnum0] at hmass
  have hbase : 0 ≤ q * (y ^ 2)⁻¹ := mul_nonneg hq (inv_nonneg.2 (sq_nonneg _))
  have hnum1 : (∫ u in uIoc c e, q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u) ≤ h * (q * (y ^ 2)⁻¹) := by
    have h2 : q * (y ^ 2)⁻¹ * |e - c| ≤ q * (y ^ 2)⁻¹ * h := mul_le_mul_of_nonneg_left hlen hbase
    linarith
  unfold in_U
  constructor
  · exact div_nonneg hnum0 hden.le
  · rw [div_le_one hden]
    nlinarith [mul_nonneg hh.le hy.le]

/-- The inner mark-average of the cut-off integrand at a fixed time: `≤ q y⁻² · rhoBound (4y)³ ballVol`. -/
lemma in_inner_le {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {y q : ℝ} (hy : 0 < y) (hq : 0 ≤ q) (z : Phase) (u : ℝ) :
    ∫ z', q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u ∂(RepulsiveChaos.markLaw f a) ≤
      q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol) := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have hbase : 0 ≤ q * (y ^ 2)⁻¹ := mul_nonneg hq (inv_nonneg.2 (sq_nonneg _))
  have hs : in_clamp c e u ∈ paddedWindow T pad := in_clamp_mem hc he u
  have hgm : Measurable (fun w : Phase => in_psi y ((φ (in_clamp c e u) a z).1 - w.1)) :=
    (in_psi_cont y).measurable.comp (measurable_const.sub (measurable_fst.comp measurable_id))
  have htr := im_transport hf hφ ha hs hgm
  have hrw : ∫ z', in_g φ a c e y z z' u ∂(RepulsiveChaos.markLaw f a) =
      ∫ w, in_psi y ((φ (in_clamp c e u) a z).1 - w.1) ∂(RepulsiveChaos.markLaw f (in_clamp c e u)) := htr
  rw [integral_const_mul, hrw]
  exact mul_le_mul_of_nonneg_left (in_ball hf hs _ hy) hbase

/-- The cut-off integrand is integrable on the product of the marks with the time interval. -/
lemma in_F_int {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {y q : ℝ} (hq : 0 ≤ q) (hy : 0 < y) (z : Phase) :
    Integrable (fun p : Phase × ℝ => q * (y ^ 2)⁻¹ * in_g φ a c e y z p.1 p.2)
      ((RepulsiveChaos.markLaw f a).prod (volume.restrict (uIoc c e))) := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hG : Continuous (fun p : Phase × ℝ => (((z, p.1) : Phase × Phase), p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hcg : Continuous (fun p : Phase × ℝ => in_g φ a c e y z p.1 p.2) := by
    have h0 := (in_g_cont hφ ha hc he y).comp hG
    exact h0
  have hcont : Continuous (fun p : Phase × ℝ => q * (y ^ 2)⁻¹ * in_g φ a c e y z p.1 p.2) :=
    continuous_const.mul hcg
  refine Integrable.mono' (integrable_const (q * (y ^ 2)⁻¹)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (in_g_bounds φ a c e y z p.1 p.2 hy hq).1]
  exact (in_g_bounds φ a c e y z p.1 p.2 hy hq).2

/-- The time-integrated mark-average of the weight: `∫ U dμ_a ≤ 64 ρ ballVol q`. -/
lemma in_U_mean {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {h y q : ℝ} (hh : 0 < h) (hy : 0 < y) (hq : 0 ≤ q) (hlen : |e - c| ≤ h) (z : Phase) :
    ∫ z', in_U φ a c e h y q z z' ∂(RepulsiveChaos.markLaw f a) ≤
      64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hbv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hbase : 0 ≤ q * (y ^ 2)⁻¹ := mul_nonneg hq (inv_nonneg.2 (sq_nonneg _))
  have hden : 0 < h * (y + q * (y ^ 2)⁻¹) :=
    mul_pos hh (by linarith [mul_nonneg hq (inv_nonneg.2 (sq_nonneg y))])
  have hC : q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol) =
      64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q * y := by
    field_simp
    ring
  have hCnn : 0 ≤ q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol) :=
    mul_nonneg hbase (mul_nonneg (mul_nonneg hρ (pow_nonneg (by linarith) 3)) hbv)
  have hfub : ∫ z', (∫ u in uIoc c e, q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u) ∂(RepulsiveChaos.markLaw f a) =
      ∫ u in uIoc c e, ∫ z', q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u ∂(RepulsiveChaos.markLaw f a) :=
    integral_integral_swap (in_F_int hf hφ ha hc he hq hy z)
  have hbd : ∀ u ∈ uIoc c e, ‖∫ z', q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u ∂(RepulsiveChaos.markLaw f a)‖ ≤
      q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol) := fun u _ => by
    rw [Real.norm_of_nonneg (integral_nonneg fun z' => (in_g_bounds φ a c e y z z' u hy hq).1)]
    exact in_inner_le hf hφ ha hc he hy hq z u
  have hmass := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_uIoc_lt_top hbd
  have hreal : volume.real (uIoc c e) = |e - c| := by
    rw [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hreal] at hmass
  have hnum : (∫ z', (∫ u in uIoc c e, q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u) ∂(RepulsiveChaos.markLaw f a)) ≤
      h * (q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol)) := by
    rw [hfub]
    have h1 : (∫ u in uIoc c e, ∫ z', q * (y ^ 2)⁻¹ * in_g φ a c e y z z' u ∂(RepulsiveChaos.markLaw f a)) ≤
        (q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol)) * |e - c| :=
      le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact hmass)
    have h2 := mul_le_mul_of_nonneg_left hlen hCnn
    linarith
  unfold in_U
  rw [integral_div, div_le_iff₀ hden]
  have hpos : 0 ≤ 64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q * h * (q * (y ^ 2)⁻¹) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ) hbv) hq) hh.le) hbase
  have hCh : h * (q * (y ^ 2)⁻¹ * (RepulsiveChaos.rhoBound Cf cf * (4 * y) ^ 3 * RepulsiveChaos.ballVol)) =
      64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q * (h * y) := by
    linear_combination h * hC
  have hden_eq : 64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q * (h * (y + q * (y ^ 2)⁻¹)) =
      64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q * (h * y) +
        64 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol * q * h * (q * (y ^ 2)⁻¹) := by
    ring
  linarith [hnum, hCh, hden_eq, hpos]

end ChaosF.Proofs
