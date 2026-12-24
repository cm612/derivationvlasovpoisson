module

public import ChaosF.Section2.Proofs.ExtNorms
public import ChaosF.Section2.Proofs.ExtRow
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport

/-! # Part F, Section 2: norms of the time-integrated kernel (`ext:norms` integrated, file ImpNorms)

Helper prefix `im_`.  For a time interval `[c, e]` and the Vlasov characteristics `φ` issued at `a`, the integrated
kernel is `U_I(z,z') = ∫_c^e q·K^out(φ(u,a)z.1 - φ(u,a)z'.1) du`, with `K^out = outForce`.
Terminal and centred variants are obtained by an indicator of a set `B` of pairs and by subtracting a mean. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The time-integrated pair kernel `U_I(z,z') = ∫_c^e q·outForce(φ(u,a)z.1 - φ(u,a)z'.1) du`. -/
noncomputable def im_UI (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    (z z' : Phase) : Pos :=
  ∫ u in c..e, q • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)

/-- The marks at time `u` are the transport of the marks at time `a` by the characteristics: `(markLaw a).map (φ u a) = markLaw u`. -/
lemma im_map {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s t : ℝ}
    (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    (RepulsiveChaos.markLaw f t).map (φ s t) = RepulsiveChaos.markLaw f s := by
  have hR := hf.toRepulsive
  obtain ⟨φD, hφD, hD⟩ := RepulsiveChaos.referenceFlow_exists hR
  have heq : φ s t = φD s t := lk_ct_eq_reference hR hφ hφD hs ht
  rw [heq]
  exact (hD s hs t ht).2

/-- **(i)**: the integrated kernel is bounded by `|c - e| · 16 q / d²`. -/
lemma im_UI_norm_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    (z z' : Phase) :
    ‖im_UI χ ζ ε d q φ a c e z z'‖ ≤ (16 * q / d ^ 2) * |e - c| := by
  unfold im_UI
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u _
  rw [norm_smul, Real.norm_of_nonneg hq]
  have h := (xt_out_le hχ hζ hε hd ((φ u a z).1 - (φ u a z').1)).2
  calc q * ‖outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)‖ ≤ q * (16 / d ^ 2) :=
        mul_le_mul_of_nonneg_left h hq
    _ = 16 * q / d ^ 2 := by ring

/-- A uIoc interval with endpoints in the padded window lies in it. -/
lemma im_uIoc_sub {T pad : ℝ} {c e : ℝ} (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) :
    uIoc c e ⊆ paddedWindow T pad :=
  (Set.uIoc_subset_uIcc).trans ((ordConnected_Ioo).uIcc_subset hc he)

/-- Joint continuity of `(u, z') ↦ φ(u,a)z'` on `S × Phase`, for a fixed issuing time `a`. -/
lemma im_cont_var {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a : ℝ} (ha : a ∈ paddedWindow T pad) {S : Set ℝ}
    (hS : S ⊆ paddedWindow T pad) :
    ContinuousOn (fun p : ℝ × Phase => φ p.1 a p.2) (S ×ˢ univ) := by
  have hmap : MapsTo (fun p : ℝ × Phase => (p.1, a, p.2)) (S ×ˢ univ)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := fun p hp =>
    ⟨hS hp.1, ha, mem_univ _⟩
  exact hφ.joint_continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn hmap

/-- Joint continuity of `(u, z') ↦ φ(u,a)z` for a fixed `z`, on `S × Phase`. -/
lemma im_cont_time {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a : ℝ} (ha : a ∈ paddedWindow T pad) {S : Set ℝ}
    (hS : S ⊆ paddedWindow T pad) (z : Phase) :
    ContinuousOn (fun p : ℝ × Phase => φ p.1 a z) (S ×ˢ univ) := by
  have hmap : MapsTo (fun p : ℝ × Phase => (p.1, a, z)) (S ×ˢ univ)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := fun p hp =>
    ⟨hS hp.1, ha, mem_univ _⟩
  exact hφ.joint_continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_const)).continuousOn hmap

/-- The product of the restricted time measure and a probability measure, as a restriction of the product. -/
lemma im_prod_restrict (S : Set ℝ) (μ : Measure Phase) [SFinite μ] :
    (volume.restrict S).prod μ = (volume.prod μ).restrict (S ×ˢ univ) := by
  simpa using Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := μ) S univ

/-- Joint measurability of the integrand `(u, z') ↦ q·outForce(φ(u,a)z.1 - φ(u,a)z'.1)` on `S × Phase`. -/
lemma im_aemeas {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε)
    {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a : ℝ} (ha : a ∈ paddedWindow T pad) {S : Set ℝ} (hS : S ⊆ paddedWindow T pad)
    (hSm : MeasurableSet S) (μ : Measure Phase) [SFinite μ] (z : Phase) :
    AEMeasurable (fun p : ℝ × Phase => q • outForce χ ζ ε d ((φ p.1 a z).1 - (φ p.1 a p.2).1))
      ((volume.restrict S).prod μ) := by
  rw [im_prod_restrict]
  have hinner : ContinuousOn (fun p : ℝ × Phase => (φ p.1 a z).1 - (φ p.1 a p.2).1) (S ×ˢ univ) :=
    ((continuous_fst.comp_continuousOn (im_cont_time hφ ha hS z)).sub
      (continuous_fst.comp_continuousOn (im_cont_var hφ ha hS)))
  have hmeas : MeasurableSet (S ×ˢ (univ : Set Phase)) := hSm.prod MeasurableSet.univ
  have hout : Measurable (fun x : Pos => q • outForce χ ζ ε d x) :=
    (xt_out_meas hχ hζ hε d).const_smul q
  exact hout.comp_aemeasurable (hinner.aemeasurable hmeas)

/-- For `u` in the padded window, `φ(u,a)` is continuous in the mark. -/
lemma im_slice_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a u : ℝ} (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) :
    Continuous (φ u a) := by
  have h1 : ContinuousOn (fun p : ℝ × Phase => φ p.1 a p.2) ({u} ×ˢ univ) :=
    im_cont_var hφ ha (S := {u}) (by simpa using hu)
  have h2 : ContinuousOn (fun z : Phase => φ u a z) univ := by
    have hm : MapsTo (fun z : Phase => (u, z)) univ ({u} ×ˢ univ) := fun z _ => ⟨rfl, mem_univ _⟩
    exact h1.comp (continuous_const.prodMk continuous_id).continuousOn hm
  exact continuousOn_univ.mp h2

/-- Transport of a function of the marks at time `u` to the marks at time `a`: `∫ g(φ(u,a)z') dμ_a = ∫ g dμ_u`. -/
lemma im_transport {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ}
    (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) {g : Phase → ℝ}
    (hg : Measurable g) :
    ∫ z', g (φ u a z') ∂(RepulsiveChaos.markLaw f a) = ∫ w, g w ∂(RepulsiveChaos.markLaw f u) := by
  rw [← im_map hf hφ hu ha]
  exact (integral_map (im_slice_cont hφ ha hu).aemeasurable hg.aestronglyMeasurable).symm

/-- **(ii), one time.** The `L¹` row of the instantaneous kernel at time `u` under the marks at `a`. -/
lemma im_slice_L1 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ}
    (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad)
    (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (z : Phase) :
    ∫ z', ‖q • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)‖ ∂(RepulsiveChaos.markLaw f a) ≤
      q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) := by
  have hgm : Measurable (fun w : Phase => ‖q • outForce χ ζ ε d ((φ u a z).1 - w.1)‖) :=
    ((xt_out_meas hχ hζ hε d).const_smul q |>.comp (measurable_const.sub measurable_fst)).norm
  rw [im_transport hf hφ ha hu hgm]
  have hfun : ∀ w : Phase, ‖q • outForce χ ζ ε d ((φ u a z).1 - w.1)‖ =
      q * ‖outForce χ ζ ε d ((φ u a z).1 - w.1)‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hq]
  simp_rw [hfun]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (xt_abs_mass hf hu hχ hζ hε hd _) hq

/-- The norm of the instantaneous integrand `q·outForce(φ(u,a)z.1 - φ(u,a)z'.1)` at time `u`. -/
noncomputable def im_G (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (z z' : Phase)
    (u : ℝ) : ℝ :=
  ‖q • outForce χ ζ ε d ((φ u a z).1 - (φ u a z').1)‖

/-- The time-integrated kernel is bounded by the time integral of the norms of the integrands. -/
lemma im_UI_le_integral {χ ζ : ℝ → ℝ} (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    (z z' : Phase) :
    ‖im_UI χ ζ ε d q φ a c e z z'‖ ≤ ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u := by
  unfold im_UI im_G
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc

/-- **(ii)**, the `L¹` row of the time-integrated kernel under the marks at `a`. -/
lemma im_row_L1 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (z : Phase) :
    ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ∂(RepulsiveChaos.markLaw f a) ≤
      q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * |e - c| := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  set μ := RepulsiveChaos.markLaw f a with hμ
  have hS : uIoc c e ⊆ paddedWindow T pad := im_uIoc_sub hc he
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hGm : AEMeasurable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1)
      ((volume.restrict (uIoc c e)).prod μ) :=
    (im_aemeas (d := d) (q := q) hχ hζ hε hφ ha hS measurableSet_uIoc μ z).norm
  have hGle : ∀ u z', 0 ≤ im_G χ ζ ε d q φ a z z' u ∧ im_G χ ζ ε d q φ a z z' u ≤ q * (16 / d ^ 2) := by
    intro u z'
    refine ⟨norm_nonneg _, ?_⟩
    unfold im_G
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hint : Integrable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1)
      ((volume.restrict (uIoc c e)).prod μ) := by
    refine Integrable.mono' (integrable_const (q * (16 / d ^ 2))) hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hGle p.1 p.2).1]
    exact (hGle p.1 p.2).2
  have hint2 : Integrable (fun z' => ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u) μ :=
    hint.integral_prod_right
  have hL : ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ∂μ ≤
      ∫ z', (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => norm_nonneg _) hint2
      (Filter.Eventually.of_forall fun z' => im_UI_le_integral ε d q φ a c e z z')
  have hsw : ∫ z', (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u) ∂μ =
      ∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ∂μ :=
    (integral_integral_swap hint).symm
  have hbd : ∀ u ∈ uIoc c e, ‖∫ z', im_G χ ζ ε d q φ a z z' u ∂μ‖ ≤
      q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) := by
    intro u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun z' => (hGle u z').1)]
    exact im_slice_L1 hχ hζ hf hφ ha (hS hu) hε hd hq z
  have hmass := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_uIoc_lt_top) hbd
  have hreal : volume.real (uIoc c e) = |e - c| := by
    rw [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  calc ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ∂μ
      ≤ ∫ z', (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u) ∂μ := hL
    _ = ∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ∂μ := hsw
    _ ≤ ‖∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ∂μ‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
    _ ≤ _ := hmass
    _ = _ := by rw [hreal]

/-- Cauchy-Schwarz for a finite measure: `(∫ g)² ≤ ν(univ) · ∫ g²`. -/
lemma im_cs_gen {ν : Measure ℝ} [IsFiniteMeasure ν] (g : ℝ → ℝ) (hg : Integrable g ν)
    (hg2 : Integrable (fun u => g u ^ 2) ν) :
    (∫ u, g u ∂ν) ^ 2 ≤ ν.real univ * ∫ u, g u ^ 2 ∂ν := by
  have hL0 : 0 ≤ ν.real univ := measureReal_nonneg
  have hexp : ∫ u, (ν.real univ * g u - ∫ v, g v ∂ν) ^ 2 ∂ν =
      ν.real univ ^ 2 * ∫ u, g u ^ 2 ∂ν - ν.real univ * (∫ v, g v ∂ν) ^ 2 := by
    have hfun : ∀ u, (ν.real univ * g u - ∫ v, g v ∂ν) ^ 2 =
        ν.real univ ^ 2 * g u ^ 2 - (2 * ν.real univ * ∫ v, g v ∂ν) * g u + (∫ v, g v ∂ν) ^ 2 :=
      fun u => by ring
    simp_rw [hfun]
    have hA : Integrable (fun u => ν.real univ ^ 2 * g u ^ 2) ν := hg2.const_mul _
    have hB : Integrable (fun u => (2 * ν.real univ * ∫ v, g v ∂ν) * g u) ν := hg.const_mul _
    have hC : Integrable (fun _ : ℝ => (∫ v, g v ∂ν) ^ 2) ν := integrable_const _
    have e1 := integral_add (hA.sub hB) hC
    have e2 := integral_sub hA hB
    simp only [Pi.sub_apply] at e1 e2
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
    ring
  have key : 0 ≤ ∫ u, (ν.real univ * g u - ∫ v, g v ∂ν) ^ 2 ∂ν :=
    integral_nonneg fun u => sq_nonneg _
  rw [hexp] at key
  rcases hL0.eq_or_lt with h0 | hpos
  · have hν : ν = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff]
      exact h0.symm
    rw [← h0]
    simp [hν]
  · nlinarith [key, hpos]

/-- **(ii), one time, squared.** The `L²` row of the instantaneous kernel at time `u` under the marks at `a`. -/
lemma im_slice_L2 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ}
    (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad)
    (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (z : Phase) :
    ∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) := by
  have hgm : Measurable (fun w : Phase => (q * ‖outForce χ ζ ε d ((φ u a z).1 - w.1)‖) ^ 2) :=
    (((xt_out_meas hχ hζ hε d).norm.const_mul q).comp (measurable_const.sub measurable_fst)).pow_const 2
  have hfun : ∀ z' : Phase, im_G χ ζ ε d q φ a z z' u ^ 2 =
      (fun w : Phase => (q * ‖outForce χ ζ ε d ((φ u a z).1 - w.1)‖) ^ 2) (φ u a z') := fun z' => by
    unfold im_G
    rw [norm_smul, Real.norm_of_nonneg hq]
  simp_rw [hfun]
  rw [im_transport hf hφ ha hu hgm]
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (xt_sq_mass hf hu hχ hζ hε hd _) (sq_nonneg q)

/-- **(iii)**, the `L²` row of the time-integrated kernel under the marks at `a`, with `V = |c - e|²/d`. -/
lemma im_row_L2 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ}
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q) (z : Phase) :
    ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) * |e - c| ^ 2 := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  set μ := RepulsiveChaos.markLaw f a with hμ
  have hS : uIoc c e ⊆ paddedWindow T pad := im_uIoc_sub hc he
  haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  have hGm : AEMeasurable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1)
      ((volume.restrict (uIoc c e)).prod μ) :=
    (im_aemeas (d := d) (q := q) hχ hζ hε hφ ha hS measurableSet_uIoc μ z).norm
  have hGle : ∀ u z', 0 ≤ im_G χ ζ ε d q φ a z z' u ∧ im_G χ ζ ε d q φ a z z' u ≤ q * (16 / d ^ 2) := by
    intro u z'
    refine ⟨norm_nonneg _, ?_⟩
    unfold im_G
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  have hint : Integrable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1)
      ((volume.restrict (uIoc c e)).prod μ) := by
    refine Integrable.mono' (integrable_const (q * (16 / d ^ 2))) hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hGle p.1 p.2).1]
    exact (hGle p.1 p.2).2
  have hGm2 : AEMeasurable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1 ^ 2)
      ((volume.restrict (uIoc c e)).prod μ) := hGm.pow_const 2
  have hint2 : Integrable (fun p : ℝ × Phase => im_G χ ζ ε d q φ a z p.2 p.1 ^ 2)
      ((volume.restrict (uIoc c e)).prod μ) := by
    refine Integrable.mono' (integrable_const ((q * (16 / d ^ 2)) ^ 2)) hGm2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (hGle p.1 p.2)
    exact pow_le_pow_left₀ h.1 h.2 2
  have hae1 : ∀ᵐ z' ∂μ, Integrable (fun u => im_G χ ζ ε d q φ a z z' u) (volume.restrict (uIoc c e)) :=
    hint.prod_left_ae
  have hae2 : ∀ᵐ z' ∂μ, Integrable (fun u => im_G χ ζ ε d q φ a z z' u ^ 2) (volume.restrict (uIoc c e)) :=
    hint2.prod_left_ae
  have hνL : (volume.restrict (uIoc c e)).real univ = |e - c| := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hpt : ∀ᵐ z' ∂μ, ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ≤
      |e - c| * ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2 := by
    filter_upwards [hae1, hae2] with z' h1 h2
    rw [← hνL]
    calc ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2
        ≤ (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (im_UI_le_integral ε d q φ a c e z z') 2
      _ ≤ (volume.restrict (uIoc c e)).real univ *
            ∫ u, im_G χ ζ ε d q φ a z z' u ^ 2 ∂(volume.restrict (uIoc c e)) :=
          im_cs_gen (ν := volume.restrict (uIoc c e)) _ h1 h2
  have hR : Integrable (fun z' => ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2) μ :=
    hint2.integral_prod_right
  have hmono : ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂μ ≤
      ∫ z', (|e - c| * ∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => sq_nonneg _) (hR.const_mul _) hpt
  have hsw : ∫ z', (∫ u in uIoc c e, im_G χ ζ ε d q φ a z z' u ^ 2) ∂μ =
      ∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂μ :=
    (integral_integral_swap hint2).symm
  have hbd : ∀ u ∈ uIoc c e, ‖∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂μ‖ ≤
      q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) := by
    intro u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun z' => sq_nonneg _)]
    exact im_slice_L2 hχ hζ hf hφ ha (hS hu) hε hd hq z
  have hmass := norm_setIntegral_le_of_norm_le_const (μ := volume) (measure_uIoc_lt_top) hbd
  have hreal : volume.real (uIoc c e) = |e - c| := by
    rw [Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [integral_const_mul, hsw] at hmono
  calc ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂μ
      ≤ |e - c| * ∫ u in uIoc c e, ∫ z', im_G χ ζ ε d q φ a z z' u ^ 2 ∂μ := hmono
    _ ≤ |e - c| * ((q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹))) *
          volume.real (uIoc c e)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (le_trans (le_of_eq (Real.norm_eq_abs _).symm) hmass))
          (abs_nonneg _)
    _ = q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) * |e - c| ^ 2 := by
        rw [hreal]; ring

end ChaosF.Proofs
