module

public import ChaosF.Section2.Proofs.ImpEncSum

/-! # Part F, Section 2: the centred kernel of the time-integrated impulse (file ImpCen)

Helper prefix `ic_`.  For a measurable set `S ⊆ Phase × Phase` the kernel `W(z,z') = 1_S(z,z') · im_UI(z,z')` and its
centred version `Y(z,z') = W(z,z') - ∫ W(z,w) dμ(w)`, `μ = markLaw f a`, satisfy the sup, row/column `L¹` and `L²` bounds
of the time-integrated pair kernel.  Columns are handled by the antisymmetry `im_UI z z' = -im_UI z' z` (from the oddness of
`outForce`), so the row bounds of `ImpNorms` and `ImpEncSum` apply to both. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The kernel `W(z,z') = 1_S(z,z') · im_UI(z,z')`. -/
noncomputable def ic_W (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    (S : Set (Phase × Phase)) (z z' : Phase) : Pos :=
  S.indicator (fun p : Phase × Phase => im_UI χ ζ ε d q φ a c e p.1 p.2) (z, z')

/-- The centred kernel `Y(z,z') = W(z,z') - ∫ W(z,w) dμ(w)`, with `μ = markLaw f a`. -/
noncomputable def ic_Y (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (f : ℝ → Phase → ℝ) (a c e : ℝ)
    (S : Set (Phase × Phase)) (z z' : Phase) : Pos :=
  ic_W χ ζ ε d q φ a c e S z z' - ∫ w, ic_W χ ζ ε d q φ a c e S z w ∂(RepulsiveChaos.markLaw f a)

/-- The integrand of the time-integrated kernel, with the time clamped to `[c,e]`. -/
noncomputable def ic_G (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ)
    (x : (Phase × Phase) × ℝ) : Pos :=
  q • outForce χ ζ ε d ((φ (max c (min x.2 e)) a x.1.1).1 - (φ (max c (min x.2 e)) a x.1.2).1)

/-- Antisymmetry of the time-integrated kernel, from the oddness of `outForce`. -/
lemma ic_UI_antisymm (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (z w : Phase) :
    im_UI χ ζ ε d q φ a c e z w = -im_UI χ ζ ε d q φ a c e w z := by
  unfold im_UI
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have h : (φ u a w).1 - (φ u a z).1 = -((φ u a z).1 - (φ u a w).1) := by abel
  rw [h, xt_out_odd, smul_neg, neg_neg]

/-- Joint measurability of the integrand `ic_G` on `(Phase × Phase) × ℝ`. -/
lemma ic_G_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q a c e : ℝ} (hε : 0 < ε)
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e) :
    Measurable (ic_G χ ζ ε d q φ a c e) := by
  have hcW : Icc c e ⊆ paddedWindow T pad := fun u hu => (ordConnected_Ioo).out hc he hu
  have hJ : ContinuousOn (fun p : ℝ × Phase => φ p.1 a p.2) (Icc c e ×ˢ univ) := im_cont_var hφ ha hcW
  have hcl : Continuous (fun p : ℝ × Phase => (max c (min p.1 e), p.2)) :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
  have hmap : ∀ p : ℝ × Phase, (max c (min p.1 e), p.2) ∈ Icc c e ×ˢ (univ : Set Phase) :=
    fun p => ⟨⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩, mem_univ _⟩
  have hΦ : Continuous (fun p : ℝ × Phase => φ (max c (min p.1 e)) a p.2) := hJ.comp_continuous hcl hmap
  have h1 : Continuous (fun x : (Phase × Phase) × ℝ => φ (max c (min x.2 e)) a x.1.1) :=
    hΦ.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun x : (Phase × Phase) × ℝ => φ (max c (min x.2 e)) a x.1.2) :=
    hΦ.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hV : Continuous (fun x : (Phase × Phase) × ℝ =>
      (φ (max c (min x.2 e)) a x.1.1).1 - (φ (max c (min x.2 e)) a x.1.2).1) :=
    (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  unfold ic_G
  exact ((xt_out_meas hχ hζ hε d).comp hV.measurable).const_smul q

/-- Joint measurability of `(z,z') ↦ im_UI(z,z')`. -/
lemma ic_UI_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q a c e : ℝ} (hε : 0 < ε)
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e) :
    Measurable (fun p : Phase × Phase => im_UI χ ζ ε d q φ a c e p.1 p.2) := by
  have hG := (ic_G_meas (d := d) (q := q) hφ hχ hζ hε ha hc he hce).stronglyMeasurable
  have hG2 : StronglyMeasurable (Function.uncurry fun (x : Phase × Phase) (u : ℝ) =>
      ic_G χ ζ ε d q φ a c e (x, u)) := hG
  have hint := (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc c e)) hG2).measurable
  have heq : (fun p : Phase × Phase => im_UI χ ζ ε d q φ a c e p.1 p.2) =
      fun p => ∫ u, ic_G χ ζ ε d q φ a c e (p, u) ∂(volume.restrict (Ioc c e)) := by
    funext p
    unfold im_UI
    rw [intervalIntegral.integral_of_le hce]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    unfold ic_G
    simp only [ic_clamp_eq hu]
  rw [heq]
  exact hint

/-- Measurability of `ic_W`. -/
lemma ic_W_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q a c e : ℝ} (hε : 0 < ε)
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) :
    Measurable (fun p : Phase × Phase => ic_W χ ζ ε d q φ a c e S p.1 p.2) := by
  have h := ((ic_UI_meas (d := d) (q := q) hφ hχ hζ hε ha hc he hce).indicator hS)
  exact h

/-- Sup bound of the kernel. -/
lemma ic_W_norm_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 ≤ q) {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ}
    (S : Set (Phase × Phase)) (z z' : Phase) :
    ‖ic_W χ ζ ε d q φ a c e S z z'‖ ≤ (16 * q / d ^ 2) * |e - c| := by
  unfold ic_W
  by_cases hm : (z, z') ∈ S
  · rw [Set.indicator_of_mem hm]
    exact im_UI_norm_le hχ hζ hε hd hq φ a c e z z'
  · rw [Set.indicator_of_notMem hm, norm_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hq) (by positivity)) (abs_nonneg _)

/-- Jensen for a real function on a probability space: `(∫ g)² ≤ ∫ g²`. -/
lemma ic_sq_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hg2 : MemLp g 2 μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have hv := ProbabilityTheory.variance_eq_sub hg2
  simp only [Pi.pow_apply] at hv
  have h0 := ProbabilityTheory.variance_nonneg g μ
  linarith

/-- `‖W(z,z')‖ ≤ ‖im_UI(z,z')‖`. -/
lemma ic_W_le_UI (χ ζ : ℝ → ℝ) (ε d q : ℝ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (S : Set (Phase × Phase))
    (z z' : Phase) : ‖ic_W χ ζ ε d q φ a c e S z z'‖ ≤ ‖im_UI χ ζ ε d q φ a c e z z'‖ := by
  unfold ic_W
  by_cases hm : (z, z') ∈ S
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm, norm_zero]
    exact norm_nonneg _

/-- The centred kernel is bounded by `32 q |e-c|/d²`. -/
lemma ic_Y_norm_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 ≤ q) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} (ha : a ∈ paddedWindow T pad)
    (S : Set (Phase × Phase)) (z z' : Phase) :
    ‖ic_Y χ ζ ε d q φ f a c e S z z'‖ ≤ (32 * q / d ^ 2) * |e - c| := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  unfold ic_Y
  have hW := ic_W_norm_le (T := T) (pad := pad) hχ hζ hε hd hq (f := f) (φ := φ) (a := a) (c := c) (e := e) S z z'
  have hM : ‖∫ w, ic_W χ ζ ε d q φ a c e S z w ∂(RepulsiveChaos.markLaw f a)‖ ≤ (16 * q / d ^ 2) * |e - c| := by
    refine (norm_integral_le_of_norm_le_const (C := (16 * q / d ^ 2) * |e - c|) ?_).trans ?_
    · exact ae_of_all _ fun w => ic_W_norm_le (T := T) (pad := pad) hχ hζ hε hd hq (f := f) (φ := φ) (a := a) (c := c) (e := e) S z w
    · rw [probReal_univ, mul_one]
  have h1 := norm_sub_le (ic_W χ ζ ε d q φ a c e S z z') (∫ w, ic_W χ ζ ε d q φ a c e S z w ∂(RepulsiveChaos.markLaw f a))
  have h2 : (32 * q / d ^ 2) * |e - c| = (16 * q / d ^ 2) * |e - c| + (16 * q / d ^ 2) * |e - c| := by ring
  linarith

/-- Measurability of the row `w ↦ W(z,w)`. -/
lemma ic_row_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q a c e : ℝ} (hε : 0 < ε)
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (z : Phase) :
    Measurable (fun w : Phase => ic_W χ ζ ε d q φ a c e S z w) :=
  (ic_W_meas (d := d) (q := q) hφ hχ hζ hε ha hc he hce hS).comp (measurable_const.prodMk measurable_id)

/-- Measurability of the row `w ↦ im_UI(z,w)`. -/
lemma ic_UI_row_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q a c e : ℝ} (hε : 0 < ε)
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    (z : Phase) :
    Measurable (fun w : Phase => im_UI χ ζ ε d q φ a c e z w) := by
  have hM := ic_UI_meas (d := d) (q := q) hφ hχ hζ hε ha hc he hce
  have hc2 : Measurable (fun w : Phase => ((z, w) : Phase × Phase)) := measurable_const.prodMk measurable_id
  have h := hM.comp hc2
  exact h

/-- The row of the centred kernel is integrable against `markLaw f a`. -/
lemma ic_row_int {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 ≤ q) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (z : Phase) :
    Integrable (fun w => ic_W χ ζ ε d q φ a c e S z w) (RepulsiveChaos.markLaw f a) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  exact Integrable.of_bound (ic_row_meas hφ hχ hζ hε ha hc he hce hS z).aestronglyMeasurable
    ((16 * q / d ^ 2) * |e - c|) (ae_of_all _ fun w => ic_W_norm_le hχ hζ hε hd hq (f := f) (T := T) (pad := pad) S z w)

/-- The centred kernel has mean zero along each row. -/
lemma ic_Y_mean_zero {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 ≤ q) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (z : Phase) :
    ∫ z', ic_Y χ ζ ε d q φ f a c e S z z' ∂(RepulsiveChaos.markLaw f a) = 0 := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  unfold ic_Y
  rw [integral_sub (ic_row_int hχ hζ hε hd hq hf hφ ha hc he hce hS z) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

/-- `L¹` row bound for the centred kernel: `∫ ‖Y(z,·)‖ dμ ≤ 2 · (row L¹ bound of im_UI)`. -/
lemma ic_Y_row_L1 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 ≤ q) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (z : Phase) :
    ∫ z', ‖ic_Y χ ζ ε d q φ f a c e S z z'‖ ∂(RepulsiveChaos.markLaw f a) ≤
      2 * (q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * |e - c|) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  set μ := RepulsiveChaos.markLaw f a with hμ
  have hWi := ic_row_int hχ hζ hε hd hq hf hφ ha hc he hce hS z
  set A := ∫ w, ‖ic_W χ ζ ε d q φ a c e S z w‖ ∂μ with hA
  have hWn : Integrable (fun w => ‖ic_W χ ζ ε d q φ a c e S z w‖) μ := hWi.norm
  have hUIi : Integrable (fun w => ‖im_UI χ ζ ε d q φ a c e z w‖) μ :=
    (Integrable.of_bound (ic_UI_row_meas hφ hχ hζ hε ha hc he hce z).norm.aestronglyMeasurable
      ((16 * q / d ^ 2) * |e - c|) (ae_of_all _ fun w => by
        rw [norm_norm]; exact im_UI_norm_le hχ hζ hε hd hq φ a c e z w))
  have hA1 : A ≤ q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * |e - c| :=
    (integral_mono hWn hUIi fun w => ic_W_le_UI χ ζ ε d q φ a c e S z w).trans
      (im_row_L1 hχ hζ hf hφ ha hc he hε hd hq z)
  have hpt : ∀ w, ‖ic_Y χ ζ ε d q φ f a c e S z w‖ ≤ ‖ic_W χ ζ ε d q φ a c e S z w‖ + A := by
    intro w
    unfold ic_Y
    have h1 := norm_sub_le (ic_W χ ζ ε d q φ a c e S z w) (∫ w', ic_W χ ζ ε d q φ a c e S z w' ∂μ)
    have h2 : ‖∫ w', ic_W χ ζ ε d q φ a c e S z w' ∂μ‖ ≤ A :=
      (norm_integral_le_integral_norm _).trans le_rfl
    linarith
  have hYi : Integrable (fun w => ‖ic_Y χ ζ ε d q φ f a c e S z w‖) μ := by
    have hYi' : Integrable (fun w => ic_Y χ ζ ε d q φ f a c e S z w) μ := by
      unfold ic_Y
      exact hWi.sub (integrable_const _)
    exact hYi'.norm
  calc ∫ w, ‖ic_Y χ ζ ε d q φ f a c e S z w‖ ∂μ
      ≤ ∫ w, (‖ic_W χ ζ ε d q φ a c e S z w‖ + A) ∂μ := integral_mono hYi (hWn.add (integrable_const _)) hpt
    _ = A + A := by rw [integral_add hWn (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (q * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) * |e - c|) := by linarith

/-- `L²` row bound for the centred kernel: `∫ ‖Y(z,·)‖² dμ ≤ 4 · (row L² bound of im_UI)`. -/
lemma ic_Y_row_L2 {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hq : 0 ≤ q) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (z : Phase) :
    ∫ z', ‖ic_Y χ ζ ε d q φ f a c e S z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      4 * (q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) * |e - c| ^ 2) := by
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  set μ := RepulsiveChaos.markLaw f a with hμ
  have hWi := ic_row_int hχ hζ hε hd hq hf hφ ha hc he hce hS z
  have hWm := ic_row_meas (d := d) (q := q) hφ hχ hζ hε ha hc he hce hS z
  have hUm := ic_UI_row_meas (d := d) (q := q) hφ hχ hζ hε ha hc he hce z
  set M := (16 * q / d ^ 2) * |e - c| with hM
  have hWn : Integrable (fun w => ‖ic_W χ ζ ε d q φ a c e S z w‖) μ := hWi.norm
  have hWn2 : Integrable (fun w => ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2) μ :=
    Integrable.of_bound (hWm.norm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (ic_W_norm_le hχ hζ hε hd hq (f := f) (T := T) (pad := pad) S z w) 2)
  have hUI2 : Integrable (fun w => ‖im_UI χ ζ ε d q φ a c e z w‖ ^ 2) μ :=
    Integrable.of_bound (hUm.norm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (im_UI_norm_le hχ hζ hε hd hq φ a c e z w) 2)
  set A := ∫ w, ‖ic_W χ ζ ε d q φ a c e S z w‖ ∂μ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun w => norm_nonneg _
  have hMem : MemLp (fun w => ‖ic_W χ ζ ε d q φ a c e S z w‖) 2 μ :=
    MemLp.of_bound hWn.aestronglyMeasurable M (ae_of_all _ fun w => by
      rw [norm_norm]; exact ic_W_norm_le hχ hζ hε hd hq (f := f) (T := T) (pad := pad) S z w)
  have hA2 : A ^ 2 ≤ ∫ w, ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2 ∂μ := ic_sq_mean μ _ hMem
  have hW2UI : ∫ w, ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2 ∂μ ≤ ∫ w, ‖im_UI χ ζ ε d q φ a c e z w‖ ^ 2 ∂μ :=
    integral_mono hWn2 hUI2 fun w => pow_le_pow_left₀ (norm_nonneg _) (ic_W_le_UI χ ζ ε d q φ a c e S z w) 2
  have hUIbd : ∫ w, ‖im_UI χ ζ ε d q φ a c e z w‖ ^ 2 ∂μ ≤
      q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (d / 4)⁻¹)) * |e - c| ^ 2 :=
    im_row_L2 hχ hζ hf hφ ha hc he hε hd hq z
  have hpt : ∀ w, ‖ic_Y χ ζ ε d q φ f a c e S z w‖ ^ 2 ≤
      2 * ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2 + 2 * A ^ 2 := by
    intro w
    have h1 : ‖ic_Y χ ζ ε d q φ f a c e S z w‖ ≤ ‖ic_W χ ζ ε d q φ a c e S z w‖ + A := by
      unfold ic_Y
      have h1 := norm_sub_le (ic_W χ ζ ε d q φ a c e S z w) (∫ w', ic_W χ ζ ε d q φ a c e S z w' ∂μ)
      have h2 : ‖∫ w', ic_W χ ζ ε d q φ a c e S z w' ∂μ‖ ≤ A := (norm_integral_le_integral_norm _).trans le_rfl
      linarith
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖ic_W χ ζ ε d q φ a c e S z w‖ - A)]
  have hYm : Measurable (fun w => ic_Y χ ζ ε d q φ f a c e S z w) := by
    unfold ic_Y
    exact hWm.sub measurable_const
  have hYi2 : Integrable (fun w => ‖ic_Y χ ζ ε d q φ f a c e S z w‖ ^ 2) μ := by
    refine Integrable.mono' ((hWn2.const_mul 2).add (integrable_const (2 * A ^ 2))) (hYm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt w
  have hsum : ∫ w, (2 * ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2 + 2 * A ^ 2) ∂μ =
      2 * ∫ w, ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2 ∂μ + 2 * A ^ 2 := by
    rw [integral_add (hWn2.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have hmono : ∫ w, ‖ic_Y χ ζ ε d q φ f a c e S z w‖ ^ 2 ∂μ ≤
      ∫ w, (2 * ‖ic_W χ ζ ε d q φ a c e S z w‖ ^ 2 + 2 * A ^ 2) ∂μ :=
    integral_mono hYi2 ((hWn2.const_mul 2).add (integrable_const (2 * A ^ 2))) hpt
  linarith

end ChaosF.Proofs
