module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedEncounter

/-! # Second moment for a single moving receiver -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- Clamp time to the integration interval when constructing a measurable extension. -/
noncomputable def arr_weighted_Ac (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (x : ℝ → Pos) (z' : Phase) (u : ℝ) : ℝ :=
  arr_weighted_A K φ a x z' (max c (min u e))

lemma arr_weighted_Ac_eq {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {x : ℝ → Pos} {z' : Phase} {u : ℝ}
    (hu : u ∈ Ioc c e) : arr_weighted_Ac K φ a c e x z' u = arr_weighted_A K φ a x z' u := by
  unfold arr_weighted_Ac
  rw [ic_clamp_eq hu]

lemma arr_weighted_Ac_nonneg (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (x : ℝ → Pos) (z' : Phase) (u : ℝ) :
    0 ≤ arr_weighted_Ac K φ a c e x z' u := by
  unfold arr_weighted_Ac arr_weighted_A
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity

lemma arr_weighted_Ac_le (K : ℕ) (φ : ℝ → ℝ → Phase → Phase) (a c e : ℝ) (x : ℝ → Pos) (z' : Phase) (u : ℝ) :
    arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) := by
  unfold arr_weighted_Ac arr_weighted_A
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> first | exact le_rfl | positivity

/-- Joint measurability of `(u, z') ↦ A_{clamp u}(z')`, from the joint continuity of the flow on `[c,e]`. -/
lemma arr_weighted_Ac_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {K : ℕ} {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c ≤ e) (x : ℝ → Pos) (hx : Continuous x) :
    Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1) := by
  have hcW : Icc c e ⊆ paddedWindow T pad := fun u hu => (ordConnected_Ioo).out hc he hu
  have hcl : Continuous (fun p : ℝ × Phase => (max c (min p.1 e), p.2)) :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd
  have hmap : ∀ p : ℝ × Phase, (max c (min p.1 e), p.2) ∈ Icc c e ×ˢ (univ : Set Phase) :=
    fun p => ⟨⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩, mem_univ _⟩
  have hJ : ContinuousOn (fun p : ℝ × Phase => φ p.1 a p.2) (Icc c e ×ˢ univ) := im_cont_var hφ ha hcW
  have hR : Continuous (fun p : ℝ × Phase => arr_weighted_R φ a x p.2 (max c (min p.1 e))) := by
    have c1 : Continuous (fun p : ℝ × Phase => x (max c (min p.1 e))) :=
      hx.comp (continuous_const.max (continuous_fst.min continuous_const))
    have c2 : Continuous (fun p : ℝ × Phase => (φ (max c (min p.1 e)) a p.2).1) :=
      continuous_fst.comp (hJ.comp_continuous hcl hmap)
    exact (c1.sub c2).norm
  unfold arr_weighted_Ac arr_weighted_A
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite (measurableSet_le hR.measurable measurable_const) measurable_const measurable_const

/-- The pointwise domination of the row integrand by the dyadic minorant. -/
lemma arr_weighted_row_dom {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {K : ℕ} (hK1 : 4 / d ≤ (2 : ℝ) ^ K) (hq : 0 ≤ q) {φ : ℝ → ℝ → Phase → Phase} {a c e u : ℝ} {x : ℝ → Pos} {z' : Phase}
    (hu : u ∈ Ioc c e) :
    ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖ ≤ q * (1 + arr_weighted_Ac K φ a c e x z' u) := by
  rw [arr_weighted_Ac_eq hu, norm_smul, Real.norm_of_nonneg hq]
  have hdom := ie_dom hχ hζ hε hd hK1 (x u - (φ u a z').1)
  have h2 : ‖outForce χ ζ ε d (x u - (φ u a z').1)‖ ≤ 1 + arr_weighted_A K φ a x z' u := hdom
  gcongr

/-- The row bound by the mean of the minorant, pointwise in the receiver `z'`. -/
lemma arr_weighted_UI_le {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d)
    {K : ℕ} (hK1 : 4 / d ≤ (2 : ℝ) ^ K) (hq : 0 ≤ q) {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {x : ℝ → Pos}
    (hce : c ≤ e) (hAm : Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1))
    (hAM : ∀ (u : ℝ) (z' : Phase), arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ arr_weighted_Ac K φ a c e x z' u) (z' : Phase) :
    ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖ ≤ q * ((e - c) + ∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) := by
  have hpair : Measurable (fun u : ℝ => ((u, z') : ℝ × Phase)) := measurable_id.prodMk measurable_const
  have hgm : Measurable (fun u : ℝ => arr_weighted_Ac K φ a c e x z' u) := by
    have h := hAm.comp hpair
    exact h
  have hgint : IntervalIntegrable (fun u => q * (1 + arr_weighted_Ac K φ a c e x z' u)) volume c e := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hce]
    refine ic_intOn_Ioc ((measurable_const.add hgm).const_mul q) c e
      (q * (1 + ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))) (fun u => ?_)
    show |q * (1 + arr_weighted_Ac K φ a c e x z' u)| ≤ q * (1 + ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    have h0 := hA0 u z'
    have h1 := hAM u z'
    rw [abs_of_nonneg (mul_nonneg hq (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hq
  have hbd : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Ioc c e →
      ‖q • outForce χ ζ ε d (x u - (φ u a z').1)‖ ≤ q * (1 + arr_weighted_Ac K φ a c e x z' u) :=
    ae_of_all _ fun u hu => arr_weighted_row_dom hχ hζ hε hd hK1 hq hu
  have hA_int : IntervalIntegrable (fun t => arr_weighted_Ac K φ a c e x z' t) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hce).2
      (ic_intOn_Ioc hgm c e (∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) (fun t => by
        rw [abs_of_nonneg (hA0 t z')]
        exact hAM t z'))
  have hint := intervalIntegral.norm_integral_le_of_norm_le hce hbd hgint
  refine hint.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hA_int,
    intervalIntegral.integral_const, intervalIntegral.integral_of_le hce, smul_eq_mul, mul_one]

/-- The row mean `Y(z') = ∫_{(c,e]} A_u(z') du` is measurable in the receiver. -/
lemma arr_weighted_Y_meas {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {x : ℝ → Pos}
    (hAm : Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1)) :
    Measurable (fun z' : Phase => ∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) := by
  have hj : Measurable (fun q : Phase × ℝ => arr_weighted_Ac K φ a c e x q.1 q.2) := by
    have h := hAm.comp (measurable_snd.prodMk measurable_fst)
    exact h
  exact (hj.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc c e))).measurable

/-- Bounds `0 ≤ Y(z') ≤ (e-c) M` for the row mean. -/
lemma arr_weighted_Y_bounds {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {x : ℝ → Pos} {z' : Phase}
    (hce : c ≤ e) (hAm : Measurable (fun u : ℝ => arr_weighted_Ac K φ a c e x z' u))
    (hAM : ∀ u : ℝ, arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ u : ℝ, 0 ≤ arr_weighted_Ac K φ a c e x z' u) :
    0 ≤ ∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u ∧
      ∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u ≤ (e - c) * ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) := by
  refine ⟨setIntegral_nonneg measurableSet_Ioc (fun u _ => hA0 u), ?_⟩
  calc ∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u
      ≤ ∫ _ in Ioc c e, ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
        setIntegral_mono_on (ic_intOn_Ioc hAm c e _ (fun u => by
          rw [abs_of_nonneg (hA0 u)]
          exact hAM u))
          (integrableOn_const (measure_Ioc_lt_top.ne)) measurableSet_Ioc (fun u _ => hAM u)
    _ = (e - c) * ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hce]

/-- The square of the row mean is integrable (bounded measurable on a probability space). -/
lemma arr_weighted_Y_sq_int {K : ℕ} {φ : ℝ → ℝ → Phase → Phase} {a c e : ℝ} {x : ℝ → Pos} {μ : Measure Phase}
    [IsFiniteMeasure μ] (hce : c ≤ e)
    (hAm : Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1))
    (hAM : ∀ (u : ℝ) (z' : Phase), arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1))
    (hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ arr_weighted_Ac K φ a c e x z' u) :
    Integrable (fun z' : Phase => (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2) μ := by
  refine Integrable.of_bound ((arr_weighted_Y_meas hAm).pow_const 2).aestronglyMeasurable
    (((e - c) * ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) ^ 2) (ae_of_all _ fun z' => ?_)
  obtain ⟨h0, h1⟩ := arr_weighted_Y_bounds hce (hAm.comp (measurable_id.prodMk measurable_const)
    |> fun h => (by exact h : Measurable (fun u : ℝ => arr_weighted_Ac K φ a c e x z' u)))
    (hAM · z') (hA0 · z')
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h0 h1 2

/-- Almost everywhere on `(c,e]²` off the diagonal, the pair mean is bounded by the kernel majorant. -/
lemma arr_weighted_G_ae {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)))
    {a c e d : ℝ} {K : ℕ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hd : 0 < d) (hK2 : (2 : ℝ) ^ K ≤ 8 / d) (hl : e - c ≤ u₀) (x : ℝ → Pos) :
    ∀ᵐ p ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))),
      ∫ z', arr_weighted_Ac K φ a c e x z' p.1 * arr_weighted_Ac K φ a c e x z' p.2 ∂(RepulsiveChaos.markLaw f a) ≤
        (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
          16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0) := by
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc c e)).prod (volume.restrict (Ioc c e))),
      p.1 ∈ Ioc c e ∧ p.2 ∈ Ioc c e := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact hp
  filter_upwards [hmem, ic_offdiag_ae c e] with p hp hne
  obtain ⟨hp1, hp2⟩ := hp
  have hfun : (fun z' => arr_weighted_Ac K φ a c e x z' p.1 * arr_weighted_Ac K φ a c e x z' p.2) =
      fun z' => arr_weighted_A K φ a x z' p.1 * arr_weighted_A K φ a x z' p.2 :=
    funext fun z' => by rw [arr_weighted_Ac_eq hp1, arr_weighted_Ac_eq hp2]
  rw [hfun]
  have hW : ∀ u ∈ Ioc c e, u ∈ paddedWindow T pad := fun u hu =>
    (ordConnected_Ioo).out hc he ⟨hu.1.le, hu.2⟩
  have hu₀ : |p.1 - p.2| ≤ u₀ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hp1.1, hp1.2, hp2.1, hp2.2]
  exact arr_weighted_pair_gb hf hφ hB H2 ha (hW p.1 hp1) (hW p.2 hp2) hne hu₀ hd hK2 x

/-- **Row second moment of the time-integrated kernel** (`arr_weighted_row_sq`): for `0 < l = e - c ≤ min(1, u₀)`
and `d ≤ l`, the squared integrated force has expectation at most
`2(1 + 18432 B) q² l (1 + |log d|)³` for a continuous receiver path. -/
theorem arr_weighted_row_sq {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
      s ∈ paddedWindow T pad → 0 < s - t → s - t ≤ u₀ →
      ∀ X Y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
      RepulsiveChaos.markLaw f a {z | ‖X - (φ t a z).1‖ ≤ r ∧ ‖Y - (φ s a z).1‖ ≤ R} ≤
        ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3))) :
    let C := 2 * (1 + 18432 * B)
    0 ≤ C ∧ ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
      ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
      c < e → e - c ≤ u₀ → e - c ≤ 1 → d ≤ e - c → ∀ x : ℝ → Pos, Continuous x →
      ∫ z', ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
        C * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := by
  refine ⟨by positivity, ?_⟩
  intro ε d q hε hd hd1 hq a c e ha hc he hce hl hl1 hdl x hx
  obtain ⟨K, hK1, hK2, hK3⟩ := ie_K_exists hd hd1
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  have : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hce' : c ≤ e := hce.le
  have hAm : Measurable (fun p : ℝ × Phase => arr_weighted_Ac K φ a c e x p.2 p.1) :=
    arr_weighted_Ac_meas (K := K) hφ ha hc he hce' x hx
  have hAM : ∀ (u : ℝ) (z' : Phase), arr_weighted_Ac K φ a c e x z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
    fun u z' => arr_weighted_Ac_le K φ a c e x z' u
  have hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ arr_weighted_Ac K φ a c e x z' u :=
    fun u z' => arr_weighted_Ac_nonneg K φ a c e x z' u
  have hL0 : 0 < e - c := by linarith
  -- the Fubini step: `∫ Y² dμ ≤ ∫∫ Gb`
  have hGi := ic_Gb_int (c := c) (e := e) hd (k1 := 256 * B * (K : ℝ) ^ 2 / d) (k2 := 16 * B * (K : ℝ) ^ 2)
    (by positivity) (by positivity)
  have hYsq := iq_sq_fubini (RepulsiveChaos.markLaw f a) (Ioc c e) (fun u z' => arr_weighted_Ac K φ a c e x z' u)
    (fun u z' => hA0 u z') (fun u z' => hAM u z') hAm
    (fun p : ℝ × ℝ => (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
      16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)) hGi
    (arr_weighted_G_ae hf hφ hB H2 ha hc he hd hK2 hl x)
  have hprod := ic_prod_bound (c := c) (e := e) hd hdl (k1 := 256 * B * (K : ℝ) ^ 2 / d)
    (k2 := 16 * B * (K : ℝ) ^ 2) (by positivity) (by positivity)
  have hlog : Real.log ((e - c) / d) ≤ |Real.log d| := by
    rw [Real.log_div hL0.ne' hd.ne']
    have h1 : Real.log (e - c) ≤ 0 := Real.log_nonpos hL0.le hl1
    have h2 : -Real.log d ≤ |Real.log d| := neg_le_abs _
    linarith
  have hS := (hprod.trans (iq_S_bound hB (Nat.cast_nonneg K) hd hL0 hlog))
  have hUI : ∫ z', ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤
      ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2)
        ∂(RepulsiveChaos.markLaw f a) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z' => by positivity)
      ((integrable_const _).add ((arr_weighted_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _))
      (ae_of_all _ fun z' => ?_)
    exact iq_sq_ineq (norm_nonneg _) (arr_weighted_UI_le hχ hζ hε hd hK1 hq hce' hAm hAM hA0 z')
  have hsplit : ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2)
      ∂(RepulsiveChaos.markLaw f a) =
      2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := by
    rw [integral_add (integrable_const _)
      ((arr_weighted_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _), integral_const,
      integral_const_mul]
    simp
  have key := iq_arith hB (Nat.cast_nonneg K) hK3 (abs_nonneg _) hL0 hl1 hq
    (S := ∫ z', (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a))
    (hYsq.trans hS)
  calc ∫ z', ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖ ^ 2 ∂(RepulsiveChaos.markLaw f a)
      ≤ _ := hUI
    _ = 2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, arr_weighted_Ac K φ a c e x z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := hsplit
    _ ≤ 2 * (1 + 18432 * B) * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := key
end ChaosF.Proofs
