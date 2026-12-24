module

public import ChaosF.Section2.Proofs.ImpNorms
public import ChaosF.Section2.Proofs.ExtKernel

/-! # Part F, Section 2: the bias of the first family of rows (file ImpBias)

Helper prefix `ib_`.  The first family subtracts `E/(N-1)` instead of the actual conditional mean.  The difference between
the time integral of `q ∫ K^out dμ_u - E_u/(N-1)` and its centred version is `∫_c^e (…) du`, bounded pointwise by
`C q (d + q)` through `xt_mean_field` (the spatial marginal of the marks at `a`, transported to time `u`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The spatial marginal: `∫ K(x - z.1) dμ_t = ∫ ρ_t(y) K(x - y) dy`, for a bounded measurable kernel `K`. -/
lemma ib_spatial {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (K : Pos → Pos) (hK : Measurable K) {C : ℝ}
    (hKb : ∀ y, ‖K y‖ ≤ C) (x : Pos) :
    ∫ z, K (x - z.1) ∂(RepulsiveChaos.markLaw f t) =
      ∫ y, CoulombCutoff.spatialDensity f t y • K (x - y) := by
  have hr := hf.toRepulsive
  rw [RepulsiveChaos.mark_integral_eq_vec hr ht]
  have hfi := RepulsiveChaos.phase_probability_integrable hr ht
  have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' (hfi.norm.mul_const C)
      (hfi.aestronglyMeasurable.smul (hK.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext y
  exact integral_smul_const (fun v => f t (y, v)) (K (x - y))

/-- Transport of the kernel from the marks at `a` to the marks at `u`, then the spatial marginal. -/
lemma ib_mean {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ}
    (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) (K : Pos → Pos) (hK : Measurable K)
    {C : ℝ} (hKb : ∀ y, ‖K y‖ ≤ C) (z : Phase) :
    ∫ w, K ((φ u a z).1 - (φ u a w).1) ∂(RepulsiveChaos.markLaw f a) =
      ∫ y, CoulombCutoff.spatialDensity f u y • K ((φ u a z).1 - y) := by
  have hg : Measurable (fun w : Phase => K ((φ u a z).1 - w.1)) :=
    hK.comp (measurable_const.sub measurable_fst)
  have h1 : ∫ w, K ((φ u a z).1 - (φ u a w).1) ∂(RepulsiveChaos.markLaw f a) =
      ∫ w, K ((φ u a z).1 - w.1) ∂(RepulsiveChaos.markLaw f u) := by
    rw [← im_map hf hφ hu ha]
    exact (integral_map (im_slice_cont hφ ha hu).aemeasurable hg.aestronglyMeasurable).symm
  exact h1.trans (ib_spatial hf hu K hK hKb _)

/-- **Pointwise bias**: `‖q ∫ K^out dμ_a(∘φ_u) - E_u/(N-1)‖ ≤ C q (d + q)`, with `q = 1/N`. -/
lemma ib_pointwise {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a u : ℝ}
    (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) {ε d : ℝ} (hε : 0 < ε)
    (hεd : ε ≤ d / 16) (hd : 0 < d) (N : ℕ) (hN : 2 ≤ N) (z : Phase) :
    ‖∫ w, (N : ℝ)⁻¹ • outForce χ ζ ε d ((φ u a z).1 - (φ u a w).1) ∂(RepulsiveChaos.markLaw f a) -
        ((N : ℝ) - 1)⁻¹ • E f u (φ u a z).1‖ ≤
      (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) * (N : ℝ)⁻¹ * (d + (N : ℝ)⁻¹) := by
  have key := xt_mean_field hχ hζ hf hu hε hεd hd N hN (φ u a z).1
  rw [integral_smul]
  rw [ib_mean hf hφ ha hu (outForce χ ζ ε d) (xt_out_meas hχ hζ hε d)
    (fun y => (xt_out_le hχ hζ hε hd y).2) z]
  exact key

/-- Fubini on `(α, β]` for a globally bounded integrand. -/
lemma ib_swap_Ioc {F : ℝ → Phase → Pos} {μ : Measure Phase} [IsFiniteMeasure μ] {α β B : ℝ}
    (hF : AEMeasurable (fun p : ℝ × Phase => F p.1 p.2) ((volume.restrict (Ioc α β)).prod μ))
    (hB : ∀ u w, ‖F u w‖ ≤ B) :
    ∫ w, (∫ u in Ioc α β, F u w) ∂μ = ∫ u in Ioc α β, ∫ w, F u w ∂μ := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc α β)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable (fun p : ℝ × Phase => F p.1 p.2) ((volume.restrict (Ioc α β)).prod μ) :=
    Integrable.mono' (integrable_const B) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hB p.1 p.2)
  exact (integral_integral_swap hint).symm

/-- Fubini on an oriented interval `c..e`. -/
lemma ib_swap {F : ℝ → Phase → Pos} {μ : Measure Phase} [IsFiniteMeasure μ] {c e B : ℝ}
    (hF : AEMeasurable (fun p : ℝ × Phase => F p.1 p.2) ((volume.restrict (uIoc c e)).prod μ))
    (hB : ∀ u w, ‖F u w‖ ≤ B) :
    ∫ w, (∫ u in c..e, F u w) ∂μ = ∫ u in c..e, ∫ w, F u w ∂μ := by
  rcases le_total c e with h | h
  · rw [uIoc_of_le h] at hF
    simp only [intervalIntegral.integral_of_le h]
    exact ib_swap_Ioc hF hB
  · rw [uIoc_of_ge h] at hF
    have e1 : ∫ w, (∫ u in c..e, F u w) ∂μ = -∫ w, (∫ u in Ioc e c, F u w) ∂μ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only
      rw [intervalIntegral.integral_symm e c, intervalIntegral.integral_of_le h]
    have e2 : ∫ u in c..e, ∫ w, F u w ∂μ = -∫ u in Ioc e c, ∫ w, F u w ∂μ := by
      rw [intervalIntegral.integral_symm e c, intervalIntegral.integral_of_le h]
    rw [e1, e2, ib_swap_Ioc hF hB]

/-- The time interval `[c,e]` lies in the padded window. -/
lemma ib_uIcc_sub {T pad : ℝ} {c e : ℝ} (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) :
    uIcc c e ⊆ paddedWindow T pad :=
  (ordConnected_Ioo).uIcc_subset hc he

/-- The clamp of the time to the interval `[c,e]` (in either orientation). -/
lemma ib_clamp_mem (c e u : ℝ) : max (min c e) (min u (max c e)) ∈ uIcc c e := by
  rw [Set.uIcc, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le min_le_max (min_le_right _ _)⟩

/-- The clamp is the identity on `[c,e]`. -/
lemma ib_clamp_id {c e u : ℝ} (hu : u ∈ uIcc c e) : max (min c e) (min u (max c e)) = u := by
  rw [Set.uIcc, Set.mem_Icc] at hu
  rw [min_eq_left hu.2, max_eq_right hu.1]

/-- The field at the clamped time, along the characteristic of a fixed mark, is continuous in time. -/
lemma ib_E_cont {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad) (z : Phase) :
    Continuous (fun u : ℝ => E f (max (min c e) (min u (max c e))) (φ (max (min c e) (min u (max c e))) a z).1) := by
  have hk : Continuous (fun u : ℝ => max (min c e) (min u (max c e))) := by fun_prop
  have hki : ∀ t, max (min c e) (min t (max c e)) ∈ paddedWindow T pad :=
    fun t => ib_uIcc_sub hc he (ib_clamp_mem c e t)
  have hE := RepulsiveChaos.reference_clamped_field hf.toRepulsive _ hk hki
  have hcont : ContinuousOn (fun t : ℝ => φ t a z) (uIcc c e) := by
    have h1 := im_cont_time hφ ha (ib_uIcc_sub hc he) z
    exact h1.comp (by fun_prop : Continuous fun t : ℝ => (t, z)).continuousOn
      (fun t ht => ⟨ht, mem_univ _⟩)
  have hψ : Continuous (fun u : ℝ => (φ (max (min c e) (min u (max c e))) a z).1) :=
    (hcont.comp_continuous hk (fun u => ib_clamp_mem c e u)).fst
  exact hE.comp (continuous_id.prodMk hψ)

/-- **Time-integrated bias of the first family** (`ib_bias`): the difference between the kernel
`∫ W(z,·) dμ_a` (with `W` the time-integrated kernel of `im_UI`) and the time-integrated field `∫_c^e E/(N-1)`
is at most `C q (d + q) |e - c|`. -/
lemma ib_bias {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {a c e : ℝ}
    (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hd : 0 < d) (N : ℕ) (hN : 2 ≤ N) (z : Phase) :
    ‖(∫ w, im_UI χ ζ ε d (charge N) φ a c e z w ∂(RepulsiveChaos.markLaw f a)) -
        ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f u (φ u a z).1‖ ≤
      (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) * (N : ℝ)⁻¹ *
        (d + (N : ℝ)⁻¹) * |e - c| := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive a ha).1
  have hS : uIoc c e ⊆ paddedWindow T pad := (Set.uIoc_subset_uIcc).trans (ib_uIcc_sub hc he)
  have hUc : uIcc c e ⊆ paddedWindow T pad := ib_uIcc_sub hc he
  set F : ℝ → Phase → Pos := fun u w => (N : ℝ)⁻¹ • outForce χ ζ ε d ((φ u a z).1 - (φ u a w).1) with hFdef
  have hB : ∀ u w, ‖F u w‖ ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) := fun u w => by
    rw [hFdef]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 (inv_nonneg.2 (Nat.cast_nonneg N))
  have hF : AEMeasurable (fun p : ℝ × Phase => F p.1 p.2)
      ((volume.restrict (uIoc c e)).prod (RepulsiveChaos.markLaw f a)) :=
    im_aemeas (q := (N : ℝ)⁻¹) hχ hζ hε hφ ha hS measurableSet_uIoc _ z
  have hL : (∫ w, im_UI χ ζ ε d (charge N) φ a c e z w ∂(RepulsiveChaos.markLaw f a)) =
      ∫ w, (∫ u in c..e, F u w) ∂(RepulsiveChaos.markLaw f a) := rfl
  rw [hL, ib_swap hF hB]
  set A : ℝ → Pos := fun u => ∫ w, F u w ∂(RepulsiveChaos.markLaw f a) with hAdef
  set k : ℝ → ℝ := fun u => max (min c e) (min u (max c e)) with hkdef
  have hGe : ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f u (φ u a z).1 =
      ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f (k u) (φ (k u) a z).1 := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    simp only [hkdef]
    rw [ib_clamp_id hu]
  have hGc : Continuous (fun u : ℝ => ((N : ℝ) - 1)⁻¹ • E f (k u) (φ (k u) a z).1) :=
    (ib_E_cont hf hφ ha hc he z).const_smul (((N : ℝ) - 1)⁻¹)
  have hAint : IntervalIntegrable A volume c e := by
    haveI : IsFiniteMeasure (volume.restrict (uIoc c e)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
    have hAm : AEStronglyMeasurable A (volume.restrict (uIoc c e)) :=
      hF.aestronglyMeasurable.integral_prod_right'
    have hbd : ∀ u, ‖A u‖ ≤ (N : ℝ)⁻¹ * (16 / d ^ 2) := fun u => by
      rw [hAdef]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => hB u w)).trans (by simp)
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (integrable_const _) hAm (ae_of_all _ fun u => hbd u)
  rw [hGe, ← intervalIntegral.integral_sub hAint (hGc.intervalIntegrable c e)]
  have hbound : ∀ u ∈ uIoc c e, ‖A u - ((N : ℝ) - 1)⁻¹ • E f (k u) (φ (k u) a z).1‖ ≤
      (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) * (N : ℝ)⁻¹ *
        (d + (N : ℝ)⁻¹) := by
    intro u hu
    have huc : u ∈ uIcc c e := Set.uIoc_subset_uIcc hu
    have hk_eq : k u = u := ib_clamp_id huc
    rw [hk_eq]
    exact ib_pointwise hχ hζ hf hφ ha (hUc huc) hε hεd hd N hN z
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  exact this

end ChaosF.Proofs
