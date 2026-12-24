module

public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Likelihood.TransportCalc

/-! # Measurability, continuity and symmetry of the primitive kernels (node A01)

The helpers are stated with explicit integrals, so that this file does not depend on the
definitions of `primitiveP` and `primitiveB` in `Likelihood/Average.lean`. -/

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- The clamp of a time parameter to `[0, τ]`. -/
noncomputable def tpClamp (τ u : ℝ) : ℝ := max 0 (min u τ)

theorem tpClamp_mem {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : tpClamp τ u ∈ Icc (0:ℝ) τ :=
  ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩

theorem tpClamp_of_mem {τ u : ℝ} (hu : u ∈ Icc (0:ℝ) τ) : tpClamp τ u = u := by
  unfold tpClamp
  rw [min_eq_left hu.2, max_eq_right hu.1]

theorem tpClamp_continuous (τ : ℝ) : Continuous (tpClamp τ) := by
  unfold tpClamp
  exact continuous_const.max (continuous_id.min continuous_const)

/-- Joint continuity of the centred score in `(s, z, z')` on the window. -/
theorem tp_centredScore_jointCont {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) :
    ContinuousOn (fun q : ℝ × Phase × Phase => centredScore f K q.1 q.2.1 q.2.2)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) := by
  have hpair := tp_pairScore_joint hKc hf
  have hA1 : ContinuousOn (fun q : ℝ × Phase × Phase => tp_meanA f K q.1 q.2.1)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    ContinuousOn.comp (g := fun r : ℝ × Phase => tp_meanA f K r.1 r.2)
      (f := fun q : ℝ × Phase × Phase => (q.1, q.2.1)) (tp_meanA_jointContinuousOn hf hKc hKb)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hA2 : ContinuousOn (fun q : ℝ × Phase × Phase => tp_meanA f K q.1 q.2.2)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    ContinuousOn.comp (g := fun r : ℝ × Phase => tp_meanA f K r.1 r.2)
      (f := fun q : ℝ × Phase × Phase => (q.1, q.2.2)) (tp_meanA_jointContinuousOn hf hKc hKb)
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hM : ContinuousOn (fun q : ℝ × Phase × Phase => tp_meanM f K q.1)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    ContinuousOn.comp (g := fun s : ℝ => tp_meanM f K s)
      (f := fun q : ℝ × Phase × Phase => q.1) (tp_meanM_continuousOn hf hKc hKb hM0)
      continuous_fst.continuousOn (fun q hq => hq.1)
  have hsum := ((hpair.sub hA1).sub hA2).add hM
  refine hsum.congr ?_
  intro q hq
  exact tp_centredScore_eq_pieces hf hKodd hq.1 q.2.1 q.2.2

/-- Continuity in time of the centred score along the transported points. -/
theorem tp_G_continuousOn {T pad C c : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M)
    (hflow : ReferenceFlow T pad f φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z z' : Phase) :
    ContinuousOn (fun s => centredScore f K s (φ s t z) (φ s t z')) (paddedWindow T pad) := by
  have hj := hflow.joint_continuous
  have hphi : ∀ w : Phase, ContinuousOn (fun s => φ s t w) (paddedWindow T pad) := fun w =>
    ContinuousOn.comp (g := fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (f := fun s : ℝ => (s, t, w)) hj (Continuous.continuousOn (by fun_prop))
      (fun s hs => ⟨hs, ht, Set.mem_univ _⟩)
  exact ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredScore f K q.1 q.2.1 q.2.2)
    (f := fun s : ℝ => (s, φ s t z, φ s t z'))
    (tp_centredScore_jointCont hf hKc hKodd hKb hM0)
    (ContinuousOn.prodMk continuousOn_id (ContinuousOn.prodMk (hphi z) (hphi z')))
    (fun s hs => ⟨hs, Set.mem_univ _, Set.mem_univ _⟩)

/-- Symmetry of the centred score at each time of the window. -/
theorem tp_centredScore_symm {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (z z' : Phase) :
    centredScore f K s z z' = centredScore f K s z' z := by
  rw [tp_centredScore_eq_pieces hf hKodd hs z z', tp_centredScore_eq_pieces hf hKodd hs z' z,
    tp_pairScore_symm (T := T) (pad := pad) (C := C) (c := c) (f := f) hKodd s z z']
  ring

/-- Measurability of the weighted time integral of the centred score, jointly in `(z, z')`. -/
theorem tp_prim_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    {w : ℝ → ℝ} (hw : Continuous w) :
    Measurable (fun p : Phase × Phase => ∫ u in Icc (0:ℝ) τ,
      w u * centredScore f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2)) := by
  have hcl : ∀ u, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hphi1 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp τ q.2) t q.1.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp τ q.2, t, q.1.1))
      hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk (continuous_fst.comp continuous_fst))).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hphi2 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp τ q.2) t q.1.2) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp τ q.2, t, q.1.2))
      hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_fst))).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hJ : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      centredScore f K (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1.1)
        (φ (t + tpClamp τ q.2) t q.1.2)) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredScore f K r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ =>
        (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t q.1.1, φ (t + tpClamp τ q.2) t q.1.2))
      (tp_centredScore_jointCont hf hKc hKodd hKb hM0)
      (ContinuousOn.prodMk
        (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd))).continuousOn)
        (ContinuousOn.prodMk hphi1 hphi2))
      (fun q _ => ⟨hcl q.2, Set.mem_univ _, Set.mem_univ _⟩)
  have hFc : Continuous (fun q : (Phase × Phase) × ℝ => w (tpClamp τ q.2) *
      centredScore f K (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1.1)
        (φ (t + tpClamp τ q.2) t q.1.2)) := by
    have h := ((hw.comp ((tpClamp_continuous τ).comp continuous_snd)).continuousOn).mul hJ
    exact continuousOn_univ.mp h
  have hint : StronglyMeasurable (fun p : Phase × Phase => ∫ u, (w (tpClamp τ u) *
      centredScore f K (t + tpClamp τ u) (φ (t + tpClamp τ u) t p.1)
        (φ (t + tpClamp τ u) t p.2)) ∂(volume.restrict (Icc (0:ℝ) τ))) :=
    StronglyMeasurable.integral_prod_right (ν := volume.restrict (Icc (0:ℝ) τ))
      (f := fun (p : Phase × Phase) (u : ℝ) => w (tpClamp τ u) *
        centredScore f K (t + tpClamp τ u) (φ (t + tpClamp τ u) t p.1)
          (φ (t + tpClamp τ u) t p.2))
      hFc.stronglyMeasurable
  have hEq : (fun p : Phase × Phase => ∫ u in Icc (0:ℝ) τ,
      w u * centredScore f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2)) =
      fun p : Phase × Phase => ∫ u, (w (tpClamp τ u) *
        centredScore f K (t + tpClamp τ u) (φ (t + tpClamp τ u) t p.1)
          (φ (t + tpClamp τ u) t p.2)) ∂(volume.restrict (Icc (0:ℝ) τ)) := by
    funext p
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [tpClamp_of_mem hu]
  rw [hEq]
  exact hint.measurable

/-- The derivative at `t` of the primitive average, with the flow composed to the anchor. -/
theorem tp_prim_deriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z z' : Phase) :
    HasDerivAt (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) *
        centredScore f K (u + v) (φ (u + v) u (φ u t z)) (φ (u + v) u (φ u t z')))
      (-centredScore f K t z z' + ∫ v in Icc (0:ℝ) τ,
        τ⁻¹ * centredScore f K (t + v) (φ (t + v) t z) (φ (t + v) t z')) t := by
  have ht' : t ∈ Ioo (-pad) (T + pad) := ht
  have hta : -pad < t := ht'.1
  have htτW : t + τ ∈ paddedWindow T pad := hcov ⟨by linarith, le_rfl⟩
  have htτ : t + τ < T + pad := htτW.2
  have hG : ContinuousOn (fun s => centredScore f K s (φ s t z) (φ s t z'))
      (Ioo (-pad) (T + pad)) :=
    tp_G_continuousOn hf hKc hKodd hKb hM0 hflow ht z z'
  have hd := tp_deriv_avg (a := -pad) (b := T + pad) hG hτ hta htτ
  have hV : Ioo (-pad) (T + pad - τ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hta, by linarith⟩
  have hev : (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) *
        centredScore f K (u + v) (φ (u + v) u (φ u t z)) (φ (u + v) u (φ u t z'))) =ᶠ[𝓝 t]
      (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) *
        (fun s => centredScore f K s (φ s t z) (φ s t z')) (u + v)) := by
    filter_upwards [hV] with u hu
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    have hr : u + v ∈ paddedWindow T pad :=
      ⟨by linarith [hv.1, hu.1], by linarith [hv.2, hu.2]⟩
    have hu' : u ∈ paddedWindow T pad := ⟨hu.1, by linarith [hu.2]⟩
    beta_reduce
    rw [hflow.comp (u + v) hr u hu' t ht z, hflow.comp (u + v) hr u hu' t ht z']
  have hfinal := hd.congr_of_eventuallyEq hev
  beta_reduce at hfinal
  convert hfinal using 1
  rw [hflow.self t ht z, hflow.self t ht z', MeasureTheory.integral_const_mul]

/-! ### Integrability and centring of the time-integrated kernel -/

/-- The integral of the exponential envelope, the constant in the density bounds. -/
noncomputable def tpI0 (c : ℝ) : ℝ := ∫ w : Phase, Real.exp (-c * (‖w.1‖ + ‖w.2‖))

theorem tp_phi_continuous {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {s t : ℝ} (hs : s ∈ paddedWindow T pad)
    (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => φ s t z) := by
  have h := ContinuousOn.comp (g := fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
    (f := fun z : Phase => (s, t, z)) (s := (univ : Set Phase)) hflow.joint_continuous
    (Continuous.continuousOn (s := (univ : Set Phase)) (by fun_prop))
    (fun z _ => ⟨hs, ht, Set.mem_univ _⟩)
  exact continuousOn_univ.mp h

theorem tp_norm_score_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    Integrable (fun y : Phase => ‖score f s y‖) (markLaw f s) := by
  have hc : 0 < c := hf.c_pos
  have hmeas : Measurable (fun y : Phase => ENNReal.ofReal (f s y)) :=
    (tp_dens_continuous_phase hf hs).measurable.ennreal_ofReal
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integrable_withDensity_iff_integrable_smul' hmeas
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  have heq : (fun y : Phase => (ENNReal.ofReal (f s y)).toReal • ‖score f s y‖) =
      fun y => f s y * ‖score f s y‖ := by
    funext y
    rw [ENNReal.toReal_ofReal (tp_dens_bounds hf hs y).1.le, smul_eq_mul]
  rw [heq]
  refine Integrable.mono' ((tp_phase_exp_integrable hc).const_mul C) ?_
    (Filter.Eventually.of_forall fun y => ?_)
  · exact ((tp_dens_continuous_phase hf hs).mul
      (tp_score_continuous_phase hf hs).norm).aestronglyMeasurable
  · have hb := tp_density_score_bound hf hs y
    rw [norm_smul, Real.norm_of_nonneg (tp_dens_bounds hf hs y).1.le] at hb
    rw [Real.norm_of_nonneg (mul_nonneg (tp_dens_bounds hf hs y).1.le (norm_nonneg _))]
    exact hb

theorem tp_transport_norm {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {t s : ℝ} (ht : t ∈ paddedWindow T pad)
    (hs : s ∈ paddedWindow T pad) (hmap : (markLaw f t).map (φ s t) = markLaw f s) :
    Integrable (fun z' : Phase => ‖score f s (φ s t z')‖) (markLaw f t) ∧
      ∫ z', ‖score f s (φ s t z')‖ ∂(markLaw f t) ≤ C * tpI0 c := by
  have hc : 0 < c := hf.c_pos
  have hφc : Continuous (fun z' : Phase => φ s t z') := tp_phi_continuous hflow hs ht
  have hg : Continuous (fun y : Phase => ‖score f s y‖) := (tp_score_continuous_phase hf hs).norm
  have h1 : Integrable (fun y : Phase => ‖score f s y‖) ((markLaw f t).map (φ s t)) := by
    rw [hmap]
    exact tp_norm_score_integrable hf hs
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hφc.aemeasurable).1 h1, ?_⟩
  have e := integral_map (μ := markLaw f t) hφc.aemeasurable hg.aestronglyMeasurable
    (f := fun y : Phase => ‖score f s y‖)
  have hint : ∫ z', ‖score f s (φ s t z')‖ ∂(markLaw f t) =
      ∫ y, ‖score f s y‖ ∂(markLaw f s) := by
    rw [← hmap]
    exact e.symm
  rw [hint, tp_markLaw_integral_eq hf hs]
  have hbd : ∀ a : Phase, f s a * ‖score f s a‖ ≤ C * Real.exp (-c * (‖a.1‖ + ‖a.2‖)) := by
    intro a
    have hb := tp_density_score_bound hf hs a
    rw [norm_smul, Real.norm_of_nonneg (tp_dens_bounds hf hs a).1.le] at hb
    exact hb
  calc ∫ a, f s a * ‖score f s a‖
      ≤ ∫ a : Phase, C * Real.exp (-c * (‖a.1‖ + ‖a.2‖)) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun a => mul_nonneg (tp_dens_bounds hf hs a).1.le (norm_nonneg _))
          ((tp_phase_exp_integrable hc).const_mul C) (ae_of_all _ hbd)
    _ = C * tpI0 c := by
        rw [integral_const_mul]
        rfl

theorem tp_four_norm (P A B Q : ℝ) : ‖P - A - B + Q‖ ≤ ‖P‖ + ‖A‖ + ‖B‖ + ‖Q‖ := by
  have t1 := norm_add_le (P - A - B) Q
  have t2 := norm_sub_le (P - A) B
  have t3 := norm_sub_le P A
  linarith

/-- Pointwise bound of the centred score by the two scores and the mean of the density. -/
theorem tp_centredScore_norm_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKodd : ∀ x, K (-x) = -K x)
    {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (x y : Phase) {K0 : ℝ} (hK0 : ‖tp_meanM f K s‖ ≤ K0) :
    ‖centredScore f K s x y‖ ≤
      2 * M * (‖score f s x‖ + ‖score f s y‖) + 2 * M * C * tpI0 c + K0 := by
  have hX : ∫ w : Phase, f s w = 1 := (hf.probability s hs).2
  have hA : ∀ a : Phase, ‖tp_meanA f K s a‖ ≤ M * ‖score f s a‖ + M * C * tpI0 c := by
    intro a
    have := tp_meanA_norm_le hf hKb hM0 hs a
    rw [hX, mul_one] at this
    exact this
  rw [tp_centredScore_eq_pieces hf hKodd hs x y]
  have h1 := tp_pairScore_norm_le (f := f) hKb s x y
  have h4 := tp_four_norm (pairScore f K s x y) (tp_meanA f K s x) (tp_meanA f K s y)
    (tp_meanM f K s)
  have h2 := hA x
  have h3 := hA y
  linarith

theorem tp_centred_transport_zero {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {B : ℝ} (hB0 : 0 ≤ B) (hBb : ∀ x, ‖K x‖ ≤ B)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (hmap : (markLaw f t).map (φ s t) = markLaw f s) (x : Phase) :
    ∫ z', centredScore f K s x (φ s t z') ∂(markLaw f t) = 0 := by
  have hKm : Measurable K := hKc.measurable
  have hφc := tp_phi_continuous hflow hs ht
  have hg : Continuous (fun y : Phase => centredScore f K s x y) := by
    have hcont := tp_centredScore_jointCont hf hKc hKodd hBb hB0
    have h := ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredScore f K q.1 q.2.1 q.2.2)
      (f := fun y : Phase => (s, x, y)) (s := (univ : Set Phase)) hcont
      (Continuous.continuousOn (s := (univ : Set Phase)) (by fun_prop))
      (fun y _ => ⟨hs, Set.mem_univ _, Set.mem_univ _⟩)
    exact continuousOn_univ.mp h
  have e := integral_map (μ := markLaw f t) hφc.aemeasurable hg.aestronglyMeasurable
    (f := fun y : Phase => centredScore f K s x y)
  have hint : ∫ z', centredScore f K s x (φ s t z') ∂(markLaw f t) =
      ∫ y, centredScore f K s x y ∂(markLaw f s) := by
    rw [← hmap]
    exact e.symm
  rw [hint]
  exact (((centredScore_facts hf K hKm hKodd ⟨B, hB0, hBb⟩) s hs).2.2.2.2.1 x).2

/-- Integrability on the product of the transported score norm, in `(z', u)`. -/
theorem tp_prod_norm_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ) (ht : t ∈ paddedWindow T pad)
    (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s) :
    Integrable (fun q : Phase × ℝ => ‖score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1)‖)
      ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) := by
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hphi : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t q.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, q.1)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hS : ContinuousOn (fun q : Phase × ℝ =>
      score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1)) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase => score f r.1 r.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t q.1)) (s := univ)
      (tp_score_continuousOn hf)
      (ContinuousOn.prodMk
        ((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).continuousOn) hphi)
      (fun q _ => ⟨hcl q.2, Set.mem_univ _⟩)
  have hcont : Continuous (fun q : Phase × ℝ =>
      ‖score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1)‖) :=
    (continuousOn_univ.mp hS).norm
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun u => ?_, ?_⟩
  · exact (tp_transport_norm hf hflow ht (hcl u) (hmap _ (hcl u))).1
  · have hsm : AEStronglyMeasurable (fun u : ℝ => ∫ x, ‖‖score f (t + tpClamp τ u) (φ (t + tpClamp τ u) t x)‖‖
        ∂(markLaw f t)) (volume.restrict (Icc (0:ℝ) τ)) := by
      have hm := (StronglyMeasurable.integral_prod_left (μ := markLaw f t)
        (f := fun (x : Phase) (u : ℝ) => ‖‖score f (t + tpClamp τ u)
          (φ (t + tpClamp τ u) t x)‖‖) hcont.norm.stronglyMeasurable)
      exact hm.aestronglyMeasurable
    refine Integrable.mono' (integrable_const (C * tpI0 c)) hsm ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [norm_norm]
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    exact (tp_transport_norm hf hflow ht (hcl u) (hmap _ (hcl u))).2

/-- The time-integrated weighted centred score is integrable in `z'` and centred, for fixed `z`. -/
theorem tp_prim_int_centred {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) (hKb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖K x‖ ≤ B)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hmap : ∀ s ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    {w : ℝ → ℝ} (hw : Continuous w) {Wb : ℝ} (hWb0 : 0 ≤ Wb)
    (hwb : ∀ u ∈ Icc (0:ℝ) τ, ‖w u‖ ≤ Wb) (z : Phase) :
    Integrable (fun z' => ∫ u in Icc (0:ℝ) τ,
        w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) (markLaw f t) ∧
      ∫ z', (∫ u in Icc (0:ℝ) τ,
        w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) ∂(markLaw f t) = 0 := by
  obtain ⟨B, hB0, hBb⟩ := hKb
  have hc : 0 < c := hf.c_pos
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hcl' : ∀ v ∈ Icc (0:ℝ) τ, t + v ∈ paddedWindow T pad := fun v hv =>
    hcov ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcl' _ (tpClamp_mem hτ.le u)
  -- continuity of the integrand on the product `Phase × ℝ`, for the fixed point `z`
  have hphi' : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t q.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, q.1)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hphiz : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t z) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, z)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_const)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hJ : ContinuousOn (fun q : Phase × ℝ => centredScore f K (t + tpClamp τ q.2)
      (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1)) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredScore f K r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t z,
        φ (t + tpClamp τ q.2) t q.1)) (s := univ)
      (tp_centredScore_jointCont hf hKc hKodd hBb hB0)
      (ContinuousOn.prodMk
        ((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).continuousOn)
        (ContinuousOn.prodMk hphiz hphi'))
      (fun q _ => ⟨hcl q.2, Set.mem_univ _, Set.mem_univ _⟩)
  have hF : Continuous (fun q : Phase × ℝ => w (tpClamp τ q.2) * centredScore f K
      (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1)) :=
    continuousOn_univ.mp
      ((hw.comp ((tpClamp_continuous τ).comp continuous_snd)).continuousOn.mul hJ)
  -- uniform bounds in the time variable
  have hz1 : ContinuousOn (fun v : ℝ => φ (t + v) t z) (Icc (0:ℝ) τ) :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun v : ℝ => (t + v, t, z)) (s := Icc (0:ℝ) τ) hflow.joint_continuous
      (Continuous.continuousOn (by fun_prop))
      (fun v hv => ⟨hcl' v hv, ht, Set.mem_univ _⟩)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ v ∈ Icc (0:ℝ) τ, ‖score f (t + v) (φ (t + v) t z)‖ ≤ A := by
    have hsc : ContinuousOn (fun v : ℝ => score f (t + v) (φ (t + v) t z)) (Icc (0:ℝ) τ) :=
      ContinuousOn.comp (g := fun r : ℝ × Phase => score f r.1 r.2)
        (f := fun v : ℝ => (t + v, φ (t + v) t z)) (s := Icc (0:ℝ) τ) (tp_score_continuousOn hf)
        (ContinuousOn.prodMk (Continuous.continuousOn (by fun_prop)) hz1)
        (fun v hv => ⟨hcl' v hv, Set.mem_univ _⟩)
    exact isCompact_Icc.exists_bound_of_continuousOn hsc
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, ∀ v ∈ Icc (0:ℝ) τ, ‖tp_meanM f K (t + v)‖ ≤ K0 := by
    have hmc : ContinuousOn (fun v : ℝ => tp_meanM f K (t + v)) (Icc (0:ℝ) τ) :=
      ContinuousOn.comp (g := fun s : ℝ => tp_meanM f K s) (f := fun v : ℝ => t + v)
        (s := Icc (0:ℝ) τ) (tp_meanM_continuousOn hf hKc hBb hB0)
        (Continuous.continuousOn (by fun_prop)) (fun v hv => hcl' v hv)
    exact isCompact_Icc.exists_bound_of_continuousOn hmc
  -- the integrand, its bound and integrability on the product
  set F : Phase × ℝ → ℝ := fun q => w (tpClamp τ q.2) * centredScore f K
      (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1) with hFdef
  have hP1 := tp_prod_norm_integrable hf hflow hτ ht hcov hmap
  have hBint : Integrable (fun q : Phase × ℝ => Wb * (2 * B * A + 2 * B * C * tpI0 c + K0) +
      (Wb * (2 * B)) * ‖score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1)‖)
      ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) :=
    (integrable_const _).add (hP1.const_mul _)
  have hbound : ∀ q : Phase × ℝ, ‖F q‖ ≤ Wb * (2 * B * A + 2 * B * C * tpI0 c + K0) +
      (Wb * (2 * B)) * ‖score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1)‖ := by
    intro q
    have hmem := tpClamp_mem hτ.le q.2
    have hsA := hA (tpClamp τ q.2) hmem
    have hK0q := hK0 (tpClamp τ q.2) hmem
    have hG := tp_centredScore_norm_le hf hKodd hBb hB0 (hcl q.2) (φ (t + tpClamp τ q.2) t z)
      (φ (t + tpClamp τ q.2) t q.1) hK0q
    have hwq := hwb _ hmem
    rw [hFdef]
    simp only []
    rw [norm_mul]
    have hGn := mul_le_mul hwq hG (norm_nonneg _) hWb0
    set sx := ‖score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t z)‖ with hsx
    set sy := ‖score f (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1)‖ with hsy
    set I := tpI0 c with hI
    have hpos : 0 ≤ Wb * (2 * B) := mul_nonneg hWb0 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left hsA hpos
    have key : Wb * (2 * B * (sx + sy) + 2 * B * C * I + K0) ≤
        Wb * (2 * B * A + 2 * B * C * I + K0) + (Wb * (2 * B)) * sy := by
      have e1 : Wb * (2 * B * (sx + sy) + 2 * B * C * I + K0) =
          (Wb * (2 * B)) * sx + (Wb * (2 * B)) * sy + Wb * (2 * B * C * I + K0) := by ring
      have e2 : Wb * (2 * B * A + 2 * B * C * I + K0) =
          (Wb * (2 * B)) * A + Wb * (2 * B * C * I + K0) := by ring
      rw [e1, e2]
      linarith [h5]
    linarith [hGn, key]
  have P2 : Integrable F ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) :=
    Integrable.mono' hBint hF.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hQ : (fun z' => ∫ u in Icc (0:ℝ) τ,
      w u * centredScore f K (t + u) (φ (t + u) t z) (φ (t + u) t z')) =
      fun z' => ∫ u, F (z', u) ∂(volume.restrict (Icc (0:ℝ) τ)) := by
    funext z'
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [hFdef, tpClamp_of_mem hu]
  rw [hQ]
  refine ⟨P2.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun z' u => F (z', u)) P2]
  have hinner : ∀ u : ℝ, ∫ z', F (z', u) ∂(markLaw f t) = 0 := by
    intro u
    have hs := hcl u
    have hpt : ∀ z' : Phase, F (z', u) = w (tpClamp τ u) * centredScore f K
        (t + tpClamp τ u) (φ (t + tpClamp τ u) t z) (φ (t + tpClamp τ u) t z') := fun _ => rfl
    simp only [hpt]
    rw [integral_const_mul, tp_centred_transport_zero hf hKc hKodd hB0 hBb hflow ht hs
      (hmap _ hs) (φ (t + tpClamp τ u) t z), mul_zero]
  simp only [hinner, integral_zero]

end RepulsiveChaos
