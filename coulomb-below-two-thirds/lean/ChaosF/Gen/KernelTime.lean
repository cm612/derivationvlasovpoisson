module

public import ChaosF.Gen.KernelBasic
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import RepulsiveChaos.Likelihood.TransportCalc

/-! # Part F, general velocity field: continuity in time, primitives, transport

General-`s` versions of `RepulsiveChaos/Likelihood/{TransportProof, PrimitiveProof}.lean` and of
`Likelihood/Outer/{ExteriorScore, ExteriorPrimitive}.lean`.  The score is bounded here, so the dominations are simpler. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter RepulsiveChaos
open scoped Topology

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}

/-- Replaces `stop_padded`. -/
theorem gen_stop_padded (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ paddedWindow T pad :=
  ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩

/-! ## Linearity in the force (the mean of the projection does not vanish for general `s`) -/

theorem gen_pairS_sub (s : ℝ → Phase → Pos) (K L : Pos → Pos) (t : ℝ) (z z' : Phase) :
    pairS s (fun x => K x - L x) t z z' = pairS s K t z z' - pairS s L t z z' := by
  unfold pairS
  rw [inner_sub_right]

theorem gen_projS_sub (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {K L : Pos → Pos} (hKm : Measurable K) (hLm : Measurable L) {M M' : ℝ}
    (hK : ∀ x, ‖K x‖ ≤ M) (hL : ∀ x, ‖L x‖ ≤ M') (z : Phase) :
    projS s f (fun x => K x - L x) t z = projS s f K t z - projS s f L t z := by
  unfold projS
  simp_rw [gen_pairS_sub s K L]
  exact integral_sub (gen_pair_integrable_right hf hs ht K hKm M hK z)
    (gen_pair_integrable_right hf hs ht L hLm M' hL z)

theorem gen_projMeanS_sub (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {K L : Pos → Pos} (hKm : Measurable K) (hLm : Measurable L) {M M' : ℝ}
    (hK : ∀ x, ‖K x‖ ≤ M) (hL : ∀ x, ‖L x‖ ≤ M') :
    projMeanS s f (fun x => K x - L x) t = projMeanS s f K t - projMeanS s f L t := by
  unfold projMeanS
  simp_rw [gen_projS_sub hf hs ht hKm hLm hK hL]
  exact integral_sub (gen_projS_integrable hf hs ht K hKm M hK) (gen_projS_integrable hf hs ht L hLm M' hL)

theorem gen_centredS_sub (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {K L : Pos → Pos} (hKm : Measurable K) (hLm : Measurable L)
    (hKo : ∀ x, K (-x) = -K x) (hLo : ∀ x, L (-x) = -L x) {M M' : ℝ}
    (hK : ∀ x, ‖K x‖ ≤ M) (hL : ∀ x, ‖L x‖ ≤ M') (z z' : Phase) :
    centredS s f (fun x => K x - L x) t z z' = centredS s f K t z z' - centredS s f L t z z' := by
  have hRo : ∀ x : Pos, (fun x => K x - L x) (-x) = -(fun x => K x - L x) x := fun x => by
    change K (-x) - L (-x) = -(K x - L x)
    rw [hKo, hLo]; abel
  rw [gen_centred_eq_pieces s f _ hRo, gen_centred_eq_pieces s f K hKo, gen_centred_eq_pieces s f L hLo,
    gen_pairS_sub, gen_projS_sub hf hs ht hKm hLm hK hL, gen_projS_sub hf hs ht hKm hLm hK hL,
    gen_projMeanS_sub hf hs ht hKm hLm hK hL]
  ring

/-! ## Continuity of the kernels -/

theorem gen_pairS_jointCont (hs : VelData T pad Cs s) {K : Pos → Pos} (hKc : Continuous K) :
    ContinuousOn (fun q : ℝ × Phase × Phase => pairS s K q.1 q.2.1 q.2.2)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) := by
  have h1 : ContinuousOn (fun q : ℝ × Phase × Phase => s q.1 q.2.1) (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    hs.cont.comp (g := fun p : ℝ × Phase => s p.1 p.2) (f := fun q : ℝ × Phase × Phase => (q.1, q.2.1))
      (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 : ContinuousOn (fun q : ℝ × Phase × Phase => s q.1 q.2.2) (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    hs.cont.comp (g := fun p : ℝ × Phase => s p.1 p.2) (f := fun q : ℝ × Phase × Phase => (q.1, q.2.2))
      (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h3 : Continuous (fun q : ℝ × Phase × Phase => K (q.2.1.1 - q.2.2.1)) := hKc.comp (by fun_prop)
  exact (h1.sub h2).inner h3.continuousOn

theorem gen_projS_eq_lebesgue (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (z : Phase) : projS s f K t z = ∫ a, f t a * pairS s K t z a :=
  gen_markLaw_integral_eq hf ht _

/-- Dominated continuity of `t, p |-> int f t a * F t p a` for a bounded `F`. -/
theorem gen_dens_integral_continuousOn {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    (hf : DensData T pad C c f) (F : ℝ → P → Phase → ℝ) {B : ℝ}
    (hFm : ∀ t ∈ paddedWindow T pad, ∀ p, AEStronglyMeasurable (F t p) volume)
    (hFb : ∀ t ∈ paddedWindow T pad, ∀ p a, ‖F t p a‖ ≤ B)
    (hFc : ∀ a, ContinuousOn (fun q : ℝ × P => F q.1 q.2 a) (paddedWindow T pad ×ˢ (univ : Set P))) :
    ContinuousOn (fun q : ℝ × P => ∫ a, f q.1 a * F q.1 q.2 a) (paddedWindow T pad ×ˢ (univ : Set P)) := by
  intro q hq
  have hnhds : paddedWindow T pad ×ˢ (univ : Set P) ∈ 𝓝 q :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds hq
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (bound := fun a : Phase =>
    C * Real.exp (-c * (‖a.1‖ + ‖a.2‖)) * B) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with p hp
    exact (gen_dens_contDiff hf hp.1).continuous.aestronglyMeasurable.mul (hFm _ hp.1 _)
  · filter_upwards [hnhds] with p hp
    refine ae_of_all _ fun a => ?_
    obtain ⟨hpos, hle⟩ := gen_dens_bounds hf hp.1 a
    rw [norm_mul, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul hle (hFb _ hp.1 _ _) (norm_nonneg _) (by have := hf.C_pos; positivity)
  · exact ((tp_phase_exp_integrable hf.c_pos).const_mul C).mul_const B
  · refine ae_of_all _ fun a => ?_
    have h1 : ContinuousAt (fun p : ℝ × P => f p.1 a) q :=
      (ContinuousOn.comp (gen_dens_continuous_time hf a) (continuousOn_fst (s := paddedWindow T pad ×ˢ (univ : Set P)))
        (fun p hp => hp.1)).continuousAt hnhds
    exact h1.mul ((hFc a).continuousAt hnhds)

theorem gen_projS_jointCont (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) :
    ContinuousOn (fun p : ℝ × Phase => projS s f K p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  have h := gen_dens_integral_continuousOn (P := Phase) hf (fun t z a => pairS s K t z a) (B := 2 * Cs * M)
    (fun t ht z => ((gen_pairS_measurable hs ht K hKc.measurable).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun t ht z a => gen_pairS_norm_le hs hKb ht z a)
    (fun a => by
      exact ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => pairS s K q.1 q.2.1 q.2.2)
        (f := fun p : ℝ × Phase => (p.1, p.2, a)) (gen_pairS_jointCont hs hKc) (by fun_prop)
        (fun p hp => ⟨hp.1, mem_univ _, mem_univ _⟩))
  exact h.congr fun p hp => gen_projS_eq_lebesgue hf hp.1 K p.2

theorem gen_projMeanS_continuousOn (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) :
    ContinuousOn (fun t : ℝ => projMeanS s f K t) (paddedWindow T pad) := by
  have h := gen_dens_integral_continuousOn (P := Unit) hf (fun t _ a => projS s f K t a) (B := 2 * Cs * M)
    (fun t ht _ => (gen_projS_measurable hf hs ht K hKc.measurable).aestronglyMeasurable)
    (fun t ht _ a => gen_projS_norm_le hf hs ht K M hKb a)
    (fun a => by
      exact ContinuousOn.comp (g := fun p : ℝ × Phase => projS s f K p.1 p.2)
        (f := fun p : ℝ × Unit => (p.1, a)) (gen_projS_jointCont hf hs hKc hKb) (by fun_prop)
        (fun p hp => ⟨hp.1, mem_univ _⟩))
  have h' := h.comp (f := fun t : ℝ => (t, ())) (by fun_prop : ContinuousOn (fun t : ℝ => (t, ())) (paddedWindow T pad))
    (fun t ht => ⟨ht, mem_univ _⟩)
  exact h'.congr fun t ht => gen_markLaw_integral_eq hf ht _

/-- Joint continuity of the centred kernel in `(t, z, z')` on the window. -/
theorem gen_centred_jointCont (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) :
    ContinuousOn (fun q : ℝ × Phase × Phase => centredS s f K q.1 q.2.1 q.2.2)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) := by
  have hA := gen_projS_jointCont hf hs hKc hKb
  have hA1 : ContinuousOn (fun q : ℝ × Phase × Phase => projS s f K q.1 q.2.1)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    ContinuousOn.comp (g := fun r : ℝ × Phase => projS s f K r.1 r.2)
      (f := fun q : ℝ × Phase × Phase => (q.1, q.2.1)) hA (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hA2 : ContinuousOn (fun q : ℝ × Phase × Phase => projS s f K q.1 q.2.2)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    ContinuousOn.comp (g := fun r : ℝ × Phase => projS s f K r.1 r.2)
      (f := fun q : ℝ × Phase × Phase => (q.1, q.2.2)) hA (by fun_prop) (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hM : ContinuousOn (fun q : ℝ × Phase × Phase => projMeanS s f K q.1)
      (paddedWindow T pad ×ˢ (univ ×ˢ univ)) :=
    ContinuousOn.comp (g := fun t : ℝ => projMeanS s f K t) (f := fun q : ℝ × Phase × Phase => q.1)
      (gen_projMeanS_continuousOn hf hs hKc hKb) (by fun_prop) (fun q hq => hq.1)
  refine ((((gen_pairS_jointCont hs hKc).sub hA1).sub hA2).add hM).congr fun q _ => ?_
  exact gen_centred_eq_pieces s f K hKodd q.1 q.2.1 q.2.2

theorem gen_centred_continuous_second (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) : Continuous (fun y : Phase => centredS s f K t z y) := by
  have h := ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredS s f K q.1 q.2.1 q.2.2)
    (f := fun y : Phase => (t, z, y)) (s := (univ : Set Phase)) (gen_centred_jointCont hf hs hKc hKodd hKb)
    (by fun_prop) (fun y _ => ⟨ht, mem_univ _, mem_univ _⟩)
  exact continuousOn_univ.mp h

/-- Continuity in time of the centred kernel along the transported points. -/
theorem gen_G_continuousOn (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (_hM0 : 0 ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (z z' : Phase) :
    ContinuousOn (fun u => centredS s f K u (φ u t z) (φ u t z')) (paddedWindow T pad) := by
  have hphi : ∀ w : Phase, ContinuousOn (fun u => φ u t w) (paddedWindow T pad) := fun w =>
    ContinuousOn.comp (g := fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (f := fun u : ℝ => (u, t, w)) hflow.joint_continuous (Continuous.continuousOn (by fun_prop))
      (fun u hu => ⟨hu, ht, mem_univ _⟩)
  exact ContinuousOn.comp (g := fun q : ℝ × Phase × Phase => centredS s f K q.1 q.2.1 q.2.2)
    (f := fun u : ℝ => (u, φ u t z, φ u t z')) (gen_centred_jointCont hf hs hKc hKodd hKb)
    (ContinuousOn.prodMk continuousOn_id (ContinuousOn.prodMk (hphi z) (hphi z')))
    (fun u hu => ⟨hu, mem_univ _, mem_univ _⟩)

/-! ## Primitives -/

/-- Measurability of the weighted time integral of the centred kernel, jointly in `(z, z')`. -/
theorem gen_prim_measurable (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (_hM0 : 0 ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    {w : ℝ → ℝ} (hw : Continuous w) :
    Measurable (fun p : Phase × Phase => ∫ u in Icc (0:ℝ) τ,
      w u * centredS s f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2)) := by
  have hcl : ∀ u, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hphi1 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp τ q.2) t q.1.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp τ q.2, t, q.1.1)) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk (continuous_fst.comp continuous_fst))).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, mem_univ _⟩)
  have hphi2 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp τ q.2) t q.1.2) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp τ q.2, t, q.1.2)) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_fst))).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, mem_univ _⟩)
  have hJ : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      centredS s f K (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1.1)
        (φ (t + tpClamp τ q.2) t q.1.2)) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredS s f K r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ =>
        (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t q.1.1, φ (t + tpClamp τ q.2) t q.1.2))
      (gen_centred_jointCont hf hs hKc hKodd hKb)
      (ContinuousOn.prodMk
        (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd))).continuousOn)
        (ContinuousOn.prodMk hphi1 hphi2))
      (fun q _ => ⟨hcl q.2, mem_univ _, mem_univ _⟩)
  have hFc : Continuous (fun q : (Phase × Phase) × ℝ => w (tpClamp τ q.2) *
      centredS s f K (t + tpClamp τ q.2) (φ (t + tpClamp τ q.2) t q.1.1)
        (φ (t + tpClamp τ q.2) t q.1.2)) := by
    have h := ((hw.comp ((tpClamp_continuous τ).comp continuous_snd)).continuousOn).mul hJ
    exact continuousOn_univ.mp h
  have hint : StronglyMeasurable (fun p : Phase × Phase => ∫ u, (w (tpClamp τ u) *
      centredS s f K (t + tpClamp τ u) (φ (t + tpClamp τ u) t p.1)
        (φ (t + tpClamp τ u) t p.2)) ∂(volume.restrict (Icc (0:ℝ) τ))) :=
    StronglyMeasurable.integral_prod_right (ν := volume.restrict (Icc (0:ℝ) τ))
      (f := fun (p : Phase × Phase) (u : ℝ) => w (tpClamp τ u) *
        centredS s f K (t + tpClamp τ u) (φ (t + tpClamp τ u) t p.1)
          (φ (t + tpClamp τ u) t p.2))
      hFc.stronglyMeasurable
  have hEq : (fun p : Phase × Phase => ∫ u in Icc (0:ℝ) τ,
      w u * centredS s f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2)) =
      fun p : Phase × Phase => ∫ u, (w (tpClamp τ u) *
        centredS s f K (t + tpClamp τ u) (φ (t + tpClamp τ u) t p.1)
          (φ (t + tpClamp τ u) t p.2)) ∂(volume.restrict (Icc (0:ℝ) τ)) := by
    funext p
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [tpClamp_of_mem hu]
  rw [hEq]
  exact hint.measurable

/-- The derivative at `t` of the primitive average, with the flow composed to the anchor. -/
theorem gen_prim_deriv (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z z' : Phase) :
    HasDerivAt (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) *
        centredS s f K (u + v) (φ (u + v) u (φ u t z)) (φ (u + v) u (φ u t z')))
      (-centredS s f K t z z' + ∫ v in Icc (0:ℝ) τ,
        τ⁻¹ * centredS s f K (t + v) (φ (t + v) t z) (φ (t + v) t z')) t := by
  have ht' : t ∈ Ioo (-pad) (T + pad) := ht
  have hta : -pad < t := ht'.1
  have htτW : t + τ ∈ paddedWindow T pad := hcov ⟨by linarith, le_rfl⟩
  have htτ : t + τ < T + pad := htτW.2
  have hG : ContinuousOn (fun u => centredS s f K u (φ u t z) (φ u t z')) (Ioo (-pad) (T + pad)) :=
    gen_G_continuousOn hf hs hKc hKodd hKb hM0 hflow ht z z'
  have hd := tp_deriv_avg (a := -pad) (b := T + pad) hG hτ hta htτ
  have hV : Ioo (-pad) (T + pad - τ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hta, by linarith⟩
  have hev : (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) *
        centredS s f K (u + v) (φ (u + v) u (φ u t z)) (φ (u + v) u (φ u t z'))) =ᶠ[𝓝 t]
      (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) *
        (fun r => centredS s f K r (φ r t z) (φ r t z')) (u + v)) := by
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

/-- Replaces `tp_centred_transport_zero`. -/
theorem gen_centred_transport_zero (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {B : ℝ} (_hB0 : 0 ≤ B) (hBb : ∀ x, ‖K x‖ ≤ B)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t r : ℝ}
    (ht : t ∈ paddedWindow T pad) (hr : r ∈ paddedWindow T pad)
    (hmap : (markLaw f t).map (φ r t) = markLaw f r) (x : Phase) :
    ∫ z', centredS s f K r x (φ r t z') ∂(markLaw f t) = 0 := by
  have hφc := tp_phi_continuous hflow hr ht
  have hg := gen_centred_continuous_second hf hs hKc hKodd hBb hr x
  have e := integral_map (μ := markLaw f t) hφc.aemeasurable hg.aestronglyMeasurable
    (f := fun y : Phase => centredS s f K r x y)
  have hint : ∫ z', centredS s f K r x (φ r t z') ∂(markLaw f t) =
      ∫ y, centredS s f K r x y ∂(markLaw f r) := by
    rw [← hmap]
    exact e.symm
  rw [hint]
  exact gen_centred_zero_mean hf hs hr K hKc.measurable hKodd B hBb x

/-! ## Joint continuity with the time clamped into `[0, T]` -/

theorem gen_clamp_mem_window (hf : DensData T pad C c f) (t : ℝ) : tpClamp T t ∈ paddedWindow T pad := by
  have h := tpClamp_mem hf.T_pos.le t
  exact ⟨by linarith [h.1, hf.pad_pos], by linarith [h.2, hf.pad_pos]⟩

/-- Replaces `outer_score_joint`. -/
theorem gen_scoreSum_joint (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (_hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M) (N : ℕ) :
    Continuous (fun q : ℝ × Config N => scoreSumS s f K (tpClamp T q.1) q.2) := by
  have hc := gen_centred_jointCont hf hs hKc hKodd hKb
  have h (i j : Fin N) : Continuous (fun q : ℝ × Config N =>
      centredS s f K (tpClamp T q.1) (q.2 i) (q.2 j)) := by
    rw [← continuousOn_univ]
    let g : ℝ × Config N → ℝ × Phase × Phase := fun q => (tpClamp T q.1, q.2 i, q.2 j)
    have hg : Continuous g := ((tpClamp_continuous T).comp continuous_fst).prodMk
      (((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply j).comp continuous_snd))
    exact hc.comp (f := g) hg.continuousOn (fun q _ => ⟨gen_clamp_mem_window hf q.1, mem_univ _, mem_univ _⟩)
  unfold scoreSumS pairSum
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => h i j)

/-- Replaces `outer_score_sum_cap`. -/
theorem gen_scoreSum_cap (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {K : Pos → Pos}
    (_hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) :
    |scoreSumS s f K t Z| ≤ (N : ℝ) ^ 2 * (8 * Cs * M) := by
  have hCs := hs.C_nonneg ht
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hq1 : charge N ≤ 1 := by
    unfold charge
    apply inv_le_one_of_one_le₀
    exact_mod_cast hN
  rw [← Real.norm_eq_abs]
  unfold scoreSumS pairSum
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hq]
  calc _ ≤ ∑ i : Fin N, ‖∑ j ∈ Finset.univ.filter (fun j => i < j), centredS s f K t (Z i) (Z j)‖ :=
        (mul_le_of_le_one_left (norm_nonneg _) hq1).trans (norm_sum_le _ _)
    _ ≤ ∑ _i : Fin N, (N : ℝ) * (8 * Cs * M) := by
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin N => i < j), 8 * Cs * M :=
            Finset.sum_le_sum fun j _ => gen_centred_norm_le hf hs ht K hKodd M hKb _ _
        _ ≤ (N : ℝ) * (8 * Cs * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show (Finset.univ.filter (fun j : Fin N => i < j)).card ≤ N from
            (Finset.card_filter_le _ _).trans_eq (by simp))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Replaces `outer_weighted_prim_joint`. -/
theorem gen_weighted_prim_joint (hf : DensData T pad C c f) (hs : VelData T pad Cs s)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (_hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M)
    {τ : ℝ} (hτ : 0 < τ) (hcov : ∀ t ∈ Icc 0 T, Icc t (t + τ) ⊆ paddedWindow T pad)
    (w : ℝ → ℝ) (hw : Continuous w) {W : ℝ} (hW : 0 ≤ W) (hWb : ∀ u ∈ Icc 0 τ, ‖w u‖ ≤ W) :
    Continuous (fun q : ℝ × Phase × Phase => ∫ u in Icc 0 τ, w u *
      centredS s f K (tpClamp T q.1 + u) (φ (tpClamp T q.1 + u) (tpClamp T q.1) q.2.1)
        (φ (tpClamp T q.1 + u) (tpClamp T q.1) q.2.2)) := by
  let k := tpClamp T
  let l := tpClamp τ
  have hk := tpClamp_continuous T
  have hl := tpClamp_continuous τ
  have hkw (t : ℝ) : k t ∈ paddedWindow T pad := gen_clamp_mem_window hf t
  have hsw (t u : ℝ) : k t + l u ∈ paddedWindow T pad := by
    apply hcov (k t) (tpClamp_mem hf.T_pos.le t)
    have hu := tpClamp_mem hτ.le u
    constructor <;> linarith [hu.1, hu.2]
  let X := ℝ × Phase × Phase
  let σ : X × ℝ → ℝ := fun q => k q.1.1 + l q.2
  have hσ : Continuous σ := (hk.comp (continuous_fst.comp continuous_fst)).add (hl.comp continuous_snd)
  let a : X × ℝ → Phase := fun q => φ (σ q) (k q.1.1) q.1.2.1
  let b : X × ℝ → Phase := fun q => φ (σ q) (k q.1.1) q.1.2.2
  have ha : Continuous a := hφ.1.joint_continuous.comp_continuous
    (hσ.prodMk ((hk.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst))))
    (fun q => ⟨hsw _ _, hkw _, mem_univ _⟩)
  have hb : Continuous b := hφ.1.joint_continuous.comp_continuous
    (hσ.prodMk ((hk.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst))))
    (fun q => ⟨hsw _ _, hkw _, mem_univ _⟩)
  let F : X → ℝ → ℝ := fun q u => w (l u) * centredS s f K (σ (q, u)) (a (q, u)) (b (q, u))
  have hF : Continuous (Function.uncurry F) := by
    have hC := (gen_centred_jointCont hf hs hKc hKodd hKb).comp_continuous
      (hσ.prodMk (ha.prodMk hb)) (fun q => ⟨hsw _ _, mem_univ _, mem_univ _⟩)
    exact (hw.comp (hl.comp continuous_snd)).mul hC
  have hbound (q : X) (u : ℝ) (hu : u ∈ Icc 0 τ) : ‖F q u‖ ≤ W * (8 * Cs * M) := by
    change ‖w (l u) * _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hWb _ (tpClamp_mem hτ.le u))
      (gen_centred_norm_le hf hs (hsw _ _) K hKodd M hKb _ _) (norm_nonneg _) hW
  have hI : Continuous (fun q : X => ∫ u in Icc 0 τ, F q u) := by
    apply continuous_of_dominated (bound := fun _ => W * (8 * Cs * M))
    · intro q
      exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro q
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hbound q u hu
    · exact integrable_const _
    · exact Eventually.of_forall fun u => hF.comp (continuous_id.prodMk continuous_const)
  refine hI.congr fun q => ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have he : tpClamp τ u = u := tpClamp_of_mem hu
  simp only [F, σ, a, b, k, l, he]

/-- Replaces `outer_primitive_joint`. -/
theorem gen_primitive_joint (hf : DensData T pad C c f) (hs : VelData T pad Cs s)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M)
    {τ : ℝ} (hτ : 0 < τ) (hcov : ∀ t ∈ Icc 0 T, Icc t (t + τ) ⊆ paddedWindow T pad) (N : ℕ) :
    Continuous (fun q : ℝ × Phase × Phase => primitivePS s f φ K N τ (tpClamp T q.1) q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × Phase × Phase => primitiveBS s f φ K N τ (tpClamp T q.1) q.2.1 q.2.2) := by
  have h1 := gen_weighted_prim_joint hf hs hφ hKc hKodd hM hKb hτ hcov
    (fun u => 1 - u / τ) (continuous_const.sub (continuous_id.div_const _))
    (show 0 ≤ (1:ℝ) by norm_num) (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hτ).mpr (by simpa using hu.2)))]
      linarith [div_nonneg hu.1 hτ.le])
  have h2 := gen_weighted_prim_joint hf hs hφ hKc hKodd hM hKb hτ hcov
    (fun _ => τ⁻¹) continuous_const (inv_nonneg.mpr hτ.le) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hτ.le)])
  exact ⟨continuous_const.mul h1, continuous_const.mul h2⟩

end ChaosF
