module
public import RieszChaos.ProofsB.SoftUniform.T1aSupport
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.IndependentFlowSupport
public import CoulombCutoff.Infra.Flow.TimeDependent
public import CoulombCutoff.Infra.VP.LocalFlow
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux
public import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
/-!
# Regularised kernel Vlasov frames (SoftUniform T1a)
`sun_KernelSoftVlasovFrameOn` with identity, composition, joint `C¹`,
kernel characteristic ODE and measure preservation; existence for `fd N`.
-/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
/-! ## The regularised kernel frame interface -/
/-- Regularised Vlasov characteristic frame on `[0,T0]` for a force kernel `K` and a profile `g`.  This is the kernel-generic analogue of `IsSoftVlasovFrameOn`: the ODE uses `kernelVlasovField K g` and the pushed measures are `vlasovMeasure g`. -/
structure sun_KernelSoftVlasovFrameOn (K : Pos → Pos) (T0 : ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  identity : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, Φ s s z = z
  composition : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
    ∀ r ∈ softTimeInterval T0, ∀ z : Phase, Φ t s (Φ s r z) = Φ t r z
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
    ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))
  contDiffOn_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
    ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))
  deriv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
    HasDerivWithinAt (fun r : ℝ => Φ r s z)
      (kernelVlasovField K g t (Φ t s z)) (softTimeInterval T0) t
  pushes_measure : ∀ t ∈ softTimeInterval T0,
    MeasurePreserving (Φ t 0) (vlasovMeasure g 0) (vlasovMeasure g t)
  pushes_measure_backward : ∀ t ∈ softTimeInterval T0,
    MeasurePreserving (Φ 0 t) (vlasovMeasure g t) (vlasovMeasure g 0)
/-- A transport flow with forward/backward joint `C¹` regularity is a regularised kernel frame.  This packages `exists_regularisedTransportFlow` with the timedep-flow regularity supplied by `CoulombCutoff`. -/
theorem sun_kernelFrameOn_of_transportFlow {K : Pos → Pos} {T0 : ℝ}
    {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hflow : IsSoftTransportFlow T0 K g Φ)
    (hforward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)))
    (hbackward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))) :
    sun_KernelSoftVlasovFrameOn K T0 g Φ where
  identity := hflow.self
  composition := hflow.comp
  contDiffOn := hforward
  contDiffOn_backward := hbackward
  deriv := hflow.deriv
  pushes_measure := fun t ht =>
    hflow.measurePreserving 0 ⟨le_rfl, le_trans ht.1 ht.2⟩ t ht
  pushes_measure_backward := fun t ht =>
    hflow.measurePreserving t ht 0 ⟨le_rfl, le_trans ht.1 ht.2⟩
namespace sun_KernelSoftVlasovFrameOn
variable {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
lemma sun_inverse_left (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (z : Phase) : Φ s t (Φ t s z) = z := by
  rw [h.composition s hs t ht s hs z, h.identity s hs z]
lemma sun_inverse_right (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (z : Phase) : Φ t s (Φ s t z) = z := by
  rw [h.composition t ht s hs t ht z, h.identity t ht z]
lemma sun_continuousOn_time (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (z : Phase) :
    ContinuousOn (fun r : ℝ => Φ r s z) (softTimeInterval T0) :=
  fun r hr => (h.deriv r hr s hs z).continuousWithinAt
lemma sun_measurePreserving (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    MeasurePreserving (Φ t s) (vlasovMeasure g s) (vlasovMeasure g t) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, le_trans hs.1 hs.2⟩
  have hcomp_fun : (Φ t 0) ∘ (Φ 0 s) = Φ t s := by
    funext z
    exact h.composition t ht 0 h0 s hs z
  have hmp := MeasurePreserving.comp (h.pushes_measure t ht) (h.pushes_measure_backward s hs)
  simpa [hcomp_fun] using hmp
lemma sun_integral_comp (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    {F : Phase → ℝ} (hF : AEStronglyMeasurable F (vlasovMeasure g t)) :
    ∫ z, F (Φ t s z) ∂(vlasovMeasure g s) = ∫ z, F z ∂(vlasovMeasure g t) := by
  have hmp := h.sun_measurePreserving hs ht
  rw [← hmp.map_eq]
  exact (integral_map hmp.aemeasurable (by rwa [hmp.map_eq])).symm
lemma sun_lintegral_comp (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (Φ t s z) ∂(vlasovMeasure g s) = ∫⁻ z, F z ∂(vlasovMeasure g t) := by
  have hmp := h.sun_measurePreserving hs ht
  rw [← hmp.map_eq]
  exact (lintegral_map hF hmp.measurable).symm
lemma sun_isProbabilityMeasure (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (hprob : IsProbabilityMeasure (vlasovMeasure g 0))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsProbabilityMeasure (vlasovMeasure g t) := by
  rw [← (h.pushes_measure t ht).map_eq]
  infer_instance
lemma sun_integral_density_eq (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (hint_s : Integrable (g s) (volume : Measure Phase))
    (hint_t : Integrable (g t) (volume : Measure Phase))
    (hnn_s : ∀ z : Phase, 0 ≤ g s z) (hnn_t : ∀ z : Phase, 0 ≤ g t z) :
    ∫ z : Phase, g t z = ∫ z : Phase, g s z := by
  have hmp := h.sun_measurePreserving hs ht
  have huniv : vlasovMeasure g t Set.univ = vlasovMeasure g s Set.univ := by
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ,
      Set.preimage_univ]
  have hlin : ENNReal.ofReal (∫ z : Phase, g t z) =
      ENNReal.ofReal (∫ z : Phase, g s z) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t
        (Filter.Eventually.of_forall hnn_t),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s
        (Filter.Eventually.of_forall hnn_s)]
    simp only [vlasovMeasure, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at huniv
    exact huniv
  have htn : 0 ≤ ∫ z : Phase, g t z := integral_nonneg hnn_t
  have hsn : 0 ≤ ∫ z : Phase, g s z := integral_nonneg hnn_s
  have hreal := congrArg ENNReal.toReal hlin
  simpa [ENNReal.toReal_ofReal htn, ENNReal.toReal_ofReal hsn] using hreal
lemma sun_transport_of_equation (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (hfcont : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)))
    (heq : ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      fderivWithin ℝ (fun p : ℝ × Phase => g p.1 p.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)) (t, z)
        (1, (velocity z, kernelRieszField K g t (position z))) = 0)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (z : Phase) : g t (Φ t s z) = g s z :=
  transport_of_kernel_frame_data hfcont heq h.identity h.deriv hs ht z
lemma sun_transport (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (hclass : IsClassicalVlasovWithKernelOnInterval K T0 g)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (z : Phase) : g t (Φ t s z) = g s z :=
  sun_transport_of_equation h hclass.contDiffOn hclass.equation hs ht z
theorem sun_mono {K : Pos → Pos} {T0 T1 : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (hT : T1 ≤ T0) :
    sun_KernelSoftVlasovFrameOn K T1 g Φ where
  identity := fun s hs z => h.identity s ⟨hs.1, hs.2.trans hT⟩ z
  composition := fun t ht s hs r hr z =>
    h.composition t ⟨ht.1, ht.2.trans hT⟩ s ⟨hs.1, hs.2.trans hT⟩ r
      ⟨hr.1, hr.2.trans hT⟩ z
  contDiffOn := by
    refine h.contDiffOn.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩
  contDiffOn_backward := by
    refine h.contDiffOn_backward.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩
  deriv := by
    intro t ht s hs z
    have hsub : softTimeInterval T1 ⊆ softTimeInterval T0 := by
      intro r hr
      exact ⟨hr.1, hr.2.trans hT⟩
    exact (h.deriv t ⟨ht.1, ht.2.trans hT⟩ s ⟨hs.1, hs.2.trans hT⟩ z).mono hsub
  pushes_measure := fun t ht => h.pushes_measure t ⟨ht.1, ht.2.trans hT⟩
  pushes_measure_backward := fun t ht =>
    h.pushes_measure_backward t ⟨ht.1, ht.2.trans hT⟩
end sun_KernelSoftVlasovFrameOn
/-! ## Comparing an interval flow with a global time-dependent flow -/
lemma sun_hasDerivWithinAt_Ici_of_soft {T0 x : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} (hx0 : 0 ≤ x) (hxT : x < T0)
    (h : HasDerivWithinAt f f' (softTimeInterval T0) x) :
    HasDerivWithinAt f f' (Ici x) x := by
  have hsub : Icc x T0 ⊆ softTimeInterval T0 :=
    fun y hy => ⟨le_trans hx0 hy.1, hy.2⟩
  have h1 : HasDerivWithinAt f f' (Icc x T0) x := h.mono hsub
  have hmem : Icc x T0 ∈ 𝓝[Ici x] x := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iic T0, Iic_mem_nhds hxT, ?_⟩
    intro y hy
    exact ⟨hy.2, hy.1⟩
  exact h1.mono_of_mem_nhdsWithin hmem
lemma sun_hasDerivWithinAt_Iic_of_soft {T0 x : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} (hx0 : 0 < x) (hxT : x ≤ T0)
    (h : HasDerivWithinAt f f' (softTimeInterval T0) x) :
    HasDerivWithinAt f f' (Iic x) x := by
  have hsub : Icc 0 x ⊆ softTimeInterval T0 :=
    fun y hy => ⟨hy.1, le_trans hy.2 hxT⟩
  have h1 : HasDerivWithinAt f f' (Icc 0 x) x := h.mono hsub
  have hmem : Icc 0 x ∈ 𝓝[Iic x] x := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioi 0, Ioi_mem_nhds hx0, ?_⟩
    intro y hy
    exact ⟨le_of_lt hy.1, hy.2⟩
  exact h1.mono_of_mem_nhdsWithin hmem
lemma sun_forward_eq_flow {T0 : ℝ} (hT0 : 0 < T0)
    {K : NNReal} {F : ℝ → Phase → Phase} (hF : ∀ t, LipschitzWith K (F t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψself : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, ψ s s z = z)
    (hψderiv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
      ∀ z : Phase, HasDerivWithinAt (fun r => ψ r s z)
        (F t (ψ t s z)) (softTimeInterval T0) t)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase) :
    ψ t 0 z = φ t 0 z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hψcont : ContinuousOn (fun r => ψ r 0 z) (softTimeInterval T0) :=
    fun r hr => (hψderiv r hr 0 h0 z).continuousWithinAt
  have hφcont : ContinuousOn (fun r => φ r 0 z) (softTimeInterval T0) :=
    fun r _ => (hφ.deriv 0 z r).continuousAt.continuousWithinAt
  have hψder : ∀ r ∈ Ico (0 : ℝ) T0,
      HasDerivWithinAt (fun r' => ψ r' 0 z) (F r (ψ r 0 z)) (Ici r) r := by
    intro r hr
    exact sun_hasDerivWithinAt_Ici_of_soft hr.1 hr.2
      (hψderiv r ⟨hr.1, hr.2.le⟩ 0 h0 z)
  have hφder : ∀ r ∈ Ico (0 : ℝ) T0,
      HasDerivWithinAt (fun r' => φ r' 0 z) (F r (φ r 0 z)) (Ici r) r := by
    intro r _
    exact (hφ.deriv 0 z r).hasDerivWithinAt
  have ha : dist (ψ 0 0 z) (φ 0 0 z) ≤ 0 := by
    rw [hψself 0 h0 z, hφ.self 0 z, dist_self]
  have hdist := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun r => F r) (K := K) (a := 0) (b := T0)
    (f := fun r => ψ r 0 z) (g := fun r => φ r 0 z) (δ := 0)
    (fun r _ => (hF r).lipschitzOnWith) hψcont hψder (fun _ _ => mem_univ _)
    hφcont hφder (fun _ _ => mem_univ _) ha
  have hgt := hdist t ⟨ht.1, ht.2⟩
  have hzero : dist (ψ t 0 z) (φ t 0 z) ≤ 0 := by simpa using hgt
  exact dist_eq_zero.mp (le_antisymm hzero dist_nonneg)
lemma sun_backward_eq_flow {T0 : ℝ} (_hT0 : 0 < T0)
    {K : NNReal} {F : ℝ → Phase → Phase} (hF : ∀ t, LipschitzWith K (F t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψself : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, ψ s s z = z)
    (hψderiv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
      ∀ z : Phase, HasDerivWithinAt (fun r => ψ r s z)
        (F t (ψ t s z)) (softTimeInterval T0) t)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase) :
    ψ 0 t z = φ 0 t z := by
  let G : ℝ → Phase → Phase := fun r x => -(F (t - r) x)
  have hG : ∀ r : ℝ, LipschitzWith K (G r) := fun r => (hF (t - r)).neg
  have hψcontσ : ContinuousOn (fun σ : ℝ => ψ σ t z) (softTimeInterval T0) :=
    fun u hu => (hψderiv u hu t ht z).continuousWithinAt
  have hφcontσ : ContinuousOn (fun σ : ℝ => φ σ t z) (softTimeInterval T0) :=
    (continuous_iff_continuousAt.2 fun σ => (hφ.deriv t z σ).continuousAt).continuousOn
  have hmap_sub : MapsTo (fun r : ℝ => t - r) (Icc 0 t) (softTimeInterval T0) := by
    intro r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩
  have hψcont : ContinuousOn (fun r : ℝ => ψ (t - r) t z) (Icc 0 t) :=
    hψcontσ.comp ((continuous_const.sub continuous_id).continuousOn) hmap_sub
  have hφcont : ContinuousOn (fun r : ℝ => φ (t - r) t z) (Icc 0 t) :=
    hφcontσ.comp ((continuous_const.sub continuous_id).continuousOn) hmap_sub
  have hder_common : ∀ r ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun r' : ℝ => t - r') (-1 : ℝ) (Ici r) r := by
    intro r _
    have h := (hasDerivAt_id r).const_sub t
    simpa using h.hasDerivWithinAt
  have hmaps_sub : ∀ r : ℝ, MapsTo (fun r' : ℝ => t - r') (Ici r) (Iic (t - r)) := by
    intro r r' hr'
    simp only [Set.mem_Ici] at hr'
    simp only [Set.mem_Iic]
    linarith
  have hψder : ∀ r ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun r' : ℝ => ψ (t - r') t z) (G r (ψ (t - r) t z))
        (Ici r) r := by
    intro r hr
    have hτpos : 0 < t - r := by linarith [hr.1, hr.2]
    have hτle : t - r ≤ T0 := by linarith [hr.1, ht.2]
    have hτmem : t - r ∈ softTimeInterval T0 := ⟨hτpos.le, hτle⟩
    have hleft := sun_hasDerivWithinAt_Iic_of_soft (T0 := T0) hτpos hτle
      (hψderiv (t - r) hτmem t ht z)
    have hcomp := hleft.scomp r (hder_common r hr) (hmaps_sub r)
    simpa [Function.comp_def, neg_one_smul, G] using hcomp
  have hφder : ∀ r ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun r' : ℝ => φ (t - r') t z) (G r (φ (t - r) t z))
        (Ici r) r := by
    intro r hr
    have hbase : HasDerivWithinAt (fun σ : ℝ => φ σ t z)
        (F (t - r) (φ (t - r) t z)) (Iic (t - r)) (t - r) :=
      (hφ.deriv t z (t - r)).hasDerivWithinAt
    have hcomp := hbase.scomp r (hder_common r hr) (hmaps_sub r)
    simpa [Function.comp_def, neg_one_smul, G] using hcomp
  have ha : dist (ψ (t - 0) t z) (φ (t - 0) t z) ≤ 0 := by
    simp [hψself t ht z, hφ.self t z]
  have hdist := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun r => G r) (K := K) (a := 0) (b := t)
    (f := fun r => ψ (t - r) t z) (g := fun r => φ (t - r) t z) (δ := 0)
    (fun r _ => (hG r).lipschitzOnWith) hψcont hψder (fun _ _ => mem_univ _)
    hφcont hφder (fun _ _ => mem_univ _) ha
  have hgt := hdist t ⟨ht.1, le_rfl⟩
  have hzero : dist (ψ (t - t) t z) (φ (t - t) t z) ≤ 0 := by simpa using hgt
  have hzero' : dist (ψ 0 t z) (φ 0 t z) ≤ 0 := by
    simpa [sub_self] using hzero
  exact dist_eq_zero.mp (le_antisymm hzero' dist_nonneg)
end RieszChaos.ProofsB.SoftUniform
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
/-! ## Existence of regularised frames -/
/-- **Existence of the regularised kernel frame (T1a).**  For every `N` there is a frame on `[0,T0]` for the regularised kernel `regularisedKernel 2 χ (softCutoffScale σ N)` and the profile `fd N`, with both forward and backward joint `C¹` regularity. The proof combines the transport flow of `exists_regularisedTransportFlow` with the `C¹` time-dependent flow of the clamped regularised field (`CoulombCutoff.exists_flow_of_lipschitz_timedep`, `contDiff_timedepFlow_final` and `hasFDerivAt_timedepFlow_initial`); the derivative regularity needed for the flow is `sun_regularised_field_facts`. -/
theorem sun_exists_regularisedFrame {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N))
        T0 (fd N) Φ := by
  let d : ℝ := softCutoffScale σ N
  let K : Pos → Pos := regularisedKernel 2 χ d
  let g : ℝ → Phase → ℝ := fd N
  have hd : 0 ≤ d := softCutoffScale_nonneg σ N
  have hregN : SoftRegularity T0 g := sun_softRegularity_fd h N
  have hf : SoftRegularisedFamily σ T0 χ fd := h.regularised.toSoftRegularisedFamily
  -- Transport flow with all transport/measure-preservation fields.
  obtain ⟨ψ, hψ⟩ := exists_regularisedTransportFlow h.cutoff hf h.hT0 N
  -- Derivative facts of the clamped regularised field.
  obtain ⟨D, hD0, hHasFD, hContDeriv, hBoundDeriv⟩ := sun_regularised_field_facts h N
  let E : ℝ → Pos → Pos := fun s x =>
    regularisedRieszField 2 χ d (g) (softTimeClamp T0 s) x
  have hEcont : Continuous (Function.uncurry E) := by
    have hcontD : ContinuousOn
        (fun q : ℝ × Pos => regularisedRieszField 2 χ d g q.1 q.2)
        ((softTimeInterval T0) ×ˢ (Set.univ : Set Pos)) :=
      continuousOn_regularisedRieszField h.cutoff hregN hd
    have hmap : Continuous (fun p : ℝ × Pos =>
        (softTimeClamp T0 p.1, p.2)) :=
      ((continuous_softTimeClamp T0).comp continuous_fst).prodMk continuous_snd
    have hcomp : ContinuousOn
        ((fun q : ℝ × Pos => regularisedRieszField 2 χ d g q.1 q.2) ∘
          (fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2)))
        (Set.univ : Set (ℝ × Pos)) :=
      hcontD.comp (f := fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2))
        (s := Set.univ)
        (g := fun q : ℝ × Pos => regularisedRieszField 2 χ d g q.1 q.2)
        (t := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
        hmap.continuousOn (fun p _ => ⟨softTimeClamp_mem h.hT0 p.1, Set.mem_univ p.2⟩)
    change Continuous (fun p : ℝ × Pos =>
      regularisedRieszField 2 χ d g (softTimeClamp T0 p.1) p.2)
    exact continuousOn_univ.mp hcomp
  have hEdiff_has : ∀ (t : ℝ) (x : Pos),
      HasFDerivAt (E t) (rkFieldDeriv 2 χ d g (softTimeClamp T0 t) x) x := by
    intro t x
    exact hHasFD (softTimeClamp T0 t) (softTimeClamp_mem h.hT0 t) x
  have hEdiff : ∀ t : ℝ, Differentiable ℝ (E t) := fun t x =>
    (hEdiff_has t x).differentiableAt
  have hDEcont : Continuous (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) := by
    have hfun : (fun p : ℝ × Pos => fderiv ℝ (E p.1) p.2) =
        fun p : ℝ × Pos => rkFieldDeriv 2 χ d g (softTimeClamp T0 p.1) p.2 := by
      funext p
      exact (hEdiff_has p.1 p.2).fderiv
    rw [hfun]
    have hmap : Continuous (fun p : ℝ × Pos =>
        (softTimeClamp T0 p.1, p.2)) :=
      ((continuous_softTimeClamp T0).comp continuous_fst).prodMk continuous_snd
    have hcomp : ContinuousOn
        ((fun q : ℝ × Pos => rkFieldDeriv 2 χ d g q.1 q.2) ∘
          (fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2)))
        (Set.univ : Set (ℝ × Pos)) :=
      hContDeriv.comp (f := fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2))
        (s := Set.univ)
        (g := fun q : ℝ × Pos => rkFieldDeriv 2 χ d g q.1 q.2)
        (t := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
        hmap.continuousOn (fun p _ => ⟨softTimeClamp_mem h.hT0 p.1, Set.mem_univ p.2⟩)
    simpa [Function.comp_def] using continuousOn_univ.mp hcomp
  have hFieldBound : ∀ (t : ℝ) (x : Pos),
      ‖fderiv ℝ (E t) x‖ ≤ D / d ^ 3 := by
    intro t x
    rw [(hEdiff_has t x).fderiv]
    exact hBoundDeriv (softTimeClamp T0 t) (softTimeClamp_mem h.hT0 t) x
  -- The clamped Vlasov field and its C¹ time-dependent flow.
  let F : ℝ → Phase → Phase := CoulombCutoff.vlasovField E
  have hFc : Continuous (Function.uncurry F) :=
    continuous_uncurry_vlasovField (G := E) hEcont
  have hFd : ∀ t : ℝ, Differentiable ℝ (F t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := E) (t := t) (z := z)
      (hEdiff_has t z.1)).differentiableAt
  have hDF : Continuous (fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2) :=
    continuous_fderiv_vlasovField (G := E) hEdiff hDEcont
  have hDdnonneg : 0 ≤ D / d ^ 3 := div_nonneg hD0 (pow_nonneg hd 3)
  let Knn : NNReal := ⟨1 + D / d ^ 3, by positivity⟩
  have hKb : ∀ (t : ℝ) (z : Phase), ‖fderiv ℝ (F t) z‖ ≤ (Knn : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := E) (t := t) (hEdiff t) z
    have h2 := hFieldBound t z.1
    have h3 : (Knn : ℝ) = 1 + D / d ^ 3 := rfl
    rw [h3]
    linarith
  have hF : ∀ t : ℝ, LipschitzWith Knn (F t) := fun t =>
    CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
  obtain ⟨φ, hφ⟩ :=
    CoulombCutoff.exists_flow_of_lipschitz_timedep (F := F) hFc hF
  -- Convert the transport flow ODE to the clamped field `F` on `[0,T0]`.
  have hψderivF : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
      ∀ z : Phase, HasDerivWithinAt (fun r : ℝ => ψ r s z)
        (F t (ψ t s z)) (softTimeInterval T0) t := by
    intro t ht s hs z
    have hd := hψ.deriv t ht s hs z
    have hval : kernelVlasovField (regularisedKernel 2 χ (softCutoffScale σ N))
        (fd N) t (ψ t s z) = F t (ψ t s z) := by
      simp [F, CoulombCutoff.vlasovField, kernelVlasovField, E, position,
        velocity, d, g, softTimeClamp_eq_of_mem ht, kernelRieszField,
        regularisedRieszField]
    simpa [hval] using hd
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, h.hT0.le⟩
  have hfwd : ∀ t ∈ softTimeInterval T0, ψ t 0 = φ t 0 :=
    fun t ht => funext (fun z =>
      sun_forward_eq_flow h.hT0 hF hφ hψ.self hψderivF ht z)
  have hbwd : ∀ t ∈ softTimeInterval T0, ψ 0 t = φ 0 t :=
    fun t ht => funext (fun z =>
      sun_backward_eq_flow h.hT0 hF hφ hψ.self hψderivF ht z)
  refine ⟨φ, ?_⟩
  refine
    { identity := fun s _ z => hφ.self s z
      composition := fun t ht s hs r hr z =>
        (CoulombCutoff.timedepFlow_comp hFc hF hφ t s r z).symm
      contDiffOn := (contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0).contDiffOn
      contDiffOn_backward :=
        (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1.contDiffOn
      deriv := ?_
      pushes_measure := ?_
      pushes_measure_backward := ?_ }
  · intro t ht s hs z
    have hd := hφ.deriv s z t
    have hval : kernelVlasovField (regularisedKernel 2 χ (softCutoffScale σ N))
        (fd N) t (φ t s z) = F t (φ t s z) := by
      simp [F, CoulombCutoff.vlasovField, kernelVlasovField, E, position,
        velocity, d, g, softTimeClamp_eq_of_mem ht, kernelRieszField,
        regularisedRieszField]
    have hd' : HasDerivWithinAt (fun r : ℝ => φ r s z)
        (F t (φ t s z)) (softTimeInterval T0) t := hd.hasDerivWithinAt
    simpa [hval] using hd'
  · intro t ht
    have hmp := hψ.measurePreserving 0 h0 t ht
    have hfun : ψ t 0 = φ t 0 := hfwd t ht
    simpa [hfun] using hmp
  · intro t ht
    have hmp := hψ.measurePreserving t ht 0 h0
    have hfun : ψ 0 t = φ 0 t := hbwd t ht
    simpa [hfun] using hmp
end RieszChaos.ProofsB.SoftUniform
