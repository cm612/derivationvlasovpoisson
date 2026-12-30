module

public import RieszChaos.ProofsB.InfoGram.ShortTimeFisherFromRows
public import RieszChaos.ProofsB.InfoGram.ShortPulledJointMeasurable

/-! # Bounded pointwise score rows realize the short-time Fisher Gram -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

set_option maxHeartbeats 800000 in
theorem infoGram_short_time_fisher_realization {T : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hT : 0 < T)
    (D : LinearisedPropagatorData 2 (T-1) f) (H : SoftVlasovFrameFields T f D.Φ)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    {R a M : ℝ} (m : ℕ) (hM : 0 ≤ M)
    (g : ℝ→ParameterSpace (Fintype.card {z // z∈tbCentres R m})→Phase→ℝ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m}))
    (he : ∀ t∈softTimeInterval T,g t η=f t) :
    let μ := vlasovMeasure f 0
    let ell := Fintype.card {z // z∈tbCentres R m}
    let A (i : Fin ell) (t : ℝ) (z : Phase) := fisherScore (g t) a η (D.Φ t 0 z) i
    (∀ i, ContinuousOn (fun p : ℝ×Phase=>A i p.1 p.2) (softTimeInterval T ×ˢ univ)) →
    (∀ i s,s∈softTimeInterval T→∀ z,|A i s z| ≤ M) →
    (∀ i,(infoGram_bumpLp μ m (tbCen R m i) : Phase→ℝ)=ᵐ[μ] A i 0) →
    (∀ s,s∈softTimeInterval T→RepresentsIntegralOperator
      (pulledBackKernel 2 f D.Φ s) (D.Tfam s)) →
    (∀ i t,t∈softTimeInterval T→∀ z,
      A i t z=A i 0 z-∫ s in (0:ℝ)..t,
        ∫ p,pulledBackKernel 2 f D.Φ s z p*A i s p ∂μ) →
    ∀ t∈softTimeInterval T,
      fisherMatrix (g t) a η=fun i j=>inner ℝ
        (D.Ufam t 0 (infoGram_bumpLp μ m (tbCen R m i)))
        (D.Ufam t 0 (infoGram_bumpLp μ m (tbCen R m j))) := by
  classical
  intro μ ell A hCont hBound h₀ hOp hEq
  let c (s : ℝ) : ℝ := Set.projIcc 0 T hT.le s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcI (s : ℝ) : c s∈softTimeInterval T := (Set.projIcc 0 T hT.le s).2
  have hcEq (s : ℝ) (hs : s∈softTimeInterval T) : c s=s := congrArg Subtype.val (projIcc_of_mem hT.le hs)
  let A' (i : Fin ell) (s : ℝ) (z : Phase) := A i (c s) z
  have hA' (i : Fin ell) : Continuous (fun p : ℝ×Phase=>A' i p.1 p.2) :=
    (hCont i).comp_continuous ((hc.comp continuous_fst).prodMk continuous_snd)
      (fun p=>⟨hcI _,mem_univ _⟩)
  have hAeq (i : Fin ell) (s : ℝ) (hs : s∈softTimeInterval T) : A' i s=A i s := by
    unfold A'
    rw [hcEq s hs]
  have hLp (i : Fin ell) (s : ℝ) : MemLp (A' i s) 2 μ := by
    refine MemLp.of_bound (((hA' i).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) M ?_
    exact ae_of_all _ fun z=>by simpa [A',Real.norm_eq_abs] using hBound i (c s) (hcI s) z
  let w (i : Fin ell) (s : ℝ) := (hLp i s).toLp (A' i s)
  have hw (i : Fin ell) (s : ℝ) (hs : s∈softTimeInterval T) :
      (w i s : Phase→ℝ)=ᵐ[μ] A i s := by
    rw [← hAeq i s hs]
    exact (hLp i s).coeFn_toLp
  have hzero : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hT.le⟩
  let J (i : Fin ell) (s : ℝ) (z : Phase) := ∫ p,pulledBackKernel 2 f D.Φ s z p*A i s p ∂μ
  let J' (i : Fin ell) (s : ℝ) (z : Phase) := ∫ p,
    (Ioc (0:ℝ) T).indicator (fun q=>pulledBackKernel 2 f D.Φ q z p) s*A' i s p ∂μ
  have hJ' (i : Fin ell) : StronglyMeasurable (fun p : ℝ×Phase=>J' i p.1 p.2) := by
    have hK : Measurable (fun p : (ℝ×Phase)×Phase =>
        (Ioc (0:ℝ) T).indicator (fun q=>pulledBackKernel 2 f D.Φ q p.1.2 p.2) p.1.1) :=
      (infoGram_short_pulled_joint_measurable hf H hT le_rfl).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hA : Measurable (fun p : (ℝ×Phase)×Phase=>A' i p.1.1 p.2) :=
      (hA' i).measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (hK.mul hA).stronglyMeasurable.integral_prod_right'
  have hJ (i : Fin ell) : AEStronglyMeasurable (fun p : ℝ×Phase=>J i p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod μ) := by
    refine (hJ' i).aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioc)]
      with p hp
    change p.1∈Ioc 0 T at hp
    simp only [J',J,indicator_of_mem hp,hAeq i _ ⟨hp.1.le,hp.2⟩]
  refine infoGram_short_time_fisher_from_rows hf hT D H m hM g η he w J hw ?_ hBound ?_ hJ ?_ ?_
  · intro i z
    exact (hCont i).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs=>⟨hs,mem_univ _⟩)
  · exact fun i=>Lp.ext ((hw i 0 hzero).trans (h₀ i).symm)
  · intro i s hs
    filter_upwards [hOp s hs (w i s)] with z hz
    refine hz.trans (integral_congr_ae ?_)
    filter_upwards [hw i s hs] with p hp
    exact congrArg (fun x=>pulledBackKernel 2 f D.Φ s z p*x) hp
  · intro i t ht
    filter_upwards [hw i t ht,hw i 0 hzero] with z hz hz₀
    rw [hz,hz₀]
    exact hEq i t ht z

end RieszChaos.ProofsB
