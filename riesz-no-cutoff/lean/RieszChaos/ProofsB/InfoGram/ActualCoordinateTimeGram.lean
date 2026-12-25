module

public import RieszChaos.ProofsB.InfoGram.ShortTimeFisherRealization
public import RieszChaos.ProofsB.InfoGram.CoordinatePointwiseScore
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.InfoGram.ActiveInitialGram

/-! # The actual nonlinear parameter family evolves by the uncut score propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped RealInnerProductSpace ENNReal

set_option maxHeartbeats 1200000 in
theorem infoGram_actual_coordinate_time_gram {T R a B S Cstar : ℝ} {m : ℕ}
    (hT : 0<T) (ha : 0<a) (hB : 0≤B) (hS : 0≤S) (hCstar : 0≤Cstar)
    
    (X : ParameterSpace (Fintype.card {z // z∈tbCentres R m})→FixedDatumRaw)
    (hData : ∀ ξ∈doubledParameterBox a _,IsSmoothFixedDatum T (X ξ))
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m}))
    (hη : η∈doubledParameterBox a _) :
    let f := fixedDatumProfile (X η)
    let g (t : ℝ) (ξ : ParameterSpace (Fintype.card {z // z∈tbCentres R m})) := fixedDatumProfile (X ξ) t
    ∀ (D : LinearisedPropagatorData 2 (T-1) f),
    letI := D.finiteMeasure
    SoftVlasovFrameFields T f D.Φ →
    Continuous (fun p : (ℝ×ℝ)×Phase=>D.Φ p.1.1 p.1.2 p.2) →
    (∀ ξ∈doubledParameterBox a _,∀ s∈softTimeInterval T,∀ z,‖velocityScore (fixedDatumProfile (X ξ)) s z‖ ≤ B) →
    (∀ ξ∈doubledParameterBox a _,∀ s∈softTimeInterval T,∀ z w,
      ‖velocityScore (fixedDatumProfile (X ξ)) s z-velocityScore (fixedDatumProfile (X ξ)) s w‖ ≤ S*phaseDist z w) →
    (∀ t∈softTimeInterval T,paramLogDerivativeBound (g t) a m Cstar) →
    (∀ i z,fisherScore (g 0) a η z i =
      bumpAt m (tbCen R m i) z-∫ p,bumpAt m (tbCen R m i) p*f 0 p) →
    ∀ t∈softTimeInterval T,
      fisherMatrix (g t) a η=fun i j=>inner ℝ
        (D.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)))
        (D.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j))) := by
  intro f g D
  letI := D.finiteMeasure
  intro H hΦc hCap hLip hReg hInit
  let μ := vlasovMeasure f 0
  have hf := dense_smooth_to_soft (hData η hη)
  let L := Fintype.card {z // z∈tbCentres R m}
  have hW : doubledParameterBox a L=cube 0 (2*a) := doubled_box_eq_cube a
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hT.le⟩
  have hC (s : ℝ) (hs : s∈softTimeInterval T) (z : Phase) :
      ContDiffOn ℝ 3 (fun ξ=>Real.log (g s ξ z)) (cube 0 (2*a)) :=
    hW ▸ (hReg s hs).1 z
  have hB' (s : ℝ) (hs : s∈softTimeInterval T) (z : Phase) (ξ : ParameterSpace L)
      (hξ : ξ∈cube 0 (2*a)) (i : Fin L) :
      |scoreCoord (cube 0 (2*a)) (fun y=>Real.log (g s y z)) ξ i| ≤ Cstar*(m:ℝ)^9 := by
    rw [←hW]
    exact score_bound_on_box _ _ _ _ ha (hReg s hs) ξ (hW.symm ▸ hξ) i z
  have hH (s : ℝ) (hs : s∈softTimeInterval T) (z : Phase) (ξ : ParameterSpace L)
      (hξ : ξ∈cube 0 (2*a)) (i j : Fin L) :
      |hessCoord (cube 0 (2*a)) (fun y=>Real.log (g s y z)) ξ i j| ≤ Cstar*(m:ℝ)^18 := by
    rw [←hW]
    exact hess_bound_on_box _ _ _ _ (hReg s hs) ξ (hW.symm ▸ hξ) i j z
  have hEq (s : ℝ) (z : Phase) (i : Fin L) :
      scoreCoord (cube 0 (2*a)) (fun y=>Real.log (g s y z)) η i=fisherScore (g s) a η z i := by
    rw [←hW]; rfl
  let S₀ := softTimeInterval T ×ˢ (univ : Set Phase)
  have hCont (i : Fin L) :
      Continuous (fun p : S₀=>fisherScore (g p.1.1) a η p.1.2 i) := by
    have H' := infoGram_closed_box_score_continuity (Ω:=S₀) (show 0<2*a by positivity)
      (show 0≤Cstar*(m:ℝ)^18 by positivity)
      (fun ξ p=>Real.log (g p.1.1 ξ p.1.2))
      (fun ξ hξ=>by
        have hξ' : ξ∈doubledParameterBox a L := hW.symm ▸ hξ
        have hc := (dense_smooth_to_soft (hData ξ hξ')).classical.contDiffOn.continuousOn.restrict
        exact hc.log (fun p=>(hData ξ hξ').positive p.1.1 p.2.1 p.1.2 |>.ne'))
      (fun p=>hC p.1.1 p.2.1 p.1.2) (fun p=>hH p.1.1 p.2.1 p.1.2)
      (hW ▸ hη) i
    simpa only [hEq] using H'
  obtain ⟨CK,hCK,hRow⟩ := ecm1_phase_row_bound_uniform hf
  have hRow' (s : ℝ) (hs : s∈softTimeInterval T) (x : Pos) :
      (∫ p : Phase,f s p*‖rieszKernel 2 (x-p.1)‖) ≤ CK.toReal := by
    change (∫ p : Phase,f s p • ‖rieszKernel 2 (x-p.1)‖) ≤ CK.toReal
    rw [←ecm1_vlasov_integral hf hs]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _=>norm_nonneg _)]
    · exact ENNReal.toReal_mono hCK.ne (hRow s hs x)
    · exact ((measurable_rieszKernel 2).comp
        (measurable_const.sub measurable_fst)).norm.aestronglyMeasurable
  have hId (z : Phase) : D.Φ 0 0 z=z := H.identity 0 h0 z
  have hTime : profileTimeInterval (T-1)=softTimeInterval T := by
    simp only [profileTimeInterval,softTimeInterval,sub_add_cancel]
  refine infoGram_short_time_fisher_realization hf hT D H m
    (show 0≤Cstar*(m:ℝ)^9 by positivity) g η (fun _ _=>rfl) ?_ ?_ ?_ ?_ ?_
  · intro i
    have hc := hCont i
    change Continuous (S₀.domRestrict (fun p : ℝ×Phase=>fisherScore (g p.1) a η p.2 i)) at hc
    rw [←continuousOn_iff_continuous_domRestrict] at hc
    exact hc.comp
      (continuous_fst.prodMk (hΦc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))).continuousOn
      (fun _ hp=>⟨hp.1,mem_univ _⟩)
  · intro i s hs z
    exact score_bound_on_box _ _ _ _ ha (hReg s hs) η hη i _
  · intro i
    have hRep : (infoGram_bumpLp μ m (tbCen R m i) : Phase→ℝ)=ᵐ[μ] centredBump μ m (tbCen R m i) :=
      tb_smooth_coe (centredBump_isSmoothBounded m (tbCen R m i))
    filter_upwards [hRep] with z hz
    rw [hz,hId,hInit]
    unfold centredBump bumpMass
    rw [ecm1_vlasov_integral hf h0]
    simp only [smul_eq_mul,mul_comm]
    rfl
  · intro s hs
    exact D.propagator.represents s (hTime.symm ▸ hs)
  · intro i t ht z
    have hG := infoGram_coordinate_pointwise_score hT ht (show 0<2*a by positivity)
      (show 0≤Cstar*(m:ℝ)^9 by positivity) (show 0≤Cstar*(m:ℝ)^18 by positivity) (le_max_left B S |>.trans' hB)
      ENNReal.toReal_nonneg X (fun ξ hξ=>hData ξ (hW.symm ▸ hξ)) (hW ▸ hη) i H hΦc
      (fun ξ hξ s hs z=>(hCap ξ (hW.symm ▸ hξ) s hs z).trans (le_max_left B S))
      (fun ξ hξ=>by
        intro s hs z w
        exact (hLip ξ (hW.symm ▸ hξ) s hs z w).trans (mul_le_mul_of_nonneg_right (le_max_right B S) (by unfold phaseDist phaseNorm; positivity)))
      hRow' hC hB' hH z
    simpa only [g,f,←hW,scoreCoord,fisherScore,hId] using hG

end RieszChaos.ProofsB
