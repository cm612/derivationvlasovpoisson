module
public import RieszChaos.ProofsB.InfoData.VariantActualScoreEquation
public import RieszChaos.ProofsB.InfoData.VariantScoreEvolution
public import RieszChaos.ProofsB.InfoData.VariantPosteriorJetRestrict
public import RieszChaos.ProofsB.InfoData.VariantFisherFrame

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology
open scoped ContDiff RealInnerProductSpace

set_option maxHeartbeats 2000000 in
/-- Actual variant Fisher frame: the nonlinear log-score is transported
by the genuine singular linearised operator. The posterior box is
strictly inside the larger nonlinear parameter cube. -/
theorem w1_variant_actual_fisher_frame {M N m : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {R T t a A D H C B : ℝ} (hT : 0 ≤ T) (ht : t ∈ fixedTimeInterval T)
    (ha : 0<a) (haA : a<A) (hD : 0 ≤ D) (hH : 0 ≤ H) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ)
    (hα : 1<α N ∧ α N ≤ 2) (hρ : 0 ≤ ρ N)
    (X : ParameterSpace (Fintype.card {z // z ∈ tbCentres R m}) → VariantDatumRaw)
    (η : ParameterSpace (Fintype.card {z // z ∈ tbCentres R m}))
    (hη : η ∈ doubledParameterBox a _)
    (hx : ∀ ξ ∈ doubledParameterBox A _,IsFiniteVariantDatum M T α ρ χ (X ξ))
    (hcap : ∀ ξ ∈ doubledParameterBox A _,∀ t ∈ fixedTimeInterval T,∀ z,
      ‖variantDatumProfile (X ξ) N t z‖ ≤ C*w1PhaseWeight z)
    (hgrad : ∀ ξ ∈ doubledParameterBox A _,∀ t ∈ fixedTimeInterval T,∀ x y,
      ‖fderiv ℝ (variantDatumProfile (X ξ) N t) y-fderiv ℝ (variantDatumProfile (X ξ) N t) x‖ ≤ H*‖y-x‖)
    (hscore : ∀ ξ ∈ doubledParameterBox A _,∀ t ∈ fixedTimeInterval T,∀ z,
      ‖velocityScore (variantDatumProfile (X ξ) N) t z‖ ≤ B)
    (hJ : ∀ t ∈ fixedTimeInterval T,W1ParameterLogJets (fun ξ=>variantDatumProfile (X ξ) N t) A D)
    (hfc : ∀ ξ ∈ doubledParameterBox A _,Continuous (fun p : (fixedTimeInterval T)×Phase=>variantDatumProfile (X ξ) N p.1 p.2))
    (hsc : ∀ ξ ∈ doubledParameterBox A _,Continuous (fun p : ℝ×Phase=>velocityScore (variantDatumProfile (X ξ) N) p.1 p.2))
    (hEc : ∀ ξ ∈ doubledParameterBox A _,Continuous (fun p : ℝ×Pos=>variantRieszField (α N) (ρ N) χ (variantDatumProfile (X ξ) N) p.1 p.2))
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile (X η) N))) Φ)
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hpush : ∀ t ∈ fixedTimeInterval T,MeasurePreserving (Φ t 0)
      (vlasovMeasure (variantDatumProfile (X η) N) 0) (vlasovMeasure (variantDatumProfile (X η) N) t))
    (hemb : ∀ t ∈ fixedTimeInterval T,MeasurableEmbedding (Φ t 0))
    [IsFiniteMeasure (vlasovMeasure (variantDatumProfile (X η) N) 0)]
    (P : W1VariantOperatorData T (vlasovMeasure (variantDatumProfile (X η) N) 0))
    (hK : P.K=w1VariantPulledKernel (α N) (ρ N) χ (variantDatumProfile (X η) N) Φ)
    (hKm : Measurable (fun p : ℝ×(Phase×Phase)=>P.K p.1 p.2.1 p.2.2))
    (hinit : ∀ i z,fisherScore (fun ξ=>variantDatumProfile (X ξ) N 0) a η z i=
      bumpAt m (tbCen R m i) z-∫ p,bumpAt m (tbCen R m i) p*variantDatumProfile (X η) N 0 p) :
    let b := fun i=>infoGram_bumpLp (vlasovMeasure (variantDatumProfile (X η) N) 0) m (tbCen R m i)
    fisherMatrix (fun ξ=>variantDatumProfile (X ξ) N 0) a η = (fun i j=>inner ℝ (b i) (b j)) ∧
    fisherMatrix (fun ξ=>variantDatumProfile (X ξ) N t) a η =
      (fun i j=>inner ℝ (P.Ufam t 0 (b i)) (P.Ufam t 0 (b j))) := by
  intro b
  let ell := Fintype.card {z // z ∈ tbCentres R m}
  let f := variantDatumProfile (X η) N
  let g := fun ξ=>variantDatumProfile (X ξ) N
  have hηA := w1_variant_smaller_box_interior haA ell hη
  have hη' := interior_subset hηA
  have hA : 0<A := ha.trans haA
  have h0 : (0:ℝ) ∈ fixedTimeInterval T := ⟨le_rfl,hT⟩
  have hp (ξ : ParameterSpace ell) (hξ : ξ ∈ doubledParameterBox A ell) (s : ℝ) (hs : s ∈ fixedTimeInterval T) (z : Phase) :
      0<g ξ s z := (hx ξ hξ).positive N hN s hs z
  have He (i : Fin ell) :
      ∃ w : ℝ → Lp ℝ 2 (vlasovMeasure f 0),
        (∀ s ∈ fixedTimeInterval T,(w s : Phase → ℝ)=ᵐ[vlasovMeasure f 0]
          fun z=>fisherScore (fun ξ=>g ξ s) a η (Φ s 0 z) i) ∧
        ∀ s ∈ fixedTimeInterval T,w s=P.Ufam s 0 (w 0) := by
    let v : ParameterSpace ell := EuclideanSpace.single i 1
    have hv : ‖v‖=1 := by simp [v]
    have hPath : Continuous (fun s : ℝ=>η+s • v) := continuous_const.add (continuous_id.smul continuous_const)
    have hnh : (fun s : ℝ=>η+s • v) ⁻¹' interior (doubledParameterBox A ell) ∈ 𝓝 0 := by
      apply (isOpen_interior.preimage hPath).mem_nhds
      simpa only [mem_preimage,zero_smul,add_zero] using hηA
    obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp hnh
    let r := d/2
    have hr : 0<r := by unfold r; positivity
    have hrsub (s : ℝ) (hs : s ∈ Icc (-r) r) : η+s • v ∈ interior (doubledParameterBox A ell) := by
      apply hdsub
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      have H := abs_le.mpr hs
      exact H.trans_lt (by unfold r; linarith)
    let score (s : ℝ) (z : Phase) := fderiv ℝ (fun ξ=>Real.log (g ξ s z)) η v
    have hscore' := w1_variant_directional_score_continuous hA hD g η v hr hrsub hp hfc hJ
    let wfun (s : ℝ) (z : Phase) := score s (Φ s 0 z)
    have hc : Continuous (fun p : (fixedTimeInterval T)×Phase=>wfun p.1 p.2) := by
      have H : Continuous (fun p : (fixedTimeInterval T)×Phase=>Φ p.1 0 p.2) :=
        hΦc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      exact hscore'.comp (continuous_fst.prodMk H)
    have hB' (s : ℝ) (hs : s ∈ fixedTimeInterval T) (z : Phase) : ‖wfun s z‖ ≤ D := by
      have H := (w1_variant_log_jets_open hA (hJ s hs) (Φ s 0 z)).2 1 le_rfl (by omega) η hηA
      rw [norm_iteratedFDeriv_one,pow_one] at H
      exact (ContinuousLinearMap.le_opNorm _ v).trans ((mul_le_mul_of_nonneg_right H (norm_nonneg _)).trans_eq (by rw [hv,mul_one]))
    have H := w1_variant_actual_score_equation hM hN hT hA hD hC hH hB hχ hα hρ X η v hr hrsub hx hcap hgrad hscore hJ hfc hsc hEc hΦ hΦc hpush hemb
    have hpoint (s : ℝ) (hs : s ∈ fixedTimeInterval T) (z : Phase) :
        wfun s z=wfun 0 z-∫ u in (0:ℝ)..s,∫ p,P.K u z p*wfun u p ∂(vlasovMeasure f 0) := by
      unfold wfun
      rw [hΦ.self,hK]
      exact H s hs z
    obtain ⟨w,hw,hU⟩ := w1_variant_score_evolution hT hD P hKm wfun hc hB' hpoint
    refine ⟨w,?_,hU⟩
    intro s hs
    refine (hw s hs).trans (ae_of_all _ fun z=>?_ )
    unfold wfun score
    exact (w1_variant_fisher_score_ordinary ha haA (hJ s hs) hη (Φ s 0 z) i).symm
  classical
  choose w hw hUw using He
  have hw₀ (i : Fin ell) : (w i 0 : Phase → ℝ)=ᵐ[vlasovMeasure f 0]
      fun z=>fisherScore (fun ξ=>g ξ 0) a η z i := by
    simpa only [hΦ.self] using hw i 0 h0
  have hfd (s : ℝ) (hs : s ∈ fixedTimeInterval T) := (hx η hη').contDiff_time N hN s hs
  exact w1_variant_fisher_frame (fun ξ=>g ξ 0) (fun ξ=>g ξ t) η rfl rfl
    (fun z=>(hp η hη' 0 h0 z).le) (hfd 0 h0).continuous.measurable
    (fun z=>(hp η hη' t ht z).le) (hfd t ht).continuous.measurable
    hinit (hpush t ht) (hemb t ht) (P.Ufam t 0)
    (fun i=>w i 0) (fun i=>w i t) hw₀ (fun i=>hw i t ht) (fun i=>hUw i t ht)

end RieszChaos.ProofsB
