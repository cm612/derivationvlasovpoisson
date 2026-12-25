module

public import RieszChaos.ProofsB.InfoGram.ActiveTimeGram
public import RieszChaos.ProofsB.InfoGram.ShortScoreL2Continuity

/-! # The actual score row equation yields the exact time-Fisher Gram -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- Assemble the direct pullback, bounded-score dominated convergence,
and uniqueness of the actual uncut linearized evolution. -/
theorem infoGram_short_time_fisher_from_rows {T : ℝ} {f : ℝ→Phase→ℝ}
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
    ∀ (w : Fin ell→ℝ→Lp ℝ 2 μ) (J : Fin ell→ℝ→Phase→ℝ),
      (∀ i s,s∈softTimeInterval T→(w i s : Phase→ℝ)=ᵐ[μ] A i s) →
      (∀ i z,ContinuousOn (fun s=>A i s z) (softTimeInterval T)) →
      (∀ i s,s∈softTimeInterval T→∀ z,|A i s z| ≤ M) →
      (∀ i,w i 0=infoGram_bumpLp μ m (tbCen R m i)) →
      (∀ i,AEStronglyMeasurable (fun p : ℝ×Phase=>J i p.1 p.2)
        ((volume.restrict (Ioc 0 T)).prod μ)) →
      (∀ i s,s∈softTimeInterval T→(D.Tfam s (w i s) : Phase→ℝ)=ᵐ[μ] J i s) →
      (∀ i t,t∈softTimeInterval T→∀ᵐ z ∂μ,
        (w i t : Phase→ℝ) z=(w i 0 : Phase→ℝ) z-∫ s in (0:ℝ)..t,J i s z) →
      ∀ t∈softTimeInterval T,
        fisherMatrix (g t) a η=fun i j=>inner ℝ
          (D.Ufam t 0 (infoGram_bumpLp μ m (tbCen R m i)))
          (D.Ufam t 0 (infoGram_bumpLp μ m (tbCen R m j))) := by
  intro μ ell A w J hRep hCont hBound h0 hJ hJR hPoint t ht
  have heT : profileTimeInterval (T-1)=softTimeInterval T := by
    simp only [profileTimeInterval,softTimeInterval,sub_add_cancel]
  have hP := heT ▸ D.propagator
  have hTc := heT ▸ D.T_continuous
  have hEq (i : Fin ell) : w i t=D.Ufam t 0 (infoGram_bumpLp μ m (tbCen R m i)) := by
    have hW := infoGram_short_score_L2_continuity μ hM (A i) (w i)
      (hRep i) (hCont i) (hBound i)
    have hI : IntervalIntegrable (fun s=>D.Tfam s (w i s)) volume 0 T := by
      have H' := hTc.clm_apply hW
      exact H'.intervalIntegrable_of_Icc hT.le
    rw [← h0 i]
    exact infoGram_short_score_evolution_from_rows μ hT.le hP hTc (w i) hI (J i)
      (hJ i) (hJR i) (hPoint i) t ht
  exact infoGram_active_time_gram hf hT.le ht H (g t) η (he t ht) _ fun i=>by
    rw [← hEq i]
    exact hRep i t ht

end RieszChaos.ProofsB
