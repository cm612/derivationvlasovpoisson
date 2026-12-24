module
public import RepulsiveChaos.Restart.Rest.Primitive.PairFTC
public import RepulsiveChaos.Restart.Rest.Step.EndpointBudget

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

set_option maxHeartbeats 700000 in
/-- IP2, reference primitive identity plus the checked actual/reference
absolute-error estimate and the endpoint comparison. -/
theorem step_inner_identity (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N),
      |charge N * (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j),
          ∫ u in Icc s.a s.b, centredScore s.f (nearForce χ δ σ N) u (physical s u i) (physical s u j)) -
        ((pairSum S (primitiveP s.f s.φ (nearForce χ δ σ N) N (avgTau δ N) s.a) (physical s s.a) -
          pairSum S (primitiveP s.f s.φ (nearForce χ δ σ N) N (avgTau δ N) s.b) (physical s s.b)) +
          ∫ u in s.a..s.b, pairSum S (primitiveB s.f s.φ (nearForce χ δ σ N) N (avgTau δ N) u) (refStep s false u))| ≤
        stepAbsoluteError χ s S false + |restartEndpointError χ s S| := by
  obtain ⟨Nf,hFTC⟩ := pair_primitive_ftc δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨Nr,hReg⟩ := primitiveB_measurable_clamped δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨max Nf Nr,?_⟩
  intro N hN hN2 s hs hδs hσs S
  obtain ⟨_,_,_,_,_,ht,hf,hφ,hinit,ha,hb,hlen⟩ := hs
  let K := nearForce χ δ σ N
  let τ := avgTau δ N
  let P := primitiveP s.f s.φ K N τ
  let B := primitiveB s.f s.φ K N τ
  let A := fun u i j=>centredScore s.f K u (physical s u i) (physical s u j)
  let F := fun u i j=>centredScore s.f K u (refStep s false u i) (refStep s false u j)
  let G := fun u i j=>B u (refStep s false u i) (refStep s false u j)
  let q := charge N
  have hq : 0≤q := by unfold q charge;positivity
  have htime (u : ℝ) (hu : u∈Icc s.a s.b) : u∈Icc 0 T := ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
  have hX (i : Fin N) : ContinuousOn (fun u=>physical s u i) (Icc s.a s.b) :=
    ((continuous_apply i).comp (particleFlow_cont_all s.δ s.σ s.initial)).continuousOn
  have hY (i : Fin N) : ContinuousOn (fun u=>refStep s false u i) (Icc s.a s.b) :=
    refStep_continuousOn s hf.pad_pos hφ.1 ha hb false i
  have hc := near_score_continuousOn δ σ T pad Cdata cdata χ hχ hδ hσ (by linarith) N (by omega) s.f hf
  have hAc (i j : Fin N) : ContinuousOn (fun u=>A u i j) (Icc s.a s.b) :=
    pair_observable_along (Icc 0 T) (centredScore s.f K) hc (fun u=>physical s u i) (fun u=>physical s u j)
      (hX i) (hX j) htime
  have hFc (i j : Fin N) : ContinuousOn (fun u=>F u i j) (Icc s.a s.b) :=
    pair_observable_along (Icc 0 T) (centredScore s.f K) hc (fun u=>refStep s false u i) (fun u=>refStep s false u j)
      (hY i) (hY j) htime
  have hGc (i j : Fin N) : ContinuousOn (fun u=>G u i j) (Icc s.a s.b) := by
    have h := (hReg s.f hf s.φ hφ N (by omega) hN2).2.comp_continuousOn
      (continuousOn_id.prodMk ((hY i).prodMk (hY j)))
    refine h.congr ?_
    intro u hu
    change B u (refStep s false u i) (refStep s false u j)=B (tpClamp T u) (refStep s false u i) (refStep s false u j)
    rw [tpClamp_of_mem (htime u hu)]
  have hAi (i j : Fin N) : IntegrableOn (fun u=>A u i j) (Icc s.a s.b) := (hAc i j).integrableOn_Icc
  have hFi (i j : Fin N) : IntegrableOn (fun u=>F u i j) (Icc s.a s.b) := (hFc i j).integrableOn_Icc
  have hGi (i j : Fin N) : IntervalIntegrable (fun u=>G u i j) volume s.a s.b := by
    have h := hGc i j
    rw [← uIcc_of_le hb.1] at h
    exact h.intervalIntegrable
  have hPair (i j : Fin N) :
      q*(∫ u in Icc s.a s.b,F u i j)=(∫ u in s.a..s.b,G u i j)-
        (P s.b (refStep s false s.b i) (refStep s false s.b j)-P s.a (physical s s.a i) (physical s s.a j)) := by
    have h := hFTC N (by omega) hN2 s.f hf s.φ hφ s.a s.b ha hb (physical s s.a i) (physical s s.a j)
    rw [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc] at h
    simpa [q,F,G,P,K,τ,B,refStep,stepLaunch] using h
  let SA := q*∑ i∈S,∑ j∈S.filter (fun j=>i < j),∫ u in Icc s.a s.b,A u i j
  let SF := q*∑ i∈S,∑ j∈S.filter (fun j=>i < j),∫ u in Icc s.a s.b,F u i j
  let SB := ∫ u in s.a..s.b,pairSum S (B u) (refStep s false u)
  have hSB : SB=∑ i∈S,∑ j∈S.filter (fun j=>i < j),∫ u in s.a..s.b,G u i j := by
    change (∫ u in s.a..s.b,∑ i∈S,∑ j∈S.filter (fun j=>i < j),G u i j)=_
    have hOuter : ∀ i ∈ S, IntervalIntegrable (fun u => ∑ j ∈ S.filter (fun j => i < j), G u i j) volume s.a s.b := by
      intro i hi
      have hh := IntervalIntegrable.sum (S.filter (fun j=>i < j)) (fun j _=>hGi i j)
      have he : (∑ j∈S.filter (fun j=>i < j),fun u=>G u i j) = (fun u=>∑ j∈S.filter (fun j=>i < j),G u i j) := by
        funext u
        simp only [Finset.sum_apply]
      rwa [he] at hh
    rw [intervalIntegral.integral_finsetSum hOuter]
    apply Finset.sum_congr rfl
    intro i _
    exact intervalIntegral.integral_finsetSum (fun j _=>hGi i j)
  have hRef : SF=pairSum S (P s.a) (physical s s.a)-pairSum S (P s.b) (refStep s false s.b)+SB := by
    unfold SF pairSum
    simp_rw [Finset.mul_sum,hPair]
    rw [hSB]
    simp only [Finset.sum_sub_distrib]
    ring
  have hdiff : |SA-SF|≤stepAbsoluteError χ s S false := by
    unfold SA SF stepAbsoluteError
    rw [← mul_sub,abs_mul,abs_of_nonneg hq]
    apply mul_le_mul_of_nonneg_left _ hq
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j hj
    rw [← integral_sub (hAi i j) (hFi i j)]
    have h := norm_integral_le_integral_norm (μ:=volume.restrict (Icc s.a s.b)) (fun u=>A u i j-F u i j)
    simp only [Real.norm_eq_abs] at h
    simpa only [A,F,K,← hδs,← hσs] using h
  have herr : restartEndpointError χ s S=pairSum S (P s.b) (physical s s.b)-pairSum S (P s.b) (refStep s false s.b) := by
    simp [restartEndpointError,P,K,τ,hδs,hσs]
  change |SA-((pairSum S (P s.a) (physical s s.a)-pairSum S (P s.b) (physical s s.b))+SB)|≤_
  have he : SA-((pairSum S (P s.a) (physical s s.a)-pairSum S (P s.b) (physical s s.b))+SB)=SA-SF+restartEndpointError χ s S := by rw [hRef,herr];ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hdiff le_rfl)

end RepulsiveChaos.RestartRest
