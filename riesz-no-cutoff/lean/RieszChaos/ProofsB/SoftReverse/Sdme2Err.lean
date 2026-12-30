module

public import RieszChaos.ProofsB.SoftReverse.Sdme1Basic

/-! # Joint measurability of `sdeErr`, of the score term and of the path log-likelihood (prefix `sdme_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

variable {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- **(c)** `(s,t,ξ) ↦ sdeErr s (P s t) ξ` is jointly measurable. -/
theorem sdme_err {μ : Measure Phase} [SFinite μ] (hD : SdyData C d T χ g Φ)
    (O : SdyOps C₁ d T μ (sdyW χ d g Φ)) (N : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × Config N =>
      sdeErr χ d g Φ μ (sdyW χ d g Φ) (sdgClamp T p.1.1)
        (O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2)) p.2) := by
  have hT := hD.T_pos
  have hξ : ∀ i : Fin N, Measurable (fun p : (ℝ × ℝ) × Config N => p.2 i) :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have hs : Measurable (fun p : (ℝ × ℝ) × Config N => p.1.1) := measurable_fst.comp measurable_fst
  have h3 : Measurable (fun q : (Phase →L[ℝ] ℝ) × Phase => q.1 q.2) :=
    (isBoundedBilinearMap_apply.continuous).measurable
  have hD1 : ∀ i j : Fin N, Measurable (fun p : (ℝ × ℝ) × Config N =>
      sdeD1 (O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2)) (p.2 i) (p.2 j)) := fun i j =>
    (sdme_D1 hT O).comp (f := fun p : (ℝ × ℝ) × Config N => (p.1, (p.2 i, p.2 j)))
      (measurable_fst.prodMk ((hξ i).prodMk (hξ j)))
  have hK : ∀ i k : Fin N, Measurable (fun p : (ℝ × ℝ) × Config N =>
      sdeK χ d g Φ (sdgClamp T p.1.1) (p.2 i) (p.2 k)) := fun i k =>
    (sdme_K hD).comp (f := fun p : (ℝ × ℝ) × Config N => (p.1.1, (p.2 i, p.2 k)))
      (hs.prodMk ((hξ i).prodMk (hξ k)))
  have hE : ∀ i : Fin N, Measurable (fun p : (ℝ × ℝ) × Config N =>
      sdeE χ d g Φ (sdgClamp T p.1.1) (p.2 i)) := fun i =>
    (sdme_E hD).comp (f := fun p : (ℝ × ℝ) × Config N => (p.1.1, p.2 i)) (hs.prodMk (hξ i))
  have t1 : Measurable (fun p : (ℝ × ℝ) × Config N => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ∑ k ∈ Finset.univ.erase i, sdeD1 (O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2)) (p.2 i) (p.2 j)
        (sdeK χ d g Φ (sdgClamp T p.1.1) (p.2 i) (p.2 k))) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ => h3.comp ((hD1 i j).prodMk (hK i k))
  have t2 : Measurable (fun p : (ℝ × ℝ) × Config N => ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 (O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2)) (p.2 i) (p.2 j)
        (sdeE χ d g Φ (sdgClamp T p.1.1) (p.2 i))) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      h3.comp ((hD1 i j).prodMk (hE i))
  have hWc := sdme_W hD
  have hPc := sdme_P_cont hT O
  have hTQ : Measurable (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      sdeTQ μ (sdyW χ d g Φ) (sdgClamp T q.1.1)
        (O.P (sdgClamp T q.1.1) (sdgClamp T q.1.2)) q.2.1 q.2.2) := by
    have hs' : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase => r.1.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_fst)
    have ht' : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase => r.1.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hz : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase => r.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have hz' : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase => r.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    have hW1 : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase =>
        sdyW χ d g Φ (sdgClamp T r.1.1.1) r.2 r.1.2.1) :=
      hWc.comp (f := fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase => (r.1.1.1, (r.2, r.1.2.1)))
        (hs'.prodMk (continuous_snd.prodMk hz))
    have hW2 : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase =>
        sdyW χ d g Φ (sdgClamp T r.1.1.1) r.2 r.1.2.2) :=
      hWc.comp (f := fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase => (r.1.1.1, (r.2, r.1.2.2)))
        (hs'.prodMk (continuous_snd.prodMk hz'))
    have hP1 : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase =>
        O.P (sdgClamp T r.1.1.1) (sdgClamp T r.1.1.2) r.2 r.1.2.2) :=
      hPc.comp (f := fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase =>
        ((r.1.1.1, r.1.1.2), (r.2, r.1.2.2))) ((hs'.prodMk ht').prodMk (continuous_snd.prodMk hz'))
    have hP2 : Continuous (fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase =>
        O.P (sdgClamp T r.1.1.1) (sdgClamp T r.1.1.2) r.1.2.1 r.2) :=
      hPc.comp (f := fun r : ((ℝ × ℝ) × (Phase × Phase)) × Phase =>
        ((r.1.1.1, r.1.1.2), (r.1.2.1, r.2))) ((hs'.prodMk ht').prodMk (hz.prodMk continuous_snd))
    have hF := (hW1.mul hP1).add (hP2.mul hW2)
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have t3 : Measurable (fun p : (ℝ × ℝ) × Config N => pairKernelAverage
      (sdeTQ μ (sdyW χ d g Φ) (sdgClamp T p.1.1)
        (O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2))) p.2) := by
    unfold pairKernelAverage
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact hTQ.comp (f := fun p : (ℝ × ℝ) × Config N => (p.1, (p.2 i, p.2 j)))
        (measurable_fst.prodMk ((hξ i).prodMk (hξ j)))
    · simp only [hij, ite_false]
      exact measurable_const
  have t4 : Measurable (fun q : ℝ × ℝ => ∫ z, (∫ z',
      O.P (sdgClamp T q.1) (sdgClamp T q.2) z z' * sdyW χ d g Φ (sdgClamp T q.1) z z' ∂μ) ∂μ) := by
    have hF : Continuous (fun r : ((ℝ × ℝ) × Phase) × Phase =>
        O.P (sdgClamp T r.1.1.1) (sdgClamp T r.1.1.2) r.1.2 r.2
          * sdyW χ d g Φ (sdgClamp T r.1.1.1) r.1.2 r.2) := by
      have hs' : Continuous (fun r : ((ℝ × ℝ) × Phase) × Phase => r.1.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_fst)
      have ht' : Continuous (fun r : ((ℝ × ℝ) × Phase) × Phase => r.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp continuous_fst)
      have hz : Continuous (fun r : ((ℝ × ℝ) × Phase) × Phase => r.1.2) :=
        continuous_snd.comp continuous_fst
      have hW1 : Continuous (fun r : ((ℝ × ℝ) × Phase) × Phase =>
          sdyW χ d g Φ (sdgClamp T r.1.1.1) r.1.2 r.2) :=
        hWc.comp (f := fun r : ((ℝ × ℝ) × Phase) × Phase => (r.1.1.1, (r.1.2, r.2)))
          (hs'.prodMk (hz.prodMk continuous_snd))
      have hP1 : Continuous (fun r : ((ℝ × ℝ) × Phase) × Phase =>
          O.P (sdgClamp T r.1.1.1) (sdgClamp T r.1.1.2) r.1.2 r.2) :=
        hPc.comp (f := fun r : ((ℝ × ℝ) × Phase) × Phase => ((r.1.1.1, r.1.1.2), (r.1.2, r.2)))
          ((hs'.prodMk ht').prodMk (hz.prodMk continuous_snd))
      exact hP1.mul hW1
    have h1 := hF.stronglyMeasurable.integral_prod_right' (ν := μ)
    exact (h1.integral_prod_right' (ν := μ)).measurable
  unfold sdeErr
  exact (((measurable_const.mul t1).sub (measurable_const.mul t2)).add t3).add
    (t4.comp (f := fun p : (ℝ × ℝ) × Config N => p.1) measurable_fst)

/-- The score term `(s,Y) ↦ sdsa_F s Y` is jointly measurable. -/
theorem sdme_sdsa (hD : SdyData C d T χ g Φ) (N : ℕ) :
    Measurable (fun p : ℝ × Config N => sdsa_F χ d g (sdgClamp T p.1) N p.2) := by
  unfold sdsa_F
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  have hy : Measurable (fun p : ℝ × Config N => (p.1, p.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  unfold sdsa_X
  exact ((sdme_score hD).comp hy).inner ((sdme_field hD).comp
    (f := fun p : ℝ × Config N => (p.1, position (p.2 i)))
    (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))

/-- **(e)** `(s,Z) ↦ pathLogRatio S g (g 0) s Z` is jointly measurable. -/
theorem sdme_plr (hD : SdyData C d T χ g Φ) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) :
    Measurable (fun p : ℝ × Config N => pathLogRatio S g (g 0) (sdgClamp T p.1) p.2) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hg0 : Measurable (g 0) := (hD.regularity.slice_contDiff 0 h0).continuous.measurable
  have hSc : Measurable (fun p : ℝ × Config N => S (sdgClamp T p.1) p.2) :=
    (sdme_S hS).comp (f := fun p : ℝ × Config N => (sdgClamp T p.1, p.2))
      (((sdgClamp_cont T).measurable.comp measurable_fst).prodMk measurable_snd)
  unfold pathLogRatio
  refine Finset.measurable_sum _ fun i _ => Measurable.sub ?_ ?_
  · exact (hg0.comp ((measurable_pi_apply i).comp measurable_snd)).log
  · exact ((sdme_g_cont hD).measurable.comp
      (f := fun p : ℝ × Config N => (p.1, S (sdgClamp T p.1) p.2 i))
      (measurable_fst.prodMk ((measurable_pi_apply i).comp hSc))).log

end RieszChaos.ProofsB
