module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.CurrentBias
public import ChaosF.Section6.Proofs.CurrentWeightedFibre

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
/-- The precise relation between the physical leave-two-out displacement
and the centred hatted impulse used in the colour average. -/
theorem current_tcur_biased {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (he : 0<F.E.ε N) (hr : 0<rCur L) (her : F.E.ε N≤rCur L/16)
    (δ : ℝ) (hδ : 0≤δ)
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w,0≤F.hatDens N L.I.a w)
    (hd : ∀ w,|F.hatDens N L.I.a w-F.E.f L.I.a w|≤δ*F.E.f L.I.a w)
    [IsProbabilityMeasure (F.hatLaw N L.I.a)] (Z : Config N) (i j : Fin N) (hij : i≠j) :
    let I := Icc L.I.a L.I.b
    let J := Finset.univ \ ({i,j}:Finset (Fin N))
    let B := δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1)+
        (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rCur L+charge N)+2*Cf*charge N
    let W := sSup ((fun t=>‖∑ k∈J,currentCenteredImpulse F L χ (F.hatLaw N L.I.a) (Z i) (Z k) t‖) '' I)
    ∀ t∈I,‖Tcur F L χ Z i j t‖≤2*L.I.h*(W+B*L.I.h) := by
  intro I J B W
  let μ := F.hatLaw N L.I.a
  let g := currentImpulseKernel F L χ (Z i)
  let A := fun t=>∫ y,g t y ∂μ
  let E₀ := fun t=>ChaosF.E F.E.f t (F.E.φ t L.I.a (Z i)).1
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hT (u : ℝ) (hu : u∈I) : u∈Icc 0 F.E.T := ⟨ha.trans hu.1,hu.2.trans hb⟩
  have hh : 0≤L.I.h := (sub_nonneg.mpr hL.order).trans hL.len
  have hB := current_leave_two_bias L χ hχ P Bs T pad Cf cf Λ hF hL he hr her δ hδ hm hn hd (Z i)
  have hB' (u : ℝ) (hu : u∈I) : ‖((N:ℝ)-2) • A u-E₀ u‖≤B := hB u hu
  have hB0 : 0≤B := (norm_nonneg _).trans (hB' L.I.a (left_mem_Icc.mpr hL.order))
  have hJ : J=(Finset.univ.erase i).erase j := by
    ext k; simp [J,and_comm,ne_comm]
  have hJcard : (J.card:ℝ)=(N:ℝ)-2 := by
    rw [hJ,card_erase_of_mem (by simp [hij.symm]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    push_cast [Nat.cast_sub (show 1≤N by have := hF.two; omega),Nat.cast_sub (show 1≤N-1 by have := hF.two; omega)]
    ring
  have hgm : Measurable (Function.uncurry g) := by
    let e := fun p : ℝ×Phase=>((Z i,p.1),p.2)
    have hcont : Continuous e := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact ((current_impulse_kernel_cont L χ hχ P Bs T pad Cf cf hF).comp hcont).measurable
  have hgb (t : ℝ) (y : Phase) : ‖g t y‖≤charge N*(16/rCur L^2) :=
    current_impulse_kernel_cap L χ hχ P Bs T pad Cf cf hF hr _ _ _
  have hcenter := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  have hWbd : BddAbove ((fun t=>‖∑ k∈J,currentCenteredImpulse F L χ μ (Z i) (Z k) t‖) '' I) :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_finsetSum _ (fun k _=>hcenter.2.1 _ _)).norm).bddAbove
  have hW0 : 0≤W := (norm_nonneg _).trans (le_csSup hWbd ⟨L.I.a,left_mem_Icc.mpr hL.order,rfl⟩)
  have hImp (t : ℝ) (ht : t∈I) :
      ‖∫ u in L.I.a..t,charge N • ∑ k∈(Finset.univ.erase i).erase j,
        outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k u).1 -
        ChaosF.E F.E.f u (F.path L.I.a Z i u).1‖≤W+B*L.I.h := by
    -- use the checked current source sum on this exact interval
    -- Rewrite the deterministic centre term separately; each source
    -- contributes the same mean. The cardinality is exactly N−2.
    have hcent (k : Fin N) : IntervalIntegrable (fun u=>g u (Z k)-A u) volume L.I.a t :=
      arr_weighted_ui_center_integrable g μ hgm ht.1 (fun u _ y=>hgb u y) (Z k)
    have hIcent : IntervalIntegrable (fun u=>∑ k∈J,(g u (Z k)-A u)) volume L.I.a t := by
      exact (IntervalIntegrable.sum J (fun k _=>hcent k)).congr_ae (ae_of_all _ fun _=>by simp [Finset.sum_apply])
    have hAm : Measurable A := hgm.stronglyMeasurable.integral_prod_right'.measurable
    have hEcont : ContinuousOn E₀ (Icc L.I.a t) := by
      let c := fun u=>RepulsiveChaos.tpClamp F.E.T u
      have hc := dns_reference_clamped_field hF.env.data c (RepulsiveChaos.tpClamp_continuous _)
        (fun u=>by
          have hu := RepulsiveChaos.tpClamp_mem hF.env.data.T_pos.le u
          exact ⟨by linarith [hu.1,hF.env.data.pad_pos],by linarith [hu.2,hF.env.data.pad_pos]⟩)
      have hpath : Continuous (fun u=>currentMarkPath F L (Z i) u) := (current_mark_path_cont L P Bs T pad Cf cf hF).comp (continuous_const.prodMk continuous_id)
      refine (hc.comp (continuous_id.prodMk hpath)).continuousOn.congr ?_
      intro u hu
      have hU := hT u ⟨hu.1,hu.2.trans ht.2⟩
      unfold E₀ c currentMarkPath
      change ChaosF.E F.E.f u (F.E.φ u L.I.a (Z i)).1=ChaosF.E F.E.f (RepulsiveChaos.tpClamp F.E.T u) (F.E.φ (RepulsiveChaos.tpClamp F.E.T u) L.I.a (Z i)).1
      rw [RepulsiveChaos.tpClamp_of_mem hU]
    have hBiasI : IntervalIntegrable (fun u=>((N:ℝ)-2) • A u-E₀ u) volume L.I.a t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      letI : IsFiniteMeasure (volume.restrict (Icc L.I.a t)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      exact Integrable.of_bound (((hAm.const_smul ((N:ℝ)-2)).aestronglyMeasurable).sub
        (hEcont.aestronglyMeasurable measurableSet_Icc)) B ((ae_restrict_mem measurableSet_Icc).mono (fun u hu=>hB' u ⟨hu.1,hu.2.trans ht.2⟩))
    have heq :
        (∫ u in L.I.a..t,charge N • ∑ k∈(Finset.univ.erase i).erase j,
          outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k u).1 -
          ChaosF.E F.E.f u (F.path L.I.a Z i u).1)=
        (∫ u in L.I.a..t,∑ k∈J,(g u (Z k)-A u))+(∫ u in L.I.a..t,((N:ℝ)-2) • A u-E₀ u) := by
      rw [←intervalIntegral.integral_add hIcent hBiasI]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have hU := hT u ⟨hu.1,hu.2.trans ht.2⟩
      have hk (k : Fin N) : g u (Z k)=charge N • outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k u).1 := by
        unfold g currentImpulseKernel currentMarkPath
        rw [RepulsiveChaos.tpClamp_of_mem hU]
        rfl
      dsimp only
      rw [←hJ,Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ, hJcard]
      simp_rw [hk]
      unfold E₀ Pred.path
      abel
    have hcentEq : (∫ u in L.I.a..t,∑ k∈J,(g u (Z k)-A u))=∑ k∈J,currentCenteredImpulse F L χ μ (Z i) (Z k) t := by
      rw [intervalIntegral.integral_finsetSum (fun k _=>hcent k)]
      rfl
    rw [heq,hcentEq]
    have hBias : ‖∫ u in L.I.a..t,((N:ℝ)-2) • A u-E₀ u‖≤B*L.I.h := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu=>hB' u ⟨(by
        rw [uIoc_of_le ht.1] at hu; exact hu.1.le),by
        rw [uIoc_of_le ht.1] at hu; exact hu.2.trans ht.2⟩)).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans hL.len) hB0
    exact (norm_add_le _ _).trans (add_le_add (le_csSup hWbd ⟨t,ht,rfl⟩) hBias)
  intro t ht
  have H := current_tcur_from_impulse F L χ hχ Z i j hF.env hF.two ha hb hL.order hL.len (W+B*L.I.h)
    (by positivity) hImp t ht
  exact (le_add_of_nonneg_right (mul_nonneg hh (norm_nonneg _))).trans H

end ChaosF.Proofs
