module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedPhysicalErrorBudget
public import ChaosF.Section7.Proofs.SignedCoarseVectorBias
public import ChaosF.Section7.Proofs.SignedCoarseBiasScale
public import ChaosF.Section7.Proofs.SignedPairSecond
public import ChaosF.Section7.Proofs.SignedNearMomentScale
public import ChaosF.Section7.Proofs.SignedKernelMomentsIntegrable
public import ChaosF.Section7.Proofs.SignedDensityMoment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs RepulsiveChaos Classical
open scoped ENNReal

set_option maxHeartbeats 1500000 in
/-- The true near mean, clipping and boxing correction, and the centered
far row give the required uniform placement error at the outer scale. -/
theorem signed_outer_impulse_error_four (T pad Cf cf K Cδ Cfar : ℝ)
    (hCf : 0 ≤ Cf) (hcf : 0 < cf) (hK : 0 ≤ K) (hCδ : 0 ≤ Cδ) (hCfAr : 0 ≤ Cfar) :
    ∃ CE u₀ : ℝ, 0 < CE ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
        (P : Prof) (Bs : ℕ → ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
        (hN : 16 ≤ N) (hOuter : L.Outer) (hε : 0 < F.E.ε N) (hεr : F.E.ε N ≤ rr L/16)
        (Λ : ℝ) (hL : L.Ok F Λ) (ha : L.I.a∈paddedWindow F.E.T pad)
        (hb : L.I.b∈paddedWindow F.E.T pad) (hah : L.I.a+L.I.h∈paddedWindow F.E.T pad)
        (hh₀ : L.I.h ≤ u₀) (hh₁ : L.I.h ≤ 1)
        (hprob : IsProbabilityMeasure (F.hatLaw N L.I.a))
        (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
        (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ Cδ*scRf N*F.E.f L.I.a w)
        (hμ : F.hatLaw N L.I.a ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
        (Z : Config N),
        let μ := F.hatLaw N L.I.a
        let Q := Metric.closedBall (0:Phase) (N:ℝ)
        let B := outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N)
        let D := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-B x
        let X := fun i => signedKernelImpulse F L D (Z i)
        let Y := fun i => signedKernelImpulse F L B (Z i)
        let M := fun i => ∫ z, X i z ∂μ
        let M' := fun i => ∫ z, rproj (T0 L) (Q.indicator (X i) z) ∂μ
        let bias := fun i =>
          ((∑ j∈Finset.univ.erase i, Y i (Z j))-signedFieldImpulse F L (Z i))+
            ((Finset.univ.erase i).card:ℝ) • M i
        (N:ℝ)*scGam N*μ.real Qᶜ ≤ 1 →
        (∀ i, ‖∑ j∈Finset.univ.erase i, (Y i (Z j)-∫ z, Y i z ∂μ)‖ ≤ Cfar*L.sq) →
        ∀ (i : Fin N) (m : ℕ), m ≤ 4 →
          (N:ℝ)*‖M' i-M i‖+(m:ℝ)*‖M i‖+‖bias i‖ ≤ CE*logScale N^3*L.sq := by
  obtain ⟨Cv,u₀,hCv,hu₀,hVar⟩ := signed_kernel_second_uniform T pad Cf cf
  let ρ := RepulsiveChaos.rhoBound Cf cf
  let Bv := RepulsiveChaos.ballVol
  let Fc := Cδ*(ρ*(3*Bv)+1)+2*(3*Bv*ρ+2*Cf)
  let Vc := 8*K*Cv
  let CE := 3*Vc+4+Cfar+Fc
  have hρ : 0 ≤ ρ := RepulsiveChaos.rhoBound_nonneg (cd:=cf) hCf
  have hBv : 0 ≤ Bv := measureReal_nonneg
  have hFc : 0 ≤ Fc := by unfold Fc; positivity
  have hVc : 0 ≤ Vc := by unfold Vc; positivity
  refine ⟨CE,u₀,by unfold CE; positivity,hu₀,?_⟩
  intro F N L χ hχ P Bs h hN hOuter hε hεr Λ hL ha hb hah hh₀ hh₁ hprob hm hn hr hμ Z
  dsimp only
  intro hBox hFar i m hm₀
  let μ := F.hatLaw N L.I.a
  let μ₀ := RepulsiveChaos.markLaw F.E.f L.I.a
  let Q := Metric.closedBall (0:Phase) (N:ℝ)
  let y := signedNearRadius N
  let B := outForce χ F.E.ζ (F.E.ε N) y
  let U := outForce χ F.E.ζ (F.E.ε N) (rr L)
  let D := fun x => U x-B x
  let X := signedKernelImpulse F L D (Z i)
  let Y := signedKernelImpulse F L B (Z i)
  let V := signedKernelImpulse F L U (Z i)
  let s := L.sq
  let ℓ := logScale N
  let q := charge N
  haveI : IsProbabilityMeasure μ := hprob
  haveI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts h.env.data.toDensData L.I.a ha).1
  have hN₁ : 1 ≤ N := by omega
  have hq : 0 < q := by unfold q charge; positivity
  have hh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hq hh)
  have hΓ : 1 ≤ scGam N := Real.one_le_rpow (by exact_mod_cast hN₁) (by norm_num [eta])
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₃ : 1 ≤ ℓ^3 := one_le_pow₀ hℓ
  obtain ⟨hd,hd₁,hdh,hdy,hy,_⟩ := signed_near_scale_bounds L hOuter hN
  have hU (u) : ‖D u‖ ≤ ‖U u‖ := (signed_near_kernel hχ h.env.cut hε hd hdy u).1
  have hUm : Measurable U := xt_out_meas hχ h.env.cut hε _
  have hBm : Measurable B := xt_out_meas hχ h.env.cut hε _
  have hDm : Measurable D := hUm.sub hBm
  have hDb (u) : ‖D u‖ ≤ 16/(rr L)^2 := (hU u).trans (xt_out_le hχ h.env.cut hε hd u).2
  obtain ⟨hXm,hXi,hX₂⟩ := signed_kernel_moments_integrable L P Bs T pad Cf cf h hL ha hb hh D hDm _
    (by positivity) hDb μ (Z i)
  obtain ⟨_,_,hX₂₀⟩ := signed_kernel_moments_integrable L P Bs T pad Cf cf h hL ha hb hh D hDm _
    (by positivity) hDb μ₀ (Z i)
  obtain ⟨_,hYi,_⟩ := signed_kernel_moments_integrable L P Bs T pad Cf cf h hL ha hb hh B hBm _
    (by positivity) (fun u => (xt_out_le hχ h.env.cut hε hy u).2) μ (Z i)
  obtain ⟨_,hVi,_⟩ := signed_kernel_moments_integrable L P Bs T pad Cf cf h hL ha hb hh U hUm _
    (by positivity) (fun u => (xt_out_le hχ h.env.cut hε hd u).2) μ (Z i)
  have hM := signed_moment_of_domination μ μ₀ K hK hμ (fun z => ‖X z‖^2) hX₂₀ (fun _ => sq_nonneg _)
  have hMz := hVar L χ hχ D hU P Bs h Λ hL ha hah hε hd hd₁ hdh hh₀ hh₁ (Z i)
  have hScale := (signed_near_moment_scale L hOuter h.two K Cv hK hCv).2.1
  have hVar' : (N:ℝ)*(∫ z, ‖X z‖^2 ∂μ) ≤ (Vc*ℓ^3)*s^2 := by
    refine (mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left hMz hK)) (Nat.cast_nonneg _)).trans ?_
    convert hScale using 1 <;> (try unfold Vc) <;> ring
  have hEq (z : Phase) : X z+Y z=V z := by
    have hW : uIcc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := by
      rw [uIcc_of_le hL.order]
      exact fun t ht => ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩
    have hi (r : ℝ) :
        let Kt := fun t => q • outForce χ F.E.ζ (F.E.ε N) r
          ((F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1)
        IntervalIntegrable Kt volume L.I.a L.I.b ∧
          IntervalIntegrable (fun t => ((L.I.b-t)/L.I.h) • Kt t) volume L.I.a L.I.b := by
      let Kt := fun t => q • outForce χ F.E.ζ (F.E.ε N) r
          ((F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a z).1)
      have hc := pi_core_continuous h.env.cut hε
      have hOut : Continuous (outForce χ F.E.ζ (F.E.ε N) r) := by
        unfold outForce RepulsiveChaos.radialForce
        exact hc.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hc)
      have hφ (w : Phase) : ContinuousOn (fun t => (F.E.φ t L.I.a w).1) (uIcc L.I.a L.I.b) :=
        (show ContinuousOn (fun t => F.E.φ t L.I.a w) (uIcc L.I.a L.I.b) from fun t ht =>
          (h.env.flow.deriv L.I.a ha t (hW ht) w).continuousAt.continuousWithinAt).fst
      have hc' : ContinuousOn Kt (uIcc L.I.a L.I.b) :=
        (continuous_const_smul _).comp_continuousOn (hOut.comp_continuousOn ((hφ _).sub (hφ _)))
      exact ⟨hc'.intervalIntegrable,
        (((continuous_const.sub continuous_id).div_const _).continuousOn.smul hc').intervalIntegrable⟩
    have hj := signed_kernel_impulse_diff (F:=F) L U B (Z i) z (hi (rr L)) (hi y)
    change X z=V z-Y z at hj
    rw [hj,sub_add_cancel]
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hBias := signed_coarse_vector_bias L P Bs T pad Cf cf h hL hh ha hb χ hχ hε hd hεr
    (Z i) (Cδ*scRf N) (mul_nonneg hCδ hR) hprob hm hn hr hVi
  have hcard : ((Finset.univ.erase i).card:ℝ)=(N:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub hN₁]
    norm_num
  obtain ⟨hRs,hrs,hqs⟩ := signed_coarse_bias_scale L hOuter hN₁
  have hNq := (coarse_scale_bounds N h.two).2.2.2.2.2.2.1
  have hnq : 0 ≤ ((N:ℝ)-1)*q ∧ ((N:ℝ)-1)*q ≤ 1 := by
    have hNp : (1:ℝ) ≤ N := by exact_mod_cast hN₁
    exact ⟨mul_nonneg (by linarith) hq.le,by nlinarith⟩
  have hBias' : ‖((Finset.univ.erase i).card:ℝ) • (∫ z, (X z+Y z) ∂μ)-signedFieldImpulse F L (Z i)‖ ≤ Fc*s := by
    simp_rw [hEq]
    rw [hcard]
    refine hBias.trans ?_
    have hBbound : L.I.h*(Cδ*scRf N*(ρ*(3*Bv)+1)+(3*Bv*ρ+2*Cf)*(rr L+q)) ≤ Fc*s := by
      calc
        _ = (Cδ*(ρ*(3*Bv)+1))*(L.I.h*scRf N)+
            (3*Bv*ρ+2*Cf)*(L.I.h*rr L+L.I.h*q) := by ring
        _ ≤ (Cδ*(ρ*(3*Bv)+1))*s+(3*Bv*ρ+2*Cf)*(s+s) :=
          add_le_add (mul_le_mul_of_nonneg_left hRs (by positivity))
            (mul_le_mul_of_nonneg_left (add_le_add hrs hqs) (by positivity))
        _ = _ := by unfold Fc; ring
    calc
      _ = (((N:ℝ)-1)*q)*(L.I.h*(Cδ*scRf N*(ρ*(3*Bv)+1)+(3*Bv*ρ+2*Cf)*(rr L+q))) := by ring
      _ ≤ (((N:ℝ)-1)*q)*(Fc*s) := mul_le_mul_of_nonneg_left hBbound hnq.1
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hFc hs.le) hnq.2
  have hE := signed_physical_error_budget hN₁ μ Q Metric.isClosed_closedBall.measurableSet s (scGam N) hs hΓ
    Z i X Y (signedFieldImpulse F L (Z i)) hXm hXi hX₂ hYi m (Vc*ℓ^3) 1 Cfar Fc
    (mul_nonneg hVc (by linarith)) hVar' hBox (hFar i) hBias'
  have hmR : (m:ℝ) ≤ 4 := by exact_mod_cast hm₀
  have hE' : Vc*ℓ^3+1+(m:ℝ)*((Vc*ℓ^3+1)/2)+Cfar+Fc ≤ CE*ℓ^3 := by
    have hC : 0 ≤ (Vc*ℓ^3+1)/2 := by positivity
    have he : (m:ℝ)*((Vc*ℓ^3+1)/2) ≤ 4*((Vc*ℓ^3+1)/2) :=
      mul_le_mul_of_nonneg_right hmR hC
    unfold CE
    nlinarith [mul_nonneg hVc (sub_nonneg.mpr hℓ₃),mul_nonneg hCfAr (sub_nonneg.mpr hℓ₃),
      mul_nonneg hFc (sub_nonneg.mpr hℓ₃)]
  exact hE.trans (mul_le_mul_of_nonneg_right hE' hs.le)

/-- The outer placement error for the lists with up to three edges. -/
theorem signed_outer_impulse_error (T pad Cf cf K Cδ Cfar : ℝ)
    (hCf : 0 ≤ Cf) (hcf : 0 < cf) (hK : 0 ≤ K) (hCδ : 0 ≤ Cδ) (hCfAr : 0 ≤ Cfar) :
    ∃ CE u₀ : ℝ, 0 < CE ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
        (P : Prof) (Bs : ℕ → ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
        (hN : 16 ≤ N) (hOuter : L.Outer) (hε : 0 < F.E.ε N) (hεr : F.E.ε N ≤ rr L/16)
        (Λ : ℝ) (hL : L.Ok F Λ) (ha : L.I.a∈paddedWindow F.E.T pad)
        (hb : L.I.b∈paddedWindow F.E.T pad) (hah : L.I.a+L.I.h∈paddedWindow F.E.T pad)
        (hh₀ : L.I.h ≤ u₀) (hh₁ : L.I.h ≤ 1)
        (hprob : IsProbabilityMeasure (F.hatLaw N L.I.a))
        (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
        (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ Cδ*scRf N*F.E.f L.I.a w)
        (hμ : F.hatLaw N L.I.a ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
        (Z : Config N),
        let μ := F.hatLaw N L.I.a
        let Q := Metric.closedBall (0:Phase) (N:ℝ)
        let B := outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N)
        let D := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-B x
        let X := fun i => signedKernelImpulse F L D (Z i)
        let Y := fun i => signedKernelImpulse F L B (Z i)
        let M := fun i => ∫ z, X i z ∂μ
        let M' := fun i => ∫ z, rproj (T0 L) (Q.indicator (X i) z) ∂μ
        let bias := fun i =>
          ((∑ j∈Finset.univ.erase i, Y i (Z j))-signedFieldImpulse F L (Z i))+
            ((Finset.univ.erase i).card:ℝ) • M i
        (N:ℝ)*scGam N*μ.real Qᶜ ≤ 1 →
        (∀ i, ‖∑ j∈Finset.univ.erase i, (Y i (Z j)-∫ z, Y i z ∂μ)‖ ≤ Cfar*L.sq) →
        ∀ (i : Fin N) (m : ℕ), m ≤ 3 →
          (N:ℝ)*‖M' i-M i‖+(m:ℝ)*‖M i‖+‖bias i‖ ≤ CE*logScale N^3*L.sq := by
  obtain ⟨CE,u₀,hCE,hu₀,h⟩ :=
    signed_outer_impulse_error_four T pad Cf cf K Cδ Cfar hCf hcf hK hCδ hCfAr
  refine ⟨CE,u₀,hCE,hu₀,?_⟩
  intro F N L χ hχ P Bs hs hN hOuter hε hεr Λ hL ha hb hah hh₀ hh₁ hprob hm hn hr hμ Z
  dsimp only
  intro hBox hFar i m hm₃
  exact h L χ hχ P Bs hs hN hOuter hε hεr Λ hL ha hb hah hh₀ hh₁ hprob hm hn hr hμ Z
    hBox hFar i m (hm₃.trans (by decide))

end ChaosF.S7
