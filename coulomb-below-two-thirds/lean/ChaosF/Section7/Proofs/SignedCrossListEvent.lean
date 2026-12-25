module
public import ChaosF.Section7.Proofs.SignedCrossPhysicalGlue
public import ChaosF.Section7.Proofs.SignedCrossRepeatGood
public import ChaosF.Section7.Proofs.SignedCrossMassGood
public import ChaosF.Section7.Proofs.SignedCrossListFromTuples

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1800000 in
/-- The literal cross restoration price on a common geometric event.
Only the uniform per-receiver centering and clipping error remains an input. -/
theorem signed_cross_list_event (T pad Cf cf K a A CΛ CE : ℝ)
    (hCf : 0 ≤ Cf) (hK : 0 ≤ K) (ha₀ : 0 < a) (hA : 0 < A)
    (hCΛ : 0 ≤ CΛ) (hCE : 0 ≤ CE) (mΛ mE : ℕ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hN₀ : N₀ ≤ N) (hN : 16 ≤ N) (hCfN : Cf ≤ N)
      (hOuter : L.Outer) (hε : 0 < F.E.ε N)
      (μ : Measure Phase) [IsProbabilityMeasure μ]
      (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
      (Λ : ℝ) (hΛ : 1 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (hhsmall : Cf*L.I.h^2 ≤ 1/24)
      (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
      (hα : F.α∈paddedWindow F.E.T pad) (hθ : F.θ ≤ F.E.T)
      (hWin : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad)
      (hSuf : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
      (hh₀ : L.I.h ≤ u₀) (hh₁ : L.I.h ≤ 1),
      let Bp := charge N/scRf N^2
      let Q := Metric.closedBall (0:Phase) (N:ℝ)
      let B := outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N)
      let D := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-B x
      let X := fun i (Z : Config N) => signedKernelImpulse F L D (Z i)
      let M := fun i Z => ∫ z, X i Z z ∂μ
      let M' := fun i Z => ∫ z, rproj (T0 L) (Q.indicator (X i Z) z) ∂μ
      let bias := fun i Z =>
        ((∑ j∈Finset.univ.erase i, signedKernelImpulse F L B (Z i) (Z j))-signedFieldImpulse F L (Z i))+
          ((Finset.univ.erase i).card:ℝ) • M i Z
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧
        ∀ Z∈G, (∀ i, ‖Z i‖ ≤ (N:ℝ)) →
          (∀ i, (N:ℝ)*‖M' i Z-M i Z‖+3*‖M i Z‖+‖bias i Z‖ ≤ CE*logScale N^mE*L.sq) →
          ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          let E := signedSuffixEdges (F:=F) L A Z S
          Bp*(∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Z e d) e d) ≤
            C*logScale N^(mE+9)*((N:ℝ)*scTau N^4*L.sq*ff N) := by
  classical
  obtain ⟨Cn,u₀,hCn,hu₀,Nn,hNear⟩ := signed_cross_physical_near T pad Cf cf K (a+2) A CΛ
    hCf hK (by linarith) hA.le hCΛ mΛ
  obtain ⟨Cr,hCr,Nr,hRep⟩ := signed_cross_repeat_good T pad Cf cf K (a+2) A CΛ
    hCf hK (by linarith) hA hCΛ mΛ
  obtain ⟨Cm,hCm,Nm,hMass⟩ := signed_cross_mass_good T pad Cf cf A K (a+1) CΛ
    hCf hA.le hK (by linarith) hCΛ mΛ
  let B₀ := Cn+CE*(Cm+1)+Cr+Cn+(Cm+1)
  have hB₀ : 0 < B₀ := by unfold B₀; positivity
  refine ⟨8*B₀,u₀,by positivity,hu₀,max (max Nn Nr) Nm,?_⟩
  intro F N L χ hχ P Bs h hN₀ hN hCfN hOuter hε μ hprob hμ Λ hΛ hΛU hL hpad hτsmall hscale
    hhsmall ha hb hα hθ hWin hSuf hh₀ hh₁
  dsimp only
  have hΛ₀ : 0 ≤ Λ := by linarith
  obtain ⟨Gn,hGn,hGNear⟩ := hNear L χ hχ P Bs h
    ((le_max_left _ _).trans ((le_max_left _ _).trans hN₀)) hN hCfN hOuter hε μ hμ Λ hΛ hΛU hL
    hpad hτsmall hscale hhsmall ha hα hWin hSuf hh₀ hh₁
  obtain ⟨Gr,hGr,hGRep⟩ := hRep L χ hχ P Bs h
    ((le_max_right _ _).trans ((le_max_left _ _).trans hN₀)) hN hCfN hOuter hε μ hμ Λ hΛ₀ hΛU hL
    hpad hτsmall hscale ha hθ
  obtain ⟨Gm,hGm,hGMass⟩ := hMass L P Bs h ((le_max_right _ _).trans hN₀) hOuter Λ hΛ₀ hΛU hL
    hpad hτsmall hscale μ hμ
  have haEq : a+2=(a+1)+1 := by ring
  rw [haEq] at hGn hGr
  have hGrn : SampleGood (a+1) 1 (Measure.pi fun _ : Fin N => μ) (Gn∩Gr) :=
    canon_inter_good h.two (a+1) _ Gn Gr hGn hGr
  refine ⟨(Gn∩Gr)∩Gm,canon_inter_good h.two a _ _ _ hGrn hGm,?_⟩
  intro Z hZ hBox hErr S hS
  let Bp := charge N/scRf N^2
  let ℓ := logScale N
  let W₀ := (N:ℝ)*scTau N^3*ff N
  let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
  let Q := Metric.closedBall (0:Phase) (N:ℝ)
  let D := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-
    outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N) x
  let X := signedKernelImpulse F L D
  let E := CE*ℓ^mE
  let W := (Cm+1)*ℓ^6*W₀
  let Nw := Cn*ℓ^9*W₀
  let Rw := Cr*ℓ^9*W₀
  let w := signedCrossWeight (F:=F) L A Z S
  have hBox' (i : Fin N) : Z i∈Q := by simpa only [Q,Metric.mem_closedBall,dist_zero_right] using hBox i
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hLh : 0 < L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
  have hq : 0 < charge N := by unfold charge; positivity
  have hA' : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hLh)
  have hΓ : 1 ≤ scGam N := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hW₀ : 0 ≤ W₀ := by unfold W₀ ff scTau scRf powScale; positivity
  have hW : W₀ ≤ W := by
    refine le_mul_of_one_le_left hW₀ ?_
    exact (one_le_pow₀ hℓ : 1 ≤ ℓ^6).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hw (rev : Bool) (t : Fin 4 → Fin N) : 0 ≤ w rev t := by
    unfold w signedCrossWeight
    apply Finset.prod_nonneg
    intro j _
    have hp := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h (signed_suffix_subset hL)
      Z S hS hΛ₀ (signedCrossKind j)).1
    split_ifs <;> exact hp _ _
  have hCoeff : Nw+E*W+Rw+Nw+W ≤ (B₀*ℓ^(mE+9))*W₀ := by
    let d := mE+9
    have h₇ : ℓ^9 ≤ ℓ^d := pow_le_pow_right₀ hℓ (by omega)
    have h₄ : ℓ^6 ≤ ℓ^d := pow_le_pow_right₀ hℓ (by omega)
    have hₑ : ℓ^(mE+6) ≤ ℓ^d := pow_le_pow_right₀ hℓ (by omega)
    have hNw : Nw ≤ Cn*ℓ^d*W₀ := by unfold Nw; gcongr
    have hRw : Rw ≤ Cr*ℓ^d*W₀ := by unfold Rw; gcongr
    have hWw : W ≤ (Cm+1)*ℓ^d*W₀ := by unfold W; gcongr
    have hEw : E*W ≤ CE*(Cm+1)*ℓ^d*W₀ := by
      calc
        _ = CE*(Cm+1)*ℓ^(mE+6)*W₀ := by unfold E W; rw [pow_add]; ring
        _ ≤ _ := by gcongr
    exact (add_le_add (add_le_add (add_le_add (add_le_add hNw hEw) hRw) hNw) hWw).trans_eq
      (by unfold B₀ d; ring)
  have hroot (rev : Bool) : Bp*(∑ t∈I, w rev t*‖Jhat F L χ Z (t 0)‖) ≤
      (B₀*ℓ^(mE+9))*(W₀*L.sq) := by
    obtain ⟨C,hC,hCut,hLin,hHub,hFlag⟩ := hGNear Z hZ.1.1 hBox S hS rev
    have hZMass := hGMass Z hZ.2 S hS rev
    have hZMass' : Bp*(∑ t∈I, w rev t) ≤ W :=
      hZMass.trans (by unfold W; gcongr; linarith)
    have hroot' := signed_cross_physical_glue L χ hχ P Bs T pad Cf cf h ha hb hε Z S A rev Q hBox' μ C
      W₀ W Nw (Nw*L.sq^2) Rw Nw E hW (hW₀.trans hW) (by unfold Nw; positivity)
      (by unfold E; positivity) hA' hΓ (hw rev) hErr hZMass' hCut hLin hHub
    have hRp := hGRep Z hZ.1.2 S hS rev
    have hRp' : Bp*(∑ t∈I, w rev t*
        (∑ j ∈ (Finset.univ.image t).erase (t 0), min (T0 L)
          ‖Q.indicator (X (Z (t 0))) (Z j)‖)) ≤ Rw*L.sq := by
      simpa only [Set.indicator_of_mem (hBox' _)] using hRp
    have hh := hroot' hRp' hFlag
    exact hh.trans ((mul_le_mul_of_nonneg_right hCoeff hA'.le).trans_eq (by ring))
  let D₀ := ∑ t∈I, w false t*(‖Jhat F L χ Z (t 0)‖+‖Jhat F L χ Z (t 2)‖)
  let J := fun i => ‖Jhat F L χ Z i‖
  let E₀ := signedSuffixEdges (F:=F) L A Z S
  have hRe := signed_cross_reindex (F:=F) L A Z S true (fun i _ => J i)
  change (∑ t∈I,w false t*J (t 2))=∑ t∈I,w true t*J (t 0) at hRe
  have hD : Bp*D₀ ≤ 2*((B₀*ℓ^(mE+9))*(W₀*L.sq)) := by
    unfold D₀
    simp only [mul_add,Finset.sum_add_distrib,mul_left_comm (w false _),←Finset.mul_sum]
    change Bp*(∑ t∈I,w false t*J (t 0))+Bp*(∑ t∈I,w false t*J (t 2)) ≤ _
    rw [hRe]
    linarith [hroot false,hroot true]
  have hWgt (t : Fin 4→Fin N) : w false t =
      signedVisitRow (F:=F) L A Z S (t 0) (t 1)*signedVisitRow (F:=F) L A Z S (t 2) (t 3)*
        signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2) := by
    unfold w signedCrossWeight
    rw [Fin.prod_univ_three]
    change signedVisitRow (F:=F) L A Z S (t 0) (t 1)*
      signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)*
      signedVisitRow (F:=F) L A Z S (t 2) (t 3) = _
    ring
  have hCross : (∑ e∈E₀, ∑ d∈E₀.erase e, signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Z e d) e d) ≤
      4*scTau N*D₀ := by
    simpa only [D₀,hWgt] using signed_cross_list_from_tuples (F:=F) L χ A Z S
  calc
    _ ≤ Bp*(4*scTau N*D₀) := mul_le_mul_of_nonneg_left hCross hBp
    _ = (4*scTau N)*(Bp*D₀) := by ring
    _ ≤ (4*scTau N)*(2*((B₀*ℓ^(mE+9))*(W₀*L.sq))) :=
      mul_le_mul_of_nonneg_left hD (by unfold scTau powScale; positivity)
    _ = _ := by unfold W₀; ring

end ChaosF.S7
