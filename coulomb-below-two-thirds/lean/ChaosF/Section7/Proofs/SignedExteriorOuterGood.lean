module
public import ChaosF.Section7.Proofs.SignedExteriorListEvent
public import ChaosF.Section7.Proofs.SignedOuterImpulseError
public import ChaosF.Section7.Proofs.SignedOuterFarGood
public import ChaosF.Section7.Proofs.SignedOuterBoxGood
public import ChaosF.Section6.Proofs.CoarseLaw

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1600000 in
/-- The exterior restoration price on the original coarse
product law. No probabilistic estimates or survivor list are assumed. -/
theorem signed_exterior_outer_good (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a A CΛ : ℝ)
    (hCf : 0 < Cf) (hcf : 0 < cf) (ha₀ : 0 < a) (hA : 0 < A) (hCΛ : 0 ≤ CΛ) (mΛ : ℕ) :
    ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∃ N₀ : ℕ,
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      (hN₀ : N₀ ≤ N) (hN : 16 ≤ N) (hCfN : Cf ≤ N)
      (hOuter : L.Outer) (hε : 0 < F.E.ε N) (hεr : F.E.ε N ≤ rr L/16)
      (Λ : ℝ) (hΛ : 1 ≤ Λ) (hΛU : Λ ≤ CΛ*logScale N^mΛ) (hL : L.Ok F Λ)
      (hpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/8)
      (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
      (hhsmall : Cf*L.I.h^2 ≤ 1/24)
      (hh₀ : L.I.h ≤ u₀) (hh₁ : L.I.h ≤ 1) (hhp : L.I.h ≤ pad/2) (hEnd : L.T'=F.θ),
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G ∧
        ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
          let E := signedSuffixEdges (F:=F) L A Z S
          (charge N/scRf N^2)*(∑ e∈E, ∑ d∈E.erase e, signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Z e-edgeCprime (F:=F) L χ Z e d)*edgeBprime (F:=F) L.I.a Z e d) e d) ≤
            C*logScale N^15*((N:ℝ)*scTau N^6*L.sq*ff N) := by
  classical
  obtain ⟨Cδ,hCδ,Nd,hOffset⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨Ck,hCk,Nk,hLaw⟩ := coarse_laws P hP Bs T pad Cf cf
  let K := 1+Ck
  have hK : 0 ≤ K := by unfold K; linarith
  obtain ⟨Cfar,hCfAr,Nf,hFar⟩ := signed_outer_far_good (a+2) K Cf cf (by linarith) hK
  obtain ⟨Nb,hBox⟩ := signed_outer_box_good T pad Cf cf K (a+2) hCf hcf hK (by linarith)
  obtain ⟨CE,uE,hCE,huE,hErr⟩ := signed_outer_impulse_error_four T pad Cf cf K Cδ Cfar hCf.le hcf hK hCδ.le hCfAr.le
  obtain ⟨C,uL,hC,huL,Nl,hList⟩ := signed_exterior_list_event T pad Cf cf K (a+2) A CΛ CE
    hCf.le hK (by linarith) hA hCΛ hCE.le mΛ 3
  refine ⟨8*C,min uL uE,by positivity,lt_min huL huE,max Nd (max Nk (max Nf (max Nb Nl))),?_⟩
  intro F N L χ hχ h hN₀ hN hCfN hOuter hε hεr Λ hΛ hΛU hL hpad hτsmall hscale hhsmall hh₀ hh₁ hhp hEnd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  let N := n+1
  let μ := F.hatLaw N L.I.a
  obtain ⟨hNd,hNk,hNf,hNb,hNl⟩ :
      Nd≤N ∧ Nk≤N ∧ Nf≤N ∧ Nb≤N ∧ Nl≤N := by
    simpa only [N,max_le_iff] using hN₀
  have hT : ChaosData T pad Cf cf F.E.f := by rw [←h.time]; exact h.env.data
  have hs : L.I.a∈Icc 0 T := ⟨h.ok.start.trans h.mem.1,
    (h.mem.2.trans h.ok.stop).trans_eq h.time⟩
  have hpad₀ := hT.pad_pos
  have hα : F.α∈paddedWindow F.E.T pad := ⟨by linarith [h.ok.start],by linarith [h.ok.order,h.ok.stop]⟩
  have ha : L.I.a∈paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.mem.2,h.ok.stop]⟩
  have hb : L.I.b∈paddedWindow F.E.T pad := ⟨ha.1.trans_le hL.order,by linarith [hL.suffix,hL.stop,h.ok.stop]⟩
  have hah : L.I.a+L.I.h∈paddedWindow F.E.T pad := by
    have hh : 0<L.I.h := by rw [hOuter.1]; unfold sch1 powScale; positivity
    exact ⟨by linarith [ha.1],by linarith [h.mem.2,h.ok.stop]⟩
  have hWin : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad :=
    fun t ht => ⟨ha.1.trans_le ht.1,ht.2.trans_lt hah.2⟩
  have hSuf : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad :=
    fun t ht => ⟨hb.1.trans_le ht.1,by linarith [ht.2,hL.stop,h.ok.stop]⟩
  obtain ⟨hprob,_,_,hd⟩ := hOffset F N L.I.a hNd h
  haveI : IsProbabilityMeasure μ := hprob
  have hμ := (hLaw F N L.I.a hNk h μ (Or.inl rfl)).2.2.2
  have hm : Measurable (F.hatDens N L.I.a) := by
    have hg := (od_slice_cont h.env.data ha).measurable
    have hp : Measurable F.P.ψ := by rw [h.prof]; exact hP.ψ.smooth.continuous.measurable
    have hfun : Measurable (fun zz : Phase×Pos =>
        F.P.ψ zz.2 * F.E.f L.I.a (zz.1.1-scRf N • zz.2,zz.1.2)) := by
      exact (hp.comp measurable_snd).mul (hg.comp (by fun_prop))
    exact (hfun.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  obtain ⟨Gf,hGf,hGF⟩ := hFar F L hNf P Bs T pad h hL hOuter ha hb hε χ hχ μ hμ
  obtain ⟨hGb,hTail⟩ := hBox hT L.I.a hs μ hμ N hNb (by omega)
  obtain ⟨Gl₀,hGl₀,hGL₀⟩ := hList L χ hχ P Bs h hNl hN hCfN hOuter hε μ hμ Λ hΛ hΛU hL
    hpad hτsmall hscale hhsmall ha hb hα h.ok.stop hWin hSuf (hh₀.trans (min_le_left _ _)) hh₁ hEnd false
  obtain ⟨Gl₁,hGl₁,hGL₁⟩ := hList L χ hχ P Bs h hNl hN hCfN hOuter hε μ hμ Λ hΛ hΛU hL
    hpad hτsmall hscale hhsmall ha hb hα h.ok.stop hWin hSuf (hh₀.trans (min_le_left _ _)) hh₁ hEnd true
  let Gbox : Set (Config N) := {Z | ∀ i, ‖Z i‖ ≤ (N:ℝ)}
  have haEq : a+2=(a+1)+1 := by ring
  rw [haEq] at hGf hGb hGl₀ hGl₁
  have hgFb : SampleGood (a+1) 1 (Measure.pi fun _ : Fin N => μ) (Gf∩Gbox) :=
    canon_inter_good h.two (a+1) _ Gf Gbox hGf hGb
  have hgL : SampleGood (a+1) 1 (Measure.pi fun _ : Fin N => μ) (Gl₀∩Gl₁) :=
    canon_inter_good h.two (a+1) _ Gl₀ Gl₁ hGl₀ hGl₁
  refine ⟨(Gf∩Gbox)∩(Gl₀∩Gl₁),canon_inter_good h.two a _ _ _ hgFb hgL,?_⟩
  intro Z hZ S hS
  have herr := hErr L χ hχ P Bs h hN hOuter hε hεr Λ hL ha hb hah
    (hh₀.trans (min_le_right _ _)) hh₁ hprob hm (fun w => (hd w).1.le) (fun w => (hd w).2.2.1)
    hμ Z hTail (hGF Z hZ.1.1)
  have ht₀ := hGL₀ Z hZ.2.1 hZ.1.2 (fun i => by simpa only [Nat.cast_ofNat] using herr i 4 (by decide)) S hS
  have ht₁ := hGL₁ Z hZ.2.2 hZ.1.2 (fun i => by simpa only [Nat.cast_ofNat] using herr i 4 (by decide)) S hS
  have hTup := signed_exterior_list_from_tuples (F:=F) L χ A Z S
  let Bp := charge N/scRf N^2
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  dsimp only at hTup ht₀ ht₁ ⊢
  refine (mul_le_mul_of_nonneg_left hTup hBp).trans ?_
  rw [←mul_assoc,mul_comm Bp (4*scTau N),mul_assoc,mul_add Bp]
  exact (mul_le_mul_of_nonneg_left (add_le_add ht₀ ht₁) (by positivity)).trans_eq (by ring)

end ChaosF.S7
