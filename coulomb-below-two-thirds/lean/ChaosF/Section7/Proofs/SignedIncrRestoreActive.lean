module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProfiles
public import ChaosF.Section7.Proofs.SignedIncrRestoreRealProduct
public import ChaosF.Section7.Proofs.SignedIncrRestoreWitness
public import ChaosF.Section7.Proofs.SignedIncrRestorePairBounds
public import ChaosF.Section7.Proofs.SignedIncrRestoreZero
public import ChaosF.Section7.Proofs.SignedIncrRestoreOrdinaryMajorant
public import ChaosF.Section7.Proofs.SignedIncrRestoreClassPrice
public import ChaosF.Section7.Proofs.SignedIncrRestoreMassPrice

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

set_option maxHeartbeats 750000 in
theorem signed_restore_active (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (Cf B₀ : ℝ)
    (hCf : 0 < Cf) (hB₀ : 0 ≤ B₀) :
    ∃ K C' : ℝ, 0 < K ∧ 0 < C' ∧
    ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ ΛL : ℝ} (hL : L.Ok F ΛL) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : K*(scTau N*T0 L) ≤ scRf N/16)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (hΓ : 250/gz 2 N ≤ 1)
      (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
      (hVU : scYv N ≤ scUv N) (hb : 0 < scBf N) (hb₁ : scBf N ≤ 1)
      (hspace : 8*scRf N ≤ scBf N) (hvel : 2*Cf*scTau N ≤ scBf N/4)
      (hε : 0 < F.E.ε N) (hερ : F.E.ε N ≤ scRho N) (hρ : scRho N ≤ scRf N/2)
      (hg₁ : 1 ≤ gz 2 N) (hgE : gz 2 N ≤ scRf N/(F.E.ε N))
      (hbudget : 250000/gz 2 N*Λ ≤ 1)
      (hbudget' : (4320*max 0 (Bs 1))*(250000/gz 2 N*Λ) ≤ 1/4)
      (A : ℝ) (hA : 8 ≤ A) (Zh : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
      (M : Fin n → Fin N × Fin N) (hM : SignMatch F L χ A Λ Zh S M)
      (ξ : Fin N → Pos) (S₁ : Finset (Fin n))
      (hwitness : ∀ e∈S₁, ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧
        0 < F.mult L.I.a (shift Zh η) (M e).1 (M e).2)
      (C₁ C₂ : Fin n → Finset (Fin n)) (hC : ∀ e∈S₁, C₁ e ⊆ C₂ e)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (μ ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (hμ : ∀ e∈S₁, μ e = volume.withDensity (g e))
      (hB : ∀ i x, g i x ≤ ENNReal.ofReal B₀) (hgS : ∀ i x, 1 < ‖x‖ → g i x = 0),
      let w e d := C'*logScale N*(charge N/scRf N^2*(gz 2 N*cpair F L χ Zh M e d+
        scRf N/(F.E.ε N)*((dpair F L χ Zh M e-cpair F L χ Zh M e d)*bpair F L.I.a Zh M e d)))
      (∫ ω, ∏ e ∈ S₁, |Xinc F L χ Zh M ξ (C₁ e) ω e-Xinc F L χ Zh M ξ (C₂ e) ω e|
          ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤
        ∏ e ∈ S₁, ∑ d ∈ ((C₂ e \ C₁ e).erase e), w e d := by
  obtain ⟨K₀,hK₀,hprod⟩ := signed_restore_six_product Cf hCf.le
  obtain ⟨C₀,hC₀,hOrd⟩ := signed_restore_ordinary_majorant Bs
  obtain ⟨C₃,hC₃,hMix⟩ := signed_restore_fine_majorant P.φ hP.φ Cf hCf.le Bs
  obtain ⟨Lφ,hLφ⟩ := signed_restore_cutoff_lip P.φ hP.φ
  obtain ⟨Lχ,hLχ⟩ := signed_restore_cutoff_lip P.χ hP.χ
  obtain ⟨Lω,hLω⟩ := frozen_speed_switch_lip P hP
  let Q := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
  let P₀ := 3000*max 0 (Bs 1)+728
  let V₀ := (Lχ:ℝ)*(162000+8400*(Lφ:ℝ))
  let K := 2*(1+K₀+Q+(1+Real.exp (max 1 Cf)))
  let T₀ := 3*(V₀*C₀*Q)+2*C₀*Q+(C₃*Q)*(1+P₀)
  let B₁ := 21504*B₀*Cf
  let C' := B₁*T₀+1
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hP₀ : 0 ≤ P₀ := by unfold P₀; positivity
  have hV₀ : 0 ≤ V₀ := by unfold V₀; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hT₀ : 0 ≤ T₀ := by unfold T₀; positivity
  refine ⟨K,C',by unfold K; positivity,by unfold C'; positivity,?_⟩
  intro F N n L χ T pad cf h Λ ΛL hL hOut hτ hτs hR hRτ hsmall hexp hgeom hΓ hf hy hu
    hVU hb hb₁ hspace hvel hε hερ hρ hg₁ hgE hbudget hbudget' A hA Zh S hS M hM ξ S₁
    hwitness C₁ C₂ hC g hg hp μ ν _ _ hμ hB hgS
  classical
  let s := L.I.a
  let R := scRf N
  let ε := F.E.ε N
  let lg := logScale N
  let p := fun e => e∈S₁
  let wgt e d := C'*lg*(charge N/R^2*(gz 2 N*cpair F L χ Zh M e d+
    R/ε*((dpair F L χ Zh M e-cpair F L χ Zh M e d)*bpair F s Zh M e d)))
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hφF : LipschitzWith Lφ F.P.φ := h.prof.symm ▸ hLφ
  have hχF : LipschitzWith Lχ F.P.χ := h.prof.symm ▸ hLχ
  have hωF : LipschitzWith Lω F.P.ω := h.prof.symm ▸ hLω
  have hτT : 0 ≤ scTau N*T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hs₀ : 2*K₀*scTau N*T0 L ≤ scRf N := by
    have hh := mul_le_mul_of_nonneg_right (show 2*K₀ ≤ K by unfold K; nlinarith [Real.exp_pos (max 1 Cf),hQ]) hτT
    rw [←mul_assoc] at hh
    exact hh.trans (hsmall.trans (by linarith))
  have hs₁ : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N := by
    have hh := mul_le_mul_of_nonneg_right (show 2*(1+Real.exp (max 1 Cf)) ≤ K by
      unfold K; nlinarith [Real.exp_pos (max 1 Cf),hK₀,hQ]) hτT
    rw [←mul_assoc] at hh
    exact hh.trans (hsmall.trans (by linarith))
  have hs₂ : 2*Q*(scTau N*T0 L) ≤ scRf N/2 := by
    exact ((mul_le_mul_of_nonneg_right (show 2*Q ≤ K by unfold K; nlinarith [hK₀,hQ,Real.exp_pos (max 1 Cf)])
      hτT).trans hsmall).trans (by linarith)
  have hrF : R ≤ scYf N := by linarith
  have hrV : R ≤ scYv N := by linarith
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hlg : 0 ≤ lg := zero_le_one.trans (RepulsiveChaos.StepRest.step_logScale_one_le h.two)
  choose η hη hm using fun e : {e // p e} => hwitness e e.property
  have hrows (e : {e // p e}) := signed_restore_witness_rows L χ P Bs T pad Cf cf A Λ h hpF hL
    Zh S hS M hM e (η e) (hη e) (hm e) hexp hR hτ hf hy hu hbudget hbudget' hs₂
  let E (e : Fin n) := ((C₂ e \ C₁ e).erase e)
  let D (e : {e // p e}) := dpair F L χ Zh M e
  let Δ (e : {e // p e}) := ∑ d ∈ E e,cpair F L χ Zh M e d
  let B (e : {e // p e}) := ∑ d ∈ E e,bpair F s Zh M e d
  let l (e : {e // p e}) := P₀*R*B e
  let J (e : {e // p e}) := {t ∈ Icc L.I.b L.T' | ‖(F.rel s Zh (M e).1 (M e).2 t).1‖ ≤ 7*R}
  let u (e : {e // p e}) := min 1 ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖
  let c (e : {e // p e}) := charge N*(3*Cf*u e)
  let m (e : {e // p e}) := V₀*gz 2 N*B e
  let W (e : {e // p e}) := Q*Δ e+(Q*D e-Q*Δ e)*(l e/ε)
  let P₁ (e : {e // p e}) := C₀*lg*(Q*D e)
  let P₂ (e : {e // p e}) := C₀*lg*(2*Q*Δ e)
  let P₃ := C₃*lg
  have hPair (e : {e // p e}) := signed_restore_pair_bounds L χ P Bs T pad Cf cf h hpF hL hOut
    A hA Zh M hM.matching hM.nonadj (η e) (hη e) e (hm e) (C₁ e) (C₂ e) (hC e e.property)
    (hrows e).1 (hrows e).2.1 hL.em_mem hR hτ hexp hΓ hs₁ hrF hrV hVU Lφ Lχ hφF hχF
  have hD e : 0 ≤ D e := (hPair e).1.trans (hPair e).2.1
  have hΔ e : 0 ≤ Δ e := (hPair e).1
  have hB' e : 0 ≤ B e := (hPair e).2.2.1
  have hl e : 0 ≤ l e := mul_nonneg (mul_nonneg hP₀ hR.le) (hB' e)
  have hW e : 0 ≤ W e := add_nonneg (mul_nonneg hQ (hΔ e)) (mul_nonneg
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hPair e).2.1 hQ)) (div_nonneg (hl e) hε.le))
  choose H₁ hH₁ hn₁ hOrd₁ hMass₁ using fun e : {e // p e} => hOrd F N h.two h.env.beta h.env.cut hε hερ
    h.ok.smoothed (Q*D e) (mul_nonneg hQ (hD e))
  choose H₂ hH₂ hn₂ hOrd₂ hMass₂ using fun e : {e // p e} => hOrd F N h.two h.env.beta h.env.cut hε hερ
    h.ok.smoothed (2*Q*Δ e) (mul_nonneg (mul_nonneg (by norm_num) hQ) (hΔ e))
  choose H₃ hH₃ hn₃ hMix₃ hMass₃ using fun e : {e // p e} => hMix F N h.two h.env.beta h.env.cut
    h.env.core hε hερ h.ok.smoothed (l e) (Q*D e) (Q*Δ e) (hl e)
    (mul_nonneg hQ (hΔ e)) (mul_le_mul_of_nonneg_left (hPair e).2.1 hQ)
  have hfast (e : {e // p e}) : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖ := (hM.visit e).2.1
  have hwin (e : {e // p e}) := signed_incr_coarse_window s Zh P Bs T pad Cf cf h (M e).1 (M e).2
    L.I.b L.T' (7*R) hL.order hL.stop (by positivity) (by linarith [hfast e]) (by linarith [hfast e])
  have hv (e : {e // p e}) : volume (J e) ≤ ENNReal.ofReal (56*R/u e) := by
    have hsubset : J e ⊆ Icc L.I.b L.T' := fun _ z => z.1
    have hh := (hwin e).2.2
    rw [Measure.restrict_apply (hwin e).2.1,Set.inter_eq_left.mpr hsubset] at hh
    unfold u
    convert hh using 1 <;> ring
  have hActive := hprod L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hs₀ hexp hgeom Zh M hM.matching ξ p
    (fun e => (hrows e).2.2.1) g hg hp μ ν (fun e => hμ e e.property) (ENNReal.ofReal B₀) hB hgS
    (fun e => C₁ e) (fun e => C₂ e) J (fun e => (hwin e).2.1) (fun _ _ ht => ht.1)
    H₁ H₂ H₃ hH₁ hH₂ hH₃ (fun e => ENNReal.ofReal (c e)) (fun e => ENNReal.ofReal (m e))
    (fun e => ENNReal.ofReal (W e)) (fun e => ENNReal.ofReal (P₁ e)) (fun e => ENNReal.ofReal (P₂ e))
    (fun _ => ENNReal.ofReal P₃) hMass₁ hMass₂ hMass₃
  let f (e : Fin n) (ω : Fin n → Pos × Pos) := |Xinc F L χ Zh M ξ (C₁ e) ω e-Xinc F L χ Zh M ξ (C₂ e) ω e|
  let Wgt (e : Fin n) := ∑ d∈E e,wgt e d
  have hWgt (e : Fin n) : 0 ≤ Wgt e := by
    apply Finset.sum_nonneg
    intro d hd
    exact mul_nonneg (mul_nonneg (by unfold C'; positivity) hlg)
      (mul_nonneg (by positivity) (signed_restore_price_nonneg L χ Zh M hM.matching e d
        (Finset.ne_of_mem_erase hd).symm))
  dsimp only
  change (∫ ω,∏ e∈S₁,f e ω ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤ ∏ e∈S₁,Wgt e
  apply signed_restore_real_product _ S₁ f Wgt (fun _ _ _ => abs_nonneg _) (fun e _ => hWgt e)
  have huniv : @Finset.univ {i : Fin n // i ∈ S₁} (Finset.Subtype.fintype S₁) =
      @Finset.univ {i : Fin n // i ∈ S₁} (Subtype.fintype p) := by ext; simp
  simp_rw [huniv]
  refine (hActive ?_).trans ?_
  · intro ω e
    let Z := freeze M (C₁ e) e (glue M ξ ω)
    let Z' := freeze M (C₂ e) e (glue M ξ ω)
    have hZu : ∀ k, ‖Z k‖ ≤ 1 := signed_incr_frozen_unit M ξ (C₁ e) ω e
    have hZ'u : ∀ k, ‖Z' k‖ ≤ 1 := signed_incr_frozen_unit M ξ (C₂ e) ω e
    obtain ⟨ha,hb',hm',hTime⟩ := (hPair e).2.2.2.2 ξ ω
    have hv' : 2*Cf*scTau N ≤ scBf N/2 := by linarith
    have hshift (t : ℝ) (ht : t ∈ Icc L.I.b L.T') := hTime t ht
    have hcap : Q*D e ≤ R/2 := (hrows e).2.2.2
    have heq (t : ℝ) (ht : t ∈ Icc L.I.b L.T') := (hshift t ht).1
    have hsh (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :=
      And.intro ((hshift t ht).2.2.1.trans hcap)
        (And.intro ((hshift t ht).2.2.2.1.trans hcap)
          (And.intro (hshift t ht).2.2.2.1 (hshift t ht).2.1))
    have hforce (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
        let x := (F.dz s (shift Zh Z) (M e).1 (M e).2 t).1
        let y := (F.dz s (shift Zh Z') (M e).1 (M e).2 t).1
        let q := Qhat F L χ Zh (shift Zh Z) (M e).1 (M e).2 t
        let r := Qhat F L χ Zh (shift Zh Z') (M e).1 (M e).2 t
        let D' := fineK F.E F.Kt N
        ‖D' (x+q)-D' x‖ ≤ H₁ e (x+q)+H₁ e x ∧
        ‖D' (x+q)-D' (x+r)‖ ≤ H₂ e (x+q)+H₂ e (x+r) := by
      dsimp only
      exact ⟨hOrd₁ e _ _ (by simpa only [add_sub_cancel_left] using (hshift t ht).2.2.1),
        hOrd₂ e _ _ (by simpa only [add_sub_add_left_eq_sub] using (hshift t ht).2.2.2.2)⟩
    have hh := signed_restore_time_envelope L χ Zh P Bs T pad Cf cf h hpF hL (M e).1 (M e).2
      Z Z' hZu hZ'u Lω hωF hexp hR hb hb₁ hspace hv' (hfast e) hερ hρ
      (H₁ e) (H₂ e) (H₃ e) (hn₁ e) (hn₂ e) (hn₃ e) (hH₃ e)
      (m e) (Q*D e) (W e) (l e) (hW e) (hMix₃ e)
      (hwin e).2.1 ha hb' hm' heq hsh hforce
    simpa only [Xinc,c,ENNReal.ofReal_mul hq] using hh
  · apply Finset.prod_le_prod
    intro e _
    have hu' : 0 < u e := (hwin e).1
    have hm' : 0 ≤ m e := mul_nonneg (mul_nonneg hV₀ (zero_le_one.trans hg₁)) (hB' e)
    have h₁p : 0 ≤ P₁ e := mul_nonneg (mul_nonneg hC₀.le hlg) (mul_nonneg hQ (hD e))
    have h₂p : 0 ≤ P₂ e := mul_nonneg (mul_nonneg hC₀.le hlg) (mul_nonneg (mul_nonneg (by norm_num) hQ) (hΔ e))
    have h₃p : 0 ≤ P₃ := by unfold P₃; positivity
    have hMass := signed_restore_mass_price R (u e) (charge N) Cf B₀ B₀ (m e) (W e) (P₁ e) (P₂ e) P₃
      hR hu' hq hCf.le hB₀ hm' (hW e) h₁p h₂p h₃p hB₀ le_rfl
    have hClass := signed_restore_class_price (E e) (fun d => bpair F s Zh M e d)
      (fun d => cpair F L χ Zh M e d) (gz 2 N) R ε (D e) Q V₀ P₀ C₀ C₃ lg
      hg₁ hR hε hgE hQ hV₀ hP₀ hC₀.le hC₃ hlg
      (fun d _ => signed_bpair_nonneg F s Zh M e d)
      (fun d hd => (signed_cpair_bounds F L χ Zh M hM.matching (Finset.ne_of_mem_erase hd).symm).1)
      (hPair e).2.2.2.1 (hPair e).2.1
    have hPrice : B₁*(charge N/R^2)*(m e*P₁ e+P₂ e+W e*P₃) ≤ Wgt e := by
      refine (mul_le_mul_of_nonneg_left hClass (by positivity : 0 ≤ B₁*(charge N/R^2))).trans ?_
      unfold Wgt wgt
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d hd
      have hn := signed_restore_price_nonneg (F:=F) L χ Zh M hM.matching e d (Finset.ne_of_mem_erase hd).symm
      have hh := mul_le_mul_of_nonneg_right (show B₁*T₀ ≤ C' by unfold C'; linarith)
        (show 0 ≤ lg*(charge N/R^2)*_ by exact mul_nonneg (mul_nonneg hlg (by positivity)) hn)
      dsimp [T₀] at hh
      convert hh using 1 <;> ring
    refine (mul_le_mul' le_rfl (hv e)).trans ?_
    simpa only [c,mul_assoc] using
      hMass.trans (ENNReal.ofReal_le_ofReal hPrice)

end ChaosF.S7
