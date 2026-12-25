module

public import ChaosF.Section7.Proofs.HatTestsTupleHits
public import ChaosF.Section7.Proofs.HatTestsPairMeas
public import ChaosF.Section7.Proofs.CurShiftJointMaps
public import ChaosF.Section6.Proofs.InitialConditional

/-! # Disintegrate the disjoint translated family over the coarse marks -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem hat_tests_tuple_joint (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad cf : ℝ) (hχ : RadialCutoff χ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (G : Set (Config N)) (hG : MeasurableSet G)
      (hfast : ∀ Zh ∈ G, ∀ e, scBf N/4 ≤ spd F L false Zh (M e).1 (M e).2),
      let Eligible := fun (Zh : Config N) (e : Fin n) =>
        ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) (M e).1 (M e).2 ≠ 0
      (∀ Zh ∈ G, ∀ e, Eligible Zh e → let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4) →
      (∀ Zh ∈ G, ∀ e, Eligible Zh e → ∀ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) →
        ∀ t ∈ Icc L.I.b L.T', ‖Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2 t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ Zh (shift Zh η) (M e).1 (M e).2) t‖ ≤
            spd F L false Zh (M e).1 (M e).2) →
      ∀ (D : ℝ), 0 ≤ D →
      IsProbabilityMeasure (F.hatLaw N L.I.a) →
      (∀ w, IsProbabilityMeasure (F.offLaw N L.I.a w)) →
      (∀ w ξ, ENNReal.ofReal (F.offDens N L.I.a w ξ) ≤ ENNReal.ofReal D) →
      (∀ w ξ, 1 < ‖ξ‖ → ENNReal.ofReal (F.offDens N L.I.a w ξ) = 0) →
      (∀ w, F.offLaw N L.I.a w {ξ | 1 < ‖ξ‖} = 0) →
      let Z := fun q : Config N × (Fin N → Pos) => shift q.1 q.2
      curJointLaw F N L.I.a
        {q | q.1 ∈ G ∧ ∀ e, Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
          if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
          1 r (Icc L.I.b L.T') (M e).1 (M e).2} ≤
        (ENNReal.ofReal ((1024*D*(volume (ball (0:Pos) 1)).toReal*1001) * (r/scRf N)^2))^n *
          (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G := by
  classical
  obtain ⟨K,hK,H⟩ := hat_tests_tuple_hits Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P hP Bs T pad cf hχ h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    M hM r hr hrR hd hs hRbf G hG hfast Eligible hrow hQ D hD hhat hprob hgB hu hunit Z
  let Ω := Config N × (Fin N → Pos)
  let E := {q : Ω | q.1 ∈ G ∧ ∀ e, Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
    if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
    1 r (Icc L.I.b L.T') (M e).1 (M e).2}
  have hZ : Measurable Z := by unfold Z shift; fun_prop
  have hE : MeasurableSet E := by
    have hEq : E = (Prod.fst ⁻¹' G) ∩ ⋂ e : Fin n, {q : Ω |
      Fine F L false (Z q) (fun i j t => ypos F L false (Z q) i j t +
        if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t)
        1 r (Icc L.I.b L.T') (M e).1 (M e).2} := by
      ext q
      simp only [E,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter]
    rw [hEq]
    exact (measurable_fst hG).inter (MeasurableSet.iInter (fun e =>
      (measurable_fst.prodMk hZ) (hat_tests_pair_meas L χ P hP Bs T pad Cf cf hχ h hL (M e).1 (M e).2 r)))
  let B := (ENNReal.ofReal ((1024*D*(volume (ball (0:Pos) 1)).toReal*1001) * (r/scRf N)^2))^n
  change curJointLaw F N L.I.a E ≤ B * (Measure.pi fun _ : Fin N => F.hatLaw N L.I.a) G
  rw [← lintegral_indicator_one hE]
  have hm : Measurable (E.indicator (1 : Ω → ℝ≥0∞)) := measurable_const.indicator hE
  rw [cur_joint_lintegral L.I.a P hP Bs T pad Cf cf h hhat hprob (E.indicator 1) hm]
  have hinner (Zh : Config N) :
      (∫⁻ ξ, E.indicator (1 : Ω → ℝ≥0∞) (Zh,ξ) ∂(Measure.pi fun i : Fin N => F.offLaw N L.I.a (Zh i))) ≤
        G.indicator (fun _ => B) Zh := by
    by_cases hZh : Zh ∈ G
    · rw [indicator_of_mem hZh]
      let μ := fun i : Fin N => F.offLaw N L.I.a (Zh i)
      letI (i : Fin N) : IsProbabilityMeasure (μ i) := hprob _
      let V := {ξ : Fin N → Pos | (Zh,ξ) ∈ E}
      have hV : MeasurableSet V := (measurable_const.prodMk measurable_id) hE
      have he : (fun ξ : Fin N → Pos => E.indicator (1 : Ω → ℝ≥0∞) (Zh,ξ)) = V.indicator (1 : (Fin N → Pos) → ℝ≥0∞) := by
        funext ξ
        by_cases hv : ξ ∈ V
        · rw [indicator_of_mem (show (Zh,ξ) ∈ E from hv), indicator_of_mem hv] <;> rfl
        · rw [indicator_of_notMem (show (Zh,ξ) ∉ E from hv), indicator_of_notMem hv]
      rw [he,lintegral_indicator_one hV]
      refine initial_conditional_tail M hM μ (fun i => hunit (Zh i)) V hV B (fun ξ => ?_)
      let g := fun e (x : Pos) => ENNReal.ofReal (F.offDens N L.I.a (Zh (M e).1) x)
      let ν := fun e => μ (M e).2
      letI (e : Fin n) : IsProbabilityMeasure (ν e) := hprob _
      have hg (e : Fin n) : Measurable (g e) :=
        (cur_offdens_meas L.I.a P hP Bs T pad Cf cf h).comp (measurable_const.prodMk measurable_id)
      refine (measure_mono ?_).trans (H L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
        Zh M hM ξ r hr hrR hd hs hRbf (hfast Zh hZh) (Eligible Zh)
        (fun e η hη he => ⟨η,hη,he⟩) (hrow Zh hZh) (hQ Zh hZh)
        g hg (fun e => hprob (Zh (M e).1)) ν D hD (fun e => hgB (Zh (M e).1)) (fun e => hu (Zh (M e).1)))
      intro ω hω
      exact hω.2
    · rw [indicator_of_notMem hZh]
      have hzero (ξ : Fin N → Pos) : E.indicator (1 : Ω → ℝ≥0∞) (Zh,ξ) = 0 :=
        indicator_of_notMem (fun h : (Zh,ξ) ∈ E => hZh h.1) _
      simp [hzero]
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_indicator hG,lintegral_const,Measure.restrict_apply_univ]

end ChaosF.Proofs
