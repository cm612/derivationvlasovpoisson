module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetShiftedProjection
public import RieszChaos.ProofsB.Cut.MixJetImpulseProjection
public import RieszChaos.ProofsB.Cut.MixJetImpulseCentring
public import RieszChaos.ProofsB.Cut.MixJetCommonShift

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff MeasureTheory Set
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem cut_mix_N4_fixed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα2 : D.α≤2)
    {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-D.α) :
    ∃ H C E : ℝ,0<H ∧ H≤1 ∧ 0≤C ∧ 0≤E ∧
    ∀ {N : ℕ},2≤N→∀ {s : ℝ},s∈Icc 0 D.T→∀ {K : ℝ},cut_nine_slice (D.F N) s K→
      ∀ {r h c B ν L : ℝ}, 0 < r → r ≤ h → h ≤ 1 → 0 < c → c ≤ B → B ≤ L →
      4*B ≤ 1 → 0 < ν → ν ≤ 1 → 0 < L → L ≤ H →
      let p := cut_mix_p D h r N s
      let g := midPrimitiveG p
      let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
      let μ := vlasovMeasure (D.F N) s
      ∀ P G M₂ M₁ Q A₀ C₀ C₂ : ℝ,
        0≤P→0≤G→0≤M₂→0≤M₁→0≤Q→0≤A₀→0≤C₂→
        rowNorm μ p ≤ ENNReal.ofReal P →
        Measurable (Function.uncurry g) →
        (∀ x : Pos,∀ j : Phase,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) →
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2) →
        (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤Q) →
        (∀ i,(∫ j,‖g i j‖^2 ∂μ)≤G^2) →
        (∀ i : Phase,(∫ j,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖^2 ∂μ)≤M₂^2) →
        (∀ j : Phase,(∫⁻ i,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ)≤ENNReal.ofReal M₁) →
        Measurable (Function.uncurry A) → (∀ i k,‖A i k‖≤A₀) →
        let M := midCenteredMajorant D.α D.flow.Φ s L B c d C₀
        Measurable (Function.uncurry M) → (∀ i k,0≤M i k) →
        (∀ i,Integrable (fun k=>M i k^2) μ ∧
          (∫ k,M i k^2 ∂μ)≤C₂*L*(shellJ B c:ℝ)^2*B^(2*d)) →
        (∀ lam∈Icc (0:ℝ) 1,
          let δ : Phase×Phase→Pos := fun q=>(lam/(N:ℝ)) • A q.1 q.2
          let Tshift (q : Phase×Phase) := ((q.1.1,q.1.2+δ q),(q.2.1,q.2.2+δ q))
          (∀ F : Phase×Phase→ℝ≥0∞,Measurable F→
            (∫⁻ q,F (Tshift q) ∂(μ.prod μ))≤32*(∫⁻ q,F q ∂(μ.prod μ))) ∧
          (∀ w : ℝ→ℝ,(∀ u∈Icc 0 L,|w u|≤1)→∀ q : Phase×Phase,
            ‖∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s q.1 q.2‖≤
              M (Tshift q).1 (Tshift q).2)) →
        ∀ w : ℝ→ℝ, Measurable w → (∀ u∈Icc 0 L,|w u|≤1) →
        ∀ U₀ ≥ 0,
        let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k
        (∀ i k,‖U i k‖≤U₀) →
        let R := (C+C₂)*L*(shellJ B c:ℝ)^2*B^(2*d)
        let I := E*(K+1)*(shellJ B c+1:ℕ)*L^2*B^d*P
        ∀ lam∈Icc (0:ℝ) 1,
        midRawL2 (D.F N) s (fun X : Config N =>
          ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>
            g ((X i).1,(X i).2+(lam/(N:ℝ))•A (X i) (X k)) (X j) (U (X i) (X k)))) ≤
          Real.sqrt 720*(G*Real.sqrt R/Real.sqrt N+I+R*M₂/N+Real.sqrt N*(32*R*M₁/N)) := by
  obtain ⟨H,C,E,hH,hH1,hC,hE,HI⟩ := cut_mix_impulse_projection D hm ha hα2 hd hdhalf hdα
  refine ⟨H,C,E,hH,hH1,hC,hE,?_⟩
  intro N hN s hs K S r h c B ν L hr hrh hh1 hc hcB hBL hB4 hν hν1 hL hLH p g A μ
    P G M₂ M₁ Q A₀ C₀ C₂ hP hG hM₂ hM₁ hQ hA₀ hC₂ hp hgm hgd hDgm hDb hG2 hD2 hD1
    hAm hAb M hMm hM0 hM2 Hshift w hwm hwb U₀ hU₀ U hUb R I lam hlam
  have hn : 1≤N := by omega
  have hn0 : 0<N := by omega
  have hL1 := hLH.trans hH1
  let _ : IsProbabilityMeasure μ := S.prob
  obtain ⟨_,_,_,P₀,hP₀,_,hgb,hgc⟩ := cut_mix_primitive_fixed D hm ha hN hr hrh hh1 hs hgm
  have hK : 0≤K := S.nonneg
  have hB := hc.trans_le hcB
  have hR : 0≤R := by unfold R; positivity
  have hI : 0≤I := by unfold I; positivity
  let w₀ : ℝ→ℝ := fun u=>1-u/L
  have hw₀ : Measurable w₀ := (continuous_const.sub (continuous_id.div_const L)).measurable
  have hw₀b (u : ℝ) (hu : u∈Icc 0 L) : |w₀ u|≤1 := by
    have h0 := div_nonneg hu.1 hL.le
    have h1 := (div_le_one hL).mpr hu.2
    dsimp [w₀]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hR' : C*L*(shellJ B c:ℝ)^2*B^(2*d)≤R := by
    unfold R
    gcongr <;> try positivity
    exact le_add_of_nonneg_right hC₂
  have hRA := HI hN hs S hr hrh hh1 hc hcB hBL hB4 hν hν1 hL hLH w₀ hw₀ hw₀b hgm P hP hp
  have hRU := HI hN hs S hr hrh hh1 hc hcB hBL hB4 hν hν1 hL hLH w hwm hwb hgm P hP hp
  have hUm := cut_mix_impulse_measurable D (N:=N) hs hL.le hL1 hc hcB hν hwm
  have hUc := cut_mix_impulse_center_exact D hn hs hL hL1 hc hcB hν w hwm hwb
  let B₀ := P₀+A₀+U₀
  have hB₀ : 0≤B₀ := by unfold B₀; positivity
  have hMr (i : Phase) : (∫⁻ k,ENNReal.ofReal (M i k^2) ∂μ)≤ENNReal.ofReal R := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hM2 i).1 (ae_of_all _ (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal ((hM2 i).2.trans (by
      unfold R
      gcongr <;> try positivity
      exact le_add_of_nonneg_left hC))
  have H := cut_mix_shifted_projection (μ:=μ) hn0 g A U hgm hAm hUm hgd hDgm
    hQ hB₀ (show (0:ℝ)≤32 by norm_num) hR hG hI hM₂ hM₁
    (fun i j=>(hgb i j).trans (by unfold B₀; linarith))
    (fun i k=>(hAb i k).trans (by unfold B₀; linarith))
    (fun i k=>(hUb i k).trans (by unfold B₀; linarith)) hDb hG2 hD2 hD1 hgc hUc
    (fun k=>(hRA.1 k).trans hR') (fun i=>(hRA.2.1 i).trans hR')
    (fun k=>(hRU.1 k).trans hR') (fun i=>(hRU.2.1 i).trans hR') hRU.2.2
    (Function.uncurry M) hMm (fun q=>hM0 _ _) hMr
    (by intro t ht; refine ⟨?_,?_⟩
        · intro F hF
          simpa using (Hshift t ht).1 F hF
        · intro q
          exact ⟨(Hshift t ht).2 w₀ hw₀b q,(Hshift t ht).2 w hwb q⟩)
    lam hlam
  unfold midRawL2 productLaw
  refine (Real.sqrt_le_sqrt H).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]

end RieszChaos.ProofsB
