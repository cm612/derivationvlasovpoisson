module

public import RieszChaos.ProofsB.Cut.MixJetImpulseCaps
public import RieszChaos.ProofsB.Cut.MixJetMajorantSecond
public import RieszChaos.ProofsB.Cut.MixJetTranslatedProduct
public import RieszChaos.ProofsB.Mid.MidTranslateSmall

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped ENNReal NNReal

set_option maxHeartbeats 750000 in
theorem cut_mix_common_shift (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α≤2)
    {d ε δ₀ : ℝ} (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-D.α)
    (hε : 0<ε) (hδ : 0<δ₀) :
    ∃ H C K C₀ C₂ : ℝ,0<H ∧ H≤1 ∧ 0≤C ∧ 0≤K ∧ 0≤C₀ ∧ 0≤C₂ ∧
    ∀ᶠ N : ℕ in atTop,∀ s∈Icc 0 D.T,∀ L : ℝ,0<L→L≤H→
      ∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→
      (1+C*(N:ℝ)^ε+K*(C*(N:ℝ)^ε))*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4 →
      C*(N:ℝ)^ε*L/(N:ℝ)≤1/4 →
      C*c^(-1+d)/((N:ℝ)*ν)≤(N:ℝ)^(-δ₀) →
      let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
      let M := midCenteredMajorant D.α D.flow.Φ s L B c d C₀
      let μ := vlasovMeasure (D.F N) s
      Measurable (Function.uncurry A) ∧ (∀ z z',‖A z z'‖≤C*c^(-1+d)/ν) ∧
      Measurable (Function.uncurry M) ∧ (∀ i k,0≤M i k) ∧
      (∀ i,Integrable (fun k=>M i k^2) μ ∧
        (∫ k,M i k^2 ∂μ)≤C₂*L*(shellJ B c:ℝ)^2*B^(2*d)) ∧
      ∀ lam∈Icc (0:ℝ) 1,
        let δ : Phase×Phase→Pos := fun q=>(lam/(N:ℝ)) • A q.1 q.2
        let Tshift (q : Phase×Phase) := ((q.1.1,q.1.2+δ q),(q.2.1,q.2.2+δ q))
        (∀ F : Phase×Phase→ℝ≥0∞,Measurable F→
          (∫⁻ q,F (Tshift q) ∂(μ.prod μ))≤32*(∫⁻ q,F q ∂(μ.prod μ))) ∧
        (∀ w : ℝ→ℝ,(∀ u∈Icc 0 L,|w u|≤1)→∀ q : Phase×Phase,
          ‖∫ u in (0:ℝ)..L,w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s q.1 q.2‖≤
            M (Tshift q).1 (Tshift q).2) := by
  obtain ⟨H₁,hH₁,hH₁1,C,hC,HA⟩ := cut_mix_impulse_caps D hm hd hdα hε
  obtain ⟨K,C₀,hK,hC₀,HD⟩ := cut_mix_shifted_impulse_domination D hm hα2
  obtain ⟨C₂,hC₂,H₂,hH₂,hH₂1,HR⟩ := cut_mix_majorant_second D hm hα2 hC₀
  have HT := cut_mix_small_translation_product D hm hδ (R := 1) zero_le_one
  refine ⟨min H₁ H₂,C,K,C₀,C₂,lt_min hH₁ hH₂,(min_le_right _ _).trans hH₂1,hC,hK,hC₀,hC₂,?_⟩
  filter_upwards [HA,HT,eventually_ge_atTop (1:ℕ)] with N hA hT hn
  intro s hs L hL hLH c B ν hc hcB hB4 hν hν1 hsmall hsmallL hsize A M μ
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  have hL1 := hLH.trans ((min_le_left _ _).trans hH₁1)
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  obtain ⟨hAm,hAb,hAlip⟩ := hA s hs L hL (hLH.trans (min_le_left _ _)) c B ν hc hcB (by linarith) hν hν1
  obtain ⟨hMm,hM0,hM2⟩ := HR N hn s hs L hL (hLH.trans (min_le_right _ _)) B c d hc hcB hB4 hd hdhalf (by linarith)
  refine ⟨hAm,hAb,hMm,fun i k=>(hM0 i k).2,hM2,?_⟩
  intro lam hlam δ Tshift
  have hAb' (p : Phase×Phase) : ‖Function.uncurry A p‖ ≤ C*(N:ℝ)^ε*c^(-1+d)/ν := by
    exact (hAb p.1 p.2).trans (by
      gcongr
      exact le_mul_of_one_le_right hC (Real.one_le_rpow hn1 hε.le))
  have hAlip' (x x' w v v' : Pos) :
      ‖A (x,v) (x',v+w)-A (x,v') (x',v'+w)‖≤
        C*(N:ℝ)^ε*(L+L^3*c^(-2+d)/ν)*‖v-v'‖ := hAlip x x' v' v w
  obtain ⟨hδm,hlip,_,hshell⟩ := mid_translation_scale_small
    ((Nat.succ_le_iff).mp hn) hc hν hL.le hL1 (show 0≤C*(N:ℝ)^ε by positivity)
    hK hsmall (Function.uncurry A) hAm hAb' hAlip' hsmallL lam hlam.1 hlam.2
  have hlam₀ : 0≤lam := hlam.1
  have hb (q : Phase×Phase) : ‖δ q‖≤1*(N:ℝ)^(-δ₀) := by
    change ‖(lam/(N:ℝ)) • A q.1 q.2‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]
    calc
      _ ≤ (lam/(N:ℝ))*(C*c^(-1+d)/ν) := mul_le_mul_of_nonneg_left (hAb _ _) (by positivity)
      _ = lam*(C*c^(-1+d)/((N:ℝ)*ν)) := by ring
      _ ≤ C*c^(-1+d)/((N:ℝ)*ν) := mul_le_of_le_one_left (by positivity) hlam.2
      _ ≤ _ := hsize
  refine ⟨hT s hs' δ hδm hlip hb,?_⟩
  intro w hw q
  exact HD N hn s hs L hL hL1 q.1.1 q.2.1 q.1.2 q.2.2 (δ q) c B ν d
    hc hcB hν hB4 hd hdhalf (by linarith) (hshell q) w hw

end RieszChaos.ProofsB
