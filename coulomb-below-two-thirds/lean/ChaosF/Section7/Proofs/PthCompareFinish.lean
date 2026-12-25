module

public import ChaosF.Section7.Proofs.PthCompareWork
public import ChaosF.Section7.Proofs.PthCompareGain

/-! # The suffix comparison with simultaneous path estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_compare_finish {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ} {χ : ℝ → ℝ}
    (hp : P.Ok) (h : AlongPath P Bs T pad Cf cf χ pth_compare_claims) :
    AlongPath P Bs T pad Cf cf χ pth_need_suffix_compare := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K₀,c₂,hc₂,h'⟩ := h c₀ Cl ml m₁ hc₀
  refine ⟨K₀,c₂,hc₂,?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀,Ct₀,mt₀,hk⟩ := h' K hK c' hc'
  refine ⟨κ₀,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨C,c,hC,hc,m,N₀,hfull⟩ := hk κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  refine ⟨200*(C+1)^2,c,by positivity,hc,2*m+1,N₀,?_⟩
  intro F N L Z U S₀ S hN hF hdata B d hd hB he
  have hcmp := pth_compare_unpack (hfull F N L Z U S₀ S hN hF hdata)
  have hn := (hF false).two
  have hl : 0 ≤ L.ℓ := by
    rcases hdata.ok.level with hlev | hlev <;> rw [hlev.2.2.1] <;> exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh : 0 ≤ L.I.h := (sub_nonneg.mpr hdata.ok.order).trans hdata.ok.len
  have hP : 0 ≤ L.I.P := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans
    hdata.ok.allow.1
  have hS : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hlog := zero_le_one.trans (st_logScale_one hn)
  have ha : 0 ≤ C * logScale N ^ m := by positivity
  have ht : 0 ≤ tiny L d := by unfold tiny likelihoodScale; positivity
  obtain ⟨hb,hΛ,hgain⟩ := pth_compare_gain C m hC hn
  have hp' : F.P.Ok := by
    rw [(hF false).prof]
    exact hp
  obtain ⟨Q,hs⟩ := pth_compare_select hp' hdata.ok hn hh (hb.trans hB) (hΛ.trans hB) hd hcmp he
  have hw := pth_compare_work hF hdata.ok hdata.sol hdata.vary_cont hh hl hd ha hcmp hs
  exact (pth_compare_budget F L Z U hp' hdata.ok S Q K c' _ _ _ hs.reg hs.pair hs.mark hs.mult hw).trans
    (hgain B _ _ hB (mul_nonneg hP hS) ht)

end ChaosF.Proofs
