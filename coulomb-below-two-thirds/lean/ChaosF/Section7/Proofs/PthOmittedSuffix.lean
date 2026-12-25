module

public import ChaosF.Section7.Proofs.PthOmitConclusion
public import ChaosF.Section7.Proofs.PthOmitGain
public import ChaosF.Section7.Proofs.PthLargeWork
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.PthShiftSmall
public import ChaosF.Section4.Proofs.MissPath

/-! # Omitted sources on the suffix (L7442–7505) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_omitted_suffix (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ *
      (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i) := by
  intro c₀ Cl ml m₁ hc₀
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨K₀,min c₂ ((1/2)/G),lt_min hc₂ (by positivity),?_⟩
  intro K hK e he
  have hg : G * e ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hG).mp (he.2.trans (min_le_right _ _))
  obtain ⟨κ₀,Ct₀,mt₀,htest⟩ := hstep K hK e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  refine ⟨max κ₀ 2,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := htest κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  let A := 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨Na,ha⟩ := pth_omit_gain (288 * (64 * max 1 (Bs 0)) * (1 + |Cf|)) Cl C₁ ml m₂
    (by positivity)
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  refine ⟨1 + 2304 * A * (1 + |Cf|) * C₁^2, 1/100, by positivity, by norm_num,
    m₂*2+2,Na+Nr+Ns+Nq,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hn := (hF false).two
  have hp : F.P.Ok := by rw [(hF false).prof]; exact hP
  have hκ' := (le_max_right _ _).trans hκ
  have hscale : L.I.Scales := by
    rcases h.ok.level with ho|hi
    · exact .inr (.inl ⟨ho.1,ho.2.1⟩)
    · exact .inl ⟨hi.1,hi.2.1⟩
  have hP₀ := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans h.ok.allow.1
  obtain ⟨hsmall,_,hR⟩ := hs N (by omega) hn
  have hq := hQ F N L Z U S₀ S (by omega) hF h
  refine pth_omit_conclusion F L Z U κ K e S P Bs T pad Cf cf hn hF h hp
    (le_trans (by norm_num) hκ') hc₁ (hg.trans (by norm_num)) A hA ?_
    (ha N (by omega) hn L.I hscale hP₀ h.ok.allow.2)
  intro b i hi j hj hij
  exact pth_large_work F L Z U P Bs T pad Cf cf _ κ cq hP hn hF h.ok h.sol
    hκ' (hr N (by omega)) hsmall hR b i j hij (hq i hi j hj hij)

end ChaosF.Proofs
