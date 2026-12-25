module

public import ChaosF.Section7.Proofs.PthLargeBaseSmall
public import ChaosF.Section7.Proofs.PthLargeBudget
public import ChaosF.Section7.Proofs.PthLargeGain
public import ChaosF.Section7.Proofs.PthLargeRegular
public import ChaosF.Section7.Proofs.PthLargeSum
public import ChaosF.Section7.Proofs.PthLargeWork
public import ChaosF.Section7.Proofs.PthShiftSmall
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section3.Proofs.SparseCells

/-! # Pairs with a large displacement or a close direct visit (L7207–7440) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_large_displacement (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U _ K c' Λ₂ c _ S =>
    Cheap F L Z U Λ₂ c S fun i j => ¬ RegPair F L Z K c' S i j := by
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
  refine ⟨max κ₀ 2,max Ct₀ (max 1 (max (3*K) (G*Cl^2/(e/4)))),max mt₀ (ml*2),?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := htest κ ((le_max_left _ _).trans hκ) Ct
    ((le_max_left _ _).trans hCt) mt ((le_max_left _ _).trans hmt) c₁ C₁ m₂ hc₁
  let A := 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨Na,habs⟩ := pth_large_budget A c₁ hA hc₁
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Nd,hdiff⟩ := cap_small_power c₀ (1/2) hc₀ (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  obtain ⟨Nb,hbase⟩ := pth_large_base_small |Cl| ml G (e/4) (abs_nonneg _) hG.le
    (div_pos he.1 (by norm_num))
  refine ⟨1,c₁/2,one_pos,half_pos hc₁,0,Na+Nr+Nd+Ns+Nb+Nq,?_⟩
  intro F N L Z U S₀ S hN hF h b
  have hn := (hF b).two
  have hx := st_logScale_one hn
  have hl := zero_lt_one.trans_le hx
  have ht : L.I.InTime F.E.T :=
    ⟨(hF b).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF b).ok.stop),h.ok.len⟩
  have hscale : L.I.Scales := by
    rcases h.ok.level with ho|hi
    · exact .inr (.inl ⟨ho.1,ho.2.1⟩)
    · exact .inl ⟨hi.1,hi.2.1⟩
  obtain ⟨hh,hh₁,_⟩ := miss_step_scales L.I hn hscale
  have hΛ₀ : 0 ≤ Cl * logScale N ^ ml := by
    obtain ⟨s,_,hcost⟩ := h.list.square b
    exact nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcost) hh
  have hb := hbase N (by omega) hn L.I hscale
  have hCl : 0 ≤ Cl := nonneg_of_mul_nonneg_left hΛ₀ (by positivity)
  rw [abs_of_nonneg hCl] at hb
  obtain ⟨hΛ,hdir,hgain⟩ := pth_large_gain he.1 hx ((le_max_right _ _).trans hCt)
    ((le_max_right _ _).trans hmt)
  have hp : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hreg := pth_large_regular F L Z χ P Bs T pad Cf cf K e hP hn hF h ht hh hh₁
    (ratio_d_le_near L.I hn hscale) hΛ₀ hΛ he.1 hg (hdiff N (by omega)) hdir hb hgain b
  obtain ⟨hsmall,_,hR⟩ := hs N (by omega) hn
  have hw := pth_large_work F L Z U P Bs T pad Cf cf _ κ cq hP hn hF h.ok h.sol
    ((le_max_right _ _).trans hκ) (hr N (by omega)) hsmall hR b
  have hq := hQ F N L Z U S₀ S (by omega) hF h
  have hβ := (hF b).env.beta
  have hsum := pth_large_sum F L Z U S₀ S b κ _ _ c₁ A K e hp h.ok hn hβ (h.tests b).strong
    hA (fun i hi j hj hij => hw i j hij (hq i hi j hj hij)) hreg
  have hP₀ := (show 0 ≤ likelihoodScale N by unfold likelihoodScale; positivity).trans h.ok.allow.1
  refine (hsum.trans (habs N (by omega) hn F L hβ hh)).trans (le_add_of_nonneg_left ?_)
  unfold sStar2 Env.ε coreRadius charge
  positivity

end ChaosF.Proofs
