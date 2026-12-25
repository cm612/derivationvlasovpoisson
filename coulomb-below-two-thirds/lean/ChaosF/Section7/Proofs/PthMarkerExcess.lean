module

public import ChaosF.Section7.Proofs.PthShortLog
public import ChaosF.Section7.Proofs.PthShortRetained
public import ChaosF.Section7.Proofs.PthLargeWork
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section7.Proofs.PthShiftSmall

public import ChaosF.Section7.Proofs.PthExcessFixed
public import ChaosF.Section7.Proofs.PthExcessCombine
public import ChaosF.Section7.Proofs.PthExcessScales
public import ChaosF.Section7.Proofs.PthRefinedPointwise
public import ChaosF.Section4.Proofs.RatioSupport

/-! # Excess of the marker at a restart (L8080–8266) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_marker_excess (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      mu F L Z back i j * (mk F L Z back i j - min (mk F L Z false i j) (mk F L Z true i j)) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c := by
  intro c₀ Cl ml m₁ hc₀
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨max K₀ 1,min c₂ ((1/8)/G),lt_min hc₂ (by positivity),?_⟩
  intro K hK e he
  have hg : G * e ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hG).mp (he.2.trans (min_le_right _ _))
  obtain ⟨κ₀,Ct₀,mt₀,htest⟩ := hstep K ((le_max_left _ _).trans hK) e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  refine ⟨max κ₀ 2,Ct₀,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  have hk : 2 ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := htest κ ((le_max_left _ _).trans hκ) Ct hCt mt hmt c₁ C₁ m₂ hc₁
  let A := 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|)
  have hA : 0 ≤ A := by unfold A; positivity
  by_cases hCf : 0 < Cf
  swap
  · refine ⟨1,1,one_pos,one_pos,0,2,?_⟩
    intro F N L Z U S₀ S _ hF
    exact (hCf (hF false).env.data.C_pos).elim
  obtain ⟨D,hD,mD,Nd,hdev⟩ := pth_refined_strong P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  obtain ⟨C,hC,hω⟩ := pth_excess_lip P hP
  obtain ⟨B,hB,m,Nb,hb⟩ := pth_excess_combine A C Cf Cl D C₁ ml mD m₂ hA hC.le hCf.le hD.le
  obtain ⟨Na,ha⟩ := cap_small_power c₀ (1/8) hc₀ (by norm_num)
  obtain ⟨Nw,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨Nx,hx⟩ := pth_excess_scales Cf
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  obtain ⟨Nk,hprobe⟩ := probe_scales Cf κ (by linarith) Bs
  obtain ⟨Ne,hcore⟩ := miss_core_small
  obtain ⟨Nl,hlog⟩ := pth_short_log Cf
  refine ⟨B,1/60000,hB,by norm_num,m,Nq+Nd+Nb+Na+Nw+Nx+Nr+Ns+Nk+Ne+Nl,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hn := (hF false).two
  have hE := (hF false).env
  have ht : L.I.InTime F.E.T :=
    ⟨(hF false).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF false).ok.stop),h.ok.len⟩
  have hscale : L.I.Scales := by
    rcases h.ok.level with ho|hi
    · exact .inr (.inl ⟨ho.1,ho.2.1⟩)
    · exact .inl ⟨hi.1,hi.2.1⟩
  obtain ⟨hh,hh₁,hd,hdh,hdSc⟩ := miss_step_scales L.I hn hscale
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h :=
    (mul_le_of_le_one_left hd.le (Real.rpow_le_one_of_one_le_of_nonpos hn₁
      (neg_nonpos.mpr hc₀.le))).trans hdh
  have hed : F.E.ε N ≤ L.I.d / 4 :=
    (hcore N (by omega) hn F.E.β hE.beta L.I hscale).trans (by linarith)
  have hP₀ := (show 0 < likelihoodScale N by unfold likelihoodScale; positivity).trans_le h.ok.allow.1
  have hΛ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.missing) hP₀
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hg',hM⟩ := hlog N (by omega)
  obtain ⟨C₀,hcard,hcov⟩ := pth_short_centers F L Z P Bs T pad Cf cf _ hn hF h ht hh hh₁
  obtain ⟨hhm,hm,hcf,hsize,hrτ,hff,hms⟩ := hx N (by omega) hn L h.ok.level
  have hl := zero_le_one.trans (st_logScale_one hn)
  have hΛ₀ : 0 ≤ Cl * logScale N ^ ml := by
    obtain ⟨s,_,hcost⟩ := h.list.square false
    exact nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcost) hh
  refine ⟨fun _ _ => False,fun _ _ h' => h',?_,?_⟩
  · intro b
    simp only [Finset.filter_false,Finset.sum_empty,Finset.sum_const_zero]
    have hp := hP₀.le
    unfold tiny likelihoodScale sStar2 charge Env.ε coreRadius
    positivity
  · intro b
    have hq := hQ F N L Z U S₀ S (by omega) hF h
    obtain ⟨hsmall,_,hR⟩ := hs N (by omega) hn
    have hr' := hr N (by omega)
    have hkρ := (hprobe N (by omega) hn).2.2.1
    have hω' : LipschitzWith (Real.toNNReal C) F.P.ωm := by rw [(hF b).prof]; exact hω
    have hdev' := (hdev F N L Z U S₀ S κ c₁ _ _ hc₁ (by omega) hF h b).1
    refine le_trans (le_of_eq ?_) ((pth_excess_fixed F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh
      (hh.trans_le hhm) hhm hm hcf hsize (ha N (by omega)) hΛ₀ hd hed (ratio_d_le_near L.I hn hscale)
      hdSc b ?_ _ (by positivity) hdev' hP K e he.1.le hg C hω' C₀ hcov hh₁
      (pth_short_radius hn L.I hscale) hδ hg' hM hΛ hC ((le_max_right _ _).trans hK) hms hrτ hff
      hk hkρ A hA ?_ ?_).trans
      (hb N (by omega) hn F L h.ok.level hscale hh hP₀.le h.ok.allow.2 hΛ₀ hΛ _ (by positivity) hcard))
    · simp only [pth_total, pth_mark_cost, Finset.sum_filter, not_false_eq_true, true_and]
    · intro i hi j hj
      have hp' := h.list.prices b
      exact (hdwell N (by omega) hn L.I hscale F.E hE ht b _ _
        (hp'.speed i ((h.tests b).sub hi)) (hp'.speed j hj)).1
    · intro i hi j hj hij
      exact pth_large_work F L Z U P Bs T pad Cf cf _ κ cq hP hn hF h.ok h.sol
        hk hr' hsmall hR b i j hij (hq i hi j hj hij)
    · intro i hi j hj hij hμ t ht'
      obtain ⟨_,_,_,hq'⟩ := hq i hi j hj hij hμ
      exact (hq' t ht').2.1.trans (mul_le_of_le_one_left hρ (hr'.trans (by norm_num)))

end ChaosF.Proofs
