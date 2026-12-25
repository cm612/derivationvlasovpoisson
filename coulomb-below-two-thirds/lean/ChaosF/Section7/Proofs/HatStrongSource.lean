module

public import ChaosF.Section7.Proofs.HatStrongSourceChain
public import ChaosF.Section7.Proofs.HatStrongSourceFour
public import ChaosF.Section7.Proofs.ArrHatAdjProof
public import ChaosF.Section7.Proofs.ArrHatBase
public import ChaosF.Section7.Proofs.HatTestsTubeWeighted
public import ChaosF.Section7.Proofs.MktDeg

/-! # Translated strong edges with a displaced source -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Finset Classical MeasureTheory

set_option maxHeartbeats 800000 in
theorem w2_hat_strong_source_base (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z Y Λ Λ₁ c S₀ S => stg_source F L false Z Y κ Λ Λ₁ c S₀ S := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨CT,hCT,mT,NT,hT⟩ := hat_tests_tube_weighted P hP Bs T pad Cf cf κ (a+2) Cl ml hκ (by linarith) χ hχ
  obtain ⟨C4,hC4,m4,N4,h4⟩ := w2_hat_source_four P hP Bs T pad Cf cf κ (a+3) hκ (by linarith) 2 χ hχ
  obtain ⟨Cj,hCj,mj,Nj,hAdj⟩ := arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ (a+3) (by linarith)
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = 1 + |Cl| + |Ct| + |C₀| + CT := ⟨_, rfl⟩
  have hKCl : |Cl| ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Ct, abs_nonneg C₀]
  have hKCt : |Ct| ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg C₀]
  have hKC0 : |C₀| ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg Ct]
  have hKCT : CT ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg Ct, abs_nonneg C₀]
  have hK1 : 1 ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg Ct, abs_nonneg C₀]
  have hK0 : 0 ≤ K1 := by linarith
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = ml + mt + m₀ + mT := ⟨_, rfl⟩
  obtain ⟨CB, hCBdef⟩ : ∃ CB : ℝ, CB = 4000000 * C4 * K1 ^ 4 + 8 * K1 := ⟨_, rfl⟩
  obtain ⟨mB, hmBdef⟩ : ∃ mB : ℕ, mB = 4 * n + 12 := ⟨_, rfl⟩
  obtain ⟨cB, hcB, NB, hB⟩ := sts_budget CB mB
  obtain ⟨NS, hNS⟩ := sts_small Ct mt
  obtain ⟨Npad, hpad⟩ := mkt_small P Bs T pad Cf cf
  obtain ⟨N₃, hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  let J := (2+|Cl|)*C4
  let mU := max mT (max mj (m4+ml))
  refine ⟨CT+Cj+J, cB, by unfold J; positivity, hcB, mU,
    NT+N4+NB+NS+Npad+N₃+Nj+200, fun F N L hN hS hout => ?_⟩
  let back := false
  have hL := hout.1
  have hNT : NT ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hNB : NB ≤ N := by omega
  have hNS' : NS ≤ N := by omega
  have hNp : Npad ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN200 : 200 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N hN1).2
  have hL1 : 1 ≤ logScale N := (tasm_logScale N (by omega)).1
  have hL0 : 0 ≤ logScale N := by linarith
  have hhval : L.I.h = sch1 N ∨ L.I.h = scH N := by
    rcases hL.level with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hhs : L.I.h ≤ sch1 N := by
    rcases hhval with h | h
    · rw [h]
    · rw [h]; exact (sts_scale_order N hN1).1
  obtain ⟨hh0', hhτ, -, hH0⟩ := sts_h_bounds N hN1 L.I.h hhval
  have hIa : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hL.order.trans hL.suffix).trans hL.stop⟩
  have HT := hT F N L hNT hS hout
  have hcardι : (Fintype.card {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 := Fintype.card_subtype_le (sts_ok F N L.I.h (Ct * logScale N ^ mt))
    have h2 : Fintype.card (StsCls N) = (sts_K N + 1) * (sts_K N + 1) := by
      simp [StsCls, Fintype.card_prod, Fintype.card_fin]
    have h3 : ((Fintype.card {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} : ℕ) : ℝ) ≤
        ((sts_K N : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 (h1.trans h2.le)
      push_cast at this
      nlinarith [this]
    exact h3.trans (sts_K_sq N (by omega))
  have hyp : ∀ e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e},
      F.α ≤ (fun _ => sts_s F L) e ∧ (fun _ => sts_s F L) e ≤ (fun _ => sts_s F L + L.I.h) e ∧
      (fun _ => sts_s F L + L.I.h) e ≤ F.α + scTau N ∧
      0 < (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_r F N e.1) e ∧
      0 < (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_U F N L.I.h e.1) e ∧
      (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_r F N e.1) e ≤
        ((fun _ => sts_s F L + L.I.h) e - (fun _ => sts_s F L) e) *
          (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_U F N L.I.h e.1) e ∧
      scRf N ≤ (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_Y F N L.I.h (Ct * logScale N ^ mt) e.1) e ∧
      (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_Y F N L.I.h (Ct * logScale N ^ mt) e.1) e ≤ scTau N := by
    rintro ⟨e, hok⟩
    obtain ⟨hY1, hY2, hr⟩ := hok
    have hpos_r : 0 < sts_r F N e := mul_pos two_pos (mul_pos (sts_eps_pos F.E N hN1) (by positivity))
    have hpos_U : 0 < sts_U F N L.I.h e :=
      mul_pos four_pos (mul_pos (div_pos (sts_eps_pos F.E N hN1) hH0) (by positivity))
    have hmin := min_le_right L.I.a (F.α + scTau N - L.I.h)
    have hmin2 := le_min hL.start (show F.α ≤ F.α + scTau N - L.I.h by linarith)
    refine ⟨hmin2, by unfold sts_s; linarith, by unfold sts_s; linarith, hpos_r, hpos_U, ?_, hY1, hY2⟩
    show sts_r F N e ≤ (sts_s F L + L.I.h - sts_s F L) * sts_U F N L.I.h e
    rw [show sts_s F L + L.I.h - sts_s F L = L.I.h by ring]
    exact hr
  have H4 := h4 F N L hN4 hS ⟨_,hout⟩
    {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} hcardι
    (fun _ => sts_s F L) (fun _ => sts_s F L + L.I.h) (fun e => sts_r F N e.1) (fun e => sts_U F N L.I.h e.1)
    (fun e => sts_Y F N L.I.h (Ct * logScale N ^ mt) e.1) hyp
  obtain ⟨hτpad', -, -, hCτ', hCτ2', -, -, -⟩ := hpad F N (L.I.from' back) hNp hS
  have hκρ' : κ * scRho N ≤ scRf N := hκρ N hN3
  have hsmN : 8 * (Ct * logScale N ^ mt) * logScale N * Real.sqrt (L.I.h / likelihoodScale N) ≤ scTau N :=
    hNS N L.I.h hNS' hH0.le hhs
  have hΛb : Ct * logScale N ^ mt ≤ K1 * logScale N ^ n :=
    le_trans (le_abs_self _) (sts_pow_le Ct K1 (logScale N) mt n hKCt hL1 (by omega) hK0)
  have hΛ0b : |Cl * logScale N ^ ml| ≤ K1 * logScale N ^ n :=
    sts_pow_le Cl K1 (logScale N) ml n hKCl hL1 (by omega) hK0
  have hΛcb : C₀ * logScale N ^ m₀ ≤ K1 * logScale N ^ n :=
    le_trans (le_abs_self _) (sts_pow_le C₀ K1 (logScale N) m₀ n hKC0 hL1 (by omega) hK0)
  have hΛc0 : 0 ≤ C₀ * logScale N ^ m₀ := mul_nonneg hC₀.le (pow_nonneg hL0 _)
  have hΛ₁b : CT * logScale N ^ mT ≤ K1 * logScale N ^ n :=
    le_trans (le_abs_self _) (sts_pow_le CT K1 (logScale N) mT n (by rw [abs_of_pos hCT]; exact hKCT) hL1
      (by omega) hK0)
  have hΛ₁0 : 0 ≤ CT * logScale N ^ mT := mul_nonneg hCT.le (pow_nonneg hL0 _)
  have HAdj := hAdj F N L (by omega) hS ⟨_,hout⟩
  have hea : a+2+1 = a+3 := by ring
  have heb : a+1+1 = a+2 := by ring
  refine arr_hat_mono (arr_hat_inter (a := a+1) hp1 (heb ▸ HT)
    (heb ▸ arr_hat_inter (a := a+2) hp1 (hea ▸ H4) (hea ▸ HAdj))) ?_
  intro Zh ξ H
  let Z := shift Zh ξ
  let Y := arr_hat_y F L χ Zh Z
  obtain ⟨OT,hOT,hTube⟩ := H.1
  obtain ⟨O4,hO4,hFour⟩ := H.2.1
  obtain ⟨Oj,hOj,hAdj'⟩ := H.2.2
  dsimp only
  intro S₀ hPr _
  let Lc := |Cl| *logScale N^ml
  have hLc : 0 ≤ Lc := by unfold Lc; positivity
  have hdeg (i : Fin N) (hi : i ∈ S₀) :
      (((S₀.erase i).filter fun j => L.I.near F.E back (Z i) (Z j)).card : ℝ) ≤ Lc :=
    (hPr.degree i hi).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hL0 _))
  obtain ⟨Ormv,hOrmv,hNe⟩ := mkt_removal F L back Z S₀ O4 Lc hLc hdeg
  have hp0 := zero_le_one.trans hp1
  have hJ : 0 ≤ J := by unfold J; positivity
  have hOU : (((OT ∪ Oj) ∪ O4) ∪ Ormv).card ≤ ((OT ∪ Oj).card + O4.card) + Ormv.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hOU' : (((((OT ∪ Oj) ∪ O4) ∪ Ormv).card : ℕ) : ℝ) ≤
      (OT.card : ℝ) + Oj.card + (2+Lc)*O4.card := by
    have h1 : (((((OT ∪ Oj) ∪ O4) ∪ Ormv).card : ℕ) : ℝ) ≤
        ((OT ∪ Oj).card : ℝ)+O4.card+Ormv.card := by exact_mod_cast hOU
    have h2 : (((OT ∪ Oj).card : ℕ) : ℝ) ≤ (OT.card : ℝ)+Oj.card := by exact_mod_cast Finset.card_union_le OT Oj
    nlinarith only [h1,h2,hOrmv]
  refine ⟨((OT ∪ Oj) ∪ O4) ∪ Ormv, ?_, fun S S' hSS₀ hSO hSS' hCo _ _ => ?_⟩
  · have hT' : (OT.card : ℝ) ≤ CT*logScale N^mU*likelihoodScale N :=
      hOT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL1 (le_max_left _ _)) hCT.le) hp0)
    have hJ' : (Oj.card : ℝ) ≤ Cj*logScale N^mU*likelihoodScale N :=
      hOj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL1 (by unfold mU; omega)) hCj.le) hp0)
    have h4' : (2+Lc)*O4.card ≤ J*logScale N^mU*likelihoodScale N := by
      have hL' : 2+Lc ≤ (2+|Cl|)*logScale N^ml := by
        unfold Lc
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL1)) le_rfl
      calc
        _ ≤ ((2+|Cl|)*logScale N^ml)*(C4*logScale N^m4*likelihoodScale N) :=
          mul_le_mul hL' hO4 (Nat.cast_nonneg _) (by positivity)
        _ = J*logScale N^(m4+ml)*likelihoodScale N := by unfold J; rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hL1 (by unfold mU; omega)) hJ) hp0
    exact hOU'.trans ((add_le_add (add_le_add hT' hJ') h4').trans_eq (by ring))
  have htkeep (i : Fin N) (hi : i ∈ S) : i ∉ OT := fun he =>
    hSO i hi (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he)))
  have hjkeep (i : Fin N) (hi : i ∈ S) : i ∉ Oj := fun he =>
    hSO i hi (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he)))
  have h4keep (i : Fin N) (hi : i ∈ S) : i ∉ O4 := fun he =>
    hSO i hi (Finset.mem_union_left _ (Finset.mem_union_right _ he))
  have hNe' (i : Fin N) (hi : i ∈ S) (j : Fin N) (hij : Ne F L back Z S₀ i j) : j ∉ O4 :=
    hNe _ _ hij (fun he => hSO i hi (Finset.mem_union_right _ he))
  have hTS := hTube S (fun i hi => Finset.mem_compl.mpr (htkeep i hi))
  exact w2_hat_source_chain P hP Bs T pad Cf cf κ hκ0.le F L back Z Y (Ct * logScale N ^ mt)
    (Cl * logScale N ^ ml) (C₀ * logScale N ^ m₀) (CT * logScale N ^ mT) C4 K1 CB cB n mB S₀ S S'
    (by omega) hS hL hPr hSS₀ hSS' hK1 hC4.le (le_of_eq hCBdef.symm) (le_of_eq hmBdef.symm)
    hΛb hΛ0b hΛcb hΛc0 hΛ₁b hΛ₁0 hsmN hκρ' hτpad' hCτ' hCτ2' hN200 hTS hCo
    (fun z hz i j hf hi hj => hAdj' z hz.2 i (hjkeep _ hi) j (hjkeep _ hj) hf)
    O4 h4keep hNe'
    (fun e hok z'' hz'' 𝒮 h𝒮 D hD => hFour ⟨e,hok⟩ z'' hz'' 𝒮 h𝒮 D hD)
    (fun h z Y => hB N h z Y hNB)

end ChaosF.Proofs
