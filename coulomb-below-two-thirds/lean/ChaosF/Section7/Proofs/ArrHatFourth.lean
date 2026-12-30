module

public import ChaosF.Section7.Proofs.ArrHatFinal
public import ChaosF.Section7.Proofs.ArrHatFourthClass
public import ChaosF.Section7.Proofs.ArrHatFourthDegree
public import ChaosF.Section7.Proofs.MktFourth

/-! # Near fourth-label partners of translated fine pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- Near partners of the fine endpoint and the marked label on the shifted array. -/
theorem arr_hat_fourth (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (hClass : arr_hat_Class P Bs T pad Cf cf κ χ)
    (hadj : arr_hat_Adj P Bs T pad Cf cf κ χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L false Z i),
          ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L false Z S₀ i l + bn F L false Z S₀ k l) ≤
        Λ₁ * (L.nn * scTau L.nn * scRho L.nn * L.f' * L.sq) := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨Cq, hCq, mq, Nq, hq⟩ := arr_hat_fourth_class P hP Bs T pad Cf cf κ (a + 1 + 1) χ (by linarith) hClass 3 98 2
  obtain ⟨Cj, hCj, mj, Nj, hAdj⟩ := hadj (a + 1 + 1) (by linarith)
  obtain ⟨Ns, hsm⟩ := mkt_small P Bs T pad Cf cf
  obtain ⟨Nl, hlev⟩ := tasm_level 1
  obtain ⟨Cl', hCl'⟩ : ∃ x : ℝ, x = |Cl| := ⟨_, rfl⟩
  obtain ⟨Cfin, hCfin⟩ : ∃ x : ℝ, x = 10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 := ⟨_, rfl⟩
  have hCl0 : 0 ≤ Cl' := by rw [hCl']; exact abs_nonneg _
  have hCfin0 : 0 ≤ Cfin := by
    rw [hCfin]; exact mul_nonneg (mul_nonneg (by norm_num) hCq.le) (pow_nonneg (by linarith) 3)
  have hCC : 0 < Cfin + (2 + Cl') * Cq + 1 := by
    have h1 : 0 ≤ (2 + Cl') * Cq := mul_nonneg (by linarith) hCq.le
    linarith
  refine ⟨Cfin + (2 + Cl') * Cq + 1 + Cj, 1, by linarith, one_pos, mq + ml + (6 + 3 * max m₀ ml) + mj,
    200 + Nq + Ns + Nl + Nj, ?_⟩
  intro F N L hN hS hout
  have hL := hout.1
  have hN200 : 200 ≤ N := by omega
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL1, hlogL2⟩ := tasm_logScale N h3
  have hlog1 := tcl_log_ge_one N h3
  have hL0 : 0 ≤ logScale N := by linarith
  obtain ⟨hh0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  obtain ⟨hτpad, hRρ, hεpos, hCτ, hCτ2, hτ0, hτ1, hCf0⟩ := hsm F N L.I.a (by omega) hS
  have hθ : F.θ - F.α ≤ scTau N := hS.ok.length
  have hRf : 0 < scRf N := by unfold scRf powScale; positivity
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hβ := hS.env.beta
  -- the step height
  have hhlow : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ L.I.h := by
    rcases hL.level with ⟨hh, -⟩ | ⟨hh, -⟩ <;> rw [hh]
    · unfold sch1 powScale
      apply Real.rpow_le_rpow_of_exponent_le hN1; norm_num [eta]
    · unfold scH powScale
      apply Real.rpow_le_rpow_of_exponent_le hN1; norm_num [eta]
  have hh0' : 0 < L.I.h := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hhlow
  have hh1 : L.I.h ≤ 1 := by linarith
  have hdp0 : 0 ≤ dPlus L.I.h N := by
    unfold dPlus; exact Real.rpow_nonneg (mul_nonneg hN0.le hh0'.le) _
  have hdp1 : dPlus L.I.h N ≤ 1 := by
    unfold dPlus
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
    have e : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hN0.le (by norm_num)]; norm_num
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hhlow hN0.le
    linarith
  have hε_ge : 1 / (N : ℝ) ≤ F.E.ε N := by
    show 1 / (N : ℝ) ≤ coreRadius F.E.β N
    unfold coreRadius
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hN1; linarith [hβ.2]
  have hε1 : F.E.ε N ≤ 1 := by
    show coreRadius F.E.β N ≤ 1
    unfold coreRadius
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hβ.1])
  have hL2 : logScale N ^ 2 ≤ 16 * N := mkt_sq_le_sixteen N (by omega) (logScale N) hL0 hlogL2
  obtain ⟨K, hK1, hK2⟩ := mkt_K_choice N hN200 (F.E.ε N) (dPlus L.I.h N) (logScale N ^ 2) hε_ge hε1 hdp0 hdp1
    (sq_nonneg _) hL2
  have hKcard := mkt_iota_card K N hN200 hK2 hlog1
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hθ hh0
  have hhτ : L.I.h ≤ scTau N := by linarith
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := mkt_window_exists F.α (scTau N) L.I.a L.I.b L.I.h hh0' hhτ hL.start
    hL.order hL.len (by linarith [hL.suffix, hL.stop])
  -- the class data (all classes; the sum runs over the ordered ones `E`)
  obtain ⟨rr, hrr⟩ : ∃ rr : Fin (K + 1) × Fin (K + 1) × Bool → ℝ,
      ∀ e, rr e = 2 * (F.E.ε N * 2 ^ (e.1 : ℕ)) := ⟨fun e => 2 * (F.E.ε N * 2 ^ (e.1 : ℕ)), fun e => rfl⟩
  obtain ⟨uu, huu⟩ : ∃ uu : Fin (K + 1) × Fin (K + 1) × Bool → ℝ,
      ∀ e, uu e = max (4 * (F.E.ε N / L.I.h * 2 ^ (e.2.1 : ℕ))) (rr e / L.I.h) :=
    ⟨fun e => max (4 * (F.E.ε N / L.I.h * 2 ^ (e.2.1 : ℕ))) (rr e / L.I.h), fun e => rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (K + 1) × Fin (K + 1) × Bool → Fin 4,
      ∀ e, cc e = if e.2.2 then 2 else 0 := ⟨fun e => if e.2.2 then 2 else 0, fun e => rfl⟩
  have hcc_c : ∀ e, cc e = 0 ∨ cc e = 2 := fun e => by
    rw [hcc e]; cases e.2.2 <;> simp
  have hτc : ∀ e (τ : Fin 4 → Fin N), τ (cc e) = if e.2.2 then τ 2 else τ 0 := fun e τ => by
    rw [hcc e]; cases e.2.2 <;> rfl
  have hrr_pos : ∀ e, 0 < rr e := fun e => by
    rw [hrr e]; exact mul_pos (by norm_num) (mul_pos hεpos (by positivity))
  have huu_pos : ∀ e, 0 < uu e := fun e => by
    rw [huu e]
    exact lt_max_of_lt_left (mul_pos (by norm_num) (mul_pos (div_pos hεpos hh0') (by positivity)))
  have hrr_le : ∀ e, rr e ≤ L.I.h * uu e := fun e => by
    rw [huu e]
    calc rr e = L.I.h * (rr e / L.I.h) := by field_simp
      _ ≤ L.I.h * max (4 * (F.E.ε N / L.I.h * 2 ^ (e.2.1 : ℕ))) (rr e / L.I.h) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hh0'.le
  have hmw1 : 5 * scRf N ≤ ((t₁ + 8 * L.h') - t₁) * (8 * logScale N ^ 2) := by
    have e1 : (t₁ + 8 * L.h') - t₁ = 8 * L.h' := by ring
    have hL2' : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
    rw [e1]
    nlinarith [mul_nonneg hh0.le (sub_nonneg.2 hL2')]
  have hιcard : Fintype.card (Fin (K + 1) × Fin (K + 1) × Bool) = (K + 1) * (K + 1) * 2 := by
    simp [Fintype.card_prod]; ring
  have hGp := hq F N L (by omega) hS ⟨_, hout⟩ (Fin (K + 1) × Fin (K + 1) × Bool)
    (by rw [hιcard]; exact hKcard.1) (by rw [hιcard]; exact hKcard.2) cc (fun _ => s) (fun _ => s + L.I.h) rr uu
    t₁ (t₁ + 8 * L.h') hcc_c ht1 (by linarith) ht2 hmw1 (fun e => by
      refine ⟨hs1, ?_, hs4, hrr_pos e, huu_pos e, ?_⟩
      · show s ≤ s + L.I.h; linarith
      · show rr e ≤ (s + L.I.h - s) * uu e
        rw [show s + L.I.h - s = L.I.h by ring]; exact hrr_le e)
  have hAj := hAdj F N L (by omega) hS ⟨_, hout⟩
  refine arr_hat_mono (arr_hat_inter (a := a + 1) (tut_log_le_p N (by omega)).2 hGp hAj) ?_
  intro Zh ξ h
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨Oc, hOc, hcount⟩ := h.1
  obtain ⟨Oj, hOj, hAdjZ⟩ := h.2
  dsimp only
  intro S₀ hPr _
  have hΛn : 0 ≤ Cl' * logScale N ^ ml := mul_nonneg hCl0 (pow_nonneg hL0 _)
  have hdeg : ∀ l ∈ S₀, (((S₀.erase l).filter fun i => L.I.near F.E false (Z l) (Z i)).card : ℝ) ≤
      Cl' * logScale N ^ ml := fun l hl =>
    (hPr.degree l hl).trans (mul_le_mul_of_nonneg_right (by rw [hCl']; exact le_abs_self _) (pow_nonneg hL0 _))
  obtain ⟨O', hO'card, hO'⟩ := mkt_removal F L false Z S₀ Oc _ hΛn hdeg
  have hlik : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  refine ⟨(Oc ∪ O') ∪ Oj, ?_, fun S S' hSS₀ havoidAll hSS' hCo Λ₁ hΛ₁ => ?_⟩
  · have hUn : ((Oc ∪ O').card : ℝ) ≤ (2 + Cl' * logScale N ^ ml) * Oc.card := by
      have h1 : ((Oc ∪ O').card : ℝ) ≤ (Oc.card : ℝ) + O'.card := by exact_mod_cast Finset.card_union_le Oc O'
      have h2 : (O'.card : ℝ) ≤ (1 + Cl' * logScale N ^ ml) * Oc.card := hO'card
      nlinarith
    have hOc' : (Oc.card : ℝ) ≤ Cq * logScale N ^ mq * likelihoodScale N :=
      hOc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogL1 mq) hCq.le) hlik)
    have hY : (1 : ℝ) ≤ logScale N ^ ml := one_le_pow₀ hL1
    have hX : 0 ≤ logScale N ^ mq * likelihoodScale N := mul_nonneg (pow_nonneg hL0 _) hlik
    have hA := mkt_card_arith Cl' Cq (logScale N ^ ml) (logScale N ^ mq * likelihoodScale N)
      (Cfin + (2 + Cl') * Cq + 1) hCl0 hCq.le hY hX (by linarith)
    have hpow : logScale N ^ (mq + ml) ≤ logScale N ^ (mq + ml + (6 + 3 * max m₀ ml)) :=
      pow_le_pow_right₀ hL1 (by omega)
    have hpow2 : logScale N ^ ml * (logScale N ^ mq * likelihoodScale N) ≤
        logScale N ^ (mq + ml + (6 + 3 * max m₀ ml)) * likelihoodScale N := by
      have e : logScale N ^ ml * (logScale N ^ mq * likelihoodScale N) = logScale N ^ (mq + ml) * likelihoodScale N := by
        rw [pow_add]; ring
      rw [e]; exact mul_le_mul_of_nonneg_right hpow hlik
    have hCpos : 0 ≤ Cfin + (2 + Cl') * Cq + 1 := by
      have h1 : 0 ≤ (2 + Cl') * Cq := mul_nonneg (by linarith) hCq.le
      linarith
    have hbase : ((Oc ∪ O').card : ℝ) ≤ (Cfin + (2 + Cl') * Cq + 1) *
        logScale N ^ (mq + ml + (6 + 3 * max m₀ ml)) * likelihoodScale N := by
      calc ((Oc ∪ O').card : ℝ) ≤ (2 + Cl' * logScale N ^ ml) * Oc.card := hUn
        _ ≤ (2 + Cl' * logScale N ^ ml) * (Cq * logScale N ^ mq * likelihoodScale N) :=
            mul_le_mul_of_nonneg_left hOc' (by have := mul_nonneg hCl0 (pow_nonneg hL0 ml); linarith)
        _ = (2 + Cl' * logScale N ^ ml) * (Cq * (logScale N ^ mq * likelihoodScale N)) := by ring
        _ ≤ (Cfin + (2 + Cl') * Cq + 1) * (logScale N ^ ml * (logScale N ^ mq * likelihoodScale N)) := hA
        _ ≤ (Cfin + (2 + Cl') * Cq + 1) * (logScale N ^ (mq + ml + (6 + 3 * max m₀ ml)) * likelihoodScale N) :=
            mul_le_mul_of_nonneg_left hpow2 hCpos
        _ = (Cfin + (2 + Cl') * Cq + 1) * logScale N ^ (mq + ml + (6 + 3 * max m₀ ml)) * likelihoodScale N := by ring
    have hcard : (((Oc ∪ O') ∪ Oj).card : ℝ) ≤ ((Oc ∪ O').card : ℝ) + Oj.card := by
      exact_mod_cast Finset.card_union_le (Oc ∪ O') Oj
    have hbase' := hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL1 (show mq + ml + (6 + 3 * max m₀ ml) ≤ mq + ml + (6 + 3 * max m₀ ml) + mj by omega))
      hCpos) hlik)
    have hj' := hOj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL1 (show mj ≤ mq + ml + (6 + 3 * max m₀ ml) + mj by omega))
      hCj.le) hlik)
    linarith only [hcard, hbase', hj']
  · have hSO : ∀ i ∈ S, i ∉ Oc ∪ O' := fun i hi h => havoidAll i hi (Finset.mem_union_left _ h)
    have hSOj : ∀ i ∈ S, i ∉ Oj := fun i hi h => havoidAll i hi (Finset.mem_union_right _ h)
    intro z hz
    obtain ⟨z', hz'sh, hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
    have hz'0 : 0 < z' := hz0.trans_le hzz
    have hbτ : L.I.b ≤ F.α + scTau N := by linarith [hL.suffix, hL.stop, hθ]
    have hbn : ∀ i l, 0 ≤ bn F L false Z S₀ i l := fun i l => by
      unfold S7.bn; split_ifs
      · exact mkt_pb_nonneg L.I F.E false (Z i) (Z l) hL.order hεpos hh0'
      · exact le_rfl
    have hshell := tasm_sum_shell F L false Z κ hκ0.le y z z' hz0 (Icc L.I.b L.T') hzz hz'z S
      (fun i j => ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L false Z i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L false Z S₀ i l + bn F L false Z S₀ k l))
      (fun i j => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => add_nonneg (hbn i l) (hbn k l))
    refine hshell.trans ?_
    -- the classes: the ordered classes `E` with the smallness `r ≤ d₊`
    obtain ⟨E, hE⟩ : ∃ E : Finset (Fin (K + 1) × Fin (K + 1) × Bool), E = Finset.univ.filter fun e =>
        F.E.ε N * 2 ^ (e.1 : ℕ) ≤ 2 * (F.E.ε N * 2 ^ (e.2.1 : ℕ)) ∧
          F.E.ε N * 2 ^ (e.1 : ℕ) ≤ 2 * dPlus L.I.h N := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : Fin (K + 1) × Fin (K + 1) × Bool → ℝ, ∀ e, W e = 2 * (N : ℝ)⁻¹ /
        ((F.E.ε N * 2 ^ (e.1 : ℕ) / 2) * (F.E.ε N / L.I.h * 2 ^ (e.2.1 : ℕ))) := ⟨_, fun e => rfl⟩
    have hW0 : ∀ e, 0 ≤ W e := fun e => by
      rw [hW e]
      exact div_nonneg (by positivity) (mul_nonneg (div_nonneg (mul_nonneg hεpos.le (by positivity)) (by norm_num))
        (mul_nonneg (div_nonneg hεpos.le hh0'.le) (by positivity)))
    obtain ⟨cp, hcp⟩ : ∃ cp : Fin (K + 1) × Fin (K + 1) × Bool → Fin N → Fin N → Fin N → Fin N → Prop,
        ∀ e i j k l, cp e i j k l ↔ (S7.Ne F L false Z S₀ (if e.2.2 then k else i) l ∧
          ∃ t ∈ Icc s (s + L.I.h), ‖(F.E.φ t L.I.a (Z (if e.2.2 then k else i))).1 -
              (F.E.φ t L.I.a (Z l)).1‖ ≤ rr e ∧
            ‖(F.E.φ t L.I.a (Z (if e.2.2 then k else i))).2 -
              (F.E.φ t L.I.a (Z l)).2‖ ≤ uu e) :=
      ⟨fun e i j k l => S7.Ne F L false Z S₀ (if e.2.2 then k else i) l ∧
          ∃ t ∈ Icc s (s + L.I.h), ‖(F.E.φ t L.I.a (Z (if e.2.2 then k else i))).1 -
              (F.E.φ t L.I.a (Z l)).1‖ ≤ rr e ∧
            ‖(F.E.φ t L.I.a (Z (if e.2.2 then k else i))).2 -
              (F.E.φ t L.I.a (Z l)).2‖ ≤ uu e, fun _ _ _ _ _ => Iff.rfl⟩
    -- the covering of a near pair by a class (with the prescribed bit)
    have hnear_cov : ∀ (bl : Bool) (i l : Fin N), i ∈ S₀ → l ∈ S₀ → S7.Ne F L false Z S₀ i l →
        ∃ e ∈ E, e.2.2 = bl ∧ (∃ t ∈ Icc s (s + L.I.h), ‖(F.E.φ t L.I.a (Z i)).1 -
            (F.E.φ t L.I.a (Z l)).1‖ ≤ rr e ∧
          ‖(F.E.φ t L.I.a (Z i)).2 - (F.E.φ t L.I.a (Z l)).2‖ ≤ uu e) ∧
        L.I.pb F.E false (Z i) (Z l) ≤ W e := by
      intro bl i l hi hl hNe
      obtain ⟨a, b, haK, hbK, t₀, ht₀, hx, hv, hpb, hord, hdp⟩ := mkt_near_cover P Bs T pad Cf cf F L false hS
        (logScale N ^ 2) (dPlus L.I.h N) K (Z i) (Z l) hεpos hL.order hL.len hh0' hh1 hL.start hbτ hhτ hτ.le
        hτpad hCτ hCτ2 (hPr.speed i hi) (hPr.speed l hl) (sq_nonneg _) hNe.2.2.2 hK1 s hs1 hs2 hs3 hs4
      refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, bl), ?_, rfl, ⟨t₀, ht₀, ?_, ?_⟩, ?_⟩
      · rw [hE, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hord, hdp⟩
      · rw [hrr]; exact hx
      · rw [huu]; exact hv.trans (le_max_left _ _)
      · refine hpb.trans (le_of_eq ?_)
        rw [hW]
        simp only [charge]
        field_simp
        ring
    -- the sums: the weights `bn i l` (base label `i`, bit false) and `bn k l` (base label `k`, bit true)
    set p := Fine F L false Z y κ z' (Icc L.I.b L.T') with hpdef
    set m := Marked' F L false Z with hmdef
    have hsp : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hCo.speed _ (hSS' hi)
    have hbnN : ∀ i l, 0 < bn F L false Z S₀ i l → S7.Ne F L false Z S₀ i l := fun i l h => by
      by_contra hc
      unfold S7.bn at h
      rw [if_neg hc] at h
      exact lt_irrefl _ h
    have hcov1 : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S₀, j ≠ i → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l ≠ k →
        p i j → m i k → 0 < bn F L false Z S₀ i l → ∃ e ∈ E, cp e i j k l ∧ bn F L false Z S₀ i l ≤ W e := by
      intro i hi j _ k _ l hl _ _ _ _ _ _ _ _ hpos
      obtain ⟨e, he, hbit, htube, hpb⟩ := hnear_cov false i l (hSS₀ hi) hl (hbnN i l hpos)
      have hbi : bn F L false Z S₀ i l = L.I.pb F.E false (Z i) (Z l) := by
        unfold S7.bn; rw [if_pos (hbnN i l hpos)]
      refine ⟨e, he, ?_, ?_⟩
      · rw [hcp]; simp only [hbit]; exact ⟨hbnN i l hpos, htube⟩
      · rw [hbi]; exact hpb
    have hcov2 : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S₀, j ≠ i → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l ≠ k →
        p i j → m i k → 0 < bn F L false Z S₀ k l → ∃ e ∈ E, cp e i j k l ∧ bn F L false Z S₀ k l ≤ W e := by
      intro i _ j _ k hk l hl _ _ _ _ _ _ _ _ hpos
      obtain ⟨e, he, hbit, htube, hpb⟩ := hnear_cov true k l (hSS₀ hk) hl (hbnN k l hpos)
      have hbk : bn F L false Z S₀ k l = L.I.pb F.E false (Z k) (Z l) := by
        unfold S7.bn; rw [if_pos (hbnN k l hpos)]
      refine ⟨e, he, ?_, ?_⟩
      · rw [hcp]; simp only [hbit]; exact ⟨hbnN k l hpos, htube⟩
      · rw [hbk]; exact hpb
    -- the quadruples of a class avoid the omitted labels
    have havoid : ∀ e τ, τ ∈ mkt_quad S S₀ p m (cp e) → ∀ i, τ i ∉ Oc := by
      intro e τ hτq i
      simp only [mkt_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hτq
      obtain ⟨-, h0S, h1S, h2S, -, -, -, hcτ⟩ := hτq
      rw [hcp] at hcτ
      obtain ⟨hNe, -⟩ := hcτ
      have hcS : τ (cc e) ∈ S := by rw [hτc e τ]; split_ifs; exacts [h2S, h0S]
      have hnO : τ (cc e) ∉ O' := fun h => hSO _ hcS (Finset.mem_union_right _ h)
      have hNe' : S7.Ne F L false Z S₀ (τ (cc e)) (τ 3) := by rw [hτc e τ]; exact hNe
      fin_cases i
      · exact fun h => hSO _ h0S (Finset.mem_union_left _ h)
      · exact fun h => hSO _ h1S (Finset.mem_union_left _ h)
      · exact fun h => hSO _ h2S (Finset.mem_union_left _ h)
      · exact hO' _ _ hNe' hnO
    -- the quadruples of a class: injective, fine `(0,1)`, and the class predicate `mkt_Q4`
    have hquad : ∀ e τ, τ ∈ mkt_quad S S₀ p m (cp e) →
        Function.Injective τ ∧ Fine F L false Z y κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧
        mkt_Q4 F N L.I.a s (s + L.I.h) (rr e) (uu e) t₁ (t₁ + 8 * L.h') (cc e)
          (fun k => Z (τ k)) := by
      intro e τ hτq
      simp only [mkt_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hτq
      obtain ⟨hinj, h0S, h1S, h2S, h3S₀, hpτ, hmτ, hcτ⟩ := hτq
      refine ⟨hinj, hpτ, ?_⟩
      unfold mkt_Q4
      refine ⟨?_, ?_, ?_⟩
      · intro k
        fin_cases k
        · exact hsp _ h0S
        · exact hsp _ h1S
        · exact hsp _ h2S
        · exact hPr.speed _ h3S₀
      · rw [hcp] at hcτ
        obtain ⟨-, t, ht, h1, h2⟩ := hcτ
        refine ⟨t, ht, ?_, ?_⟩
        · show ‖(F.E.φ t L.I.a (Z (τ (cc e)))).1 - (F.E.φ t L.I.a (Z (τ 3))).1‖ ≤ rr e
          rw [hτc e τ]; exact h1
        · show ‖(F.E.φ t L.I.a (Z (τ (cc e)))).2 - (F.E.φ t L.I.a (Z (τ 3))).2‖ ≤ uu e
          rw [hτc e τ]; exact h2
      · obtain ⟨t', ht', hta, htb, hx⟩ := hmτ
        exact ⟨t', hwin t' ht' hta htb, hx⟩
    -- the degrees of the quadruples
    obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, Dn = 4 * (max ⌈C₀ * logScale N ^ m₀⌉₊ ⌈Cl' * logScale N ^ ml⌉₊) ^ 3 :=
      ⟨_, rfl⟩
    have hdegE : ∀ e (v : Fin N), ((mkt_quad S S₀ p m (cp e)).filter fun τ => ∃ i, τ i = v).card ≤ Dn := by
      intro e v
      rw [hDn]
      refine arr_hat_fourth_degree F L Z S₀ S' S₀ (C₀ * logScale N ^ m₀) (Cl' * logScale N ^ ml) hCo hdeg
        (cc e) (hcc_c e) (mkt_quad S S₀ p m (cp e)) ?_ v
      intro τ hτq
      simp only [mkt_quad, Finset.mem_filter, Finset.mem_univ, true_and] at hτq
      obtain ⟨hinj, h0S, h1S, h2S, h3S₀, hpτ, hmτ, hcτ⟩ := hτq
      rw [hcp] at hcτ
      obtain ⟨hNe, -⟩ := hcτ
      have hne02 : τ 0 ≠ τ 2 := hinj.ne (by decide)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i
        exacts [hSS₀ h0S, hSS₀ h1S, hSS₀ h2S, h3S₀]
      · exact ⟨hSS' h0S, hSS' h1S, hAdjZ z' hz'ρ _ (hSOj _ h0S) _ (hSOj _ h1S) hpτ⟩
      · obtain ⟨t, ht, -, -, hx⟩ := hmτ
        have had : (F.cgraph L.I.a Z 20).Adj (τ 0) (τ 2) :=
          (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne02, Or.inl ⟨t, ht, hx.trans (by linarith)⟩⟩
        exact ⟨hSS' h0S, hSS' h2S, Finset.mem_filter.2 ⟨Finset.mem_univ _, had.reachable⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, had.symm.reachable⟩⟩
      · rw [hτc e τ]; exact hNe
    -- the count of the quadruples of a class
    have hcount_e : ∀ e ∈ E, ((mkt_quad S S₀ p m (cp e)).card : ℝ) ≤ Cq * logScale N ^ 4 *
        ((z' / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (8 * L.h' * scRf N ^ 2) *
          (L.I.h * rr e ^ 2 * (uu e * min 1 (uu e ^ 3))))) * (Dn : ℝ) := by
      intro e _
      have hc := hcount e z' hz'sh (mkt_quad S S₀ p m (cp e))
        (fun τ hτ i => havoid e τ hτ i) (fun τ hτ => hquad e τ hτ) Dn (fun v => hdegE e v)
      simp only [add_sub_cancel_left] at hc
      exact hc
    obtain ⟨Bc, hBc⟩ : ∃ B : ℝ, B = 4 * (131072 * (Cq * logScale N ^ 4 * (Dn : ℝ)) *
        (((N : ℝ) * scTau N * z' * ((N : ℝ) * L.h' * scRf N ^ 2)) * Real.sqrt ((N : ℝ)⁻¹ * L.I.h))) := ⟨_, rfl⟩
    have hcls : ∀ e ∈ E, 2 * (charge N / z') * (W e * ((mkt_quad S S₀ p m (cp e)).card : ℝ)) ≤ Bc := by
      intro e he
      have hEm := he
      rw [hE, Finset.mem_filter] at hEm
      obtain ⟨-, hxy, hdp⟩ := hEm
      have hWe : W e = 4 * (2 * (N : ℝ)⁻¹ / ((rr e / 4) * uu e)) := by
        rw [hW e, huu e, hrr e]
        exact mkt_W_eq _ _ _ _ _ hεpos hh0' (by positivity) (by positivity) hxy
      have hrd : rr e / 4 ≤ ((N : ℝ) * L.I.h) ^ (-(1 / 2 : ℝ)) := by
        rw [hrr e]; unfold dPlus at hdp; linarith
      have hb := mkt_cls_bd (N : ℝ) L.I.h L.h' (scRf N) (scTau N) z' (rr e) (uu e) Cq (logScale N ^ 4)
        (Dn : ℝ) _ (W e) hN0 hh0' (hrr_pos e) (huu_pos e) hτ.le hz'0 hRf hh0.le
        (by positivity) (pow_nonneg hL0 4) hCq.le hrd hWe (hcount_e e he)
      rw [hBc]; exact hb
    have hq0 : 0 ≤ 2 * (charge N / z') := by
      have hq : 0 ≤ charge N := by rw [show charge N = (N : ℝ)⁻¹ from rfl]; positivity
      have := div_nonneg hq hz'0.le
      linarith
    have hBc0 : 0 ≤ Bc := by
      rw [hBc]
      have hA1 : 0 ≤ Cq * logScale N ^ 4 * (Dn : ℝ) :=
        mul_nonneg (mul_nonneg hCq.le (pow_nonneg hL0 4)) (Nat.cast_nonneg _)
      have hA2 : 0 ≤ (N : ℝ) * scTau N * z' * ((N : ℝ) * L.h' * scRf N ^ 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hN0.le hτ.le) hz'0.le)
          (mul_nonneg (mul_nonneg hN0.le hh0.le) (sq_nonneg _))
      exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hA1)
        (mul_nonneg hA2 (Real.sqrt_nonneg _)))
    have hsplit : (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
        ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L false Z S₀ i l + bn F L false Z S₀ k l) else 0) =
        (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
          ∑ l ∈ ((S₀.erase i).erase j).erase k, bn F L false Z S₀ i l else 0) +
        (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i),
          ∑ l ∈ ((S₀.erase i).erase j).erase k, bn F L false Z S₀ k l else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [Finset.sum_add_distrib]
      · simp
    rw [hsplit, mul_add]
    have hH1 := mkt_half_le S S₀ p m E cp (fun i j k l => bn F L false Z S₀ i l) W (2 * (charge N / z'))
      Bc hq0 hBc0 (fun e _ => hW0 e) (fun i j k l => hbn i l) hcov1 hcls
    have hH2 := mkt_half_le S S₀ p m E cp (fun i j k l => bn F L false Z S₀ k l) W (2 * (charge N / z'))
      Bc hq0 hBc0 (fun e _ => hW0 e) (fun i j k l => hbn k l) hcov2 hcls
    beta_reduce at hH1 hH2
    have hcardι : (Fintype.card (Fin (K + 1) × Fin (K + 1) × Bool) : ℝ) ≤ 98 * logScale N ^ 2 := by
      rw [hιcard]
      have h1 : Real.log N ^ 2 ≤ logScale N ^ 2 := pow_le_pow_left₀ (by linarith) hlogL1 2
      linarith [hKcard.2]
    have h5 : (Fintype.card (Fin (K + 1) × Fin (K + 1) × Bool) : ℝ) * Bc +
        (Fintype.card (Fin (K + 1) × Fin (K + 1) × Bool) : ℝ) * Bc ≤ 2 * (98 * logScale N ^ 2) * Bc := by
      have h6 := mul_le_mul_of_nonneg_right hcardι hBc0
      calc _ ≤ 98 * logScale N ^ 2 * Bc + 98 * logScale N ^ 2 * Bc := add_le_add h6 h6
        _ = 2 * (98 * logScale N ^ 2) * Bc := by ring
    have hΛ' : (10 ^ 9 * Cq * (C₀ + Cl' + 2) ^ 3 + (2 + Cl') * Cq + 1) *
        logScale N ^ (mq + ml + (6 + 3 * max m₀ ml)) ≤ Λ₁ := by
      rw [← hCfin]
      refine (mul_le_mul ?_ (pow_le_pow_right₀ hL1 (by omega)) (pow_nonneg hL0 _) ?_).trans hΛ₁
      · linarith
      · linarith
    have hPpos : 0 ≤ (N : ℝ) * scTau N * scRho N * (N * L.h' * scRf N ^ 2) *
        Real.sqrt ((N : ℝ)⁻¹ * L.I.h) := by
      apply mul_nonneg
      · apply mul_nonneg (mul_nonneg (mul_nonneg hN0.le hτ.le) (hz'0.trans_le hz'ρ).le)
        exact mul_nonneg (mul_nonneg hN0.le hh0.le) (sq_nonneg _)
      · exact Real.sqrt_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hΛ' hPpos)
    have hDnb : (Dn : ℝ) ≤ 4 * (C₀ + Cl' + 2) ^ 3 * logScale N ^ (3 * max m₀ ml) := by
      rw [hDn]
      exact (mkt_D_bound (C₀ * logScale N ^ m₀) (Cl' * logScale N ^ ml)
        (mul_nonneg hC₀.le (pow_nonneg hL0 _)) (mul_nonneg hCl0 (pow_nonneg hL0 _))).trans
        (mkt_D_pow (logScale N) C₀ Cl' m₀ ml (max m₀ ml) hL1 hC₀.le hCl0 (le_max_left _ _)
          (le_max_right _ _))
    apply mkt_budget (logScale N) Cq C₀ Cl' (Dn : ℝ) (N : ℝ) (scTau N) z' (scRho N)
      (N * L.h' * scRf N ^ 2) (Real.sqrt ((N : ℝ)⁻¹ * L.I.h)) _ Bc (max m₀ ml)
      (mq + ml + (6 + 3 * max m₀ ml)) hL1 hCq.le hC₀.le hCl0 (by omega) (by positivity) hDnb
      hN0.le hτ.le hz'0.le (by linarith [hz'0, hz'ρ]) (mul_nonneg (mul_nonneg hN0.le hh0.le) (sq_nonneg _))
      (Real.sqrt_nonneg _) hBc
    exact (add_le_add hH1 hH2).trans h5

theorem arr_hat_marker_fourth (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L false Z i),
          ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L false Z S₀ i l + bn F L false Z S₀ k l) ≤
        Λ₁ * (L.nn * scTau L.nn * scRho L.nn * L.f' * L.sq) :=
  arr_hat_assemble hP ha (arr_hat_fourth P hP Bs T pad Cf cf κ a χ hκ ha
    (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ))

end ChaosF.Proofs
