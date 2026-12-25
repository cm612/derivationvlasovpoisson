module

public import ChaosF.Section7.Proofs.HatPropPartnerFar
public import ChaosF.Section7.Proofs.HatPropPartnerNear
public import ChaosF.Section7.Proofs.HatPropPartnerJoin
public import ChaosF.Section7.Proofs.HatPropPartnerReduce
public import ChaosF.Section7.Proofs.HatTestsAssembly
public import ChaosF.Section7.Proofs.ArrRepeatFirst

/-! # Exact translated propagation-partner field -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

set_option maxHeartbeats 900000 in
theorem w2_hat_prop_partner (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propPartner κ χ) := by
  apply arr_hat_assemble hP ha
  intro Cl ml Ct mt C₀ m₀ hC₀
  let b := a+1
  let q := b+1+1+1
  have hq : 0 < q := by dsimp [q,b]; linarith
  have hκ' : 0 < κ+1 := by linarith
  have hκ₀ : 0 ≤ κ := by linarith
  have hrow := arr_light_rows P Bs T pad Cf cf (2*q+1+1) (by linarith)
  have hone := arr_direct_one_event P hP Bs T pad Cf cf (κ+1) (2*q+1+1) hκ' (by linarith)
  have hthree := arr_direct_three_event P hP Bs T pad Cf cf (κ+1) (2*q+1) hκ' (by linarith)
  obtain ⟨A,_,hA,_,mA,nA,hOrd⟩ := (arr_collect (a:=2*q) (arr_collect hrow hone) hthree) Cl ml Ct mt
  obtain ⟨B,hB,mB,nB,hCo⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl q hq
  obtain ⟨nS,hSmall⟩ := w2_hat_partner_bound_small P hP Bs T pad Cf cf κ B Cl mB ml hκ₀ χ hχ
  obtain ⟨C,hC,mC,nC,hFar₀⟩ := w2_hat_partner_far P hP Bs T pad Cf cf κ q hκ hq χ hχ 0
  obtain ⟨D,hD,mD,nD,hFar₁⟩ := w2_hat_partner_far P hP Bs T pad Cf cf κ q hκ hq χ hχ 1
  obtain ⟨R,hR,nR,hThird⟩ := arr_direct_third P Bs T pad Cf cf
  obtain ⟨E,hE,mE,nE,hAdj⟩ := w2_hat_strong_near P hP Bs T pad Cf cf κ χ hχ hκ q hq
  obtain ⟨_,_,nξ,hξlaw⟩ := offset_density_proof P hP Bs T pad Cf cf
  obtain ⟨nW,hWin⟩ := arr_window_setup P Bs T pad Cf cf
  let Y₀ := 1+A+B+C+D+R+E+C₀
  let k := mA+mB+mC+mD+mE+m₀+1
  let Cstar := 14*(1+Y₀)^4
  have hY₀ : 0 < Y₀ := by dsimp [Y₀]; positivity
  have hCstar : 0 < Cstar := by dsimp [Cstar]; positivity
  refine ⟨Cstar,1,hCstar,one_pos,4*k,nA+nB+nS+nC+nD+nR+nE+nξ+nW+3,?_⟩
  intro F N L hn hF hOut
  obtain ⟨G,hG,hOrd'⟩ := hOrd F N L false (by omega) hF hOut.1
  have Ho := arr_hat_lift (a:=q) hP hF hG
  obtain ⟨Gh,hGh,hCo'⟩ := hCo F N L.I.a (by omega) hF
  obtain ⟨_,hprob,hunit,_⟩ := hξlaw F N L.I.a (by omega) hF
  let Uξ : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖ ≤ 1}
  have hUξ : MeasurableSet Uξ := by
    have he : Uξ = ⋂ i : Fin N, {ξ | ‖ξ i‖ ≤ 1} := by ext ξ; simp [Uξ]
    rw [he]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  have Hh : F.OffGood N L.I.a q (fun Zh ξ => Zh ∈ Gh ∧ ξ ∈ Uξ) := by
    refine ⟨Gh ×ˢ Uξ,hGh.1.prod hUξ,fun _ h => h,Gh,hGh.1,?_,?_⟩
    · simpa only [one_mul] using hGh.2
    · intro Zh hZh
      let (i : Fin N) : IsProbabilityMeasure (F.offLaw N L.I.a (Zh i)) := hprob _
      have h := op_unit_ae (ν := fun i => F.offLaw N L.I.a (Zh i)) (fun i => hunit (Zh i))
      have he : {ξ | (Zh,ξ) ∉ Gh ×ˢ Uξ} = {ξ | ¬ ∀ i, ‖ξ i‖ ≤ 1} := by ext ξ; simp [Uξ,hZh]
      rw [he,ae_iff.mp h]
      exact zero_le
  have ho : ∃ Ξ, OutRestart P F L Ξ := ⟨_,hOut⟩
  let Xp : (Fin 3 → Phase) → ℝ := fun w => min 1 (coarseB F N L.I.a (w 0) (w 2))
  have Hp := hFar₀ F N L (by omega) hF ho (fun _ => 1) 1 (arr_direct_one _ _)
  have Ht := hFar₁ F N L (by omega) hF ho Xp (R*logScale N*scTau N^2) (hThird F N L.I.a (by omega) hF)
  have Ha := hAdj F N L (by omega) hF ho
  have hpN := (tut_log_le_p N (by omega)).2
  have hlog := st_logScale_one hF.two
  have hlog₀ : 0 ≤ logScale N := zero_le_one.trans hlog
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hJ (r : ℝ) : F.OffGood N L.I.a r (fun _ _ => True) := by
    refine ⟨univ,MeasurableSet.univ,by simp,univ,MeasurableSet.univ,by simp,by simp⟩
  have H := arr_hat_inter (a:=b) hpN
    (arr_hat_inter (a:=b+1) hpN (arr_hat_inter (a:=b+1+1) hpN Ho Hh)
      (arr_hat_inter (a:=b+1+1) hpN Hp Ht))
    (arr_hat_inter (a:=b+1) hpN (arr_hat_inter (a:=b+1+1) hpN Ha (hJ q)) (hJ (b+1+1)))
  refine arr_hat_mono H ?_
  intro Zh ξ HH
  dsimp only
  intro S₀ hprice hrow₀
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨Oa,hOa,hOrdS⟩ := hOrd' Z HH.1.1.1 S₀ hprice hrow₀
  obtain ⟨Sh,hSh⟩ := hCo' Zh HH.1.1.2.1
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 := HH.1.1.2.2
  obtain ⟨Op,hOp,hpS⟩ := HH.1.2.1
  obtain ⟨Ot,hOt,htS⟩ := HH.1.2.2
  obtain ⟨Oe,hOe,heS⟩ := HH.2.1.1
  let O := ((Oa ∪ Shᶜ) ∪ (Op ∪ Ot)) ∪ Oe
  let A₀ := A*logScale N^mA
  let Cp := C*logScale N^mC
  let Ct' := D*logScale N^mD
  let X₀ := R*logScale N
  let V := logScale N^k
  have hV : 1 ≤ V := one_le_pow₀ hlog
  have hUpos : 0 < V := by linarith
  have hmon (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : m ≤ k) : x*logScale N^m ≤ x*V :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hm) hx
  have hbig : Y₀*V ≤ Cstar*logScale N^(4*k) := by
    rw [show 4*k = k*4 by ring,pow_mul]
    change Y₀*V ≤ 14*(1+Y₀)^4*V^4
    have hY : 1 ≤ 1+Y₀ := by linarith [hY₀]
    have h₁ := le_self_pow₀ hY (by decide : 4 ≠ 0)
    have h₂ := le_self_pow₀ hV (by decide : 4 ≠ 0)
    calc
      _ ≤ (1+Y₀)^4*V^4 :=
        mul_le_mul (show Y₀ ≤ (1+Y₀)^4 by linarith only [h₁]) h₂
          (zero_le_one.trans hV) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hO : (O.card:ℝ) ≤ Cstar*logScale N^(4*k)*likelihoodScale N := by
    have hc (A B : Finset (Fin N)) : ((A∪B).card:ℝ) ≤ (A.card:ℝ)+B.card := by
      exact_mod_cast Finset.card_union_le A B
    have hdel := (hc ((Oa∪Shᶜ)∪(Op∪Ot)) Oe).trans
      (add_le_add ((hc (Oa∪Shᶜ) (Op∪Ot)).trans
        (add_le_add (hc Oa Shᶜ) (hc Op Ot))) le_rfl)
    have hsum : (Oa.card:ℝ)+Shᶜ.card+(Op.card+Ot.card)+Oe.card ≤ Y₀*V*likelihoodScale N := by
      have pp := zero_le_one.trans hpN
      have H₁ := mul_le_mul_of_nonneg_right (hmon A hA.le mA (by dsimp [k]; omega)) pp
      have H₂ := mul_le_mul_of_nonneg_right (hmon B hB.le mB (by dsimp [k]; omega)) pp
      have H₃ := mul_le_mul_of_nonneg_right (hmon C hC.le mC (by dsimp [k]; omega)) pp
      have H₄ := mul_le_mul_of_nonneg_right (hmon D hD.le mD (by dsimp [k]; omega)) pp
      have H₅ := mul_le_mul_of_nonneg_right (hmon E hE.le mE (by dsimp [k]; omega)) pp
      have htemp : (Oa.card:ℝ)+Shᶜ.card+(Op.card+Ot.card)+Oe.card ≤
          (A+B+C+D+E)*V*likelihoodScale N := by
        calc
          _ ≤ A*V*likelihoodScale N+B*V*likelihoodScale N+
                (C*V*likelihoodScale N+D*V*likelihoodScale N)+E*V*likelihoodScale N :=
            add_le_add
              (add_le_add (add_le_add (hOa.trans H₁) (hSh.missing.trans H₂))
                (add_le_add (hOp.trans H₃) (hOt.trans H₄))) (hOe.trans H₅)
          _ = _ := by ring
      exact htemp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [Y₀]; linarith only [hR.le,hC₀.le]) hUpos.le) pp)
    exact (hdel.trans hsum).trans (mul_le_mul_of_nonneg_right hbig (zero_le_one.trans hpN))
  refine ⟨O,hO,?_⟩
  intro S S' hSS₀ havoid hSS' hCo' Λ₁ hΛ z hz
  have hmem (i) (hi : i ∈ S) :
      i ∉ Oa ∧ i ∈ Sh ∧ i ∉ Op ∧ i ∉ Ot ∧ i ∉ Oe := by
    have hh := havoid i hi
    simp only [O,Finset.mem_union,Finset.mem_compl,not_or,not_not] at hh
    exact ⟨hh.1.1.1,hh.1.1.2,hh.1.2.1,hh.1.2.2,hh.2⟩
  have hS₁ : S ⊆ S₀ \ Oa := fun i hi => Finset.mem_sdiff.mpr ⟨hSS₀ hi,(hmem i hi).1⟩
  have hspeed (i) (hi : i ∈ S) := hprice.speed i (hSS₀ hi)
  obtain ⟨⟨Ain,hAin,_,_,⟨Br,hBr,_,_,hrowS⟩,Cn,hCn,_,_,hpair⟩,Dn,hDn,_,_,En,hEn,Xn,hXn,htri⟩ :=
    hOrdS S hS₁
  have hnOut : ∀ i j, 0 ≤ bn F L false Z S₀ i j := by
    intro i j
    have hw := hWin N (by omega) F _ hF
    have ht : L.I.InTime F.E.T :=
      ⟨hw.start.trans hOut.1.start,hOut.1.order,(hOut.1.suffix.trans hOut.1.stop).trans hw.stop,hOut.1.len⟩
    obtain ⟨hh,hh'⟩ := arr_rep_time hF.two hOut.1
    unfold bn
    split
    · exact (arr_rep_pb hF.two hw.env ht hh (hh'.trans hw.short) false (Z i) (Z j)).1
    · exact le_rfl
  have hAdj' (i) (hi : i ∈ S) (j) (hj : j ∈ S)
      (hf : Fine F L false Z y κ z (Icc L.I.b L.T') i j) :
      (F.cgraph L.I.a Z 20).Adj i j := by
    obtain ⟨t,ht,hx⟩ := heS z hz.2 i (hmem i hi).2.2.2.2 j (hmem j hj).2.2.2.2 hf
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hf.1,Or.inl
      ⟨t,⟨(hOut.1.start.trans hOut.1.order).trans ht.1,ht.2.trans hOut.1.stop⟩,hx⟩⟩
  -- Use the two ordinary witnesses on the small shells and the
  -- weighted conditional witnesses on the far shells.
  have hpN' : w2_hat_PartnerRestricted F L false Z y κ Cn S (n:=0) (fun _ => 1) 1
      (fun r => r ≤ scRf N) :=
    hSmall F N L (by omega) hF hOut Zh ξ hξ Sh S (fun i hi => (hmem i hi).2.1) hSh _ _ _ hpair
  have hpF' : w2_hat_PartnerRestricted F L false Z y κ Cp S (n:=0) (fun _ => 1) 1
      (fun r => scRf N ≤ r) :=
    hpS S (fun i hi => (hmem i hi).2.2.1) hspeed
  -- In the ordinary triple witness the scale Xn is an upper bound; the
  -- far witness uses the fixed X₀ scale. Raise both to their sum.
  let X' := Xn+X₀
  have hsmallT : w2_hat_PartnerRestricted F L false Z y κ En S (n:=1) Xp (Xn*scTau N^2)
      (fun r => r ≤ scRf N) :=
    hSmall F N L (by omega) hF hOut Zh ξ hξ Sh S (fun i hi => (hmem i hi).2.1) hSh _ _ _ htri
  have hfarT : w2_hat_PartnerRestricted F L false Z y κ Ct' S (n:=1) Xp (X₀*scTau N^2)
      (fun r => scRf N ≤ r) :=
    htS S (fun i hi => (hmem i hi).2.2.2.1) hspeed
  have hEn₀ := hEn.1.le
  have hCt₀ : 0 ≤ Ct' := by dsimp [Ct']; positivity
  have hX₀ : 0 ≤ X₀ := by dsimp [X₀]; positivity
  have hXn₀ := hXn.1.le
  have hts : w2_hat_PartnerBound F L false Z y κ (En+Ct') S Xp (X'*scTau N^2) :=
    w2_hat_partner_bound_join (fun zz hzz U hU d hd =>
      (hsmallT zz hzz U hU d hd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hX₀) (sq_nonneg _)) hEn₀)
          (Nat.cast_nonneg d)))
      (fun zz hzz U hU d hd => (hfarT zz hzz U hU d hd).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hXn₀) (sq_nonneg _)) hCt₀)
          (Nat.cast_nonneg d)))
  have hA₀ := hmon A hA.le mA (by dsimp [k]; omega)
  have hC₀₀ := hmon C₀ hC₀.le m₀ (by dsimp [k]; omega)
  have hCC := hmon C hC.le mC (by dsimp [k]; omega)
  have hDD := hmon D hD.le mD (by dsimp [k]; omega)
  have hRR := hmon R hR.le 1 (by dsimp [k]; omega)
  rw [pow_one] at hRR
  have hAV : 0 < C₀*logScale N^m₀ := by positivity
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  have hCt' : 0 < Ct' := by dsimp [Ct']; positivity
  have hLV (q₁ : ℝ) (hq₁ : 0 < q₁) (hle : q₁ ≤ Y₀*V) : q₁ ∈ Ioc 0 (Y₀*V) := ⟨hq₁,hle⟩
  have hYmul (x : ℝ) (hx : x ≤ Y₀) : x*V ≤ Y₀*V :=
    mul_le_mul_of_nonneg_right hx hUpos.le
  have hAass := hLV _ hAV (hC₀₀.trans (hYmul _ (by dsimp [Y₀]; linarith)))
  have hBass := hLV Br hBr.1 (hBr.2.trans (hAin.2.trans (hA₀.trans (hYmul _ (by dsimp [Y₀]; linarith)))))
  have hCass := hLV (Cn+Cp) (add_pos hCn.1 hCp) (by
    exact (add_le_add (hCn.2.trans (hAin.2.trans hA₀)) hCC).trans
      (by rw [← add_mul]; exact hYmul _ (by dsimp [Y₀]; linarith)))
  have hDass := hLV (En+Ct') (add_pos hEn.1 hCt') (by
    exact (add_le_add (hEn.2.trans (hDn.2.trans hA₀)) hDD).trans
      (by rw [← add_mul]; exact hYmul _ (by dsimp [Y₀]; linarith)))
  have hXass := hLV X' (add_pos_of_pos_of_nonneg hXn.1 hX₀) (by
    exact (add_le_add (hXn.2.trans (hDn.2.trans hA₀)) hRR).trans
      (by rw [← add_mul]; exact hYmul _ (by dsimp [Y₀]; linarith)))
  refine (w2_hat_partner_reduce F L false Z Z y S₀ S S' κ z _ Br _ _ X' _
    hz hτ hτ₁ hSS' hCo' hAdj' hrowS hnOut (w2_hat_partner_bound_join hpN' hpF') hts
    hAass hBass hCass hDass hXass).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ hΛ
  have hle : 1+Y₀*V ≤ (1+Y₀)*V := by
    calc
      1+Y₀*V ≤ V+Y₀*V := add_le_add hV le_rfl
      _ = (1+Y₀)*V := by ring
  rw [show 4*k = k*4 by ring,pow_mul]
  change 14*(1+Y₀*V)^4 ≤ 14*(1+Y₀)^4*V^4
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (mul_nonneg hY₀.le hUpos.le)) hle 4) (by norm_num)

end ChaosF.Proofs
