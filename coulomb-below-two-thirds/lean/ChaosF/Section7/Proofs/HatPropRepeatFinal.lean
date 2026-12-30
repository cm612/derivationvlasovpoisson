module

public import ChaosF.Section7.Proofs.HatPropRepeatBound
public import ChaosF.Section7.Proofs.HatTestsAssembly
public import ChaosF.Section7.Proofs.HatStrongNear
public import ChaosF.Section7.Proofs.HatTestsPairWeights

/-! # Exact repeated-source propagation field on the translated law -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 900000 in
theorem w2_hat_prop_repeated (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propRepeated κ χ) := by
  apply arr_hat_assemble hP ha
  intro Cl ml Ct mt C₀ m₀ hC₀
  let q := a+1+1+1
  have hq : 0 < q := by dsimp [q]; linarith
  obtain ⟨B,_,hB,_,mB,nB,hTube⟩ := (arr_tube_data P hP Bs T pad Cf cf κ (2*q) hκ (by positivity)) Cl ml Ct mt
  obtain ⟨C,hC,mC,nC,hPos⟩ := w2_hat_positive_test P hP Bs T pad Cf cf κ q χ hχ hκ hq 1
  obtain ⟨R,hR,nR,hRep⟩ := arr_rep_pos P hP Bs T pad Cf cf
  obtain ⟨J,hJ,mJ,nJ,hAdj⟩ := w2_hat_strong_near P hP Bs T pad Cf cf κ χ hχ hκ q hq
  obtain ⟨nW,hWin⟩ := arr_window_setup P Bs T pad Cf cf
  let k := ml+mB+mC+mJ+10
  let V := 1+|Cl|+B+C+R+J
  let D := 26*(1+V)^4
  have hV : 0 < V := by dsimp [V]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,1,hD,one_pos,4*k,nB+nC+nR+nJ+nW+3,?_⟩
  intro F N L hn hF hout
  obtain ⟨G,hG,hTube'⟩ := hTube F N L false (by omega) hF hout.1
  have Ht := arr_hat_lift (a:=q) hP hF hG
  let g (j : Fin 3) := arr_rep_weight F L false j
  let price := R*logScale N^10*arr_rep_mass L
  have hpos (j : Fin 3) (hj : j ≠ 2) :=
    hPos F N L (by omega) hF ⟨_,hout⟩ (g j) price
      (hRep F N L false (by omega) hF ⟨_,hout.1⟩ j hj)
  have Hj := hAdj F N L (by omega) hF ⟨_,hout⟩
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter (a:=a+1) hp
    (arr_hat_inter (a:=a+1+1) hp Ht Hj)
    (arr_hat_inter (a:=a+1+1) hp (hpos 0 (by decide)) (hpos 1 (by decide)))) ?_
  intro Zh ξ HH
  dsimp only
  intro S₀ hprice hrow
  let Z := shift Zh ξ
  let Y := arr_hat_y F L χ Zh Z
  obtain ⟨Ot,hOt,ht⟩ := hTube' Z HH.1.1 S₀ hprice hrow
  obtain ⟨Oj,hOj,hj⟩ := HH.1.2
  obtain ⟨O₀,hO₀,h₀⟩ := HH.2.1
  obtain ⟨O₁,hO₁,h₁⟩ := HH.2.2
  let O := (Ot∪Oj)∪(O₀∪O₁)
  let U := logScale N^k
  let A := V*U
  have hl := st_logScale_one hF.two
  have hU : 1 ≤ U := one_le_pow₀ hl
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hL (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ k) : x*logScale N^n ≤ x*U :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hn) hx
  have hB₀ := hL B hB.le mB (by dsimp [k]; omega)
  have hC₀' := hL C hC.le mC (by dsimp [k]; omega)
  have hJ₀ := hL J hJ.le mJ (by dsimp [k]; omega)
  have hR₀ := hL R hR.le 10 (by dsimp [k]; omega)
  have hdom (x : ℝ) (hx : x ≤ V) : x*U ≤ A := mul_le_mul_of_nonneg_right hx hUp.le
  have hDmono : 26*(1+A)^4 ≤ D*logScale N^(4*k) := by
    have hq : 1+A ≤ (1+V)*U := by
      rw [add_mul,one_mul]
      exact add_le_add hU le_rfl
    rw [show 4*k=k*4 by ring,pow_mul]
    change 26*(1+A)^4 ≤ 26*(1+V)^4*U^4
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [A]; positivity) hq _) (by norm_num)
  have hA₀ : 0 ≤ A := mul_nonneg hV.le hUp.le
  have hApow : A ≤ (1+A)^4 :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right hA₀) (by decide : 4 ≠ 0))
  refine ⟨O,?_ ,?_⟩
  · have hcc (U V : Finset (Fin N)) : ((U∪V).card:ℝ) ≤ U.card+V.card := by
      exact_mod_cast Finset.card_union_le U V
    have H := (hcc (Ot∪Oj) (O₀∪O₁)).trans (add_le_add (hcc Ot Oj) (hcc O₀ O₁))
    have K : ((Ot.card:ℝ)+Oj.card)+(O₀.card+O₁.card) ≤ (B+J+C+C)*U*likelihoodScale N := by
      calc
        _ ≤ (B*U*likelihoodScale N+J*U*likelihoodScale N)+
            (C*U*likelihoodScale N+C*U*likelihoodScale N) :=
          add_le_add (add_le_add (hOt.trans (mul_le_mul_of_nonneg_right hB₀ (by positivity)))
              (hOj.trans (mul_le_mul_of_nonneg_right hJ₀ (by positivity))))
            (add_le_add (hO₀.trans (mul_le_mul_of_nonneg_right hC₀' (by positivity)))
              (hO₁.trans (mul_le_mul_of_nonneg_right hC₀' (by positivity))))
        _ = _ := by ring
    -- Use a separate generous budget for the two positive-test deletion sets.
    have hh : (B+J+C+C)*U ≤ 26*(1+A)^4 := by
      have h₂ : B+J+C+C ≤ 2*V := by dsimp [V]; linarith only [hB.le,hC.le,hR.le,hJ.le,abs_nonneg Cl]
      have hA₂ : (B+J+C+C)*U ≤ 2*A := by
        change (B+J+C+C)*U ≤ 2*(V*U)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂ hUp.le
      exact hA₂.trans ((mul_le_mul_of_nonneg_left hApow (by norm_num : (0:ℝ)≤2)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (add_nonneg zero_le_one hA₀) _)))
    exact H.trans (K.trans (mul_le_mul_of_nonneg_right (hh.trans hDmono) (by positivity)))
  intro S S' hSS havo _ _ Λ hΛ z hz
  have hmem (i) (hi : i ∈ S) : i ∉ Ot ∧ i ∉ Oj ∧ i ∉ O₀ ∧ i ∉ O₁ := by
    have he := havo i hi
    simp only [O,Finset.mem_union,not_or] at he
    exact ⟨he.1.1,he.1.2,he.2.1,he.2.2⟩
  have hd := ht S (fun i hi => Finset.mem_sdiff.mpr ⟨hSS hi,(hmem i hi).1⟩)
  have hAdj' (i) (hi : i ∈ S) (j) (hj' : j ∈ S)
      (hf : Fine F L false Z Y κ z (Icc L.I.b L.T') i j) :
      (F.cgraph L.I.a Z 20).Adj i j := by
    obtain ⟨t,ht,hx⟩ := hj z hz.2 i (hmem i hi).2.1 j (hmem j hj').2.1 hf
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hf.1,Or.inl
      ⟨t,⟨(hout.1.start.trans hout.1.order).trans ht.1,ht.2.trans hout.1.stop⟩,hx⟩⟩
  have hB' : B*logScale N^mB ∈ Ioc 0 A :=
    ⟨by positivity,hB₀.trans (hdom B (by dsimp [V]; linarith only [hB.le,hC.le,hR.le,hJ.le,abs_nonneg Cl]))⟩
  have hC' : C*logScale N^mC ∈ Ioc 0 A :=
    ⟨by positivity,hC₀'.trans (hdom C (by dsimp [V]; linarith only [hB.le,hC.le,hR.le,hJ.le,abs_nonneg Cl]))⟩
  have hR' : R*logScale N^10 ∈ Ioc 0 A :=
    ⟨by positivity,hR₀.trans (hdom R (by dsimp [V]; linarith only [hB.le,hC.le,hR.le,hJ.le,abs_nonneg Cl]))⟩
  have hstep (i) (hi : i ∈ S₀) : (((S₀.erase i).filter fun j =>
      L.I.near F.E false (Z i) (Z j)).card:ℝ) ≤ A := (hprice.degree i hi).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self Cl) (by positivity)).trans
      ((hL |Cl| (abs_nonneg Cl) ml (by dsimp [k]; omega)).trans
        (hdom |Cl| (by dsimp [V]; linarith))))
  have hh₀ : w2_RepTest F L false Z Y κ A S 0 :=
    ⟨O₀,fun i hi => (hmem i hi).2.2.1,_,hC',_,hR',h₀⟩
  have hh₁ : w2_RepTest F L false Z Y κ A S 1 :=
    ⟨O₁,fun i hi => (hmem i hi).2.2.2,_,hC',_,hR',h₁⟩
  have hwnd := hWin N (by omega) F _ hF
  have L₀ := w2_rep_bound hwnd ⟨_,hout.1⟩ hz hB' ⟨by dsimp [A]; positivity,le_rfl⟩
    le_rfl hd hAdj' hstep 0 hh₀
  have L₁ := w2_rep_bound hwnd ⟨_,hout.1⟩ hz hB' ⟨by dsimp [A]; positivity,le_rfl⟩
    le_rfl hd hAdj' hstep 1 hh₁
  let W := fun i j => Ww F L false Z Y κ z (Icc L.I.b L.T') i j
  let T₀ := fun i j => Tw F L false Z (Icc F.α F.θ) i j
  let P₀ := fun i j => bn F L false Z S₀ i j
  let Q := fun i j => Fine F L false Z Y κ z (Icc L.I.b L.T') i j
  have hW (i j) : W i j = W j i := by
    unfold W Ww
    have hs : Fine F L false Z Y κ z (Icc L.I.b L.T') i j ↔
        Fine F L false Z Y κ z (Icc L.I.b L.T') j i :=
      hat_tests_fine_symm (F := F) L χ Zh Z κ z i j (Icc L.I.b L.T')
    rw [propext hs]
  change ∑ i∈S,∑ j∈S.erase i,W i j*∑ k∈(S.erase i).erase j,T₀ i k*(P₀ i k+P₀ j k) ≤ _
  rw [w1_hat_repeated_swap_generic S W T₀ P₀ hW]
  have hindex (X : Fin N → Fin N → Fin N → ℝ) :=
    w1_hat_repeated_index_generic S Q (Ne F L false Z S₀) (charge N/z^2)
      (fun i k => L.I.pb F.E false (Z i) (Z k)) X
  change (∑ i∈S,∑ j∈S.erase i,(if Q i j then charge N/z^2 else 0)*
    ∑ k∈(S.erase i).erase j,T₀ i k*(if Ne F L false Z S₀ i k then L.I.pb F.E false (Z i) (Z k) else 0))+
    (∑ i∈S,∑ j∈S.erase i,(if Q i j then charge N/z^2 else 0)*
    ∑ k∈(S.erase i).erase j,T₀ j k*(if Ne F L false Z S₀ i k then L.I.pb F.E false (Z i) (Z k) else 0)) ≤ _
  rw [hindex (fun i _ k => T₀ i k),hindex (fun _ j k => T₀ j k)]
  have H := add_le_add L₀ L₁
  change _ ≤ Λ * (N*scTau N*(charge N*scTau N + charge N*scTau N*L.I.h/scRf N))
  refine H.trans ?_
  have hh := (arr_rep_time hF.two hout.1).1
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hr : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hscale : 0 ≤ scTau N*(scTau N+scTau N*L.I.h/scRf N) :=
    mul_nonneg hτ (add_nonneg hτ (div_nonneg (mul_nonneg hτ hh.le) hr))
  have he : N*scTau N*(charge N*scTau N + charge N*scTau N*L.I.h/scRf N) =
      scTau N*(scTau N+scTau N*L.I.h/scRf N) := by
    unfold charge
    have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
    <;> ring
  rw [he]
  calc
    _ = (13*(1+A)^4+13*(1+A)^4)*(scTau N*(scTau N+scTau N*L.I.h/scRf N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((by nlinarith only [hDmono] :
      13*(1+A)^4+13*(1+A)^4 ≤ D*logScale N^(4*k)).trans hΛ) hscale

end ChaosF.Proofs
