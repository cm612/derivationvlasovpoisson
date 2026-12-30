module

public import ChaosF.Section7.Proofs.OutOMatCompare
public import ChaosF.Section7.Proofs.OutOMatAbsorb
public import ChaosF.Section7.Proofs.OutOMatLog
public import ChaosF.Section7.Proofs.OutOAssemble
public import ChaosF.Section7.Proofs.OutOMatInputs
public import ChaosF.Section7.Proofs.OutOMatGap
public import ChaosF.Section7.Proofs.OutOHatDet
public import ChaosF.Section7.Proofs.OutOHatJoin

/-! # Reduction of the outer matrix test to the six simultaneous estimates -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

def out_o_hat_OnList (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (χ : ℝ → ℝ)
    (Q : arr_hat_Query) : Prop :=
  ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∀ S₀ : Finset (Fin N), L.I.Prices F.E false (Cl*logScale N^ml) S₀ Z →
          (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E false L.I.d (Z i) (Z l)) ≤ Cl*logScale N^ml) →
          RList F L false Z (Cl*logScale N^ml) S₀ →
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
            ∀ S ⊆ S₀ \ O, Q F L Z (arr_hat_y F L χ Zh Z) (Ct*logScale N^mt) (C*logScale N^m) c S₀ S

def out_o_hat_Matrix (κ : ℝ) : arr_hat_Query :=
  fun {N} F L Z y Λ _ c S₀ S =>
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ sl : Fin N → ℝ, DevBound F L false Z Λ S₀ sl →
      scTau N *
        ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E false (Z i) (Z j)),
          Ww F L false Z y κ z (Icc L.I.b L.T') i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L false Z (Icc L.I.b L.T') i k *
            (matT F L false Z (rr L) S₀ sl i + matT F L false Z (rr L) S₀ sl k) ≤ tiny L c

set_option maxHeartbeats 690000 in
theorem out_o_hat_mat_finish (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ)
    (hg : arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ S₀ S => RList F L false Z Λ S₀ →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), OutOHatInputs F L Z y κ z A S₀ S) :
    out_o_hat_OnList P Bs T pad Cf cf a χ (out_o_hat_Matrix κ) := by
  intro Cl ml Ct mt
  obtain ⟨C,_,hC,_,m,n,hgood⟩ := hg Cl ml Cl ml
  obtain ⟨n₁,hlog⟩ := out_o_mat_log Cf Cl Ct C ml mt m hC
  obtain ⟨n₂,hpay⟩ := out_o_mat_pay
  refine ⟨C,eta/2,hC,by norm_num [eta],m,n+n₁+n₂,?_⟩
  intro F N L hn h hok
  have hL := hok.1
  have ho := hok.2.1
  refine arr_hat_mono (hgood F N L (by omega) h hok) ?_
  intro Zh ξ hZ Z S₀ hp hb hl
  obtain ⟨O,hO,hs⟩ := hZ S₀ hp hb
  refine ⟨O,hO,?_⟩
  intro S hS z hz sl hd
  let y := arr_hat_y F L χ Zh Z
  let Λ := Ct*logScale N^mt
  let Λ₀ := Cl*logScale N^ml
  let A := C*logScale N^m
  have ht : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans h.ok.stop),hL.len⟩
  obtain ⟨hsm₁,hsm₂,J,hJ,hJK,hlJ,h₀,hΛ,hA⟩ := hlog (N:=N) (by omega) L ho
  obtain ⟨hAJ,hfinal⟩ := hA
  let K := 5*J^3
  let D := charge N/scZ0 N
  let B := L.I.h*(L.I.h+a0 L.I.d N)+K*D
  have hK : 1 ≤ K := hJ.trans hJK
  have hN : 0 < N := by have := h.two; omega
  have hn₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : 0 < charge N := inv_pos.mpr hn₀
  have hh : 0 < L.I.h := by rw [ho.1]; exact Real.rpow_pos_of_pos hn₀ _
  have hrr : 0 < rr L := by rw [out_o_mat_radius hn₀ L ho]; positivity
  have hrl : rr L ≤ dPlus L.I.h N := by
    have hLam : 1 ≤ scLam N := Real.one_le_rpow hn₁ (by norm_num [eta])
    exact div_le_self (by unfold dPlus; positivity) hLam
  have hZ₀ : 0 < scZ0 N := by
    unfold scZ0 scrr dPlus sch1 scLam powScale
    positivity
  have hΛ₀ : 0 ≤ Λ := by
    have hh' : 0 ≤ Λ*L.I.h := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hd.square
    exact nonneg_of_mul_nonneg_left hh' hh
  have hA₀ : 0 ≤ A := mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (st_logScale_one h.two)) _)
  have hD : 0 ≤ D := div_nonneg hq.le hZ₀.le
  have hB : 0 ≤ B := by
    have hk := zero_le_one.trans hK
    unfold B a0 scD likelihoodScale
    positivity
  obtain ⟨hbase,_,hhg,hg₁,hDR,hDr⟩ := out_o_mat_displacement h.two L ho
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hpay (N:=N) (by omega) F L h.env.beta ho
  have hCK : B ≤ (3+K)*D := by rw [add_mul]; exact add_le_add hbase le_rfl
  have hS' : S ⊆ S₀ := hS.trans Finset.sdiff_subset
  have hbk := (out_o_mat_kernel F L false h.env ht h.two hL ho).2.1
  have hbm := out_o_mat_gap_kernel F L false Z h.env ht h.two ho hsm₁ hsm₂ S₀ hl
  have hcap := out_o_mat_dev_cap F L false Z S₀ h.two hL ho hp hJ hlJ h₀ hΛ hΛ₀ sl hd
  have hl' : RList F L false Z J S₀ := ⟨hl.gap,fun i hi => (hl.capped i hi).trans h₀⟩
  have hd' := pdo_devBound_mono hd hΛ hh.le (by rw [ho.2.1]; exact Real.rpow_nonneg hn₀.le _)
  have H := out_o_hat_det F L Z y κ z J Λ₀ K A hK (zero_le_one.trans hJ) hJK (h₀.trans hJK)
    hh.le ht.order hrr.le hrl hZ₀ hhg S₀ S hS' hl' hp sl hd' hcap (fun i j => (hbk _ _).1) hbm
    (fun i _ => out_o_mat_row_bound F L false h.env ht hN hh hrr Z S₀ i)
    (fun i j => (out_o_mat_pair_bound F L false h.env ht hN hh hrr (Z i) (Z j)).2.2)
    (out_o_unit_tw_le (b:=false) Z h ⟨_,hL⟩) (hs S hS hl z hz)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn₀.le _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hg₀ : 0 ≤ powScale (-10000) N := Real.rpow_nonneg hn₀.le _
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hLam : 0 ≤ scLam N := Real.rpow_nonneg hn₀.le _
  have hP : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn₀.le _
  have hV : 0 ≤ out_o_mat_five_cost F L := by unfold out_o_mat_five_cost; positivity
  have hT : 0 ≤ tiny L eta := by unfold tiny; positivity
  exact H.trans ((out_o_mat_absorb K A L.I.h D _ B _ _ _ _ _ (out_o_budget L)
    (out_o_mat_five_cost F L) (tiny L eta) hK hA₀ (hAJ.trans hJK) hh.le hD
    (Real.sqrt_nonneg _) hB hCK hg₀ hg₁ hhg hR hrr hτ (by positivity)
    (by unfold out_o_budget; positivity) hV hT hDR hDr h₁ h₂ h₃ h₄).trans hfinal)

end ChaosF.Proofs
