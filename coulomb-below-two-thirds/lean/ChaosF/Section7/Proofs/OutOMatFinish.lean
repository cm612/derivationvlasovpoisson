module

public import ChaosF.Section7.Proofs.OutOMatCompare
public import ChaosF.Section7.Proofs.OutOMatAbsorb
public import ChaosF.Section7.Proofs.OutOMatLog
public import ChaosF.Section7.Proofs.OutOAssemble
public import ChaosF.Section7.Proofs.OutOMatInputs
public import ChaosF.Section7.Proofs.OutOMatGap
public import ChaosF.Section7.Proofs.OutOMatDet

/-! # Reduction of the outer matrix test to the six simultaneous estimates -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

set_option maxHeartbeats 650000 in
theorem out_o_mat_finish (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hg : OnArray P Bs T pad Cf cf a fun F L b Z Λ A _ S₀ S => L.Outer → RList F L b Z Λ S₀ →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), OutOMatInputs F L b Z κ z A S₀ S) :
    OnArray P Bs T pad Cf cf a (out_o_Matrix κ) := by
  intro Cl ml Ct mt
  obtain ⟨C,_,hC,_,m,n,hgood⟩ := hg Cl ml Ct mt
  obtain ⟨n₁,hlog⟩ := out_o_mat_log Cf Cl Ct C ml mt m hC
  obtain ⟨n₂,hpay⟩ := out_o_mat_pay
  refine ⟨C,eta/2,hC,by norm_num [eta],m,n+n₁+n₂,?_⟩
  intro F N L b hn h hL
  obtain ⟨G,hG,hret⟩ := hgood F N L b (by omega) h hL
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hp hb
  obtain ⟨O,hO,hs⟩ := hret Z hZ S₀ hp hb
  refine ⟨O,hO,?_⟩
  intro S hS ho hl z hz sl hd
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
  have hbk := (out_o_mat_kernel F L b h.env ht h.two hL ho).2.1
  have hbm := out_o_mat_gap_kernel F L b Z h.env ht h.two ho hsm₁ hsm₂ S₀ hl
  have hcap := out_o_mat_dev_cap F L b Z S₀ h.two hL ho hp hJ hlJ h₀ hΛ hΛ₀ sl hd
  have H := out_o_mat_det F L b Z κ z Λ Λ₀ K A hK hΛ₀ (hΛ.trans hJK) (h₀.trans hJK)
    hh.le ht.order hrr.le hrl hZ₀ hhg S₀ S hS' hl hp sl hd hcap (fun i j => (hbk _ _).1) hbm
    (fun i _ => out_o_mat_row_bound F L b h.env ht hN hh hrr Z S₀ i)
    (fun i j => (out_o_mat_pair_bound F L b h.env ht hN hh hrr (Z i) (Z j)).2.2)
    (out_o_unit_tw_le Z h ⟨_,hL⟩) (hs S hS ho hl z hz)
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
