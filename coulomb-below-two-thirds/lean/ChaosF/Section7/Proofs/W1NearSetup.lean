module
public import ChaosF.Section7.Proofs.W1NearGrid
public import ChaosF.Section7.Proofs.MktFourD
public import ChaosF.Section7.Proofs.TasmScale

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7

structure W1NearSetup {N : ℕ} (F : Pred) (L : Restart N) (κ pad Cf : ℝ) (K : ℕ) (s : ℝ) : Prop where
  n200 : 200≤N
  grid : (K:ℝ)≤5*Real.log N+2
  gridPast : 4*logScale N^2+2*dPlus L.I.h N≤F.E.ε N*2^K
  gridTheta : 2+4*logScale N^2+4*Cf*scTau N≤scRf N*2^K
  hh : 0<L.I.h
  hh1 : L.I.h≤1
  hhτ : L.I.h≤scTau N
  hd : 0<dPlus L.I.h N
  hε : 0<F.E.ε N
  hτ : 0<scTau N
  hτ1 : scTau N≤1
  hR : 0<scRf N
  hR2 : scRf N≤2
  hτpad : scTau N≤pad/2
  hCτ : Cf*scTau N≤1/4
  hCτ2 : Cf*scTau N^2≤1/16
  hκρ : κ*scRho N≤scRf N
  hs1 : F.α≤s
  hs2 : s≤L.I.a
  hs3 : L.I.b≤s+L.I.h
  hs4 : s+L.I.h≤F.α+scTau N

set_option maxHeartbeats 750000 in
theorem w1_near_setup (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) :
    ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool) (Λ : ℝ),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      ∃ K : ℕ,∃ s : ℝ,W1NearSetup F L κ pad Cf K s := by
  obtain ⟨Ns,hsm⟩ := mkt_small P Bs T pad Cf cf
  obtain ⟨Nw,hwk⟩ := pth_work_scales Cf
  obtain ⟨Nl,hlev⟩ := tasm_level 1
  obtain ⟨Nκ,hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  refine ⟨200+Ns+Nw+Nl+Nκ,?_⟩
  intro F N L back Λ hN hF hL
  have hN200 : 200≤N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  obtain ⟨hh0,hLh,h8,hRh,_⟩ := hlev F N L _ (by omega) hL
  obtain ⟨hτpad,hRρ,hε,hCτ,hCτ2,hτ,hτ1,hCf⟩ := hsm F N (L.I.from' back) (by omega) hF
  have hh : 0<L.I.h := by
    have hhlow : (N:ℝ)^(-(1/2:ℝ))≤L.I.h := by
      rcases hL.level with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
      · unfold sch1 powScale; apply Real.rpow_le_rpow_of_exponent_le hn1; norm_num [eta]
      · unfold scH powScale; apply Real.rpow_le_rpow_of_exponent_le hn1; norm_num [eta]
    exact (Real.rpow_pos_of_pos hn _).trans_le hhlow
  have hhτ : L.I.h≤scTau N := by linarith
  have hh1 := hhτ.trans hτ1
  have hd : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hR2 : scRf N≤2 := (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])).trans (by norm_num)
  have hsmall := (hwk N (by omega) hF.two).1
  have hBf1 : scBf N≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hCτ' : Cf*scTau N≤1/64 := by linarith [div_nonneg hR.le hτ.le]
  have hCτ2' : Cf*scTau N^2≤1/16 := by
    have H := mul_le_of_le_one_right (mul_nonneg hCf.le hτ.le) hτ1
    nlinarith only [H,hCτ']
  obtain ⟨K,hK,hKp,hKt⟩ := w1_near_grid F L back P Bs T pad Cf cf Λ hF hL hN200 hCτ
  obtain ⟨s,hs1,hs2,hs3,hs4⟩ := mkt_window_exists F.α (scTau N) L.I.a L.I.b L.I.h hh hhτ hL.start
    hL.order hL.len (by linarith [hL.suffix,hL.stop,hF.ok.length])
  exact ⟨K,s,⟨hN200,hK,hKp,hKt,hh,hh1,hhτ,hd,hε,hτ,hτ1,hR,hR2,hτpad,hCτ,hCτ2',hκρ N (by omega),hs1,hs2,hs3,hs4⟩⟩

end ChaosF.Proofs
