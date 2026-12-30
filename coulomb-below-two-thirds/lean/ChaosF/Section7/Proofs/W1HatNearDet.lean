module
public import ChaosF.Section7.Proofs.W1HatNearSumAssembly
public import ChaosF.Section7.Proofs.W1HatNearPriceCounts
public import ChaosF.Section7.Proofs.W1NearSetup

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 800000 in
/-- Deterministic conclusion on any retained subset, with the unchanged
source list S₀. The only remaining constants are fixed before that
subset is chosen. -/
theorem w1_hat_near_det {N K : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (Λn : ℝ) (hL : L.Ok F Λn)
    (κ s : ℝ) (hκ : 0≤κ) (hSet : W1NearSetup F L κ pad Cf K s)
    (S₀ S O S' : Finset (Fin N)) (hS : S⊆S₀) (hBound : ∀ i∈S,arr_Window.Bounded N (Z i))
    (hD : ∀ i∈S,i∉O) (hPD : ∀ i∈S,∀ l,Ne F L back Z S₀ i l→l∉O)
    (Λ Λco A₀ : ℝ) (hΛ : 0≤Λ) (hPr : L.I.Prices F.E back Λ S₀ Z)
    (hSS' : S⊆S') (hCo : F.Coarse (L.I.from' back) Z 20 Λco S')
    (henc : ∀ z∈Icc (F.E.ε N) (scRho N),∀ i j,i∈S→j∈S→
      Fine F L back Z PredY κ z (Icc L.I.b L.T') i j→
      ∃ t∈Icc F.α F.θ,‖(F.rel (L.I.from' back) Z i j t).1‖≤20*scRf N)
    (hA₀ : 0≤A₀) (hT : Tubes F L back Z PredY κ Λ S)
    (hV : Visits F L back Z PredY κ Λ S)
    (E : W1HatNearEvent F L back Z PredY K s κ A₀ O)
    (D : ℕ) (hD1 : 1≤D) (hDA : A₀≤D) (hDV : 20+16*logScale N^2≤D)
    (hDC : 2*(12*logScale N^2*(1+A₀)*(1+Λ))≤D)
    (hDΛ : Λ≤D) (hDco : Λco≤D)
    (hPast : ∑ i∈S₀,∑ l∈S₀.erase i,bn F L back Z S₀ i l≤(D:ℝ)*N*(4*L.sq)) :
    ∀ z∈Icc (F.E.ε N) (scRho N),w1HatNearSum F L back Z PredY S S₀ κ z≤
      (34359738368:ℝ)*logScale N^4*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq) := by
  have hn : 0<N := by have := hSet.n200; omega
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hτ₀ := hSet.hτ.le
  have hspd : 0<scBf N := Real.rpow_pos_of_pos hn' _
  have hnon (i l : Fin N) : 0≤bn F L back Z S₀ i l := by
    unfold bn; split_ifs
    · exact mkt_pb_nonneg L.I F.E back (Z i) (Z l) hL.order hSet.hε hSet.hh
    · exact le_rfl
  have hθ (i : Fin N) (hi : i∈S) (k : Fin N) (hk : k∈S) :
      ∃ e : Option (W1NearIndex K),w1NearMid F L back Z e i k ∧
        Tw F L back Z (Icc F.α F.θ) i k≤512*w1NearMidPrice N K e := by
    rcases w1_near_theta_class_cover F L back Z P Bs T pad Cf cf hF hSet.hR hSet.hτ hSet.hCτ2 hSet.hτpad hSet.hτ1 hSet.hCτ
      i k (hPr.speed i (hS hi)) (hPr.speed k (hS hk)) hSet.gridTheta with h|⟨e,hvisit,hprice⟩
    · refine ⟨none,trivial,h.trans ?_⟩
      have hq : 0≤charge N*scTau N^2 := by unfold charge; positivity
      change _≤512*(charge N*scTau N^2)
      linarith
    · exact ⟨some e,hvisit,hprice⟩
  have hp (i : Fin N) (hi : i∈S) (l : Fin N) (hl : l∈S₀) (hne : Ne F L back Z S₀ i l) :
      ∃ f : W1NearIndex K,w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) i l := by
    obtain ⟨f,hvisit,hlo,hhi⟩ := w1_near_past_class_cover F L back Z S₀ P Bs T pad Cf cf hF hSet.hε hSet.hh hSet.hh1 hSet.hhτ
      hL.order hL.len hL.start (by linarith [hL.suffix,hL.stop,hF.ok.length]) hSet.hτ.le hSet.hτpad hSet.hCτ
      (hSet.hCτ2.trans (by norm_num)) hSet.gridPast s hSet.hs1 hSet.hs2 hSet.hs3 hSet.hs4
      i l (hPr.speed i (hS hi)) (hPr.speed l hl) hne
    exact ⟨f,hne,hvisit,hlo,hhi⟩
  intro z hz
  obtain ⟨z',hzShell,hz₀,hzz,hz'z,hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'₀ := hz₀.trans_le hzz
  have hz' : z'∈Icc (F.E.ε N) (scRho N) := ⟨hz.1.trans hzz,hz'ρ⟩
  obtain ⟨hRf,hRb⟩ := w1_hat_fine_degree F L back Z PredY κ z' Λco S₀ S S' hSS' hCo (henc z' hz')
  have hDco' : ⌈Λco⌉₊≤D := Nat.ceil_le.mpr hDco
  have hDΛ' : ⌈Λ⌉₊≤D := Nat.ceil_le.mpr hDΛ
  have hR₁ i := (hRf i).trans hDco'
  have hR₂ i := (hRb i).trans hDco'
  have hQ₁ (f : W1NearIndex K) i :=
    ((w1_near_past_degree F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) Λ hPr).1 i).trans hDΛ'
  have hQ₂ (f : W1NearIndex K) i :=
    ((w1_near_past_degree F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) Λ hPr).2 i).trans hDΛ'
  have hFine := (w1_hat_fine_price_count F L back Z PredY κ z' Λ S hz' hz'₀ hspd hn hV).trans
    (by gcongr : Λ*N*scTau N≤(D:ℝ)*N*scTau N)
  have hP (f : W1NearIndex K) :
      charge N/(w1NearV F L K f*w1NearW F L K f)*
        ((S ×ˢ S₀).filter fun e=>w1NearPastRel F L back Z S₀ s (w1NearV F L K f) (w1NearW F L K f) e.1 e.2).card≤(D:ℝ)*N*(4*L.sq) := by
    obtain ⟨hv,hw,_,_⟩ := w1_near_vw_valid F L f hSet.hε hSet.hh hSet.hd
    exact w1_near_past_price_count F L back Z S S₀ hS s _ _ D (by unfold charge; positivity) hnon hPast
  have hclass (c : Bool) (e : W1NearSumClass K) := w1_hat_sumclass_card F L back Z PredY P Bs T pad Cf cf hF S₀ S O hS hBound hD hPD
    Λ hΛ hPr κ z' s A₀ hA₀ hz' hz'₀ hzShell hT E hSet.hτ hSet.hR hSet.hR2 hSet.hh hSet.hd hSet.hε c e D hD1 hDA hDV hDC
    hR₁ hR₂ (hQ₁ e.2) (hQ₂ e.2) hFine (hP e.2)
  have h := w1_hat_sum_of_classes F L back Z PredY S S₀ hS s κ z' D hSet.hR hSet.hR2 hSet.hτ hSet.hh hSet.hd hSet.hε hz'₀ hnon hθ hp hclass
  have hs := w1_hat_shell_compare F L back Z PredY S S₀ κ z z' hκ hz₀ hzz hz'z hnon
  have hCard := w1_near_sum_grid_card N K hSet.n200 hSet.grid
  refine hs.trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4)).trans ?_)
  have hSqrt : 0≤L.sq := Real.sqrt_nonneg _
  calc
    _ ≤ 4*(1048576*(8192*logScale N^4)*(D:ℝ)^5*((N:ℝ)*scTau N^3*L.sq)) := by gcongr <;> positivity
    _ = _ := by ring

end ChaosF.Proofs
