module

public import ChaosF.Section7.Proofs.PthExcessClean
public import ChaosF.Section7.Proofs.PthExcessNear
public import ChaosF.Section7.Proofs.PthExcessClear
public import ChaosF.Section7.Proofs.PthExcessRegular

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} {U : Fin N → ℝ → Pos}

noncomputable def pth_excess_good (b : Bool) (X : Config N) (S₀ S : Finset (Fin N)) (i j : Fin N) :=
  ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L b X i k ∧
    scRf N ≤ L.I.pr F.E b (X j) (X k)), pth_excess_priceAt F L b X S₀ i k

noncomputable def pth_excess_bad (b : Bool) (X : Config N) (S₀ S : Finset (Fin N)) (i j : Fin N) :=
  if L.Outer then ((((S.erase i).erase j).filter fun k => Marked' F L b X i k ∧
    (SlowAt F L b X S₀ i ∨ SlowAt F L b X S₀ k)).card : ℝ) else 0

theorem pth_excess_bound (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hn : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hχ : RadialCutoff χ) (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hh' : 0 < L.h') (hh₁ : L.I.h ≤ L.h')
    (hs : L.h' ≤ 1 / 20) (hcf : Cf * (4 * L.h') ≤ 1 / 16)
    (hsize : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N:ℝ))
    (hc : (N : ℝ)^(-c₀) ≤ 1/8)
    (hΛ : 0 ≤ Λ₀) (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hdSc : L.I.d ≤ scD N)
    (b : Bool)
    (hdw : ∀ r ∈ S, ∀ j ∈ S₀, (∫ v in Icc L.I.a L.I.b, charge N /
      (ratioRho L.I F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j) v)^2) ≤
      16*L.I.pb F.E b (Z (L.I.from' b) r) (Z (L.I.from' b) j))
    (D : ℝ) (hD : 0 ≤ D)
    (hdev : DevBound F L b (Z (L.I.from' b)) D S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0))
    (hP : P.Ok) (K e : ℝ) (he : 0 ≤ e) (hg : (1 + Real.exp (max 1 Cf)) * e ≤ 1/8)
    (C : ℝ) (hω : LipschitzWith (Real.toNNReal C) F.P.ωm)
    (C₀ : Finset Pos)
    (hcov : ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
      (∃ v ∈ C₀, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
      ∀ a, ∃ v ∈ C₀, ‖(L.I.ref F.E Z a u k).1 - v‖ ≤ L.I.h)
    (hh₀ : L.I.h ≤ 1) (hr : scRf N ≤ L.I.h) (hδ : (N : ℝ)^(-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N^2 + Cf ≤ logScale N^3/8) (hM : 8 ≤ logScale N^3)
    (hΛ₁ : 0 ≤ Λ₁) (hC : 0 < C)
    (i j : Fin N) (hi : i ∈ S) (hreg : RegPair F L Z K e S i j) (hm : 0 < S7.mk F L Z b i j) :
    let X := Z (L.I.from' b)
    (∑ k ∈ (S.erase i).erase j, pth_excess_delta F L Z i k) ≤
      C * pth_excess_coef N Cf Λ₀ D * pth_excess_good F L b X S₀ S i j +
      C * (3 * (L.h' / scTau N)) * pth_excess_bad F L b X S₀ S i j +
      C * (3 * (L.h' / scTau N)) * Λ₁ * (if pth_excess_near L X C₀ i then 1 else 0) := by
  intro X
  have hp : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hl := zero_le_one.trans (st_logScale_one hn)
  have hf := (hF b).env.data.C_pos
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmark := pth_excess_marked F L Z P Bs T pad Cf cf Λ₀ hn (hF false) hp h.ok h.sol S K e
    he hg i j hreg
  refine pth_excess_regular F L b X S₀ S i j (pth_excess_delta F L Z i)
    (pth_excess_priceAt F L b X S₀ i) _ _ Λ₁ (pth_excess_near L X C₀ i)
    (by unfold pth_excess_coef pth_excess_A; positivity) (by positivity) hΛ₁
    (fun k => abs_nonneg _) (pth_excess_price_nonneg F L b X S₀ ht hh hh' hd hn i) ?_
    (fun k hk => pth_excess_crude F L Z P Bs T pad Cf cf Λ₀ hn (hF false) hp h.ok h.sol S K e
      he hg i j hreg k hk hh' hω) ?_ ?_
  · intro k hk hpos
    have hk' : k ∈ (Finset.univ.erase i).erase j :=
      Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ S)) hk
    exact ⟨hmark k hk hpos b,(pth_excess_price F L Z P Bs T pad Cf cf _ hn b (hF b) hP h.ok hm hk').2⟩
  · intro hfar k hk hpos hslow
    have hkS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hclear := pth_excess_is_clear F L Z χ (hF b).env hn ht hh hh₀ hr hδ hlog hM h hcov
      P Bs T b (hF b) hh₁ i k hi hkS (hmark k hk hpos b) (fun v hv hx => hfar ⟨v,hv,hx⟩)
    exact pth_excess_clean F L Z χ P Bs T pad Cf cf hn hF hχ h ht hh hh' hh₁ hs hcf hsize hc
      hΛ hd hed hdD hdSc b hdw D hD hdev hP K e he hg C hω
      i j hi hreg hm k hk hclear hslow
  · refine le_trans ?_ ((h.tests b).visits.degree i hi)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk',t,ht',_,_,hx⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hk',t,ht',hx.trans (by linarith)⟩

end ChaosF.Proofs
