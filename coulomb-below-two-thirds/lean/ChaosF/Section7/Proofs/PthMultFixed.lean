module

public import ChaosF.Section7.Proofs.PthMultWitness
public import ChaosF.Section7.Proofs.PthMultTransfer
public import ChaosF.Section7.Proofs.PthMultHit
public import ChaosF.Section7.Proofs.PthMultCount
public import ChaosF.Section7.Proofs.PthMultBoth
public import ChaosF.Section7.Proofs.PthMultHitsCost
public import ChaosF.Section7.Proofs.PthMultOmitted
public import ChaosF.Section7.Proofs.PthShortFine

/-! # The multiplier excess on the regular pairs of a fixed restart -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

theorem pth_mult_fixed (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hP : P.Ok) (hh : 0 < L.I.h) (hΛ : 0 ≤ Λ₁)
    (K e : ℝ) (he : 0 ≤ e) (hs : (1 + Real.exp (max 1 Cf)) * e ≤ 1/8)
    (ht : 256 ≤ Λ) (hκ : 2 ≤ κ) (hκρ : κ * scRho N ≤ scRf N)
    (r u : ℝ) (hr : scRf N ≤ r) (hr' : r ≤ scTau N) (hu : r / scTau N ≤ u)
    (hscale : N * scTau N * r^2 * ff N * u^4 ≤ 1)
    (hrg : 256 * scTau N * scRf N * GG N ≤ r^2)
    (hug : 128 * GG N + 2 * |Cf| * scTau N ≤ u)
    (hsmall : Cf * scTau N ^ 2 ≤ 1/16)
    (A : ℝ) (hA : 0 ≤ A) (b : Bool)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (hQ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z false i j →
      ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N) :
    pth_total S (fun i j => ¬ False ∧ RegPair F L Z K e S i j) (pth_mult_cost F L Z U b) ≤
      2 * (A * (8 * logScale N) * (8 * (1 + |Cf|) * Λ₁^2 * L.I.P * (Λ₁ * sStar2 F.E N)) +
        A * (8 * logScale N) * (Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4)))) := by
  let H := pth_mult_near F L Z b S r u
  let R := fun i j => ∃ k ∈ (S.erase i).erase j, Chg F L b (Z (L.I.from' b)) Λ i k
  let Q := fun i j => H i ∨ R i j
  have hp : F.P.Ok := by rw [(hF b).prof]; exact hP
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hρ : scRho N ≤ scRf N := (le_mul_of_one_le_left
    (show 0 ≤ scRho N from Real.rpow_nonneg hn.le _) (by linarith : 1 ≤ κ)).trans hκρ
  have h₁ (i j) (hreg : RegPair F L Z K e S i j) (a : Bool) (k : Fin N) (hki : k ≠ i)
      (hkj : k ≠ j) (hc : Chg F L a (Z (L.I.from' a)) 64 i k) : Q i j := by
    by_cases hk : k ∈ S
    · have hm := Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr ⟨hki,hk⟩⟩
      exact Or.inr ⟨k,hm,pth_mult_transfer F L Z P Bs T pad Cf cf _ hN (hF false) h.ok h.sol
        S K e Λ he hs ht i j hreg k hm a b hc⟩
    · exact Or.inl ⟨a,k,Finset.mem_compl.mpr hk,pth_mult_hit F L Z P Bs T pad Cf cf _ hN hF
        h.ok h.sol e he hs r u (hR.trans_le hr) hrg hug i k hreg.small.1 a b hc⟩
  refine pth_mult_both F L Z U S b κ A _ hp h.ok hw _ Q ?_ ?_
  · intro i _ j _ _ hreg hne
    obtain ⟨a,k,hk,hc⟩ := pth_mult_witness F L Z P Bs T pad Cf cf hN hF hp hsmall i j hne
    obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
    have hki := Finset.ne_of_mem_erase hk
    exact hc.imp (h₁ i j hreg.2 a k hki hkj)
      (h₁ j i (pth_mult_reg_reverse F L Z S K e i j hreg.2) a k hkj hki)
  · intro f hf hf'
    refine (pth_total_union S (fun i _ => H i) R f (fun i _ j _ _ _ => hf i j)).trans
      (add_le_add ?_ (pth_mult_count F L Z U S₀ S κ Λ Λ₁ c A b hN (hF b).env.beta hA
        (h.tests b).mult f hf' R (fun _ _ _ _ h' => h')))
    have hs' : N * scTau N * r^2 * ff N * min 1 (u^4) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by unfold ff; positivity)).trans hscale
    refine pth_mult_hits_cost F L b _ _ κ Λ₁ A S hN (hF b).env.beta hΛ hA (h.tests b).visits
      ?_ f hf' H _ (fun _ _ _ _ h' => h') _
      (pth_mult_omitted F L Z U P Bs T pad Cf cf hN hF h hΛ hh b r u hr hr' hu hs')
    intro z hz i hi j hj hij hv
    exact pth_short_fine F L Z U P Bs T pad Cf cf Λ₀ κ hP hF h.ok hρ (by linarith)
      hκρ b i j (hQ i hi j hj hij) z hz.2 hv

end ChaosF.Proofs
