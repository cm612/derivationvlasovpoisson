module

public import ChaosF.Section7.Proofs.PthOmitRetained
public import ChaosF.Section7.Proofs.PthOmitConstants
public import ChaosF.Section7.Proofs.PthOmitCap
public import ChaosF.Section7.Proofs.PthOmitRadii

/-! # The suffix estimate for fixed path data -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ K e : ℝ) (S : Finset (Fin N)) (R : Finset ℝ)

theorem pth_omit_conclusion (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {c₀ c Λ₀ Λ C₁ : ℝ} {m₁ m₂ : ℕ} {S₀ : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ (C₁ * logScale N ^ m₂) m₁ S₀ S)
    (hp : F.P.Ok) (hκ : 0 ≤ κ) (hc : 0 < c) (he : (1 + Real.exp (max 1 Cf)) * e ≤ 1)
    (A : ℝ) (hA : 0 ≤ A)
    (hw : ∀ b, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z
        (Icc L.I.b L.T') i j)
    (hgain : (288 * (64 * max 1 (Bs 0)) * (1 + |Cf|)) * logScale N *
      (C₁ * logScale N ^ m₂)^2 * L.I.P * scTau N^3 ≤ tiny L (1/100)) :
    SmallUpTo F L Z U κ K e
      ((1 + 2304 * A * (1 + |Cf|) * C₁^2) * logScale N ^ (m₂*2+2)) (1/100) S
      (fun _ _ i j => L.ℓ * (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i)) := by
  have hx := st_logScale_one hN
  have hl := zero_le_one.trans hx
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn
  have hP₀ := (show 0 < likelihoodScale N by unfold likelihoodScale; positivity).trans_le h.ok.allow.1
  have hΛ := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans h.missing) hP₀
  obtain ⟨R',hr,hp',hcover⟩ := pth_omit_radii hN
  let V := insert (1 : ℝ) R'
  have hcard : (V.card : ℝ) ≤ 9 * logScale N := by
    have hle : (V.card : ℝ) ≤ (R'.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le 1 R'
    linarith
  have hR (r : ℝ) (hr : r ∈ V) : scRf N ≤ r ∧ r ≤ 2 := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta]),by norm_num⟩
    · exact hp' r h
  obtain ⟨hcount,hy⟩ := pth_omit_select F L Z U κ K e S V P Bs T pad Cf cf hN hF h hκ hΛ hR
  refine ⟨pth_omit_Q F L Z U κ S V,pth_omit_both_symm _,?_,?_⟩
  · intro b
    have ht : 0 ≤ tiny L (1/100) := by
      have hh := (pth_regular_flow_scales hN L h.ok.level).1
      unfold tiny likelihoodScale
      positivity
    exact le_add_of_le_of_nonneg
      ((pth_omit_cap F L Z U S hN hp h.ok (hF b).env.beta hA _ hcount hw b).trans
        (pth_omit_cap_const hN F L hP₀.le A Cf C₁ _ m₂ hA hcard hl)) ht
  · intro b z hz
    refine (pth_omit_retained F L Z U κ K e S V P Bs T pad Cf cf hN hF h hc he hR
      (Finset.mem_insert_self _ _) ?_ b z _ hz (hy b z hz)).trans
      ((pth_omit_small_const hN L hP₀.le _ Cf _ _ (by positivity) hcard).trans hgain)
    intro x hx hx'
    obtain ⟨r,hr,hx₁,hx₂⟩ := hcover x hx hx'
    exact ⟨r,Finset.mem_insert_of_mem hr,hx₁,hx₂⟩

end ChaosF.Proofs
