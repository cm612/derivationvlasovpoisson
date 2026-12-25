module

public import ChaosF.Section7.Proofs.PthInnerGain

/-! # Simultaneous choices of the thresholds in the path estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

abbrev pth_claim := ∀ {N : ℕ}, Pred → Restart N → (ℝ → Config N) → (Fin N → ℝ → Pos) →
  ℝ → ℝ → ℝ → ℝ → ℝ → Finset (Fin N) → Finset (Fin N) → Prop

def pth_available (Q : pth_claim) : pth_claim := fun F L Z U κ K c' Λ c S₀ S =>
  ∃ D d : ℝ, 0 ≤ D ∧ D ≤ Λ ∧ c ≤ d ∧ Q F L Z U κ K c' D d S₀ S

def pth_together (Q R : pth_claim) : pth_claim := fun F L Z U κ K c' Λ c S₀ S =>
  pth_available Q F L Z U κ K c' Λ c S₀ S ∧ pth_available R F L Z U κ K c' Λ c S₀ S

theorem pth_compare_join {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ} {χ : ℝ → ℝ}
    {Q R : pth_claim} (hQ : AlongPath P Bs T pad Cf cf χ Q) (hR : AlongPath P Bs T pad Cf cf χ R) :
    AlongPath P Bs T pad Cf cf χ (pth_together Q R) := by
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨Ka,ca,hca,ha⟩ := hQ c₀ Cl ml m₁ hc₀
  obtain ⟨Kb,cb,hcb,hb⟩ := hR c₀ Cl ml m₁ hc₀
  refine ⟨max Ka Kb,min ca cb,lt_min hca hcb,?_⟩
  intro K hK c' hc'
  obtain ⟨ka,ta,ma,ha'⟩ := ha K ((le_max_left _ _).trans hK) c'
    ⟨hc'.1,hc'.2.trans (min_le_left _ _)⟩
  obtain ⟨kb,tb,mb,hb'⟩ := hb K ((le_max_right _ _).trans hK) c'
    ⟨hc'.1,hc'.2.trans (min_le_right _ _)⟩
  refine ⟨max ka kb,max ta tb,max ma mb,?_⟩
  intro κ hk Ct ht mt hm c₁ C₁ m₂ hc₁
  obtain ⟨A,a,hA,ha₀,i,Na,H⟩ := ha' κ ((le_max_left _ _).trans hk)
    Ct ((le_max_left _ _).trans ht) mt ((le_max_left _ _).trans hm) c₁ C₁ m₂ hc₁
  obtain ⟨B,b,hB,hb₀,j,Nb,G⟩ := hb' κ ((le_max_right _ _).trans hk)
    Ct ((le_max_right _ _).trans ht) mt ((le_max_right _ _).trans hm) c₁ C₁ m₂ hc₁
  refine ⟨max A B,min a b,hA.trans_le (le_max_left _ _),lt_min ha₀ hb₀,max i j,Na + Nb + 2,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hl := st_logScale_one (show 2 ≤ N by omega)
  have hl₀ := zero_le_one.trans hl
  exact ⟨⟨_,a,by positivity,
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hl (le_max_left _ _))
      (by positivity) (hA.le.trans (le_max_left _ _)),min_le_left _ _,
    H F N L Z U S₀ S (by omega) hF h⟩,
    ⟨_,b,by positivity,
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hl (le_max_right _ _))
      (by positivity) (hB.le.trans (le_max_right _ _)),min_le_right _ _,
    G F N L Z U S₀ S (by omega) hF h⟩⟩

end ChaosF.Proofs
