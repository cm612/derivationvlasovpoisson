module

public import ChaosF.Section7.Proofs.PthPropTerms
public import ChaosF.Section7.Proofs.SmallUpToAdd

/-! # One exceptional set for the two kinds of omitted-source terms -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)} {χ : ℝ → ℝ}

def pth_prop_endpoint (χ : ℝ → ℝ) : pth_claim := fun F L Z U κ K c' Λ c S₀ S =>
  SmallUpTo F L Z U κ K c' Λ c S fun _ _ i j =>
    L.ℓ * (pth_prop_miss F L Z χ S₀ i + pth_prop_miss F L Z χ S₀ j)

def pth_prop_middle (χ : ℝ → ℝ) : pth_claim := fun {N} F L Z U κ K c' Λ c S₀ S =>
  SmallUpTo F L Z U κ K c' Λ c S fun b _ i j =>
    scTau N * ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * pth_prop_miss F L Z χ S₀ k

theorem pth_prop_exclude {d D : ℝ} (hp : F.P.Ok) (ho : L.Ok F D) (hn : 2 ≤ N)
    (hh : 0 ≤ L.I.h) (hl : 0 ≤ L.ℓ) (h2 : 2 ≤ (N:ℝ)^d) (hd : 2*d ≤ c)
    (h : pth_together (pth_prop_endpoint χ) (pth_prop_middle χ) F L Z U κ K c' Λ c S₀ S) :
    ∃ Q, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U (2*Λ) d S Q ∧
      ∀ b, ∀ z ∈ Icc (F.E.ε N) (scRho N), let R := Kept F L Z K c' S Q
      L.ℓ * pth_total S R (fun i j =>
        pth_W F L Z U κ b z i j * (pth_prop_miss F L Z χ S₀ i + pth_prop_miss F L Z χ S₀ j)) ≤
        tiny L c ∧
      scTau N * pth_total S R (fun i j => pth_W F L Z U κ b z i j *
        ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * pth_prop_miss F L Z χ S₀ k) ≤
        tiny L c := by
  obtain ⟨⟨A,a,_,hA,ha,Q₁,h₁,hc₁,hs₁⟩,⟨B,b,_,hB,hb,Q₂,h₂,hc₂,hs₂⟩⟩ := h
  let Q := fun i j => Q₁ i j ∨ Q₂ i j
  refine ⟨Q,fun i j hq => hq.imp (h₁ i j) (h₂ i j),?_,?_⟩
  · intro back
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hM : 0 ≤ likelihoodScale N * L.I.h := by unfold likelihoodScale; positivity
    have ht (x : ℝ) (hx : c ≤ x) : tiny L x ≤ tiny L d / 2 :=
      tiny_half _ hn' _ _ _ hM (hd.trans hx) h2
    have hP : 0 ≤ L.I.P := (show 0 ≤ likelihoodScale N from
      by unfold likelihoodScale; positivity).trans ho.allow.1
    have hv : 0 ≤ L.I.P * sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
    refine (pth_total_union S Q₁ Q₂ (pth_pair_cost F L Z U back)
      (fun i _ j _ _ _ => (pth_compare_costs F L Z U hp ho back i j).1)).trans ?_
    apply (add_le_add (hc₁ back) (hc₂ back)).trans
    linarith only [ht a ha,ht b hb,mul_le_mul_of_nonneg_right hA hv,mul_le_mul_of_nonneg_right hB hv]
  · intro back z hz R
    have hm := pth_prop_miss_nonneg F L Z χ S₀ ho.order
    constructor
    · rw [← pth_total_mul]
      simp only [mul_left_comm L.ℓ (pth_W _ _ _ _ _ _ _ _ _)]
      exact pth_restrict_sum (X := fun _ _ i j => L.ℓ * (pth_prop_miss F L Z χ S₀ i +
        pth_prop_miss F L Z χ S₀ j)) (Q := Q)
        ⟨Q₁,a,fun _ _ => Or.inl,ha,hs₁⟩ hn hh back z hz
        (fun i j => mul_nonneg hl (add_nonneg (hm i) (hm j)))
    · rw [← pth_total_mul]
      simp only [mul_left_comm (scTau N) (pth_W _ _ _ _ _ _ _ _ _)]
      exact pth_restrict_sum (X := fun a _ i j => scTau N * ∑ k ∈ (S.erase i).erase j,
        pth_prop_T F L Z a i k * pth_prop_miss F L Z χ S₀ k) (Q := Q)
        ⟨Q₂,b,fun _ _ => Or.inr,hb,hs₂⟩ hn hh back z hz
        (fun i j => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.sum_nonneg fun k _ => mul_nonneg (pth_prop_T_nonneg F L Z back i k) (hm k)))

end ChaosF.Proofs
