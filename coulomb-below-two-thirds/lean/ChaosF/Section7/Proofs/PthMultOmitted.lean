module

public import ChaosF.Section7.Proofs.PthMultCoarse
public import ChaosF.Section7.Proofs.PthOmitLaunchSum
public import ChaosF.Section7.Proofs.PthMultTubeScale

/-! # Counting participants near any transported omitted source -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

def pth_mult_near (b : Bool) (S : Finset (Fin N)) (r u : ℝ) (i : Fin N) : Prop :=
  ∃ a, ∃ k ∈ Sᶜ, Hits F L b (Z (L.I.from' b)) (pth_omit_launch F L Z b a k) r u F.α F.θ i

theorem pth_mult_omitted (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hN : 2 ≤ N) (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    {χ : ℝ → ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hΛ : 0 ≤ Λ₁) (hh : 0 < L.I.h) (b : Bool) (r u : ℝ)
    (hr : scRf N ≤ r) (hr' : r ≤ scTau N) (hu : r / scTau N ≤ u)
    (hs : N * scTau N * r^2 * ff N * min 1 (u^4) ≤ 1) :
    ((S.filter fun i => pth_mult_near F L Z b S r u i ∧
      ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ,
        ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j t).1‖ ≤ 20 * scRf N).card : ℝ) ≤
      8 * (1 + |Cf|) * Λ₁^2 * L.I.P := by
  let J : Finset (Bool × Fin N) := Finset.univ ×ˢ Sᶜ
  let w := fun p : Bool × Fin N => pth_omit_launch F L Z b p.1 p.2
  let A := fun p => S.filter (pth_mult_hits F L b (Z (L.I.from' b)) S (w p) r u)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hc p : ((A p).card : ℝ) ≤ 4 * (1 + ‖(w p).2‖) * Λ₁ :=
    pth_mult_coarse F L b _ _ _ _ S (h.tests b).tubes hΛ (hF b).ok.order (hF b).ok.length
      hτ (w p) r u hr hr' hu hs
  refine le_trans (b := ((J.biUnion A).card : ℝ)) (Nat.cast_le.mpr (Finset.card_le_card ?_)) ?_
  · intro i hi
    obtain ⟨hi,⟨a,k,hk,hhit⟩,hj⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_biUnion.mpr ⟨(a,k),Finset.mem_product.mpr ⟨Finset.mem_univ _,hk⟩,
      Finset.mem_filter.mpr ⟨hi,hhit,hj⟩⟩
  · calc
      _ ≤ ∑ p ∈ J, ((A p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p ∈ J, 2 * (2 * (1 + ‖(w p).2‖) * Λ₁) := by
        apply Finset.sum_le_sum
        exact fun p _ => (hc p).trans_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left
          (pth_omit_launch_sum F L Z P Bs T pad Cf cf _ hN hF h hΛ hh b)
          (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end ChaosF.Proofs
