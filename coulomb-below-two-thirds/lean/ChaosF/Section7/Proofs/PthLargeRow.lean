module

public import ChaosF.Section7.Proofs.PthLargeSpeed

@[expose] public section

namespace ChaosF.Proofs
open ChaosF.S6 ChaosF.S7

/-- All prices in a row are small on the scale of the designated near pair's speed. -/
theorem pth_large_row {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (back : Bool) (Λ : ℝ) (S₀ : Finset (Fin N)) (hp : L.I.Prices F.E back Λ S₀ Z)
    (i j : Fin N) (hij : Ne F L back Z S₀ i j)
    (hr : 0 < L.I.pr F.E back (Z i) (Z j)) (hh : 0 < L.I.h) (hd : L.I.d ≤ dPlus L.I.h N) :
    (∑ k ∈ (S₀.erase i).filter (fun k => L.I.pr F.E back (Z i) (Z k) ≤ L.I.d),
      L.I.pb F.E back (Z i) (Z k)) ≤ Λ * (powScale (-9000) N * L.I.pu F.E back (Z i) (Z j)) := by
  classical
  let r := L.I.pr F.E back (Z i) (Z j)
  let u := L.I.pu F.E back (Z i) (Z j)
  let η := powScale (-9000) N
  let A := (S₀.erase i).filter (fun k => L.I.pr F.E back (Z i) (Z k) ≤ L.I.d)
  let V := (S₀.erase i).filter (fun k => L.I.near F.E back (Z i) (Z k))
  have hu : r / L.I.h ≤ u := le_max_right _ _
  have hu₀ : 0 < u := (div_pos hr hh).trans_le hu
  have hη : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsub : A ⊆ V := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk₁, hk₂.trans hd⟩
  have hcard : (A.card : ℝ) ≤ Λ :=
    (by exact_mod_cast Finset.card_le_card hsub : (A.card : ℝ) ≤ V.card).trans (hp.degree i hij.1)
  have hterm (k : Fin N) (hk : k ∈ A) : L.I.pb F.E back (Z i) (Z k) ≤ η * u := by
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
    have hnear : Ne F L back Z S₀ i k :=
      ⟨hij.1, Finset.mem_of_mem_erase hk₁, (Finset.ne_of_mem_erase hk₁).symm, hk₂.trans hd⟩
    rcases pth_large_price_le F L Z back Λ S₀ hp i j hij hr hu₀ k hnear hk₂ with h | h
    · exact h
    · have hp' := (div_le_iff₀ hr).mp h
      have hk' : L.I.pb F.E back (Z i) (Z k) ≤ η * (r / L.I.h) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ hh).mpr (by simpa only [mul_comm (L.I.pb F.E back (Z i) (Z k))] using hp')
      exact hk'.trans (mul_le_mul_of_nonneg_left hu hη)
  calc
    _ ≤ ∑ _k ∈ A, η * u := Finset.sum_le_sum hterm
    _ = (A.card : ℝ) * (η * u) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hη hu₀.le)

end ChaosF.Proofs
