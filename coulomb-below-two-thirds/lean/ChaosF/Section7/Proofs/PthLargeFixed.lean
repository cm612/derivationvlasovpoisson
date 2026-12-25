module

public import ChaosF.Section7.Proofs.PthRefVelocity

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

private theorem pth_large_fixed_row {N : ℕ} (F : Pred) (L : Restart N) (X : Config N)
    (b : Bool) (S₀ : Finset (Fin N)) (i : Fin N) (hi : i ∈ S₀)
    {Λ B : ℝ} (hB : 0 ≤ B) (hp : L.I.Prices F.E b Λ S₀ X) (hd : L.I.d ≤ dPlus L.I.h N)
    (hcap : ∀ k, Ne F L b X S₀ i k → L.I.pb F.E b (X i) (X k) ≤ B) :
    (∑ k ∈ (S₀.erase i).filter (fun k => L.I.pr F.E b (X i) (X k) ≤ L.I.d),
      L.I.pb F.E b (X i) (X k)) ≤ Λ * B := by
  classical
  let A := (S₀.erase i).filter (fun k => L.I.pr F.E b (X i) (X k) ≤ L.I.d)
  let V := (S₀.erase i).filter (fun k => L.I.near F.E b (X i) (X k))
  have hsub : A ⊆ V := by
    intro k hk
    obtain ⟨hk, hpr⟩ := Finset.mem_filter.mp hk
    change k ∈ (S₀.erase i).filter (fun k => L.I.near F.E b (X i) (X k))
    rw [Finset.mem_filter]
    exact ⟨hk, hpr.trans hd⟩
  have hV : (V.card : ℝ) ≤ Λ := by simpa only [V] using hp.degree i hi
  have hcard : (A.card : ℝ) ≤ Λ :=
    (by exact_mod_cast Finset.card_le_card hsub : (A.card : ℝ) ≤ V.card).trans hV
  calc
    _ ≤ ∑ k ∈ A, B := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk, hpr⟩ := Finset.mem_filter.mp hk
      exact hcap k ⟨hi, Finset.mem_of_mem_erase hk, (Finset.ne_of_mem_erase hk).symm, hpr.trans hd⟩
    _ = (A.card : ℝ) * B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB

/-- A sufficiently large deviation forces a high-price neighbor in the specified launch. -/
theorem pth_large_fixed {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) {c₀ Λ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)}
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hlist : StepList L.I F.E χ Z c₀ Λ m₁ S₀)
    (hΛ : 0 ≤ Λ) (hd : L.I.d ≤ dPlus L.I.h N) {δ B : ℝ} (hB : 0 ≤ B)
    (hbase : (1 + Real.exp (max 1 Cf)) * (Λ * (L.I.h * (L.I.h + a0 L.I.d N) + Λ * B)) ≤ δ)
    (back : Bool) {i : Fin N} (hi : i ∈ S₀) (hlarge : δ < dvv F L Z i) :
    ∃ k, Ne F L back (Z (L.I.from' back)) S₀ i k ∧
      B < L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) k) := by
  by_contra hn
  have hrow := pth_large_fixed_row F L (Z (L.I.from' back)) back S₀ i hi hB
    (hlist.prices back) hd (fun k hk => le_of_not_gt (fun h => hn ⟨k, hk, h⟩))
  have hV (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      ‖(Z u i).2 - (L.I.ref F.E Z back u i).2‖ ≤
        Λ * (L.I.h * (L.I.h + a0 L.I.d N) + Λ * B) :=
    (norm_snd_le (L.I.dev F.E Z back u i)).trans
      ((hlist.pointwise back i hi u hu).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hrow) hΛ))
  exact (not_lt_of_ge ((pth_ref_velocity F L Z pad Cf cf hE hsol ht hh hh₁ back i _ hV).trans hbase))
    hlarge

end ChaosF.Proofs
