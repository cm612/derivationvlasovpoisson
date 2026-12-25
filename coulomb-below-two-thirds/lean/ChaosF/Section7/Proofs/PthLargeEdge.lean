module

public import ChaosF.Section7.Proofs.PthStepMarker
public import ChaosF.Section7.Proofs.PthDirectImpact

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

/-- A large step deviation gives a price witness in the fixed source list on one launch. -/
theorem pth_large_edge {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) {c₀ Λ : ℝ} {m₁ : ℕ} {S₀ : Finset (Fin N)}
    (hok : L.Ok F Λ) (hlist : StepList L.I F.E χ Z c₀ Λ m₁ S₀)
    (hΛ : 0 ≤ Λ) (hd : L.I.d ≤ dPlus L.I.h N) {δ B : ℝ} (hB : 0 ≤ B)
    (hbase : Λ * (L.I.h * (L.I.h + a0 L.I.d N) + Λ * B) ≤ δ)
    {i : Fin N} (hi : i ∈ S₀) (hlarge : δ < dvv F L Z i) :
    ∃ back, ∃ k, Ne F L back (Z (L.I.from' back)) S₀ i k ∧
      L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) k) ≤ L.I.d ∧
      B < L.I.pb F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) k) := by
  classical
  by_contra hn
  have hrow (back : Bool) :
      ∑ k ∈ (S₀.erase i).filter (fun k => L.I.pr F.E back (Z (L.I.from' back) i)
        (Z (L.I.from' back) k) ≤ L.I.d), L.I.pb F.E back (Z (L.I.from' back) i)
        (Z (L.I.from' back) k) ≤ Λ * B := by
    let A := (S₀.erase i).filter (fun k => L.I.pr F.E back (Z (L.I.from' back) i)
      (Z (L.I.from' back) k) ≤ L.I.d)
    let V := (S₀.erase i).filter (fun k => L.I.near F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) k))
    have hsub : A ⊆ V := by
      intro k hk
      obtain ⟨hi', hk'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hi', hk'.trans hd⟩
    have hcard : (A.card : ℝ) ≤ Λ :=
      (by exact_mod_cast Finset.card_le_card hsub : (A.card : ℝ) ≤ V.card).trans
        ((hlist.prices back).degree i hi)
    calc
      _ ≤ ∑ k ∈ A, B := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_filter.mp hk
        have hne : Ne F L back (Z (L.I.from' back)) S₀ i k :=
          ⟨hi, Finset.mem_of_mem_erase hk₁, (Finset.ne_of_mem_erase hk₁).symm, hk₂.trans hd⟩
        exact le_of_not_gt (fun h => hn ⟨back, k, hne, hk₂, h⟩)
      _ = (A.card : ℝ) * B := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hB
  have hsup : dvv F L Z i ≤ δ := by
    unfold dvv
    apply csSup_le
    · exact ⟨_, ⟨(false, L.I.a), ⟨le_rfl, hok.order⟩, rfl⟩⟩
    · rintro _ ⟨⟨back, u⟩, hu, rfl⟩
      have hpt := hlist.pointwise back i hi u hu
      exact hpt.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hrow back)) hΛ).trans hbase)
  exact (not_lt_of_ge hsup) hlarge

/-- A price witness gives the corresponding upper bound on the impact-radius–speed product. -/
theorem pth_large_edge_product {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (back : Bool) (i k : Fin N) {B : ℝ} (hB : 0 < B)
    (hpr : 0 < L.I.pr F.E back (Z i) (Z k)) (hpu : 0 < L.I.pu F.E back (Z i) (Z k))
    (hb : B < L.I.pb F.E back (Z i) (Z k)) :
    L.I.pr F.E back (Z i) (Z k) * L.I.pu F.E back (Z i) (Z k) ≤ charge N / B := by
  unfold Step.pb at hb
  apply (le_div_iff₀ hB).mpr
  rw [mul_comm]
  exact ((lt_div_iff₀ (mul_pos hpr hpu)).mp hb).le

/-- Positivity of the marker gives a lower bound on the impact radius of any third-label edge. -/
theorem pth_large_edge_marker {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (back : Bool)
    (h : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hP : P.Ok) (hok : L.Ok F Λ)
    {i j k : Fin N} (hm : 0 < S7.mk F L Z back i j) (hik : i ≠ k) (hjk : j ≠ k) :
    3 * scRf N < L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) k) := by
  have hk : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
  obtain ⟨u, hu, hmin⟩ := (pth_direct_impact F L (Z (L.I.from' back)) P Bs T pad Cf cf Λ back h hok i k).2.2
  exact (pth_step_marker F L Z P Bs T pad Cf cf Λ hN back h hP hok hm hk u hu).trans_le hmin

end ChaosF.Proofs
