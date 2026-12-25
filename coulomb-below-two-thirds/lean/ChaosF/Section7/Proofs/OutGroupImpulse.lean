module

public import ChaosF.Section7.Proofs.OutGroupBad
public import ChaosF.Section7.Proofs.OutGroupCount

/-! # Total exterior impulse of the selected groups -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S3

/-- Charged sources are counted by group multiplicity, and the uniform
row remainder is counted once per label in each selected group. -/
lemma out_group_impulse {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D)
    (hN : 2 ≤ N) {C c Λ Λ₀ : ℝ} {m : ℕ} (hreg : H.RegularBounds D f C c m)
    (hf : D.ForceTests f Λ Λ₀) (hC : 0 ≤ C) (hΛ₀ : 0 ≤ Λ₀)
    {a b h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) (hlen : b - a ≤ h)
    (J : Finset (Fin N)) (n : ℕ)
    (hJ : ∀ j ∈ J, D.grp j ⊆ (H.before D H.len)ᶜ ∧ (D.grp j).card ≤ n) :
    (∑ j ∈ J, ∫ u in a..b, ∑ i ∈ D.grp j, ∑ k ∈ (D.grp j)ᶜ, D.F u i k) ≤
      (n : ℝ) * (H.extU D H.len D.tf + H.displacedImpulse D D.tf) +
      (J.card : ℝ) * (n : ℝ) * (Λ₀ * (h + (N : ℝ) ^ (-10 : ℝ)) +
        C * logScale N ^ m * (charge N / D.ε) * (1 / sc eUm N + h / sc ehs N)) := by
  classical
  let U := H.before D H.len
  let B := Λ₀ * (h + (N : ℝ) ^ (-10 : ℝ)) +
      C * logScale N ^ m * (charge N / D.ε) * (1 / sc eUm N + h / sc ehs N)
  have h₀ : 0 ≤ h := (sub_nonneg.mpr hab).trans hlen
  have hlog : 0 ≤ logScale N := zero_le_one.trans (pe_one_le_L hN)
  have hscale (x : ℝ) : 0 < sc x N := rs_sc_pos x N (by omega)
  have hB : 0 ≤ B := by
    dsimp [B]
    unfold Block.ε coreRadius charge
    exact add_nonneg (mul_nonneg hΛ₀ (by positivity))
      (mul_nonneg (by positivity) (add_nonneg (one_div_nonneg.mpr (hscale _).le)
        (div_nonneg h₀ (hscale _).le)))
  have hcount := out_group_count D J U hJ (out_group_bad D H a b)
    (out_group_bad_nonneg D H hab)
  have hcountB := out_group_count_card D J U hJ (fun _ => B) hB (fun _ _ => le_rfl)
  have hsum := out_group_bad_sum D hD hN H hH ha hab hb
  have hlocal (j : Fin N) (hj : j ∈ J) :
      (∫ u in a..b, ∑ i ∈ D.grp j, ∑ k ∈ (D.grp j)ᶜ, D.F u i k) ≤
        ∑ i ∈ D.grp j, (out_group_bad D H a b i + B) := by
    have hint (i : Fin N) (_ : i ∈ D.grp j) :
        IntervalIntegrable (fun u => ∑ k ∈ (D.grp j)ᶜ, D.F u i k) volume a b :=
      ((continuousOn_finsetSum _ fun k _ => phys_F D hD hN i k).mono
        (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_finsetSum hint]
    apply Finset.sum_le_sum
    intro i hi
    rw [← rh_grp_eq D hi]
    exact out_group_row D H hD hH hN hreg hf hC hΛ₀ ha hab hb hlen
      (Finset.mem_compl.mp ((hJ j hj).1 hi))
  calc
    _ ≤ ∑ j ∈ J, ∑ i ∈ D.grp j, (out_group_bad D H a b i + B) :=
      Finset.sum_le_sum hlocal
    _ = (∑ j ∈ J, ∑ i ∈ D.grp j, out_group_bad D H a b i) +
        ∑ j ∈ J, ∑ _i ∈ D.grp j, B := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (hcount.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n))) hcountB

end ChaosF.Proofs
