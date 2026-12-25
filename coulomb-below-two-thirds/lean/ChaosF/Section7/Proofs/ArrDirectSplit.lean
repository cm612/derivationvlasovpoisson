module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.CoarseKernelBounds

/-! # Direct-pair sums split at the matrix threshold -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

private theorem arr_direct_split_row {ι : Type*} [DecidableEq ι] (P Q : Finset ι) (hPQ : P ⊆ Q)
    (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i) {d A : ℝ} (hd : 0 < d)
    (hA : ∑ k ∈ Q, min 1 (X k / d) ≤ A) :
    ∑ k ∈ P, X k ≤ A*d + ∑ k ∈ P.filter (fun k => d ≤ X k), X k := by
  have hcap : ∑ k ∈ P, min 1 (X k / d) ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun k _ _ =>
      le_min zero_le_one (div_nonneg (hX k) hd.le))).trans hA
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ k ∈ P, (min 1 (X k / d) * d + if d ≤ X k then X k else 0) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : d ≤ X k
      · rw [if_pos hk]
        exact le_add_of_nonneg_left (mul_nonneg (le_min zero_le_one (div_nonneg (hX k) hd.le)) hd.le)
      · rw [if_neg hk, add_zero, min_eq_right ((div_le_one hd).mpr (le_of_not_ge hk))]
        rw [div_mul_cancel₀ _ hd.ne']
    _ = (∑ k ∈ P, min 1 (X k / d))*d + ∑ k ∈ P, if d ≤ X k then X k else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcap hd.le) le_rfl

theorem arr_direct_split {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S₀ S : Finset (Fin N)) (κ z A : ℝ) (hτ : 0 < scTau N)
    (hA : ∀ i ∈ S, ∑ k ∈ S.erase i,
      min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau N^2) ≤ A)
    (hp : ∀ i j, 0 ≤ bn F L b Z S₀ i j) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k) ≤
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j) *
        (A*scTau N^2) +
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j)),
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j *
        ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => scTau N^2 ≤ Tw F L b Z (Icc F.α F.θ) i k), Tw F L b Z (Icc F.α F.θ) i k) := by
  let J (i : Fin N) := (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E b (Z i) (Z j))
  let W (i j : Fin N) := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * bn F L b Z S₀ i j
  let X := Tw F L b Z (Icc F.α F.θ)
  let H (i j : Fin N) := ((S.erase i).erase j).filter (fun k => scTau N^2 ≤ X i k)
  have hX (i k : Fin N) : 0 ≤ X i k :=
    le_min zero_le_one (coarseB_nonneg F N (L.I.from' b) (Z i) (Z k))
  have hW (i j : Fin N) : 0 ≤ W i j := by
    apply mul_nonneg _ (hp i j)
    unfold Ww
    split
    · unfold charge
      positivity
    · exact le_rfl
  change (∑ i ∈ S, ∑ j ∈ J i, W i j * ∑ k ∈ (S.erase i).erase j, X i k) ≤
    (∑ i ∈ S, ∑ j ∈ J i, W i j) * (A*scTau N^2) +
      ∑ i ∈ S, ∑ j ∈ J i, W i j * ∑ k ∈ H i j, X i k
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ J i, W i j * (A*scTau N^2 + ∑ k ∈ H i j, X i k) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (arr_direct_split_row _ _ (Finset.erase_subset _ _) (X i) (hX i) (pow_pos hτ _) (hA i hi))
          (hW i j)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

end ChaosF.Proofs
