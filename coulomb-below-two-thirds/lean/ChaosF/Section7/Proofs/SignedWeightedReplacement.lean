module

public import ChaosF.Setting.Basic
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- Common replacement inequality for the linear and quadratic weighted
penalties. The centering constants are independent of the source being
replaced. -/
theorem signed_weighted_replace {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → Ω → Phase) (c : ι → κ → Phase)
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (Φ : Phase → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hΦ : ∀ x y, |Φ x-Φ y| ≤ L*‖x-y‖)
    (D : Ω → ℝ) (hD : ∀ k z, L*(∑ i, π i*‖X i k z‖) ≤ D z)
    (j : κ) (Z Z' : κ → Ω) (hZ : ∀ k, k≠j → Z k=Z' k) :
    let F := fun W : κ → Ω => ∑ i, π i*Φ (∑ k, (X i k (W k)-c i k))
    |F Z-F Z'| ≤ D (Z j)+D (Z' j) := by
  classical
  let Y := fun i (W : κ → Ω) => ∑ k, (X i k (W k)-c i k)
  have he (i : ι) : Y i Z-Y i Z'=X i j (Z j)-X i j (Z' j) := by
    unfold Y
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single j]
    · abel
    · intro k _ hk
      rw [hZ k hk,sub_self]
    · simp
  change |(∑ i, π i*Φ (Y i Z))-(∑ i, π i*Φ (Y i Z'))| ≤ _
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, π i*(L*(‖X i j (Z j)‖+‖X i j (Z' j)‖)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_of_nonneg (hπ i)]
      exact mul_le_mul_of_nonneg_left ((hΦ _ _).trans
        (mul_le_mul_of_nonneg_left (by rw [he]; exact norm_sub_le _ _) hL)) (hπ i)
    _ = L*(∑ i, π i*‖X i j (Z j)‖) + L*(∑ i, π i*‖X i j (Z' j)‖) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := add_le_add (hD _ _) (hD _ _)

end ChaosF.S7
