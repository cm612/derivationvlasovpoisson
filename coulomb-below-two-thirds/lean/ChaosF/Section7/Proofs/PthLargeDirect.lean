module

public import ChaosF.Section7.Proofs.PthLargeBad
public import ChaosF.Section7.Proofs.PthLargeRadius

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- A lower impact-radius bound on a pair passing the large-displacement tests persists on both launches. -/
theorem pth_large_direct {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) {c₀ Λ₀ Λ K : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (hlist : StepList L.I F.E χ Z c₀ Λ₀ m₁ S₀) (hab : L.I.a ≤ L.I.b) (hN : 2 ≤ N)
    (hc : (N : ℝ) ^ (-c₀) ≤ 1 / 2) (hK : 3 * K ≤ Λ) (b : Bool) (i j : Fin N)
    (hi : i ∈ S₀) (hj : j ∈ S₀) (hij : i ≠ j)
    (hg : ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S i j) (a : Bool) :
    K * scRdir N ≤ L.I.pr F.E a (Z (L.I.from' a) i) (Z (L.I.from' a) j) := by
  have hpr : Λ * scRdir N < L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) :=
    lt_of_not_ge fun h => hg (Or.inl (Or.inr (Or.inl h)))
  have hcomp := pth_large_radius F L Z i j hab (fun back u hu =>
    (hlist.relative back i hi j hj hij u hu).trans
      (mul_le_mul_of_nonneg_right hc ((norm_nonneg _).trans (le_max_right _ _)))) b a
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 ≤ scRdir N :=
    mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _)
  have hk := mul_le_mul_of_nonneg_right hK hR
  linarith only [hpr, hcomp, hk]

end ChaosF.Proofs
