module

public import ChaosF.Section7.Proofs.ArrHatGuarded
public import ChaosF.Section7.Proofs.ArrHatMassProof
public import ChaosF.Section7.Proofs.ArrHatClass
public import ChaosF.Section7.Proofs.ArrHatMult
public import ChaosF.Section7.Proofs.ArrHatMksEdge

/-! # Translated disjoint tuples and tests of the multiplier and marker -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

theorem arr_hat_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    arr_hat_Class P Bs T pad Cf cf κ χ :=
  arr_hat_class_of_mass P hP Bs T pad Cf cf κ χ hκ
    (arr_hat_mass P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ)

theorem arr_hat_mult_sums (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ Λ₁ c S₀ S =>
      MultSums F L false Z y κ Λ Λ₁ c S₀ S :=
  arr_hat_mult P hP Bs T pad Cf cf κ a χ hκ ha
    (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ)

theorem arr_hat_marker_count (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ _ S =>
      mks_CountP F L false Z y κ Λ₁ S :=
  arr_hat_assemble hP ha (arr_hat_mks_count P hP Bs T pad Cf cf κ a χ hκ ha
    (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ))

theorem arr_hat_marker_edge (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ _ S =>
      mks_EdgeP F L false Z y κ Λ₁ S :=
  arr_hat_assemble hP ha (arr_hat_mks_edge P hP Bs T pad Cf cf κ a χ hκ ha
    (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ))

end ChaosF.Proofs
