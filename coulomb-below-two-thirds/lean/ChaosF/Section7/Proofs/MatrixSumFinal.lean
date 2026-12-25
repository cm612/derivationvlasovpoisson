module
public import ChaosF.Section7.Proofs.MatrixSumProof
public import ChaosF.Section7.Proofs.ArrExtSum
public import ChaosF.Section7.Proofs.W1NearFinal

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

/-- Exact frozen matrix_sum, with the now checked exterior and near
arrays plugged into the independently audited probability assembly. -/
theorem matrix_sum_final (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S=>
      PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S (Icc F.α F.θ) :=
  matrix_sum_proof P hP Bs T pad Cf cf κ a χ hκ ha
    (fun a ha=>arr_ext_sum P hP Bs T pad Cf cf κ a χ hχ hκ ha)
    (fun a ha=>w1_near_sum_proof P hP Bs T pad Cf cf κ a hκ ha)

end ChaosF.Proofs
