module

public import ChaosF.Section7.OuterDefs

/-! # Induction hypotheses for the affine cover -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

structure out_affine_System {n : ℕ} (CK C₀ : ℝ) (K : Pos → Pos)
    (q d h M a b : ℝ) (X V F : ℝ → Fin n → Pos) : Prop where
  cont : Continuous K
  radial : ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x
  force : ∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2
  hq : 0 < q
  hd : 0 < d
  hh : 0 < h
  hab : a ≤ b
  len : b - a ≤ h
  hM : 3 ≤ M
  deriv : ∀ i, ∀ u ∈ Icc a b,
    HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
    HasDerivWithinAt (fun u => V u i)
      (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u
  ext : ∀ i, ContinuousOn (fun u => F u i) (Icc a b)
  cost : (∫ u in a..b, ∑ i, ‖F u i‖) ≤ C₀ * d / h
  diam : ∀ u ∈ Icc a b, ∀ i j, ‖X u i - X u j‖ ≤ M * d

def out_affine_Cover (x v : ℝ → Pos) (a b d B : ℝ) : Prop :=
  ∃ S : Finset Seg, (S.card : ℝ) ≤ B ∧
    (∀ u ∈ Icc a b, ∃ σ ∈ S, σ.Near d u (x u)) ∧
    ∀ σ ∈ S, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧ ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖v u‖

def out_affine_Solve (n m : ℕ) (CK C₀ C c : ℝ) : Prop :=
  ∀ (K : Pos → Pos) (q d h M a b : ℝ) (X V F : ℝ → Fin n → Pos),
    out_affine_System CK C₀ K q d h M a b X V F → q * h ^ 2 ≤ c * d ^ 3 →
    ∀ i, out_affine_Cover (fun t => X t i) (fun t => V t i) a b (C * d) (C * Real.log M ^ m)

end ChaosF.Proofs
