module

public import ChaosF.Section7.Proofs.ArrDirectProb
public import ChaosF.Section7.Proofs.ArrTubeData
public import ChaosF.Section7.Proofs.StgPairs

/-! # From tuple counts to direct-edge prices -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

def w2_hat_PartnerBound {n N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ C : ℝ)
    (S : Finset (Fin N)) (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ U : Finset (Fin (n+2) → Fin N),
    (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L b Z y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      L.I.pr F.E b (Z (e 0)) (Z (e 1)) ∈ Icc (scRdir N) (dPlus L.I.h N) ∧
      X (fun i => Z (e i)) ∈ Icc (scTau N^2) 1) →
    ∀ D : ℕ, (∀ v, (U.filter fun e => ∃ i, e i = v).card ≤ D) →
    charge N/z^2 * ∑ e∈U, L.I.pb F.E b (Z (e 0)) (Z (e 1)) * X (fun i => Z (e i)) ≤ C*M*D

end ChaosF.Proofs
