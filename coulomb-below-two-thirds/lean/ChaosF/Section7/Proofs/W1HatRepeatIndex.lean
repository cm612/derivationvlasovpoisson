module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.W1HatFiniteIndex

/-! # Tuple indexing of repeated-source weights -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

noncomputable def w1_hat_rep_set {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos) (S₀ S : Finset (Fin N)) (κ z : ℝ) : Finset (Fin 3 → Fin N) :=
  Finset.univ.filter fun e : Fin 3 → Fin N =>
    Function.Injective e ∧ (∀ i, e i ∈ S) ∧
      Fine F L b Z PredY κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
      S7.Ne F L b Z S₀ (e 0) (e 2)

theorem w1_hat_rep_index {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (PredY : Fin N→Fin N→ℝ→Pos)
    (S₀ S : Finset (Fin N)) (κ z : ℝ) (X : Fin N → Fin N → Fin N → ℝ) :
    ∑ i∈S, ∑ j∈S.erase i,
      Ww F L b Z PredY κ z (Icc L.I.b L.T') i j *
        (∑ k∈(S.erase i).erase j, X i j k * bn F L b Z S₀ i k) =
      (charge N/z^2) * (∑ e ∈ w1_hat_rep_set F L b Z PredY S₀ S κ z,
        L.I.pb F.E b (Z (e 0)) (Z (e 2)) * X (e 0) (e 1) (e 2)) := by
  exact w1_hat_repeated_index_generic S (Fine F L b Z PredY κ z (Icc L.I.b L.T'))
    (S7.Ne F L b Z S₀) (charge N/z^2) (fun i k=>L.I.pb F.E b (Z i) (Z k)) X

end ChaosF.Proofs
