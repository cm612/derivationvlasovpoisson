module

public import RieszChaos.ProofsB.S10.R1.R1Decomp

@[expose] public section
/-!
# The non-diagonal part `k ≠ b` of the `r = 1` row
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

noncomputable def nA1 (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  let I := predictionIndexSet i j
  (2 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
    Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
      Jker row N (signB row N) Φ s (Z v) (Z b) *
      Qdiff α χ row N (signB row N) (Z v) (Z p)

noncomputable def nA2 (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  let I := predictionIndexSet i j
  (2 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
    Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
      Jker row N (signB row N) Φ s (Z v) (Z b) *
      Qdiff α χ row N (signB row N) (Z b) (Z p)

noncomputable def nA3 (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  let I := predictionIndexSet i j
  (2 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
    Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
      Jker row N (signB row N) Φ s (Z v) (Z b) *
      Kforce α (Z v) (Z i)

noncomputable def nA4 (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) : ℝ :=
  let I := predictionIndexSet i j
  (2 / (N : ℝ) ^ 2) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
    Jker row N (signBPrime row N) Φ s (Z k) (Z v) *
      Jker row N (signB row N) Φ s (Z v) (Z b) *
      Kforce α (Z b) (Z i)

lemma nodiagPart_eq_nA1_add_nA2_add_nA3_add_nA4
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Fin N) (Z : Config N) :
    nodiagPart α χ row N Φ s i j Z =
      nA1 α χ row N Φ s i j Z + nA2 α χ row N Φ s i j Z +
        nA3 α χ row N Φ s i j Z + nA4 α χ row N Φ s i j Z := by
  classical
  let I := predictionIndexSet i j
  let J1 : Fin N → Fin N → ℝ := fun k v =>
    Jker row N (signBPrime row N) Φ s (Z k) (Z v)
  let J0 : Fin N → Fin N → ℝ := fun v b =>
    Jker row N (signB row N) Φ s (Z v) (Z b)
  let Qv : Fin N → Fin N → ℝ := fun v p =>
    Qdiff α χ row N (signB row N) (Z v) (Z p)
  let Kv : Fin N → ℝ := fun v => Kforce α (Z v) (Z i)
  have hW : ∀ p : Fin N, predictionWNoJ α χ row N (signB row N) i j p Z =
      (1 / (N : ℝ)) * ((∑ q ∈ I.erase p, Qv p q) + Kv p) := by
    intro p
    exact predictionWNoJ_eq_Qdiff_Kforce α χ row N (signB row N) i j Z p
  have hWb : ∀ b : Fin N, predictionWNoJ α χ row N (signB row N) i j b Z =
      (1 / (N : ℝ)) * ((∑ q ∈ I.erase b, Qv b q) + Kv b) := hW
  have hinner : ∀ k ∈ I, ∀ v ∈ I, ∀ b ∈ I.erase k,
      J1 k v * J0 v b *
        (predictionWNoJ α χ row N (signB row N) i j v Z +
          predictionWNoJ α χ row N (signB row N) i j b Z) =
      (J1 k v * J0 v b *
          ((1 / (N : ℝ)) * (∑ q ∈ I.erase v, Qv v q)) +
        J1 k v * J0 v b * ((1 / (N : ℝ)) * (∑ q ∈ I.erase b, Qv b q))) +
      (J1 k v * J0 v b * ((1 / (N : ℝ)) * Kv v) +
        J1 k v * J0 v b * ((1 / (N : ℝ)) * Kv b)) := by
    intro k hk v hv b hb
    rw [hW v, hWb b]
    ring
  have hnodiag : nodiagPart α χ row N Φ s i j Z =
      (2 / (N : ℝ)) * ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        J1 k v * J0 v b *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j b Z) := rfl
  rw [hnodiag]
  have hmulnorm : ∀ a b c : ℝ,
      (1 / (N : ℝ)) * a * b * c = a * b * (1 / (N : ℝ)) * c := by
    intro a b c; ring
  have hsplit : (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
        J1 k v * J0 v b *
          (predictionWNoJ α χ row N (signB row N) i j v Z +
            predictionWNoJ α χ row N (signB row N) i j b Z)) =
      (1 / (N : ℝ)) *
        ((∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
            J1 k v * J0 v b * Qv v p) +
         (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
            J1 k v * J0 v b * Qv b p) +
         (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
            J1 k v * J0 v b * Kv v) +
         (∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
            J1 k v * J0 v b * Kv b)) := by
    simp_rw [hW, mul_add, Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum]
    ac_rfl
  rw [hsplit]
  set A : ℝ := ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase v,
    J1 k v * J0 v b * Qv v p with hAdef
  set B : ℝ := ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k, ∑ p ∈ I.erase b,
    J1 k v * J0 v b * Qv b p with hBdef
  set C : ℝ := ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
    J1 k v * J0 v b * Kv v with hCdef
  set D : ℝ := ∑ k ∈ I, ∑ v ∈ I, ∑ b ∈ I.erase k,
    J1 k v * J0 v b * Kv b with hDdef
  have hAn1 : nA1 α χ row N Φ s i j Z = (2 / (N : ℝ) ^ 2) * A := by
    unfold nA1
    dsimp only [A, I, J1, J0, Qv]
  have hAn2 : nA2 α χ row N Φ s i j Z = (2 / (N : ℝ) ^ 2) * B := by
    unfold nA2
    dsimp only [B, I, J1, J0, Qv]
  have hAn3 : nA3 α χ row N Φ s i j Z = (2 / (N : ℝ) ^ 2) * C := by
    unfold nA3
    dsimp only [C, I, J1, J0, Kv]
  have hAn4 : nA4 α χ row N Φ s i j Z = (2 / (N : ℝ) ^ 2) * D := by
    unfold nA4
    dsimp only [D, I, J1, J0, Kv]
  rw [hAn1, hAn2, hAn3, hAn4]
  ring

end RieszChaos.ProofsB.S10.R1
