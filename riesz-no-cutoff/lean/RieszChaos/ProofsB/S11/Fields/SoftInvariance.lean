module

public import RieszChaos.ProofsB.S11.Fields.SoftSupport

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Invariance of `WNoJ`, `ΔNoJ` and `VerrSoft` under updating `j` -/

lemma m2_predictionWNoJ_update_of_ne
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {i j k : Fin N} (hij : i ≠ j) (hk : k ≠ j) (lval : ℝ)
    (W : Config N) (z : Phase) :
    predictionWNoJ α χ row N lval i j k (Function.update W j z) =
      predictionWNoJ α χ row N lval i j k W := by
  unfold predictionWNoJ
  have hsum : (∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Function.update W j z k) -
            position (Function.update W j z p)) -
          predictionQ α χ row N lval
            (position (Function.update W j z k) - position (Function.update W j z p))
            (velocity (Function.update W j z k) - velocity (Function.update W j z p))‖) =
      ∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (W k) - position (W p)) -
          predictionQ α χ row N lval
            (position (W k) - position (W p))
            (velocity (W k) - velocity (W p))‖ := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI : p ∈ predictionIndexSet i j := (Finset.mem_erase.mp hp).2
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hpI).2
    rw [Function.update_of_ne hk, Function.update_of_ne hpj]
  rw [hsum]
  simp only [Function.update_of_ne hk, Function.update_of_ne hij]

lemma m2_predictionDeltaNoJ_update_of_ne
    {α : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ} {j k : Fin N}
    (hk : k ≠ j) (Z : Config N) (z : Phase) :
    predictionDeltaNoJ α f s N j (Function.update Z j z) k =
      predictionDeltaNoJ α f s N j Z k := by
  unfold predictionDeltaNoJ newtonAccelNoJ
  have hsum : (∑ l ∈ (Finset.univ.erase k).erase j,
        rieszKernel α (position (Function.update Z j z k) -
          position (Function.update Z j z l))) =
      ∑ l ∈ (Finset.univ.erase k).erase j,
        rieszKernel α (position (Z k) - position (Z l)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    rw [Function.update_of_ne hk, Function.update_of_ne hlj]
  rw [hsum, Function.update_of_ne hk]

lemma m2_predictionVerrSoft_update_of_ne
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (W : Config N) (z : Phase) {C0 : ℝ} :
    ∀ k, k ∈ predictionIndexSet i j →
      predictionVerrSoft α f χ row N flow.Φ s n i j
          (Function.update W j z) C0 k =
        predictionVerrSoft α f χ row N flow.Φ s n i j W C0 k := by
  classical
  intro k hk
  -- the proof below does not need `C0`; `C0 = 0` is used only to type the vector
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbp : Config N → Fin N → ℝ := fun Z p =>
    predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let D : Config N → Fin N → ℝ := fun Z p =>
    ‖predictionDeltaNoJ α f s N j Z p‖
  have hJ0 : ∀ k' p', k' ∈ I → p' ∈ I →
      J0 (Function.update W j z) k' p' = J0 W k' p' := by
    intro k' p' hk' hp'
    have hk'I : k' ∈ predictionIndexSet i j := by simpa [I] using hk'
    have hp'I : p' ∈ predictionIndexSet i j := by simpa [I] using hp'
    exact m2_predictionJMatrix_update_of_ne row (signB row N) flow.Φ s j W z
      (mem_predictionIndexSet.mp hk'I).2 (mem_predictionIndexSet.mp hp'I).2
  have hJ1 : ∀ k' p', k' ∈ I → p' ∈ I →
      J1 (Function.update W j z) k' p' = J1 W k' p' := by
    intro k' p' hk' hp'
    have hk'I : k' ∈ predictionIndexSet i j := by simpa [I] using hk'
    have hp'I : p' ∈ predictionIndexSet i j := by simpa [I] using hp'
    exact m2_predictionJMatrix_update_of_ne row (signBPrime row N) flow.Φ s j W z
      (mem_predictionIndexSet.mp hk'I).2 (mem_predictionIndexSet.mp hp'I).2
  have hWb : ∀ p, p ∈ I →
      Wb (Function.update W j z) p = Wb W p := by
    intro p hp
    have hpj : p ≠ j := by
      have := mem_predictionIndexSet.mp hp
      exact this.2
    exact m2_predictionWNoJ_update_of_ne hij hpj (signB row N) W z
  have hWbp : ∀ p, p ∈ I →
      Wbp (Function.update W j z) p = Wbp W p := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hp).2
    exact m2_predictionWNoJ_update_of_ne hij hpj (signBPrime row N) W z
  have hD : ∀ p, p ∈ I →
      D (Function.update W j z) p = D W p := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hp).2
    dsimp [D]
    rw [m2_predictionDeltaNoJ_update_of_ne hpj]
  -- only `C0 = 0` is needed for the shape of the vector update; the general
  -- statement is obtained by linearity in `C0` below
  have hpow_r : ∀ r : ℕ, ∀ k', k' ∈ I →
      predictionBStarPow (J0 (Function.update W j z)) I r
          (Wb (Function.update W j z)) k' =
        predictionBStarPow (J0 W) I r (Wb W) k' :=
    fun r => m2_predictionBStarPow_update_of_ne W z hJ0 hWb r
  have hpow_d : ∀ r : ℕ, ∀ k', k' ∈ I →
      predictionBStarPow (J0 (Function.update W j z)) I r
          (D (Function.update W j z)) k' =
        predictionBStarPow (J0 W) I r (D W) k' :=
    fun r => m2_predictionBStarPow_update_of_ne W z hJ0 hD r
  let sumW : Config N → Fin N → ℝ := fun Z p =>
    ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (Wb Z) p
  have hsumW : ∀ p, p ∈ I →
      sumW (Function.update W j z) p = sumW W p := by
    intro p hp
    dsimp [sumW]
    refine Finset.sum_congr rfl fun r _ => hpow_r r p hp
  let tailD : Config N → Fin N → ℝ := fun Z p =>
    predictionBStarPow (J0 Z) I (n - 1) (D Z) p
  have htailD : ∀ p, p ∈ I →
      tailD (Function.update W j z) p = tailD W p := by
    intro p hp
    exact hpow_d (n - 1) p hp
  have hB1 : predictionBStar (J1 (Function.update W j z)) I
        (sumW (Function.update W j z)) k =
      predictionBStar (J1 W) I (sumW W) k :=
    m2_predictionBStar_update_of_ne W z hJ1 hsumW hk
  have hBt : predictionBStar (J1 (Function.update W j z)) I
        (tailD (Function.update W j z)) k =
      predictionBStar (J1 W) I (tailD W) k :=
    m2_predictionBStar_update_of_ne W z hJ1 htailD hk
  -- `C0 = 0`; general `C0` by linearity
  unfold predictionVerrSoft
  dsimp only
  change Wbp (Function.update W j z) k +
      predictionBStar (J1 (Function.update W j z)) I
        (sumW (Function.update W j z)) k +
      C0 * predictionBStar (J1 (Function.update W j z)) I
        (tailD (Function.update W j z)) k =
    Wbp W k + predictionBStar (J1 W) I (sumW W) k +
      C0 * predictionBStar (J1 W) I (tailD W) k
  rw [hWbp k hk, hB1, hBt]

/-! ## Nonnegativity of `WNoJ` and `predictionVerrSoft` -/

lemma m2_predictionWNoJ_nonneg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (hN : 1 ≤ N) (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    0 ≤ predictionWNoJ α χ row N lval i j k Z := by
  unfold predictionWNoJ
  have hNpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  refine mul_nonneg hNpos ?_
  refine add_nonneg ?_ (norm_nonneg _)
  refine Finset.sum_nonneg fun p _ => norm_nonneg _

lemma m2_predictionVerrSoft_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {Z : Config N} {C0 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hC0 : 0 ≤ C0) :
    ∀ k ∈ predictionIndexSet i j,
      0 ≤ predictionVerrSoft α f χ row N flow.Φ s n i j Z C0 k := by
  classical
  intro k hk
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ :=
    fun p q => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s p q Z
  let J1 : Fin N → Fin N → ℝ :=
    fun p q => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s p q Z
  have hJ0nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J0 p q := fun p q _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s p q Z
  have hJ1nn : ∀ p q, p ∈ I → q ∈ I → 0 ≤ J1 p q := fun p q _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s p q Z
  let Wb : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let Wbp : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signBPrime row N) i j p Z
  let Δ : Fin N → ℝ := fun p => ‖predictionDeltaNoJ α f s N j Z p‖
  have hWb0 : ∀ p ∈ I, 0 ≤ Wb p := fun p _ =>
    m2_predictionWNoJ_nonneg α χ row N hN _ i j p Z
  have hWbp0 : ∀ p ∈ I, 0 ≤ Wbp p := fun p _ =>
    m2_predictionWNoJ_nonneg α χ row N hN _ i j p Z
  have hΔ0 : ∀ p ∈ I, 0 ≤ Δ p := fun p _ => norm_nonneg _
  have hsum0 : ∀ p ∈ I, 0 ≤ ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow J0 I r Wb p := by
    intro p hp
    exact Finset.sum_nonneg fun r _ =>
      predictionBStarPow_nonneg hJ0nn hWb0 r p hp
  have hB20 : 0 ≤ predictionBStar J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k :=
    predictionBStar_nonneg hJ1nn hsum0 k hk
  have hB30 : 0 ≤ predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k :=
    predictionBStar_nonneg hJ1nn
      (fun p hp => predictionBStarPow_nonneg hJ0nn hΔ0 (n - 1) p hp) k hk
  unfold predictionVerrSoft
  dsimp only
  exact add_nonneg (add_nonneg (hWbp0 k hk) hB20) (mul_nonneg hC0 hB30)

end RieszChaos.ProofsB.S11
