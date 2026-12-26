module

public import RieszChaos.ProofsB.S5.SharpScale.SharpS11Canonical

/-!
# Exact `m1_unweighted` application to the propagated additive remainder

The propagated additive remainder contributes a soft background term
`∑_k J^b_{ik} [B_1^*(B_0^*)^{n-1} R]_k`.  This module proves that any
live `S11Input.m1_unweighted` field applies verbatim to this soft term,
for both canonical sharp remainder families.  This compiles the
`m1_unweighted` compatibility which was previously only in the scale
ledger.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- The live S11 `m1_unweighted` field applied to the soft background term
built from the general sharp remainder `R_p = C2 (1 + signH |v_p|)`. -/
theorem S11Input.m1_unweighted_apply_sharpSoftRemainder_general
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ C2 : ℝ, 0 ≤ C2 →
        Integrable (fun Z : Config N =>
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sharpSoftRemainder α (row := row) flow s (n := n) i j
                (fun p => sharpRemainderGeneral row N C2 Z p) Z)
          (productLaw f s N) ∧
        (∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sharpSoftRemainder α (row := row) flow s (n := n) i j
                  (fun p => sharpRemainderGeneral row N C2 Z p) Z
            ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η * (u + signRstar row N) *
            signRstar row N ^ (row.d : ℝ) *
            ∫ Z : Config N,
              sharpSoftRemainder α (row := row) flow s (n := n) i j
                (fun p => sharpRemainderGeneral row N C2 Z p) Z
              ∂(productLaw f s N) := by
  intro η hη
  obtain ⟨C, hC0, hev⟩ := hIn.m1_unweighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hNok
  intro i j hij u hu C2 hC2
  have hN : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (i : ℕ)) i.isLt)
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderGeneral row N C2 Z p
  let g : Config N → ℝ := fun Z =>
    sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderGeneral row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderGeneral_nonneg hC2 Z p
  have hg_meas : Measurable g :=
    measurable_sharpSoftRemainder (α := α) (T := T) (f := f) (row := row)
      (flow := flow) (s := s) (N := N) hN (i := i) (j := j) (n := n)
      (R := R) hRmeas
  have hg_ind : ∀ (W : Config N) (z : Phase),
      g (Function.update W j z) = g W := by
    intro W z
    dsimp [g, R]
    exact sharpSoftRemainder_update_of_ne (α := α) (T := T) (f := f)
      (row := row) (flow := flow) (s := s) (N := N) (i := i) (j := j) (n := n)
      hij W z
      (R := fun Z p => sharpRemainderGeneral row N C2 Z p)
      (fun p hp => sharpRemainderGeneral_update_of_ne W z
        (mem_predictionIndexSet.mp hp).2)
  have hg_nn : ∀ Z : Config N, 0 ≤ g Z :=
    fun Z => sharpSoftRemainder_nonneg (row := row) hrow hN (R := R) hRnn Z
  have hg_int : Integrable g (productLaw f s N) :=
    sharpSoftRemainder_general_integrable (χ := χ) (row := row) hbase hframe hrow
      hN hn hs hC2
  exact hNok i j hij u hu g hg_meas hg_ind hg_nn hg_int

/-- The live S11 `m1_unweighted` field applied to the soft background term
built from the `s > 0` sharp remainder
`R_p = C2 signH (1 + |v_p|)`. -/
theorem S11Input.m1_unweighted_apply_sharpSoftRemainder_time
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hIn : S11Input α T f χ row flow n s C0)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ C2 : ℝ, 0 ≤ C2 →
        Integrable (fun Z : Config N =>
          goodInd α T f χ flow s N Z *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sharpSoftRemainder α (row := row) flow s (n := n) i j
                (fun p => sharpRemainderTime row N C2 Z p) Z)
          (productLaw f s N) ∧
        (∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sharpSoftRemainder α (row := row) flow s (n := n) i j
                  (fun p => sharpRemainderTime row N C2 Z p) Z
            ∂(productLaw f s N)) ≤
          C * (N : ℝ) ^ η * (u + signRstar row N) *
            signRstar row N ^ (row.d : ℝ) *
            ∫ Z : Config N,
              sharpSoftRemainder α (row := row) flow s (n := n) i j
                (fun p => sharpRemainderTime row N C2 Z p) Z
              ∂(productLaw f s N) := by
  intro η hη
  obtain ⟨C, hC0, hev⟩ := hIn.m1_unweighted η hη
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hev] with N hNok
  intro i j hij u hu C2 hC2
  have hN : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (i : ℕ)) i.isLt)
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderTime row N C2 Z p
  let g : Config N → ℝ := fun Z =>
    sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderTime row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderTime_nonneg hC2 Z p
  have hg_meas : Measurable g :=
    measurable_sharpSoftRemainder (α := α) (T := T) (f := f) (row := row)
      (flow := flow) (s := s) (N := N) hN (i := i) (j := j) (n := n)
      (R := R) hRmeas
  have hg_ind : ∀ (W : Config N) (z : Phase),
      g (Function.update W j z) = g W := by
    intro W z
    dsimp [g, R]
    exact sharpSoftRemainder_update_of_ne (α := α) (T := T) (f := f)
      (row := row) (flow := flow) (s := s) (N := N) (i := i) (j := j) (n := n)
      hij W z
      (R := fun Z p => sharpRemainderTime row N C2 Z p)
      (fun p hp => sharpRemainderTime_update_of_ne W z
        (mem_predictionIndexSet.mp hp).2)
  have hg_nn : ∀ Z : Config N, 0 ≤ g Z :=
    fun Z => sharpSoftRemainder_nonneg (row := row) hrow hN (R := R) hRnn Z
  have hg_int : Integrable g (productLaw f s N) :=
    sharpSoftRemainder_time_integrable (χ := χ) (row := row) hbase hframe hrow
      hN hn hs hC2
  exact hNok i j hij u hu g hg_meas hg_ind hg_nn hg_int


end RieszChaos.ProofsB.S5Additive
