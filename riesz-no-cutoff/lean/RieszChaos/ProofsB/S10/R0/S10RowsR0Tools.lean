module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Pieces2

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Measurability of wrapper evaluations on configurations -/

lemma measurable_predictionJKernelPair_eval {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (row : ScalesRow) (N : ℕ)
    {lval : ℝ} (hN : 1 ≤ N) (hl : 0 < lval) (k p : Fin N) :
    Measurable (fun Z : Config N =>
      predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) := by
  have h := measurable_predictionJKernelPair flow s row N hN hl
  have hpair : Measurable (fun Z : Config N => (Z k, Z p)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply p)
  exact h.comp hpair

lemma measurable_predictionQSubKernelPair_eval {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ) (k p : Fin N) :
    Measurable (fun Z : Config N =>
      predictionQSubKernelPair α χ row N lval (Z k, Z p)) := by
  have h := measurable_predictionQSubKernelPair (α := α) hχ row N lval
  have hpair : Measurable (fun Z : Config N => (Z k, Z p)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply p)
  exact h.comp hpair

lemma measurable_rieszKernelPair_eval (α : ℝ) {N : ℕ} (k p : Fin N) :
    Measurable (fun Z : Config N => rieszKernelPair α (Z k, Z p)) := by
  have h := measurable_rieszKernelPair α
  have hpair : Measurable (fun Z : Config N => (Z k, Z p)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply p)
  exact h.comp hpair

/-! ## Finite-sum bound for `lintegral`s of nonnegative functions -/

lemma lintegral_ofReal_finset_sum_le_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {F : ι → Ω → ℝ}
    (hmeas : ∀ i ∈ s, Measurable (F i))
    (hnn : ∀ i ∈ s, ∀ x, 0 ≤ F i x)
    {M c : ℝ} (hc : 0 ≤ c) (hcard : (s.card : ℝ) ≤ M)
    (hbound : ∀ i ∈ s,
      ∫⁻ x, ENNReal.ofReal (F i x) ∂μ ≤ ENNReal.ofReal c) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, F i x) ∂μ ≤
      ENNReal.ofReal (M * c) := by
  have hsum_meas : Measurable (fun x : Ω => ∑ i ∈ s, F i x) :=
    Finset.measurable_sum s hmeas
  have hcongr : (fun x : Ω => ENNReal.ofReal (∑ i ∈ s, F i x)) =
      fun x : Ω => ∑ i ∈ s, ENNReal.ofReal (F i x) := by
    funext x
    exact ENNReal.ofReal_sum_of_nonneg (fun i hi => hnn i hi x)
  rw [hcongr, lintegral_finsetSum s (fun i hi => (hmeas i hi).ennreal_ofReal)]
  calc ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (F i x) ∂μ
      ≤ ∑ _i ∈ s, ENNReal.ofReal c := Finset.sum_le_sum hbound
    _ = (s.card : ENNReal) * ENNReal.ofReal c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((s.card : ℝ) * c) := by
        rw [← ENNReal.ofReal_natCast s.card, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (M * c) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hc)

lemma card_erase_le_nat {N : ℕ} (s : Finset (Fin N)) (a : Fin N) :
    ((s.erase a).card : ℝ) ≤ (N : ℝ) := by
  have h1 : (s.erase a).card ≤ N := by
    calc (s.erase a).card ≤ s.card := Finset.card_erase_le
      _ ≤ Fintype.card (Fin N) := Finset.card_le_univ s
      _ = N := by simp
  exact_mod_cast h1

lemma card_le_nat {N : ℕ} (s : Finset (Fin N)) : (s.card : ℝ) ≤ (N : ℝ) := by
  have h1 : s.card ≤ N := by
    simpa using Finset.card_le_univ s
  exact_mod_cast h1

end RieszChaos.ProofsB.S10
