module

public import RieszChaos.ProofsB.SoftReverse.Sde7P
public import RieszChaos.ProofsB.SoftReverse.Sde6Sym
public import RieszChaos.ProofsB.SoftReverse.Sde6Pair

/-! # M6b: measurability and boundedness of the physical error pieces (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

/-- A finite sum of uniformly bounded terms. -/
lemma sde7_sum_le {ι : Type*} [Fintype ι] (s : Finset ι) (g : ι → ℝ) {M : ℝ}
    (hg : ∀ i, |g i| ≤ M) : |∑ i ∈ s, g i| ≤ (s.card : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |g i| ≤ ∑ i ∈ s, M := Finset.sum_le_sum fun i _ => hg i
    _ = (s.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The erased sums have at most `N` terms. -/
lemma sde7_card_erase {N : ℕ} (i : Fin N) : ((Finset.univ.erase i).card : ℝ) ≤ N := by
  have h : (Finset.univ.erase i).card ≤ N := by
    simpa using (Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i))
  exact_mod_cast h

/-- The pair-average `∑_i ∑_{j ≠ i} f i j` is bounded by `N² M`. -/
lemma sde7_double_erase_le {N : ℕ} (f : Fin N → Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i j, |f i j| ≤ M) :
    |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j| ≤ (N : ℝ) * ((N : ℝ) * M) := by
  have hin : ∀ i : Fin N, |∑ j ∈ Finset.univ.erase i, f i j| ≤ (N : ℝ) * M := fun i =>
    (sde7_sum_le _ _ (fun j => hf i j)).trans
      (mul_le_mul_of_nonneg_right (sde7_card_erase i) hM)
  refine (sde7_sum_le _ _ (M := (N : ℝ) * M) hin).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  rfl

/-- The position-level force field `E` is Lipschitz, hence continuous. -/
lemma sde7_E_cont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) :
    Continuous (fun x : Phase => regularisedRieszField 2 χ d g s (position x)) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hf : ∀ x y : Phase, dist (regularisedRieszField 2 χ d g s (position x))
      (regularisedRieszField 2 χ d g s (position y))
      ≤ (C.toNNReal : ℝ) * dist x y := fun x y => by
    rw [Real.coe_toNNReal _ hC0, dist_eq_norm]
    have h1 := hD.field_lip s hs (position x) (position y)
    have h2 : ‖position x - position y‖ ≤ dist x y := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact le_max_left _ _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  exact (LipschitzWith.of_dist_le_mul hf).continuous

/-- Measurability of a joint integral `(y,w) ↦ ∫ ⟪γ x y, L x w⟫ dν(x)`. -/
lemma sde7_q_meas {ν : Measure Phase} [SFinite ν] {γ L : Phase → Phase → Pos}
    (hγm : Measurable (Function.uncurry γ)) (hLm : Measurable (Function.uncurry L)) :
    Measurable (fun p : Phase × Phase => ∫ x, ⟪γ x p.1, L x p.2⟫_ℝ ∂ν) := by
  have hG : Measurable (fun q : (Phase × Phase) × Phase => ⟪γ q.2 q.1.1, L q.2 q.1.2⟫_ℝ) :=
    (hγm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).inner
      (hLm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact sde7_pm hG

/-- Measurability of the transported pair kernel `sdeTQ` in its two positions. -/
lemma sde7_TQ_meas {μ : Measure Phase} [SFinite μ] {W Q : Phase → Phase → ℝ}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2))
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2)) :
    Measurable (fun p : Phase × Phase => ∫ w, (W w p.1 * Q w p.2 + Q p.1 w * W w p.2) ∂μ) := by
  have hG : Measurable (fun q : (Phase × Phase) × Phase =>
      W q.2 q.1.1 * Q q.2 q.1.2 + Q q.1.1 q.2 * W q.2 q.1.2) :=
    ((hWm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
      (hQm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).add
      ((hQm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hWm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  exact sde7_pm hG

/-- Bound on the pair kernel `|sdeTQ| ≤ 2 MW MQ` (as the integral of a bounded integrand). -/
lemma sde7_TQ_bdd {μ : Measure Phase} [IsProbabilityMeasure μ] {W Q : Phase → Phase → ℝ}
    {MW MQ : ℝ} (hWb : ∀ a b, |W a b| ≤ MW) (hQb : ∀ a b, |Q a b| ≤ MQ) (z z' : Phase) :
    |∫ w, (W w z * Q w z' + Q z w * W w z') ∂μ| ≤ 2 * (MW * MQ) := by
  refine sde7_abs_int_le (fun w => ?_)
  have h3 : |W w z * Q w z'| ≤ MW * MQ := by
    rw [abs_mul]
    exact mul_le_mul (hWb w z) (hQb w z') (abs_nonneg _) ((abs_nonneg _).trans (hWb w z))
  have h4 : |Q z w * W w z'| ≤ MQ * MW := by
    rw [abs_mul]
    exact mul_le_mul (hQb z w) (hWb w z') (abs_nonneg _) ((abs_nonneg _).trans (hQb z w))
  calc |W w z * Q w z' + Q z w * W w z'| ≤ |W w z * Q w z'| + |Q z w * W w z'| := abs_add_le _ _
    _ ≤ MW * MQ + MQ * MW := add_le_add h3 h4
    _ = 2 * (MW * MQ) := by ring

end RieszChaos.ProofsB
