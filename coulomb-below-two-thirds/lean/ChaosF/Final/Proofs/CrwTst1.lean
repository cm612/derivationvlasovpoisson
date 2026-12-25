module

public import ChaosF.Final.Proofs.CrwFix
public import ChaosF.Final.Proofs.CrwRet
public import ChaosF.Final.Proofs.TrjNear

/-! # Part F, `crw_tested` helpers (prefix `crw`): the pair functionals on a path.

`crwSumP ζ ε Z P u` is the sum over the ordered pairs `p` with `P p u` of the work summand
`q K_ε(x_ij) ω_ij`. The four predicates `crwPW` (all pairs at distance `≤ ε`), `crwPA` (both labels in a list `S`),
`crwPG` (both labels in a set `J`), `crwPK` (both labels outside `S`, not both in `J`, distance `< d`) are the
pieces of the decomposition of one inner step. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset

/-- The work summand of an ordered pair at time `u`. -/
noncomputable def crwTerm (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N) (p : Fin N × Fin N) (u : ℝ) : ℝ :=
  charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ *
    min 1 (‖(Z u p.1).1 - (Z u p.2).1‖ + ‖(Z u p.1).2 - (Z u p.2).2‖)

/-- The pairs at distance at most `ε`, with `p.1 < p.2`. -/
def crwPW (ε : ℝ) {N : ℕ} (Z : ℝ → Config N) (p : Fin N × Fin N) (u : ℝ) : Prop :=
  p.1 < p.2 ∧ ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ ε

/-- The pairs of `crwPW` with both labels in `S`. -/
def crwPA {N : ℕ} (S : Finset (Fin N)) (ε : ℝ) (Z : ℝ → Config N) (p : Fin N × Fin N) (u : ℝ) : Prop :=
  (p.1 ∈ S ∧ p.2 ∈ S) ∧ crwPW ε Z p u

/-- The pairs with both labels in `J`, `p.1 < p.2`. -/
def crwPG {N : ℕ} (J : Finset (Fin N)) (p : Fin N × Fin N) (_u : ℝ) : Prop :=
  p.1 ∈ J ∧ p.2 ∈ J ∧ p.1 < p.2

/-- The pairs with both labels outside `S`, not both in `J`, at distance `< d`, `p.1 < p.2`. -/
def crwPK {N : ℕ} (S J : Finset (Fin N)) (d : ℝ) (Z : ℝ → Config N) (p : Fin N × Fin N) (u : ℝ) : Prop :=
  p.1 ∈ Sᶜ ∧ p.2 ∈ Sᶜ ∧ (p.1 < p.2 ∧ ‖(Z u p.1).1 - (Z u p.2).1‖ < d ∧ ¬(p.1 ∈ J ∧ p.2 ∈ J))

open Classical in
/-- The sum of the work summands over the pairs satisfying `P`. -/
noncomputable def crwSumP (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N)
    (P : Fin N × Fin N → ℝ → Prop) (u : ℝ) : ℝ :=
  ∑ p : Fin N × Fin N, if P p u then crwTerm ζ ε Z p u else 0

theorem crw_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  change 0 ≤ (N : ℝ)⁻¹
  positivity

theorem crwTerm_nonneg (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N) (p : Fin N × Fin N) (u : ℝ) :
    0 ≤ crwTerm ζ ε Z p u :=
  mul_nonneg (mul_nonneg (crw_charge_nonneg N) (norm_nonneg _))
    (le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _)))

open Classical in
theorem crwSumP_nonneg (ζ : ℝ → ℝ) (ε : ℝ) {N : ℕ} (Z : ℝ → Config N)
    (P : Fin N × Fin N → ℝ → Prop) (u : ℝ) : 0 ≤ crwSumP ζ ε Z P u := by
  unfold crwSumP
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact crwTerm_nonneg ζ ε Z p u
  · exact le_refl 0

/-- A continuous path with distinct positions gives a continuous pair summand. -/
theorem crw_term_cont {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {Z : ℝ → Config N}
    (hZ : Continuous Z) (hd : ∀ t, DistinctPositions (Z t)) (p : Fin N × Fin N) :
    Continuous fun u => crwTerm ζ ε Z p u := by
  by_cases hij : p.1 = p.2
  · have h0 : (fun u => crwTerm ζ ε Z p u) = fun _ => (0 : ℝ) := by
      funext u
      simp [crwTerm, hij]
    rw [h0]
    exact continuous_const
  · have h1 := crw_pair_cont ζ hζ hε hZ hd p.1 p.2 hij
    have h2 : Continuous fun u => ‖(Z u p.1).1 - (Z u p.2).1‖ + ‖(Z u p.1).2 - (Z u p.2).2‖ :=
      ((crw_fst_cont hZ p.1).sub (crw_fst_cont hZ p.2)).norm.add
        ((crw_snd_cont hZ p.1).sub (crw_snd_cont hZ p.2)).norm
    exact (continuous_const.mul h1).mul (continuous_const.min h2)

/-- The pointwise bound of a pair summand. -/
theorem crw_term_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (Z : ℝ → Config N)
    (p : Fin N × Fin N) (u : ℝ) : crwTerm ζ ε Z p u ≤ charge N * (8 / ε ^ 2) := by
  unfold crwTerm
  have hq := crw_charge_nonneg N
  have hK : ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ ≤ 8 / ε ^ 2 :=
    le_trans (coreForce_le_softened_proof ζ hζ hε _)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by nlinarith [norm_nonneg ((Z u p.1).1 - (Z u p.2).1)]))
  have hm : min 1 (‖(Z u p.1).1 - (Z u p.2).1‖ + ‖(Z u p.1).2 - (Z u p.2).2‖) ≤ 1 := min_le_left _ _
  calc charge N * ‖coreForce ζ ε ((Z u p.1).1 - (Z u p.2).1)‖ *
        min 1 (‖(Z u p.1).1 - (Z u p.2).1‖ + ‖(Z u p.1).2 - (Z u p.2).2‖)
      ≤ charge N * (8 / ε ^ 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hK hq) hm
          (le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))) (mul_nonneg hq (by positivity))
    _ = charge N * (8 / ε ^ 2) := mul_one _

open Classical in
theorem crwSumP_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (Z : ℝ → Config N)
    (P : Fin N × Fin N → ℝ → Prop) (u : ℝ) :
    crwSumP ζ ε Z P u ≤ ∑ _p : Fin N × Fin N, charge N * (8 / ε ^ 2) := by
  unfold crwSumP
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact crw_term_le hζ hε Z p u
  · exact mul_nonneg (crw_charge_nonneg N) (by positivity)

open Classical in
/-- Measurability of the pair sum, from measurable predicates. -/
theorem crwSumP_meas {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {Z : ℝ → Config N}
    (hZ : Continuous Z) (hd : ∀ t, DistinctPositions (Z t)) (P : Fin N × Fin N → ℝ → Prop)
    (hP : ∀ p, MeasurableSet {u | P p u}) : Measurable (fun u => crwSumP ζ ε Z P u) := by
  unfold crwSumP
  refine Finset.measurable_sum _ (fun p _ => ?_)
  exact Measurable.ite (hP p) (crw_term_cont hζ hε hZ hd p).measurable measurable_const

/-- A pair sum is interval integrable on every interval. -/
theorem crwSumP_ii {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {Z : ℝ → Config N}
    (hZ : Continuous Z) (hd : ∀ t, DistinctPositions (Z t)) (P : Fin N × Fin N → ℝ → Prop)
    (hP : ∀ p, MeasurableSet {u | P p u}) (a b : ℝ) :
    IntervalIntegrable (fun u => crwSumP ζ ε Z P u) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (s := Set.uIoc a b) (M := ∑ _p : Fin N × Fin N, charge N * (8 / ε ^ 2))
    ?_ (crwSumP_meas hζ hε hZ hd P hP).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  · exact measure_uIoc_lt_top.ne
  · rw [Real.norm_eq_abs, abs_of_nonneg (crwSumP_nonneg ζ ε Z P u)]
    exact crwSumP_le hζ hε Z P u

/-- Sums over `S` and over the filtered `S` in the second slot, as a sum over ordered pairs. -/
theorem crw_sum_conv {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop) [∀ i j, Decidable (Q i j)]
    (f : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (Q i), f i j =
      ∑ p : Fin N × Fin N, if (p.1 ∈ S ∧ p.2 ∈ S ∧ Q p.1 p.2) then f p.1 p.2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hi, true_and]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [hj]
    · intro j _ hj
      simp [hj]
  · intro i _ hi
    simp [hi]

open Classical in
/-- Two labels at distance `≤ d` on the step lie in the same list or both outside it. -/
theorem crw_same_comp {N : ℕ} (I : ChaosF.Step N) (Z : ℝ → Config N) (Λ : ℝ) (m₁ : ℕ) (S : Finset (Fin N))
    (hL : I.IsList Z Λ m₁ S) (u : ℝ) (hu : u ∈ Icc I.a I.b) (i j : Fin N)
    (hij : ‖(Z u i).1 - (Z u j).1‖ ≤ I.d) : i ∈ S ↔ j ∈ S := by
  by_cases hne : i = j
  · subst hne
    exact Iff.rfl
  have hadj : (I.graph Z).Adj i j := by
    unfold ChaosF.Step.graph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨u, hu, hij⟩⟩
  have hr : (I.graph Z).Reachable i j := hadj.reachable
  constructor
  · intro hi
    exact hL.closed i hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
  · intro hj
    exact hL.closed j hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.symm⟩)

end ChaosF.Proofs
