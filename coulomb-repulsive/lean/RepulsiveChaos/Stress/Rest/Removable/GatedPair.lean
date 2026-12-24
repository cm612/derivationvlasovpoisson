module
public import RepulsiveChaos.Stress.Rest.Removable.PairBump
public import RepulsiveChaos.Stress.Rest.Growing.Remainder

/-!
# Part IV (gated level): removal cost and the interior term

RS24 `removal_cost_le` (each removal charged its own `nominalRemovalJump`, no factor `k`), RS25 `kdsum_integrableOn`.
Helpers: `correctionC_le_mu` (`|c(r)| ≤ 12 λ μ(r)`), `subSum_singleton`, `sum_Ioi_ite`, `removalWeight`.
-/

@[expose] public section
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open StressChord

/-- `|c(r)| ≤ 12 λ μ(r)` (from `correction_le_dimStress` and `dimStress_le_mu`). -/
theorem correctionC_le_mu {p : StressParams} (hp : p.Valid) {r : ℝ} (hr : 0 < r) :
    |correctionC p 1 r| ≤ 12 * (p.lam * stressMu r) := by
  have h1 := correction_le_dimStress hp hr
  have h2 := dimStress_le_mu hp hr
  linarith

theorem subSum_singleton {m : ℕ} (Tn : ℝ) (c : Fin m → Phase) (β : Fin m → Phase → ℝ) (α : Fin m) :
    subSum Tn c β {α} = bumpIn Tn (c α) (β α) := by
  funext q
  simp [subSum]

/-- Sum over pairs `i < j` of the indicator of `i,j ∈ S` equals the sum over `i ∈ S`, `j ∈ S`, `i < j`. -/
theorem sum_Ioi_ite {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (if i ∈ S ∧ j ∈ S then w i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j := by
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ S →
      ∑ j ∈ Finset.Ioi i, (if i ∈ S ∧ j ∈ S then w i j else 0) = 0 := by
    intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [hi, true_and]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp [Finset.mem_filter, Finset.mem_Ioi, and_comm]

/-- Weight of a removal: `λ μ(r) ψ(w) ∫ positiveBump` at the removal time, the summand of `nominalRemovalJump`. -/
noncomputable def removalWeight {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n)
    (M : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) (i j : Fin n) : ℝ :=
  p.lam * (stressMu (relR a (b.removal α) i j) * stressPsi (relV a (b.removal α) i j) *
    ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u)

theorem removalWeight_nonneg {n : ℕ} {p : StressParams} (hp : p.Valid) (Tn : ℝ) (a : StressPaths n)
    (M : ℝ → Finset (Fin n)) (b : RemovableBumps) (α : Fin b.m) (i j : Fin n) :
    0 ≤ removalWeight Tn p a M b α i j := by
  unfold removalWeight
  have hlam : 0 ≤ p.lam := (hp.2.2.2.2.2.2.2.1).le
  have hμ := stressMu_pos_le_one (relR a (b.removal α) i j)
  have hψ := (stressPsi_facts.2.1 (relV a (b.removal α) i j)).1
  have hI : 0 ≤ ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => positiveBump_nonneg' _)
  exact mul_nonneg hlam (mul_nonneg (mul_nonneg hμ.1.le hψ) hI)

/-- (RS25) The interior term is integrable: `c Kdsum = ∑_α indicator (Iio ρ_α) (c K_α')`. -/
theorem kdsum_integrableOn {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}
    (hP : Packed p Tn c β A Jc) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) (Icc 0 p.T) := by
  have hfun : (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) =
      fun t => ∑ α, (Iio (ρ α)).indicator
        (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j) t := by
    funext t
    unfold Kdsum aliveAt
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : t < ρ α
    · simp [Set.indicator_apply, h]
    · simp [Set.indicator_apply, h]
  rw [hfun]
  refine integrable_finsetSum _ (fun α _ => ?_)
  have hs : StressScore p A (bumpIn Tn (c α) (β α)) := by
    have h := hP.2.1 {α}
    rwa [subSum_singleton] at h
  exact (cKd_integrableOn' a ha hs hij).indicator measurableSet_Iio

/-- (RS24) Removal cost: each removal `α` is charged its own `nominalRemovalJump` (`|c(r)| ≤ 12 λ μ(r)`, `scalarK_bump_le`), NO factor `k`. -/
theorem removal_cost_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (Tn : ℝ)
    (b : RemovableBumps) (β : Fin b.m → Phase → ℝ) {A Jc : ℝ} (hρ : ∀ α, b.removal α ∈ Icc 0 p.T)
    (hP : Packed p Tn b.center β A Jc) (hJ : 0 ≤ Jc) {M : ℝ → Finset (Fin n)} (hM : GrowingList p M) :
    ∑ i, ∑ j ∈ Finset.Ioi i, |removalCost p a Tn b.center b.removal β M i j| ≤
      12 * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  have hterm : ∀ (α : Fin b.m) (i j : Fin n), i ≠ j →
      |(if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < b.removal α then
          correctionC p 1 (relR a (b.removal α) i j) *
            scalarK (bumpIn Tn (b.center α) (β α)) a (b.removal α) i j
        else 0)| ≤
        12 * Jc * (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) := by
    intro α i j hij
    have hW0 := removalWeight_nonneg ha.valid Tn a M b α i j
    by_cases hc : (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < b.removal α
    · have hpres := pairSet_present_at hM i j (hρ α) hc.1 hc.2
      have hr : 0 < relR a (b.removal α) i j := ha.distinct _ (hρ α) i j hij
      have hc1 := correctionC_le_mu ha.valid hr
      have hK := scalarK_bump_le a ha Tn b.center β hP α (hρ α) i j
      simp only [hc.1, hc.2, and_self, ↓reduceIte, hpres.1, hpres.2]
      rw [abs_mul]
      have hK' : |scalarK (bumpIn Tn (b.center α) (β α)) a (b.removal α) i j| ≤
          Jc * (stressPsi (relV a (b.removal α) i j) *
            ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u) := hK
      have hnn : 0 ≤ 12 * (p.lam * stressMu (relR a (b.removal α) i j)) := (abs_nonneg _).trans hc1
      calc |correctionC p 1 (relR a (b.removal α) i j)| *
            |scalarK (bumpIn Tn (b.center α) (β α)) a (b.removal α) i j|
          ≤ 12 * (p.lam * stressMu (relR a (b.removal α) i j)) *
            (Jc * (stressPsi (relV a (b.removal α) i j) *
              ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u)) :=
            mul_le_mul hc1 hK' (abs_nonneg _) hnn
        _ = 12 * Jc * removalWeight Tn p a M b α i j := by
            unfold removalWeight; ring
    · simp only [hc, ↓reduceIte, abs_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) hJ) hW0
      · simp
  calc ∑ i, ∑ j ∈ Finset.Ioi i, |removalCost p a Tn b.center b.removal β M i j|
      ≤ ∑ i, ∑ j ∈ Finset.Ioi i, ∑ α, 12 * Jc *
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
        unfold removalCost
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => hterm α i j hij)
    _ = ∑ i, ∑ α, ∑ j ∈ Finset.Ioi i, 12 * Jc *
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ α, ∑ i, ∑ j ∈ Finset.Ioi i, 12 * Jc *
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) :=
        Finset.sum_comm
    _ = ∑ α, 12 * Jc * ∑ i, ∑ j ∈ Finset.Ioi i,
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) := by
        simp only [← Finset.mul_sum]
    _ = 12 * Jc * ∑ α, ∑ i ∈ M (b.removal α),
          ∑ j ∈ (M (b.removal α)).filter (fun j => i < j), removalWeight Tn p a M b α i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        exact sum_Ioi_ite _ _
    _ = 12 * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        unfold nominalRemovalJump removalWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

end RepulsiveChaos.StressRest
end
