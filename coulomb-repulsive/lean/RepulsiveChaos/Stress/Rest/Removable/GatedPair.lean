module
public import RepulsiveChaos.Stress.Rest.Removable.PairBump
public import RepulsiveChaos.Stress.Rest.Growing.Remainder
public import RepulsiveChaos.Stress.Rest.Removable.Pieces

/-!
# Part IV (gated level): removal cost and the interior term

RS24 `removal_cost_le` (each removal charged its own `nominalRemovalJump`, no factor `k`), RS25 `kdsum_integrableOn`.
Helpers: `correctionC_le_mu` (`|c(r)| ≤ 12 λ μ(r)`), `subSum_singleton`, `sum_Ioi_ite`, `removalWeight`.
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open StressChord

/-- `|c(r)| ≤ corrM λ μ(r)` (from `correction_le_dimStress` and `dimStress_le_mu`). -/
theorem correctionC_le_mu {p : StressParams} (hp : p.Valid) {r : ℝ} (hr : 0 < r) :
    |correctionC p 1 r| ≤ corrM * (p.lam * stressMu r) := by
  have h1 := correction_le_dimStress hp hr
  have h2 := mul_le_mul_of_nonneg_left (dimStress_le_mu hp hr) corrK_pos.le
  unfold corrM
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
      corrM * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
  have hterm : ∀ (α : Fin b.m) (i j : Fin n), i ≠ j →
      |(if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < b.removal α then
          correctionC p 1 (relR a (b.removal α) i j) *
            scalarK (bumpIn Tn (b.center α) (β α)) a (b.removal α) i j
        else 0)| ≤
        corrM * Jc * (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) := by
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
      have hnn : 0 ≤ corrM * (p.lam * stressMu (relR a (b.removal α) i j)) := (abs_nonneg _).trans hc1
      calc |correctionC p 1 (relR a (b.removal α) i j)| *
            |scalarK (bumpIn Tn (b.center α) (β α)) a (b.removal α) i j|
          ≤ corrM * (p.lam * stressMu (relR a (b.removal α) i j)) *
            (Jc * (stressPsi (relV a (b.removal α) i j) *
              ∫ u in Icc (0 : ℝ) 1, nominalBumpAtChord Tn a b α (b.removal α) i j u)) :=
            mul_le_mul hc1 hK' (abs_nonneg _) hnn
        _ = corrM * Jc * removalWeight Tn p a M b α i j := by
            unfold removalWeight; ring
    · simp only [hc, ↓reduceIte, abs_zero]
      split_ifs
      · exact mul_nonneg (mul_nonneg corrM_pos.le hJ) hW0
      · simp
  calc ∑ i, ∑ j ∈ Finset.Ioi i, |removalCost p a Tn b.center b.removal β M i j|
      ≤ ∑ i, ∑ j ∈ Finset.Ioi i, ∑ α, corrM * Jc *
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
        unfold removalCost
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => hterm α i j hij)
    _ = ∑ i, ∑ α, ∑ j ∈ Finset.Ioi i, corrM * Jc *
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ α, ∑ i, ∑ j ∈ Finset.Ioi i, corrM * Jc *
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) :=
        Finset.sum_comm
    _ = ∑ α, corrM * Jc * ∑ i, ∑ j ∈ Finset.Ioi i,
          (if i ∈ M (b.removal α) ∧ j ∈ M (b.removal α) then removalWeight Tn p a M b α i j else 0) := by
        simp only [← Finset.mul_sum]
    _ = corrM * Jc * ∑ α, ∑ i ∈ M (b.removal α),
          ∑ j ∈ (M (b.removal α)).filter (fun j => i < j), removalWeight Tn p a M b α i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        exact sum_Ioi_ite _ _
    _ = corrM * Jc * ∑ α, nominalRemovalJump Tn p a M b α := by
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        unfold nominalRemovalJump removalWeight
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]


/-- Indicator of a set times a product with a sum over the alive bumps: the sum of the indicators per bump. -/
theorem indicator_alive_sum {m : ℕ} (S : Set ℝ) (ρ : Fin m → ℝ) (G : ℝ → ℝ) (X : Fin m → ℝ → ℝ) (t : ℝ) :
    S.indicator (fun t => G t * ∑ α ∈ aliveAt ρ t, X α t) t =
      ∑ α, (S ∩ Iio (ρ α)).indicator (fun t => G t * X α t) t := by
  by_cases ht : t ∈ S
  · simp only [Set.indicator_of_mem ht]
    unfold aliveAt
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : t < ρ α
    · simp [Set.indicator_apply, ht, h]
    · simp [Set.indicator_apply, ht, h]
  · simp [Set.indicator_apply, ht]

/-- (RS21) The pair transfer for the gated sum: the sum over the bumps of `pair_bump_transfer`; the entry terms and the
removal terms are `entryCost` and `removalCost`. -/
theorem pair_transfer_gated {n m : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ}
    (hρ : ∀ α, ρ α ∈ Icc 0 p.T) (hP : Packed p Tn c β A Jc) {M : ℝ → Finset (Fin n)}
    (hM : GrowingList p M) {i j : Fin n} (hij : i ≠ j) :
    ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) t =
      entryCost p a Tn c ρ β M i j - removalCost p a Tn c ρ β M i j +
      (∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) t) +
      (corrC0 p) * p.lam * (∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (gatedSum Tn c ρ β) a t i j) t) := by
  have hsc : ∀ α, StressScore p A (bumpIn Tn (c α) (β α)) := fun α => by
    have h := hP.2.1 {α}
    rwa [subSum_singleton] at h
  have hmeas : ∀ α, MeasurableSet (growingPairSet M p.T i j ∩ Iio (ρ α)) := fun α =>
    (growingPairSet_measurable hM i j).inter measurableSet_Iio
  have hgated : ∀ t, scalarK (gatedSum Tn c ρ β) a t i j =
      ∑ α ∈ aliveAt ρ t, scalarK (bumpIn Tn (c α) (β α)) a t i j := by
    intro t
    have hK : scalarK (gatedSum Tn c ρ β) a t i j = scalarK (subSum Tn c β (aliveAt ρ t)) a t i j := by
      unfold scalarK hessNN
      simp only [(gated_slice Tn c ρ β t).2]
    rw [hK, scalarK_subSum Tn c β hP.1]
  have hL : ∀ t, (growingPairSet M p.T i j).indicator (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) t =
      ∑ α, (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
        (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (bumpIn Tn (c α) (β α)) a t i j) t := by
    intro t
    have h := indicator_alive_sum (growingPairSet M p.T i j) ρ
      (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j))
      (fun α t => scalarK (bumpIn Tn (c α) (β α)) a t i j) t
    simp only [pieceK, hgated]
    exact h
  have hKd : ∀ t, (growingPairSet M p.T i j).indicator
      (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) t =
      ∑ α, (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
        (fun t => correctionC p 1 (relR a t i j) *
          scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j) t := by
    intro t
    have h := indicator_alive_sum (growingPairSet M p.T i j) ρ
      (fun t => correctionC p 1 (relR a t i j))
      (fun α t => scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j) t
    simp only [Kdsum]
    exact h
  have hY : ∀ t, (growingPairSet M p.T i j).indicator
      (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK (gatedSum Tn c ρ β) a t i j) t =
      ∑ α, (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (bumpIn Tn (c α) (β α)) a t i j) t := by
    intro t
    have h := indicator_alive_sum (growingPairSet M p.T i j) ρ
      (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j))
      (fun α t => scalarK (bumpIn Tn (c α) (β α)) a t i j) t
    simp only [hgated]
    exact h
  have hIntK : ∀ α, IntegrableOn (fun t => (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
      (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK (bumpIn Tn (c α) (β α)) a t i j) t) (Icc 0 p.T) := fun α =>
    ((XK_continuousOn a ha (hsc α) hij).integrableOn_compact isCompact_Icc).indicator (hmeas α)
  have hIntKd : ∀ α, IntegrableOn (fun t => (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
      (fun t => correctionC p 1 (relR a t i j) *
        scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j) t) (Icc 0 p.T) := fun α =>
    (cKd_integrableOn' a ha (hsc α) hij).indicator (hmeas α)
  have hIntY : ∀ α, IntegrableOn (fun t => (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
      (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK (bumpIn Tn (c α) (β α)) a t i j) t) (Icc 0 p.T) := fun α =>
    ((Y3_continuousOn a ha (hsc α) hij).integrableOn_compact isCompact_Icc).indicator (hmeas α)
  have hA : ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
      (fun t => pieceK p a (gatedSum Tn c ρ β) t i j) t =
      ∑ α, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
        (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (bumpIn Tn (c α) (β α)) a t i j) t := by
    simp only [hL]
    exact integral_finsetSum _ (fun α _ => hIntK α)
  have hI : ∑ α, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
      (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p (bumpIn Tn (c α) (β α)) a t i j) t =
      ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) t := by
    rw [← integral_finsetSum _ (fun α _ => hIntKd α)]
    congr 1
    funext t
    exact (hKd t).symm
  have hJ : ∑ α, ∫ t in Icc 0 p.T, (growingPairSet M p.T i j ∩ Iio (ρ α)).indicator
      (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
        scalarK (bumpIn Tn (c α) (β α)) a t i j) t =
      ∫ t in Icc 0 p.T, (growingPairSet M p.T i j).indicator
        (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
          scalarK (gatedSum Tn c ρ β) a t i j) t := by
    rw [← integral_finsetSum _ (fun α _ => hIntY α)]
    congr 1
    funext t
    exact (hY t).symm
  have hsplit : ∀ α : Fin m, (if (growingPairSet M p.T i j).Nonempty ∧
      sInf (growingPairSet M p.T i j) < ρ α then
        correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
            scalarK (bumpIn Tn (c α) (β α)) a (sInf (growingPairSet M p.T i j)) i j -
          correctionC p 1 (relR a (ρ α) i j) * scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j
        else 0) =
      (if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ α then
        correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
          scalarK (bumpIn Tn (c α) (β α)) a (sInf (growingPairSet M p.T i j)) i j else 0) -
      (if (growingPairSet M p.T i j).Nonempty ∧ sInf (growingPairSet M p.T i j) < ρ α then
        correctionC p 1 (relR a (ρ α) i j) * scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j else 0) := by
    intro α
    split_ifs <;> ring
  have hE : ∑ α : Fin m, (if (growingPairSet M p.T i j).Nonempty ∧
      sInf (growingPairSet M p.T i j) < ρ α then
        correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
          scalarK (bumpIn Tn (c α) (β α)) a (sInf (growingPairSet M p.T i j)) i j else 0) =
      entryCost p a Tn c ρ β M i j := by
    unfold entryCost
    by_cases hne : (growingPairSet M p.T i j).Nonempty
    · simp only [hne, ↓reduceIte, scalarK_subSum Tn c β hP.1]
      rw [Finset.mul_sum]
      unfold aliveAt
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : sInf (growingPairSet M p.T i j) < ρ α
      · simp [hne, h]
      · simp [hne, h]
    · simp [hne]
  have hR : ∑ α : Fin m, (if (growingPairSet M p.T i j).Nonempty ∧
      sInf (growingPairSet M p.T i j) < ρ α then
        correctionC p 1 (relR a (ρ α) i j) * scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j else 0) =
      removalCost p a Tn c ρ β M i j := rfl
  have hite : ∑ α : Fin m, (if (growingPairSet M p.T i j).Nonempty ∧
      sInf (growingPairSet M p.T i j) < ρ α then
        correctionC p 1 (relR a (sInf (growingPairSet M p.T i j)) i j) *
            scalarK (bumpIn Tn (c α) (β α)) a (sInf (growingPairSet M p.T i j)) i j -
          correctionC p 1 (relR a (ρ α) i j) * scalarK (bumpIn Tn (c α) (β α)) a (ρ α) i j
        else 0) = entryCost p a Tn c ρ β M i j - removalCost p a Tn c ρ β M i j := by
    simp only [hsplit]
    rw [Finset.sum_sub_distrib, hE, hR]
  rw [hA, Finset.sum_congr rfl fun α _ => pair_bump_transfer a ha (hsc α) hM hij (hρ α)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hite, hI, hJ]


/-- (RS26) G8 for the SUM of the alive bumps: the budgets are used once, with the score constant `A` of the whole sum
(`Kdsum t = scalarKDeriv (subSum (aliveAt ρ t))` pointwise, `radial_pair_pointwise` at each `t`, then
`radial_remainder_of_pointwise`). -/
theorem gated_remainder (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (Tn : ℝ) (c : Fin m → Phase) (ρ : Fin m → ℝ) (β : Fin m → Phase → ℝ) {A Jc : ℝ},
      Packed p Tn c β A Jc →
      (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
        |correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j|) ≤
      C * A * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) := by
  obtain ⟨-, -, -, -, -, Cψ, hCψ0, hCψ⟩ := StressChord.stressPsi_facts
  obtain ⟨Cc, hCc, hchord⟩ := stress_chord_bound
  have hCψ1 : 0 ≤ Cψ + 1 := by linarith
  refine ⟨2 * corrM + corrM * (Cψ + 1) * Cc, ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg corrM_pos.le hCψ1) hCc.le
    have h0 := corrM_pos
    linarith
  intro n m p a _hσ _hB' ha Tn c ρ β A Jc hP
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (velHess_norm_le hT (hP.2.1 ∅) ⟨le_rfl, hT⟩ 0)
  have hS1bd : ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (relR a t i j) * (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖) ≤
        Cc * (budgetB p a p.T + p.k * budgetE a p.T) := by
    have hcv : FrameTests.Valid (⟨∅, fun _ _ => (0:ℝ)⟩ : FrameTests 0) := fun b hb => by simp at hb
    have h := (hchord (d := 0) p a ha ⟨fun x => x.elim0, by intro x; exact x.elim0⟩ 1 p.T
      (pressure_speed_one p ha.valid) hTmem _ hcv).1
    simp only [one_mul, div_one, scaledR, scaledAccel, one_pow, inv_one, one_smul] at h
    exact h
  have hKd : ∀ (t : ℝ) (i j : Fin n), Kdsum p Tn c ρ β a t i j =
      scalarKDeriv p (subSum Tn c β (aliveAt ρ t)) a t i j := by
    intro t i j
    unfold Kdsum
    exact (scalarKDeriv_subSum p Tn c β hP.1 (aliveAt ρ t) a t i j).symm
  refine radial_remainder_of_pointwise p a ha hCψ1 hCc.le hA hS1bd
    (fun t i j => correctionC p 1 (relR a t i j) * Kdsum p Tn c ρ β a t i j) ?_
  intro t ht
  simp only [hKd]
  calc (∑ i, ∑ j ∈ Finset.Ioi i,
        |correctionC p 1 (relR a t i j) * scalarKDeriv p (subSum Tn c β (aliveAt ρ t)) a t i j|)
      ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (corrM * (Cψ + 1) * A * p.lam * (stressMu (relR a t i j) *
              (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) + corrM * A * p.lam / (1 + p.T) +
              (2 * corrM) * A * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => by
          rw [← Real.norm_eq_abs]
          exact radial_pair_pointwise ha.valid a ha (hP.2.1 (aliveAt ρ t)) hCψ ht (Finset.mem_Ioi.1 hj).ne
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

end RepulsiveChaos.StressRest
end
