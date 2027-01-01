module

public import VPFPChaos.Tracking.M7.SumTail
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Block L (m7): the unique-close-neighbour force-tail estimate

For a tag at position `x`, split the remaining `n + 1` particles into coordinate `0`
and the `n` coordinates `Fin n`.  On the event that coordinate `0` is in the closed
ball of radius `r` minus `{x}` and all other coordinates are outside, the tagged force
error equals `N⁻¹ K(x - X_0) + N⁻¹ ∑ g(X_k) - (2/N) E` with `N = n + 2`.
Chebyshev (`trkM7_sum_tail`) controls `∑ g(X_k)`, and the unique close neighbour gives
the lower bound `N⁻¹ r⁻²`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-! ## Coordinate permutation invariance of `Measure.pi` -/

/-- A permutation of coordinates preserves a product probability measure. -/
lemma trkM7_pi_perm_map {m : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    (σ : Equiv.Perm (Fin m)) :
    (Measure.pi fun _ : Fin m => μ).map (fun ω k => ω (σ k)) = Measure.pi fun _ : Fin m => μ := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => Pos) σ.symm)
      (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : Fin m => μ) := by
    have h := measurePreserving_piCongrLeft (α := fun _ : Fin m => Pos)
      (μ := fun _ : Fin m => μ) (f := σ.symm)
    simpa using h
  have hfun : (fun ω : Fin m → Pos => fun k => ω (σ k))
      = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m => Pos) σ.symm) := by
    funext ω k
    have h := MeasurableEquiv.piCongrLeft_apply_apply (e := σ.symm)
      (β := fun _ : Fin m => Pos) (x := ω) (i := σ k)
    simpa using h.symm
  rw [hfun]
  exact hmp.map_eq

/-! ## Splitting off the coordinate `0` of `Fin (n + 1) → Pos` -/

/-- The measure-preserving splitting of `Fin (n+1) → Pos` at coordinate `0`. -/
lemma trkM7_split0_measurePreserving {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ] :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Pos) 0)
      (Measure.pi fun _ : Fin (n + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ)
    (0 : Fin (n + 1))
  simpa using h

/-- The action of `piFinSuccAbove` at `0`. -/
lemma trkM7_split0_apply {n : ℕ} (ω : Fin (n + 1) → Pos) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Pos) 0 ω
      = (ω 0, fun k : Fin n => ω k.succ) := by
  apply Prod.ext
  · simp
  · funext k
    simp [Fin.tail]

/-! ## A Bernoulli lower bound -/

/-- `(1 - p)^n ≥ 1 - n p` for `0 ≤ p ≤ 1`. -/
lemma trkM7_one_sub_pow_ge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : 0 ≤ 1 - p := by linarith
      have h2 : 1 - p ≤ 1 := by linarith
      have hpow : (1 - p) ^ (n + 1) = (1 - p) ^ n * (1 - p) := pow_succ _ _
      have hstep : (1 - p) ^ n * (1 - p) ≥ (1 - (n : ℝ) * p) * (1 - p) :=
        mul_le_mul_of_nonneg_right ih h1
      have h3 : (1 - (n : ℝ) * p) * (1 - p) = 1 - ((n + 1 : ℕ) : ℝ) * p + (n : ℝ) * p ^ 2 := by
        push_cast
        ring
      have h4 : 0 ≤ (n : ℝ) * p ^ 2 := by positivity
      rw [hpow]
      nlinarith

/-! ## The unique-close-neighbour good event -/

/-- The `j`-th unique-close-neighbour good event: coordinate `j` is in `B`, all other
coordinates are outside `B`, and the truncated sum is smaller than `S`. -/
def trkM7_tagEvent {n : ℕ} (B : Set Pos) (x E : Pos) (S : ℝ) (j : Fin (n + 1)) :
    Set (Fin (n + 1) → Pos) :=
  {ω | ω j ∈ B ∧ (∀ k, k ≠ j → ω k ∉ B) ∧
    ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < S}

/-- The event on the remaining `n` coordinates. -/
def trkM7_restEvent {n : ℕ} (B : Set Pos) (x E : Pos) (S : ℝ) : Set (Fin n → Pos) :=
  {f | (∀ k, f k ∉ B) ∧ ‖∑ k : Fin n, trkM7_g B x E (f k)‖ < S}

/-- The truncated force-sum is measurable. -/
lemma trkM7_g_sum_measurable {n : ℕ} {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) :
    Measurable (fun ω : Fin n → Pos => ∑ k : Fin n, trkM7_g B x E (ω k)) := by
  have hg : Measurable (trkM7_g B x E) := trkM7_g_measurable hB x E
  exact Finset.measurable_sum _ fun k _ =>
    hg.comp (measurable_pi_apply (X := fun _ : Fin n => Pos) k)

/-- A tagged close-neighbour event is measurable. -/
lemma trkM7_tagEvent_measurable {n : ℕ} {B : Set Pos} (hB : MeasurableSet B)
    (x E : Pos) (S : ℝ) (j : Fin (n + 1)) :
    MeasurableSet (trkM7_tagEvent (n := n) B x E S j) := by
  have hBc : MeasurableSet Bᶜ := hB.compl
  have h1 : MeasurableSet {ω : Fin (n + 1) → Pos | ω j ∈ B} :=
    (measurable_pi_apply (X := fun _ : Fin (n + 1) => Pos) j) hB
  have h2 : MeasurableSet (⋂ k ∈ Finset.univ.erase j,
      {ω : Fin (n + 1) → Pos | ω k ∈ Bᶜ}) := by
    refine MeasurableSet.biInter (Finset.univ.erase j).countable_toSet fun k _ => ?_
    exact (measurable_pi_apply (X := fun _ : Fin (n + 1) => Pos) k) hBc
  have hsum : Measurable (fun ω : Fin (n + 1) → Pos =>
      ∑ k : Fin (n + 1), trkM7_g B x E (ω k)) :=
    trkM7_g_sum_measurable hB x E
  have h3 : MeasurableSet {ω : Fin (n + 1) → Pos |
      ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < S} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.preimage hsum
  have hset : trkM7_tagEvent (n := n) B x E S j
      = {ω : Fin (n + 1) → Pos | ω j ∈ B} ∩
        (⋂ k ∈ Finset.univ.erase j, {ω : Fin (n + 1) → Pos | ω k ∈ Bᶜ}) ∩
        {ω : Fin (n + 1) → Pos | ‖∑ k : Fin (n + 1), trkM7_g B x E (ω k)‖ < S} := by
    ext ω
    constructor
    · rintro ⟨h0, hall, hsum⟩
      refine ⟨⟨h0, ?_⟩, hsum⟩
      exact Set.mem_iInter₂.mpr fun k hk =>
        hall k (Finset.ne_of_mem_erase hk)
    · rintro ⟨⟨h0, hrest⟩, hsum⟩
      refine ⟨h0, ?_, hsum⟩
      intro k hk
      exact Set.mem_iInter₂.mp hrest k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  rw [hset]
  exact (h1.inter h2).inter h3

/-- The event with no close neighbour is measurable. -/
lemma trkM7_restEvent_measurable {n : ℕ} {B : Set Pos} (hB : MeasurableSet B)
    (x E : Pos) (S : ℝ) :
    MeasurableSet (trkM7_restEvent (n := n) B x E S) := by
  have hBc : MeasurableSet Bᶜ := hB.compl
  have h1 : MeasurableSet (⋂ k : Fin n, {f : Fin n → Pos | f k ∈ Bᶜ}) := by
    refine MeasurableSet.iInter fun k => ?_
    exact (measurable_pi_apply (X := fun _ : Fin n => Pos) k) hBc
  have hsum : Measurable (fun f : Fin n → Pos =>
      ∑ k : Fin n, trkM7_g B x E (f k)) := trkM7_g_sum_measurable hB x E
  have h2 : MeasurableSet {f : Fin n → Pos |
      ‖∑ k : Fin n, trkM7_g B x E (f k)‖ < S} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.preimage hsum
  have hset : trkM7_restEvent (n := n) B x E S =
      (⋂ k : Fin n, {f : Fin n → Pos | f k ∈ Bᶜ}) ∩
        {f : Fin n → Pos | ‖∑ k : Fin n, trkM7_g B x E (f k)‖ < S} := by
    ext f
    constructor
    · rintro ⟨hall, hsum⟩
      exact ⟨Set.mem_iInter.mpr fun k => hall k, hsum⟩
    · rintro ⟨hrest, hsum⟩
      exact ⟨fun k => Set.mem_iInter.mp hrest k, hsum⟩
  rw [hset]
  exact h1.inter h2

/-- The `0`-th unique-close-neighbour event is the preimage under the splitting at `0`. -/
lemma trkM7_tagEvent_zero_eq_preimage {n : ℕ} {B : Set Pos} {x E : Pos} {S : ℝ}
    (hB : MeasurableSet B) :
    trkM7_tagEvent (n := n) B x E S 0
      = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Pos) 0) ⁻¹'
          (B ×ˢ trkM7_restEvent (n := n) B x E S) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_prod, trkM7_tagEvent, trkM7_restEvent, trkM7_split0_apply]
  constructor
  · rintro ⟨h0, hall, hsum⟩
    refine ⟨h0, ?_, ?_⟩
    · intro k
      exact hall k.succ (Fin.succ_ne_zero k)
    · have hg0 : trkM7_g B x E (ω 0) = 0 := trkM7_g_of_mem h0
      have hsplit : (∑ k : Fin (n + 1), trkM7_g B x E (ω k))
          = trkM7_g B x E (ω 0) + ∑ k : Fin n, trkM7_g B x E (ω k.succ) :=
        Fin.sum_univ_succ (fun k : Fin (n + 1) => trkM7_g B x E (ω k))
      rw [hsplit, hg0, zero_add] at hsum
      exact hsum
  · rintro ⟨h0, hall, hsum⟩
    refine ⟨h0, ?_, ?_⟩
    · intro k hk
      obtain ⟨m, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
      exact hall m
    · have hg0 : trkM7_g B x E (ω 0) = 0 := trkM7_g_of_mem h0
      have hsplit : (∑ k : Fin (n + 1), trkM7_g B x E (ω k))
          = trkM7_g B x E (ω 0) + ∑ k : Fin n, trkM7_g B x E (ω k.succ) :=
        Fin.sum_univ_succ (fun k : Fin (n + 1) => trkM7_g B x E (ω k))
      rw [hsplit, hg0, zero_add]
      exact hsum

/-- The `0`-th unique-close-neighbour event measure factors through the splitting at `0`. -/
lemma trkM7_tagEvent_zero_measure {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) (S : ℝ) :
    (Measure.pi fun _ : Fin (n + 1) => μ) (trkM7_tagEvent (n := n) B x E S 0)
      = μ B * (Measure.pi fun _ : Fin n => μ) (trkM7_restEvent (n := n) B x E S) := by
  rw [trkM7_tagEvent_zero_eq_preimage (n := n) (B := B) (x := x) (E := E) (S := S) hB]
  rw [← Measure.map_apply (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => Pos) 0).measurable
    (hB.prod (trkM7_restEvent_measurable hB x E S))]
  rw [(trkM7_split0_measurePreserving (n := n) (μ := μ)).map_eq]
  exact Measure.prod_prod B (trkM7_restEvent (n := n) B x E S)

/-- All unique-close-neighbour events have the same measure, by permutation symmetry. -/
lemma trkM7_tagEvent_measure_eq {n : ℕ} {μ : Measure Pos} [IsProbabilityMeasure μ]
    {B : Set Pos} (hB : MeasurableSet B) (x E : Pos) (S : ℝ) (j : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) => μ) (trkM7_tagEvent (n := n) B x E S j)
      = (Measure.pi fun _ : Fin (n + 1) => μ) (trkM7_tagEvent (n := n) B x E S 0) := by
  classical
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
  have hσ0 : σ 0 = j := Equiv.swap_apply_left 0 j
  have hσj : σ j = 0 := Equiv.swap_apply_right 0 j
  have hmeas : Measurable (fun ω : Fin (n + 1) → Pos => fun k => ω (σ k)) := by
    refine measurable_pi_iff.mpr fun k => ?_
    exact measurable_pi_apply (X := fun _ : Fin (n + 1) => Pos) (σ k)
  have hpre : (fun ω : Fin (n + 1) → Pos => fun k => ω (σ k)) ⁻¹'
      trkM7_tagEvent (n := n) B x E S 0 = trkM7_tagEvent (n := n) B x E S j := by
    ext ω
    simp only [Set.mem_preimage, trkM7_tagEvent, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, hall, hsum⟩
      refine ⟨by simpa [hσ0] using h0, ?_, ?_⟩
      · intro k hk
        have hk0 : σ k ≠ 0 := by
          intro h
          apply hk
          have h2 : σ (σ k) = σ 0 := by rw [h]
          rw [Equiv.swap_apply_self, hσ0] at h2
          exact h2
        have h1 := hall (σ k) hk0
        rwa [Equiv.swap_apply_self] at h1
      · have hsum_perm : ∑ k : Fin (n + 1), trkM7_g B x E (ω (σ k))
            = ∑ k : Fin (n + 1), trkM7_g B x E (ω k) :=
          Equiv.sum_comp σ (fun k => trkM7_g B x E (ω k))
        rwa [← hsum_perm]
    · rintro ⟨hj, hall, hsum⟩
      refine ⟨by simpa [hσ0] using hj, ?_, ?_⟩
      · intro k hk
        have hk0 : σ k ≠ j := by
          intro h
          have h2 : σ (σ k) = σ j := by rw [h]
          rw [Equiv.swap_apply_self, hσj] at h2
          exact hk h2
        exact hall (σ k) hk0
      · have hsum_perm : ∑ k : Fin (n + 1), trkM7_g B x E (ω (σ k))
            = ∑ k : Fin (n + 1), trkM7_g B x E (ω k) :=
          Equiv.sum_comp σ (fun k => trkM7_g B x E (ω k))
        rwa [hsum_perm]
  rw [← hpre, ← Measure.map_apply hmeas (trkM7_tagEvent_measurable hB x E S 0)]
  rw [trkM7_pi_perm_map (μ := μ) σ]


end VPFPChaos.Tracking.M7
