module

public import RepulsiveChaos.Setting.Basic
public import CoulombCutoff.Short.S3Product.OmitUnion
public import CoulombCutoff.Short.S3Product.OmitRows
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open scoped ENNReal
universe u

/-- The union of every centre's off-diagonal threshold neighbours. -/
noncomputable def omissionNeighbours {α : Type u} {N : ℕ} (U : α → α → ℝ)
    (Z : Fin N → α) (v : ℝ) (S : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun j => ∃ i ∈ S, j ≠ i ∧ v ≤ U (Z i) (Z j)

/-- Deterministic one-level row removal using maximum surplus over centre sets.
It allows centres to belong to the removed set. -/
theorem omission_level_deterministic {α : Type u} {N : ℕ}
    (U : α → α → ℝ) (Z : Fin N → α) (v A P : ℝ) (hA : 0 ≤ A) (_hP : 0 ≤ P)
    (h : ∀ S : Finset (Fin N),
      ((omissionNeighbours U Z v S).card : ℝ) ≤ A*S.card+P) :
    ∃ R : Finset (Fin N), (R.card : ℝ) ≤ 2*P ∧
      ∀ i, ((Finset.univ.filter fun j => j ≠ i ∧ j ∉ R ∧ v ≤ U (Z i) (Z j)).card : ℝ)
        ≤ 2*A := by
  classical
  let f := fun S : Finset (Fin N) =>
    ((omissionNeighbours U Z v S).card : ℝ) - 2*A*S.card
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin N))) f
    ⟨∅, Finset.mem_univ _⟩
  have hS' : ∀ V, f V ≤ f S := fun V => hS V (Finset.mem_univ _)
  have hf : 0 ≤ f S := by
    have := hS' ∅
    simpa [f, omissionNeighbours] using this
  let R := omissionNeighbours U Z v S
  have hR : (R.card : ℝ) ≤ A*S.card+P := h S
  have hsur : 2*A*S.card ≤ (R.card : ℝ) := by
    dsimp [f, R] at *; linarith
  refine ⟨R, by linarith, ?_⟩
  intro i
  let Q := Finset.univ.filter fun j => j ≠ i ∧ j ∉ R ∧ v ≤ U (Z i) (Z j)
  have hdisj : Disjoint R Q := by
    rw [Finset.disjoint_left]
    intro j hjR hjQ
    exact (Finset.mem_filter.mp hjQ).2.2.1 hjR
  have hsubset : R ∪ Q ⊆ omissionNeighbours U Z v (insert i S) := by
    intro j hj
    rw [Finset.mem_union] at hj
    rw [omissionNeighbours, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hj with hj | hj
    · obtain ⟨l, hl, hne, hv⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨l, Finset.mem_insert_of_mem hl, hne, hv⟩
    · obtain ⟨hne, _, hv⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨i, Finset.mem_insert_self _ _, hne, hv⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have hcard' : (R.card : ℝ) + Q.card ≤
      ((omissionNeighbours U Z v (insert i S)).card : ℝ) := by exact_mod_cast hcard
  have hinsert : ((insert i S).card : ℝ) ≤ (S.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_le i S
  have hmax := hS' (insert i S)
  change ((omissionNeighbours U Z v (insert i S)).card : ℝ) - 2*A*(insert i S).card ≤
    (R.card : ℝ) - 2*A*S.card at hmax
  have hK := mul_le_mul_of_nonneg_left hinsert (show 0 ≤ 2*A by positivity)
  change (Q.card : ℝ) ≤ 2*A
  linarith

/-- Conditional union-neighbour event for a prescribed set of target labels,
disjoint from the prescribed centres. Sum the assignments of targets to centres. -/
theorem omission_prescribed_targets {α : Type u} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ)
    (hU : Measurable (Function.uncurry U)) (v π : ℝ) (_hπ : 0 ≤ π)
    (hprob : ∀ z, μ {z' | v ≤ U z z'} ≤ ENNReal.ofReal π)
    (S T : Finset (Fin N)) (hST : Disjoint S T) :
    Measure.pi (fun _ : Fin N => μ) {Z | T ⊆ omissionNeighbours U Z v S} ≤
      (ENNReal.ofReal ((S.card : ℝ)*π))^T.card := by
  classical
  let P := Measure.pi (fun _ : Fin N => μ)
  let B : (T → S) → Set (Fin N → α) := fun c =>
    {Z | ∀ j : T, v ≤ U (Z (c j).val) (Z j.val)}
  have hsub : {Z | T ⊆ omissionNeighbours U Z v S} ⊆ ⋃ c, B c := by
    intro Z hZ
    have hsel : ∀ j : T, ∃ i : S, v ≤ U (Z i.val) (Z j.val) := by
      intro j
      have hj := hZ j.property
      obtain ⟨i, hi, _, hv⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨⟨i, hi⟩, hv⟩
    choose c hc using hsel
    exact Set.mem_iUnion.mpr ⟨c, hc⟩
  have hB : ∀ c : T → S, P (B c) ≤ (ENNReal.ofReal π)^T.card := by
    intro c
    let r : Fin N → Fin N := fun j => if hj : j ∈ T then (c ⟨j,hj⟩).val else j
    have hr : ∀ j ∈ T, r j ∉ T := by
      intro j hj
      simp only [r, hj, dite_true]
      exact fun h => Finset.disjoint_left.mp hST (c ⟨j,hj⟩).property h
    have heq : B c = {Z | ∀ j ∈ T, v ≤ U (Z (r j)) (Z j)} := by
      ext Z
      constructor
      · intro hZ j hj
        simpa [r,hj] using hZ ⟨j,hj⟩
      · intro hZ j
        simpa [r,j.property] using hZ j.val j.property
    rw [heq]
    have h := CoulombCutoff.pi_event_le μ U hU T r hr (fun _ => v) (fun _ => π)
      (fun _ _ z => hprob z)
    simpa using h
  calc P {Z | T ⊆ omissionNeighbours U Z v S} ≤ P (⋃ c, B c) := measure_mono hsub
    _ ≤ ∑ c, P (B c) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _c : T → S, (ENNReal.ofReal π)^T.card :=
      Finset.sum_le_sum (fun c _ => hB c)
    _ = (ENNReal.ofReal ((S.card : ℝ)*π))^T.card := by
      rw [ENNReal.ofReal_mul (by positivity), mul_pow]
      simp [Nat.cast_pow]


/-- For a fixed set of centres, an excess of m off-centre neighbours has the
binomial bound. The selected neighbour set is only a witness, not a
conditioned random event. -/
theorem omission_fixed_centres {α : Type u} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ)
    (hU : Measurable (Function.uncurry U)) (v π : ℝ) (hπ : 0 ≤ π)
    (hprob : ∀ z, μ {z' | v ≤ U z z'} ≤ ENNReal.ofReal π)
    (S : Finset (Fin N)) (m : ℕ) (hm : 1 ≤ m) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | m ≤ ((omissionNeighbours U Z v S) \ S).card} ≤
      ENNReal.ofReal ((Real.exp 1 * N * S.card * π / m)^m) := by
  classical
  let P := Measure.pi (fun _ : Fin N => μ)
  let F := (Finset.univ : Finset (Fin N)).powersetCard m
  let B := fun T : Finset (Fin N) => if Disjoint S T then
    {Z : Fin N → α | T ⊆ omissionNeighbours U Z v S} else ∅
  have hsub : {Z | m ≤ ((omissionNeighbours U Z v S) \ S).card} ⊆ ⋃ T ∈ F, B T := by
    intro Z hZ
    obtain ⟨T, ht, hcard⟩ := Finset.exists_subset_card_eq hZ
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro j hjS hjT
      exact (Finset.mem_sdiff.mp (ht hjT)).2 hjS
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · simp [F, Finset.mem_powersetCard, hcard]
    · simp only [B, hdisj, ite_true, Set.mem_ofPred_eq]
      exact ht.trans Finset.sdiff_subset
  have hB : ∀ T ∈ F, P (B T) ≤ (ENNReal.ofReal ((S.card : ℝ)*π))^m := by
    intro T hT
    have hc : T.card = m := (Finset.mem_powersetCard.mp hT).2
    by_cases h : Disjoint S T
    · simp only [B, h, ite_true, ← hc]
      exact omission_prescribed_targets μ U hU v π hπ hprob S T h
    · simp [B, h]
  calc P {Z | m ≤ ((omissionNeighbours U Z v S) \ S).card} ≤ P (⋃ T ∈ F, B T) :=
      measure_mono hsub
    _ ≤ ∑ T ∈ F, P (B T) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ F, (ENNReal.ofReal ((S.card : ℝ)*π))^m :=
      Finset.sum_le_sum hB
    _ = ENNReal.ofReal ((N.choose m : ℝ) * ((S.card : ℝ)*π)^m) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (show 0 ≤ (N.choose m : ℝ) by positivity),
        ENNReal.ofReal_pow (show 0 ≤ (S.card : ℝ)*π by positivity)]
      simp [F, Finset.card_powersetCard]
    _ ≤ ENNReal.ofReal ((Real.exp 1 * N * S.card * π / m)^m) := by
      apply ENNReal.ofReal_le_ofReal
      have hc := CoulombCutoff.choose_le_exp_div N m hm
      calc (N.choose m : ℝ) * ((S.card : ℝ)*π)^m
          ≤ (Real.exp 1*N/m)^m * ((S.card : ℝ)*π)^m :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring

/-- Simultaneous one-level union surplus bound. The factor N+1 comes from
summing over the number of fixed centres, rather than conditioning on an
adaptive set of centres. -/
theorem omission_union_tail {α : Type u} [MeasurableSpace α] {N : ℕ}
    (hN : 2 ≤ N) (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ)
    (hU : Measurable (Function.uncurry U))
    (hUb : ∀ z z', 0 ≤ U z z' ∧ U z z' ≤ 1)
    (Λ v P0 : ℝ) (hΛ : 0 ≤ Λ) (hv : 0 < v) (hP0 : 0 < P0)
    (hI : ∀ z, (N : ℝ)*∫ z', U z z' ∂μ ≤ Λ) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ S : Finset (Fin N),
        (1 + Real.exp 2*Λ/v + Real.log N)*S.card + P0 <
          ((omissionNeighbours U Z v S).card : ℝ)} ≤
      ENNReal.ofReal ((N+1)*Real.exp (-P0)) := by
  classical
  let P := Measure.pi (fun _ : Fin N => μ)
  let A := Real.exp 2*Λ/v + Real.log N
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let m := fun S : Finset (Fin N) => ⌈A*S.card + P0⌉₊
  let π := min 1 (Λ / ((N : ℝ)*v))
  have hπ : 0 ≤ π := le_min zero_le_one (by positivity)
  let B : Finset (Fin N) → Set (Fin N → α) := fun S =>
    {Z | m S ≤ ((omissionNeighbours U Z v S) \ S).card}
  have hsub : {Z | ∃ S : Finset (Fin N), (1+A)*S.card+P0 <
      ((omissionNeighbours U Z v S).card : ℝ)} ⊆ ⋃ S, B S := by
    rintro Z ⟨S, hS⟩
    refine Set.mem_iUnion.mpr ⟨S, ?_⟩
    have hcard := Finset.card_sdiff_add_card_inter (omissionNeighbours U Z v S) S
    have hcard2 := Finset.card_le_card (Finset.inter_subset_right :
      omissionNeighbours U Z v S ∩ S ⊆ S)
    have hcr : ((omissionNeighbours U Z v S).card : ℝ) ≤
        ((omissionNeighbours U Z v S \ S).card : ℝ) + S.card := by exact_mod_cast (by omega : _)
    change ⌈A*S.card+P0⌉₊ ≤ _
    rw [Nat.ceil_le]
    linarith
  have hB : ∀ S, P (B S) ≤ ENNReal.ofReal
      (Real.exp (-((S.card : ℝ)*Real.log N + P0))) := by
    intro S
    have hm : (0 : ℝ) < (m S : ℝ) := by
      have := Nat.le_ceil (A*S.card+P0)
      change A*S.card+P0 ≤ (m S : ℝ) at this
      have hmul : 0 ≤ A*S.card := by positivity
      linarith
    have hm1 : 1 ≤ m S := by exact_mod_cast (show (0 : ℝ) < (m S : ℝ) from hm)
    have hmle : A*S.card+P0 ≤ (m S : ℝ) := Nat.le_ceil _
    have hprob : ∀ z, μ {z' | v ≤ U z z'} ≤ ENNReal.ofReal π :=
      fun z => CoulombCutoff.omit_markov μ U hU
        (fun z z' => ⟨(hUb z z').1, (hUb z z').2.trans (by norm_num)⟩)
        (by omega) hI hv z
    have hfix := omission_fixed_centres μ U hU v π hπ hprob S (m S) hm1
    refine hfix.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hbase : Real.exp 1 * N * S.card * π / m S ≤ Real.exp (-1) := by
      have hπle : π ≤ Λ / ((N : ℝ)*v) := min_le_right _ _
      have hpos : 0 < (N : ℝ)*v := by positivity
      rw [le_div_iff₀ hpos] at hπle
      rw [div_le_iff₀ hm]
      have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hE : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
      have hx : Real.exp 2 * Λ / v * S.card ≤ (m S : ℝ) := by
        dsimp [A] at hmle
        have : 0 ≤ Real.log N * S.card := by positivity
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hv] at hx
      have hx' := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-1)).le
      have hπ' := mul_le_mul_of_nonneg_left hπle
        (show 0 ≤ Real.exp 1 * (S.card : ℝ) by positivity)
      rw [he] at hx'
      have hcombine : Real.exp (-1) * (Real.exp 1 * Real.exp 1 * Λ * S.card) =
          Real.exp 1 * Λ * S.card := by
        rw [show Real.exp (-1) * (Real.exp 1 * Real.exp 1 * Λ * S.card) =
          (Real.exp 1 * Real.exp (-1)) * Real.exp 1 * Λ * S.card by ring, hE, one_mul]
      rw [hcombine] at hx'
      have hmul : Real.exp 1 * N * S.card * π * v ≤
          Real.exp (-1) * m S * v := by nlinarith
      exact le_of_mul_le_mul_right hmul hv
    have hbase0 : 0 ≤ Real.exp 1 * N * S.card * π / m S := by positivity
    calc (Real.exp 1*N*S.card*π/m S)^m S ≤ (Real.exp (-1))^m S :=
        pow_le_pow_left₀ hbase0 hbase _
      _ = Real.exp (-(m S : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        dsimp [A] at hmle
        have : 0 ≤ Real.exp 2*Λ/v*S.card := by positivity
        linarith
  have hsum : (∑ S : Finset (Fin N), ENNReal.ofReal
      (Real.exp (-((S.card : ℝ) * Real.log N + P0)))) ≤
      ENNReal.ofReal ((N+1)*Real.exp (-P0)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have heq : (Finset.univ : Finset (Finset (Fin N))) =
        (Finset.univ : Finset (Fin N)).powerset := by ext S; simp
    rw [heq, Finset.sum_powerset_apply_card (fun b => Real.exp (-((b : ℝ)*Real.log N+P0)))]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum' : (∑ b ∈ Finset.range (N+1), (N.choose b : ℝ) *
          Real.exp (-(↑b * Real.log N + P0))) ≤
        ∑ _b ∈ Finset.range (N+1), Real.exp (-P0) := by
      apply Finset.sum_le_sum
      intro b _
      have hc : (N.choose b : ℝ) ≤ (N : ℝ)^b := by exact_mod_cast Nat.choose_le_pow N b
      calc (N.choose b : ℝ) * Real.exp (-(↑b * Real.log N + P0))
        ≤ (N : ℝ)^b * Real.exp (-(↑b * Real.log N + P0)) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
        _ = Real.exp (-P0) := by
          rw [show -(↑b * Real.log N + P0) = -(↑b * Real.log N) + (-P0) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_natCast_mul,
            Real.exp_log (by positivity : 0 < (N : ℝ))]
          field_simp
    simpa using hsum'
  rw [add_assoc]
  change P {Z | ∃ S : Finset (Fin N), (1+A)*S.card+P0 <
      ((omissionNeighbours U Z v S).card : ℝ)} ≤ _
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le P B).trans
    ((Finset.sum_le_sum (fun S _ => hB S)).trans hsum))

theorem omissionNeighbours_measurable {α : Type u} [MeasurableSpace α] {N : ℕ}
    (U : α → α → ℝ) (hU : Measurable (Function.uncurry U))
    (v : ℝ) (S : Finset (Fin N)) :
    Measurable (fun Z => omissionNeighbours U Z v S) := by
  classical
  rw [measurable_finset_iff]
  intro j
  apply measurableSet_setOfPred.mp
  change MeasurableSet {Z | j ∈ omissionNeighbours U Z v S}
  have hset : {Z | j ∈ omissionNeighbours U Z v S} =
      ⋃ i ∈ S, {Z : Fin N → α | j ≠ i ∧ v ≤ U (Z i) (Z j)} := by
    ext Z; simp [omissionNeighbours]; tauto
  rw [hset]
  apply S.measurableSet_biUnion
  intro i _
  by_cases hij : j = i
  · simp [hij]
  · have hm := measurableSet_le (f := fun _ : Fin N → α => v) measurable_const
      (hU.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))
    simpa [hij] using hm

/-- Uniform dyadic-count conversion, retaining all centres. -/
theorem omission_level_count_bounds {N : ℕ} (hN : 2 ≤ N) :
    (1 ≤ CoulombCutoff.omitLevelCount N) ∧
      ((CoulombCutoff.omitLevelCount N : ℝ) ≤ 8*logScale N) ∧
      (N : ℝ)*CoulombCutoff.omitLevel (CoulombCutoff.omitLevelCount N-1) ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 := Real.log_two_gt_d9
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlogN' : Real.log N ≤ logScale N := Real.log_le_log hNpos (by linarith)
  refine ⟨by simp [CoulombCutoff.omitLevelCount], ?_, ?_⟩
  · have hk : (Nat.log 2 (N ^ 3) : ℝ) * Real.log 2 ≤ 3 * Real.log N := by
      have h := Nat.pow_log_le_self 2 (x := N ^ 3) (by positivity)
      have h' : (2 : ℝ) ^ (Nat.log 2 (N ^ 3)) ≤ (N : ℝ) ^ 3 := by exact_mod_cast h
      have := Real.log_le_log (by positivity) h'
      rwa [Real.log_pow, Real.log_pow] at this
    have hL' : (CoulombCutoff.omitLevelCount N : ℝ) =
        Nat.log 2 (N ^ 3) + 2 := by simp [CoulombCutoff.omitLevelCount]
    rw [hL']
    have hk0 : (0 : ℝ) ≤ Nat.log 2 (N ^ 3) := Nat.cast_nonneg _
    nlinarith
  · have hlev : CoulombCutoff.omitLevel (CoulombCutoff.omitLevelCount N-1)
        < 2 / (N : ℝ) ^ 3 := by
      have h1 : N ^ 3 < 2 ^ (Nat.log 2 (N ^ 3)).succ := Nat.lt_pow_succ_log_self (by norm_num) _
      have h1' : ((N : ℝ)) ^ 3 < 2 ^ (Nat.log 2 (N ^ 3) + 1) := by exact_mod_cast h1
      have : CoulombCutoff.omitLevelCount N-1 = Nat.log 2 (N ^ 3) + 1 := by
        simp [CoulombCutoff.omitLevelCount]
      rw [this]
      unfold CoulombCutoff.omitLevel
      rw [lt_div_iff₀ (by positivity)]
      calc 2 * (1 / 2 : ℝ) ^ (Nat.log 2 (N ^ 3) + 1) * (N : ℝ) ^ 3
          < 2 * (1 / 2 : ℝ) ^ (Nat.log 2 (N ^ 3) + 1) * 2 ^ (Nat.log 2 (N ^ 3) + 1) :=
            mul_lt_mul_of_pos_left h1' (by positivity)
        _ = 2 := by rw [mul_assoc, ← mul_pow]; norm_num
    calc (N : ℝ) * CoulombCutoff.omitLevel (CoulombCutoff.omitLevelCount N-1) ≤
        N*(2 / (N : ℝ)^3) := mul_le_mul_of_nonneg_left hlev.le hNpos.le
      _ = 2 / (N : ℝ)^2 := by field_simp
      _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith

/-- Combine one-level removals into one list and bound its row sums. -/
theorem omission_dyadic_deterministic {α : Type u} {N : ℕ} (hN : 2 ≤ N)
    (U : α → α → ℝ) (Z : Fin N → α)
    (hU : ∀ z z', 0 ≤ U z z' ∧ U z z' ≤ 1)
    (Λ P0 : ℝ) (hΛ : 0 ≤ Λ) (hP0 : 0 ≤ P0)
    (h : ∀ l < CoulombCutoff.omitLevelCount N, ∀ S : Finset (Fin N),
      ((omissionNeighbours U Z (CoulombCutoff.omitLevel l) S).card : ℝ) ≤
        (1+Real.exp 2*Λ/CoulombCutoff.omitLevel l+Real.log N)*S.card+P0) :
    ∃ R : Finset (Fin N), (R.card : ℝ) ≤ 16*P0*logScale N ∧
      ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R), U (Z i) (Z j))
        ≤ 1+8*logScale N*(8+4*Real.exp 2*Λ+8*Real.log N) := by
  classical
  let L := CoulombCutoff.omitLevelCount N
  have ⟨hL, hLle, hlow⟩ := omission_level_count_bounds hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let A := fun l => 1+Real.exp 2*Λ/CoulombCutoff.omitLevel l+Real.log N
  have hA : ∀ l, 0 ≤ A l := fun l => by dsimp [A]; have := CoulombCutoff.omitLevel_pos l; positivity
  have hR : ∀ l : Fin L, ∃ R : Finset (Fin N), (R.card : ℝ) ≤ 2*P0 ∧
      ∀ i, ((Finset.univ.filter fun j => j ≠ i ∧ j ∉ R ∧
        CoulombCutoff.omitLevel l ≤ U (Z i) (Z j)).card : ℝ) ≤ 2*A l := fun l =>
    omission_level_deterministic U Z _ _ P0 (hA l) hP0 (h l l.isLt)
  choose R hcard hrow using hR
  let Rall := Finset.univ.biUnion R
  have hcardAll : (Rall.card : ℝ) ≤ ∑ l : Fin L, ((R l).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin L))) (t := R)
  have hcardAll' : (Rall.card : ℝ) ≤ 16*P0*logScale N := by
    change (L : ℝ) ≤ 8*logScale N at hLle
    refine hcardAll.trans ?_
    calc (∑ l : Fin L, (R l).card : ℝ) ≤ ∑ _l : Fin L, 2*P0 :=
        Finset.sum_le_sum (fun l _ => hcard l)
      _ = (L : ℝ)*(2*P0) := by simp
      _ ≤ 16*P0*logScale N := by nlinarith
  refine ⟨Rall,hcardAll',?_⟩
  intro i
  let Q := Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Rall)
  have hQ : (Q.card : ℝ) ≤ N := by
    exact_mod_cast (by simpa using Finset.card_le_univ Q)
  have hpt : ∀ j ∈ Q, U (Z i) (Z j) ≤ CoulombCutoff.omitLevel (L-1) +
      ∑ l ∈ Finset.range L, (if CoulombCutoff.omitLevel l ≤ U (Z i) (Z j)
        then 2*CoulombCutoff.omitLevel l else 0) :=
    fun j _ => CoulombCutoff.le_lowest_add_sum_levels L hL _ (hU _ _).1
      ((hU _ _).2.trans (by norm_num))
  have hsum : ∑ j ∈ Q, U (Z i) (Z j) ≤
      Q.card*CoulombCutoff.omitLevel (L-1) +
      ∑ l ∈ Finset.range L, 2*CoulombCutoff.omitLevel l *
        ((Q.filter (fun j => CoulombCutoff.omitLevel l ≤ U (Z i) (Z j))).card : ℝ) := by
    calc ∑ j ∈ Q, U (Z i) (Z j) ≤ ∑ j ∈ Q, (CoulombCutoff.omitLevel (L-1)+
          ∑ l ∈ Finset.range L, (if CoulombCutoff.omitLevel l ≤ U (Z i) (Z j)
            then 2*CoulombCutoff.omitLevel l else 0)) := Finset.sum_le_sum hpt
      _ = Q.card*CoulombCutoff.omitLevel (L-1)+∑ l ∈ Finset.range L, ∑ j ∈ Q,
          (if CoulombCutoff.omitLevel l ≤ U (Z i) (Z j) then 2*CoulombCutoff.omitLevel l else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]; simp
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_filter]; simp [mul_comm]
  have hQlow : Q.card*CoulombCutoff.omitLevel (L-1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hQ (CoulombCutoff.omitLevel_pos _).le).trans hlow
  have hterm : ∀ l ∈ Finset.range L, 2*CoulombCutoff.omitLevel l *
      ((Q.filter (fun j => CoulombCutoff.omitLevel l ≤ U (Z i) (Z j))).card : ℝ) ≤
        8+4*Real.exp 2*Λ+8*Real.log N := by
    intro l hl
    let lf : Fin L := ⟨l, Finset.mem_range.mp hl⟩
    have hsubset : Q.filter (fun j => CoulombCutoff.omitLevel l ≤ U (Z i) (Z j)) ⊆
      Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R lf ∧ CoulombCutoff.omitLevel l ≤ U (Z i) (Z j)) := by
      intro j hj
      obtain ⟨hjQ, hv⟩ := Finset.mem_filter.mp hj
      obtain ⟨hne, hnot⟩ := (Finset.mem_filter.mp hjQ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_, hv⟩
      intro hjR
      exact hnot (Finset.mem_biUnion.mpr ⟨lf,Finset.mem_univ _,hjR⟩)
    have hcl : ((Q.filter (fun j => CoulombCutoff.omitLevel l ≤ U (Z i) (Z j))).card : ℝ) ≤
        2*A l := by
      have HC : ((Q.filter (fun j => CoulombCutoff.omitLevel l ≤ U (Z i) (Z j))).card : ℝ) ≤
        ((Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R lf ∧ CoulombCutoff.omitLevel l ≤ U (Z i) (Z j))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      exact HC.trans (hrow lf i)
    have hp := CoulombCutoff.omitLevel_pos l
    have h2 := CoulombCutoff.omitLevel_le_two l
    have hmul := mul_le_mul_of_nonneg_left hcl (show 0 ≤ 2*CoulombCutoff.omitLevel l by positivity)
    have hcalc : 2*CoulombCutoff.omitLevel l*(2*A l) =
        4*CoulombCutoff.omitLevel l+4*Real.exp 2*Λ+4*CoulombCutoff.omitLevel l*Real.log N := by
      dsimp [A]; field_simp; ring
    rw [hcalc] at hmul
    nlinarith
  have hsum2 : (∑ l ∈ Finset.range L, 2*CoulombCutoff.omitLevel l *
      ((Q.filter (fun j => CoulombCutoff.omitLevel l ≤ U (Z i) (Z j))).card : ℝ)) ≤
      L*(8+4*Real.exp 2*Λ+8*Real.log N) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hterm
  change ∑ j ∈ Q, U (Z i) (Z j) ≤ _
  have hnn : 0 ≤ 8+4*Real.exp 2*Λ+8*Real.log N := by positivity
  nlinarith

theorem omit_rows_proof {α : Type u} [MeasurableSpace α] (θ A B : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ),
      Measurable (Function.uncurry U) →
      (∀ z z', 0 ≤ U z z' ∧ U z z' ≤ 1) →
      (∀ z, (N : ℝ) * (∫ z', U z z' ∂μ) ≤ B * logScale N ^ k) →
      ∃ removed : (Fin N → α) → Finset (Fin N),
        (∀ i : Fin N, MeasurableSet {Z | i ∈ removed Z}) ∧
        ∃ G : Set (Fin N → α), MeasurableSet G ∧
        (Measure.pi fun _ : Fin N => μ) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-A * (N : ℝ)^θ)) ∧
        ∀ Z ∈ G,
          ((removed Z).card : ℝ) ≤ C * (N : ℝ)^θ * logScale N ^ K ∧
          ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z), U (Z i) (Z j))
            ≤ C * logScale N ^ K := by
  classical
  let C := 16*(A+8)+1+8*(16+4*Real.exp 2*B)
  refine ⟨C, by dsimp [C]; positivity, k+2, 2, ?_⟩
  intro N _ hN μ _ U hU hUb hI
  let P := Measure.pi (fun _ : Fin N => μ)
  let l := logScale N
  let p := (N : ℝ)^θ
  let Λ := B*l^k
  let P0 := (A+8)*p*l
  let L := CoulombCutoff.omitLevelCount N
  have hNpos : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlge : 1 ≤ l := by
    have ht : Real.log 4 ≤ Real.log (2*(N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have he : Real.log 4 = 2*Real.log 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [he] at ht
    have := Real.log_two_gt_d9
    change 1 ≤ Real.log (2*(N : ℝ))
    linarith
  have hlN : Real.log N ≤ l := Real.log_le_log hNpos (by linarith)
  have hlN' : l ≤ 2*N := by exact (Real.log_le_sub_one_of_pos (show 0 < 2*(N : ℝ) by positivity)).trans (by linarith)
  have hp : 1 ≤ p := Real.one_le_rpow (by linarith) hθ.le
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hP0 : 0 < P0 := by dsimp [P0]; positivity
  have hI' : ∀ z, (N : ℝ)*∫ z', U z z' ∂μ ≤ Λ := hI
  let E := fun j : Fin L => {Z | ∃ S : Finset (Fin N),
      (1+Real.exp 2*Λ/CoulombCutoff.omitLevel j+Real.log N)*S.card+P0 <
        ((omissionNeighbours U Z (CoulombCutoff.omitLevel j) S).card : ℝ)}
  let G := (⋃ j, E j)ᶜ
  have hE : ∀ j, MeasurableSet (E j) := by
    intro j
    have heq : E j = ⋃ S : Finset (Fin N), {Z |
        (1+Real.exp 2*Λ/CoulombCutoff.omitLevel j+Real.log N)*S.card+P0 <
          ((omissionNeighbours U Z (CoulombCutoff.omitLevel j) S).card : ℝ)} := by
      ext Z; simp [E]
    rw [heq]
    refine MeasurableSet.iUnion fun S => ?_
    have hc : Measurable (fun R : Finset (Fin N) => (R.card : ℝ)) :=
      measurable_of_countable _
    exact measurableSet_lt measurable_const (hc.comp (omissionNeighbours_measurable U hU _ S))
  have hG : MeasurableSet G := (MeasurableSet.iUnion hE).compl
  have hEb : ∀ j, P (E j) ≤ ENNReal.ofReal ((N+1)*Real.exp (-P0)) := fun j =>
    omission_union_tail hN μ U hU hUb Λ _ P0 hΛ
      (CoulombCutoff.omitLevel_pos _) hP0 hI'
  have hGprob : P Gᶜ ≤ ENNReal.ofReal (Real.exp (-A*p)) := by
    simp only [G, compl_compl]
    refine (measure_iUnion_fintype_le P E).trans ?_
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin L))) => hEb j)
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ENNReal.ofReal ((L : ℝ)*((N+1)*Real.exp (-P0))) =
        (L : ℝ≥0∞)*ENNReal.ofReal ((N+1)*Real.exp (-P0)) := by
      rw [ENNReal.ofReal_mul (by positivity)]; simp
    rw [← hs]
    apply ENNReal.ofReal_le_ofReal
    have hLle : (L : ℝ) ≤ 8*l := (omission_level_count_bounds hN).2.1
    have hP : A*p+8*l ≤ P0 := by
      dsimp [P0]
      have ha' : 0 ≤ A*p*(l-1) := by positivity
      have hp' : 0 ≤ 8*l*(p-1) := by positivity
      nlinarith
    have hpoly : (L : ℝ)*(N+1) ≤ Real.exp (8*l) := by
      have h1 : (L : ℝ) ≤ 16*N := by linarith
      have h2 : (N : ℝ)+1 ≤ 2*N := by linarith
      have hex : Real.exp (8*l) = (2*(N : ℝ))^8 := by
        rw [show 8*l = (8 : ℕ)*l by norm_num, Real.exp_natCast_mul]
        dsimp [l,logScale]; rw [Real.exp_log (by positivity)]
      rw [hex]
      have hb := mul_le_mul h1 h2 (show 0 ≤ (N : ℝ)+1 by positivity) (show 0 ≤ 16*(N : ℝ) by positivity)
      have hx : (2*(N : ℝ))^2 ≤ (2*(N : ℝ))^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hx2 : (2*(N : ℝ))^4 ≤ (2*(N : ℝ))^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hsq : (8 : ℝ) ≤ (2*(N : ℝ))^2 := by nlinarith
      have hsq2 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (2*(N : ℝ))^2 by positivity)
      calc (L : ℝ)*(N+1) ≤ 16*N*(2*N) := hb
        _ = 8*(2*(N : ℝ))^2 := by ring
        _ ≤ (2*(N : ℝ))^4 := by nlinarith
        _ ≤ (2*(N : ℝ))^8 := hx2
    calc (L : ℝ)*((N+1)*Real.exp (-P0)) = (L*(N+1))*Real.exp (-P0) := by ring
      _ ≤ Real.exp (8*l)*Real.exp (-P0) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = Real.exp (8*l-P0) := by rw [← Real.exp_add]; rfl
      _ ≤ Real.exp (-A*p) := Real.exp_le_exp.mpr (by linarith)
  let goodR := fun (Z : Fin N → α) (R : Finset (Fin N)) =>
    (R.card : ℝ) ≤ C*p*l^(k+2) ∧ ∀ i,
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R), U (Z i) (Z j))
        ≤ C*l^(k+2)
  have hExists : ∀ Z ∈ G, ∃ R, goodR Z R := by
    intro Z hZ
    have hbound : ∀ j < L, ∀ S : Finset (Fin N), ((omissionNeighbours U Z
        (CoulombCutoff.omitLevel j) S).card : ℝ) ≤
        (1+Real.exp 2*Λ/CoulombCutoff.omitLevel j+Real.log N)*S.card+P0 := by
      intro j hj S
      by_contra! hc
      exact hZ (Set.mem_iUnion.mpr ⟨⟨j,hj⟩, ⟨S,hc⟩⟩)
    obtain ⟨R,hcard,hrow⟩ := omission_dyadic_deterministic hN U Z hUb Λ P0 hΛ hP0.le hbound
    have hpow : 1 ≤ l^k := one_le_pow₀ hlge
    have hpow2 : l^2 ≤ l^(k+2) := pow_le_pow_right₀ hlge (by omega)
    have hpow1 : l^(k+1) ≤ l^(k+2) := pow_le_pow_right₀ hlge (by omega)
    have hpow0 : 1 ≤ l^(k+2) := one_le_pow₀ hlge
    refine ⟨R, ?_, ?_⟩
    · calc (R.card : ℝ) ≤ 16*P0*l := hcard
        _ = 16*(A+8)*p*l^2 := by dsimp [P0]; ring
        _ ≤ 16*(A+8)*p*l^(k+2) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ ≤ C*p*l^(k+2) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (by positivity)) (by positivity)
          dsimp [C]; linarith [show 0 ≤ 4*Real.exp 2*B by positivity]
    · intro i
      refine (hrow i).trans ?_
      have hpos : 0 ≤ l := by linarith
      have hsmall : l ≤ l^(k+2) := by simpa using (pow_le_pow_right₀ hlge (show 1 ≤ k+2 by omega))
      calc
        1+8*l*(8+4*Real.exp 2*Λ+8*Real.log N) ≤ 1+8*l*(8+4*Real.exp 2*B*l^k+8*l) := by
          dsimp [Λ]; nlinarith
        _ = 1+64*l+32*Real.exp 2*B*l^(k+1)+64*l^2 := by rw [pow_succ]; ring
        _ ≤ C*l^(k+2) := by
          have hcoef : 0 ≤ 32*Real.exp 2*B := by positivity
          have hmul := mul_le_mul_of_nonneg_left hpow1 hcoef
          have hCextra : 0 ≤ 16*(A+8)*l^(k+2) := by positivity
          dsimp [C]; nlinarith
  have hgoodM : ∀ R, MeasurableSet {Z | goodR Z R} := by
    intro R
    have heq : {Z | goodR Z R} = {Z : Fin N → α | (R.card : ℝ) ≤ C*p*l^(k+2)} ∩
          ⋂ i : Fin N, {Z | (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ R),
            U (Z i) (Z j)) ≤ C*l^(k+2)} := by ext Z; simp [goodR]
    rw [heq]
    apply MeasurableSet.inter
    · by_cases hR : (R.card : ℝ) ≤ C*p*l^(k+2) <;> simp [hR]
    · refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
      exact Finset.measurable_sum _ (fun j _ =>
        (hU.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) :
          Measurable fun Z : Fin N → α => Function.uncurry U (Z i,Z j)))
  let e := Fintype.equivFin (Finset (Fin N))
  let decode : ℕ → Finset (Fin N) := fun n => if hn : n < Fintype.card (Finset (Fin N))
    then e.symm ⟨n,hn⟩ else ∅
  have hdecode : ∀ R : Finset (Fin N), decode (e R).val = R := by
    intro R
    unfold decode
    rw [dite_eq_left (e R).isLt]
    exact e.symm_apply_apply R
  let pred := fun Z n => Z ∉ G ∨ goodR Z (decode n)
  have hex : ∀ Z, ∃ n, pred Z n := by
    intro Z
    by_cases hz : Z ∈ G
    · obtain ⟨R,hR⟩ := hExists Z hz
      exact ⟨(e R).val, Or.inr (by rwa [hdecode])⟩
    · exact ⟨0, Or.inl hz⟩
  have hm : ∀ n, MeasurableSet {Z | pred Z n} := fun n => hG.compl.union (hgoodM (decode n))
  let removed := fun Z => decode (Nat.find (hex Z))
  have hrm : Measurable removed :=
    (measurable_of_countable decode).comp (measurable_find hex hm)
  refine ⟨removed, fun i => (measurable_finset_iff.mp hrm i).setOf, G, hG, hGprob, ?_⟩
  intro Z hZ
  exact (Nat.find_spec (hex Z)).resolve_left (not_not_intro hZ)

end RepulsiveChaos
