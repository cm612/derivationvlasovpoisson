module
public import RepulsiveChaos.Blocks.Comparison.PairFacts
public import RepulsiveChaos.Blocks.Comparison.Geometry

/-! (LW2-6) Pointwise decomposition of the large-component slice against the signed slice
(plan `BlockTestSplit.lean`, Part LW): pure bookkeeping of finite sums, using `pair_abs_facts`
(LW2-5) and `near_same_component` (LW2-2). Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-! ### Pair quantities at block time `u` -/

noncomputable def lwSc (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : Pos :=
  score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)

noncomputable def lwDx (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : Pos :=
  (blockPath b u i).1 - (blockPath b u j).1

noncomputable def lwQn (χ : ℝ → ℝ) (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : ℝ :=
  inner ℝ (lwSc b u i j) (nearForce χ b.δ b.σ N (lwDx b u i j))

noncomputable def lwQc (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : ℝ :=
  inner ℝ (lwSc b u i j) (coreForce (coreRadius b.δ N) b.σ (lwDx b u i j))

noncomputable def lwF (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : ℝ :=
  physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Summand of `farSlice` (ordering `i < j` built in). -/
noncomputable def lwFar (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) : ℝ :=
  if (i ∈ stepL b ab ∪ blockActive b es u ∧ j ∈ stepL b ab ∪ blockActive b es u) ∧ i < j then
    (if stepSide b.tuning N ≤ pairDist (blockPath b u) i j then lwF b u i j * ‖lwSc b u i j‖ else 0)
  else 0

/-- Summand of `mixedSlice`. -/
noncomputable def lwMix (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) : ℝ :=
  if i ∈ blockActive b es u ∧ j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
    lwF b u i j else 0

/-- Summand of `smallSlice`. -/
noncomputable def lwSm (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) : ℝ :=
  if i ∈ blockActive b es u ∧ i ∉ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then pairAbs b u i j else 0

/-- Summand of `crossSlice`. -/
noncomputable def lwCr (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) : ℝ :=
  if i ∈ stepL b ab ∧ i ∉ blockActive b es u ∧ j ∉ blockActive b es u ∧
      ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N then
    pairAbs b u i j else 0

/-- Summand of `groupSlice`. -/
noncomputable def lwGr (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) : ℝ :=
  if i ∈ stepL b ab ∧ i ∉ blockActive b es u ∧ j ∈ launchGroup b.δ (blockInitial b) i ∧ j ≠ i then
    pairAbs b u i j else 0

/-! ### Elementary facts -/

theorem sum_mem_ite {M : Type*} [AddCommMonoid M] (S : Finset (Fin N)) (g : Fin N → M) :
    ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

theorem mem_stepComp_iff (b : PhysicalBlock N) (ab : ℝ × ℝ) (i j : Fin N) :
    j ∈ stepComp b ab i ↔
      sameComponent (fun u => particleFlow b.δ b.σ u b.initial) ab.1 ab.2 (stepSide b.tuning N) i j := by
  unfold stepComp componentLabels
  simp

theorem mem_stepL_iff (b : PhysicalBlock N) (ab : ℝ × ℝ) (i : Fin N) :
    i ∈ stepL b ab ↔
      b.tuning.sizeC * logScale N < (componentSize (fun u => particleFlow b.δ b.σ u b.initial) ab.1 ab.2
        (stepSide b.tuning N) i : ℝ) := by
  unfold stepL largeLabels
  simp

theorem lw_rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ x y, r x y → r y x) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hby ih => exact Relation.ReflTransGen.head (hr _ _ hby) ih

theorem componentSize_eq_of_same {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N)
    (h : sameComponent γ a b d i j) : componentSize γ a b d j = componentSize γ a b d i := by
  have hsymm : ∀ x y : Fin N, sameComponent γ a b d x y → sameComponent γ a b d y x :=
    fun x y hxy => lw_rtg_symm (fun _ _ h => stepEdge_symm γ a b d h) hxy
  have hl : componentLabels γ a b d j = componentLabels γ a b d i := by
    ext k
    unfold componentLabels
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; exact h.trans hk
    · intro hk; exact (hsymm _ _ h).trans hk
  have hc : componentCubes γ a b d j = componentCubes γ a b d i := by
    ext c
    unfold componentCubes
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hk; exact h.trans hk
    · intro hk; exact (hsymm _ _ h).trans hk
  unfold componentSize
  rw [hl, hc]

theorem stepL_closed (b : PhysicalBlock N) (ab : ℝ × ℝ) (i j : Fin N) (hi : i ∈ stepL b ab)
    (hj : j ∈ stepComp b ab i) : j ∈ stepL b ab := by
  rw [mem_stepComp_iff] at hj
  rw [mem_stepL_iff] at hi ⊢
  rw [componentSize_eq_of_same _ _ _ _ i j hj]
  exact hi


/-! ### Norm and sign facts -/

theorem lw_charge_nonneg (N : ℕ) : 0 ≤ charge N := by unfold charge; positivity

theorem lw_nearForce_eq_core (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (δ σ : ℝ) (x : Pos)
    (hx : ‖x‖ ≤ radiusR δ N) (hR : 0 < radiusR δ N) :
    nearForce χ δ σ N x = coreForce (coreRadius δ N) σ x := by
  unfold nearForce radialForce
  rw [hχ.inner (‖x‖ / radiusR δ N) ((div_le_one hR).2 hx), one_smul]

theorem lw_nearForce_norm_le (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (δ σ : ℝ) (x : Pos) :
    ‖nearForce χ δ σ N x‖ ≤ ‖coreForce (coreRadius δ N) σ x‖ := by
  unfold nearForce radialForce
  rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2

theorem lw_pairAbs_eq (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) :
    pairAbs b u i j = charge N * |lwQc b u i j| := by
  unfold pairAbs lwQc
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg (lw_charge_nonneg N), real_inner_comm]
  rfl

theorem lw_lwF_nonneg (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : 0 ≤ lwF b u i j :=
  physicalPairForce_nonneg _ _ _ _ _

theorem lwF_symm (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : lwF b u j i = lwF b u i j := by
  unfold lwF physicalPairForce
  congr 1
  have h : (blockPath b u j).1 - (blockPath b u i).1 = -((blockPath b u i).1 - (blockPath b u j).1) :=
    (neg_sub _ _).symm
  rw [h, coreForce_odd, norm_neg]

theorem lw_pairDist_symm (Z : Config N) (i j : Fin N) : pairDist Z j i = pairDist Z i j := by
  unfold pairDist
  exact norm_sub_rev _ _

theorem lwQn_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) :
    charge N * |lwQn χ b u i j| ≤ lwF b u i j * ‖lwSc b u i j‖ := by
  have h1 : |lwQn χ b u i j| ≤ ‖lwSc b u i j‖ * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (lw_nearForce_norm_le χ hχ b.δ b.σ _) (norm_nonneg _))
  have h2 : lwF b u i j = charge N * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖ := rfl
  rw [h2]
  calc charge N * |lwQn χ b u i j| ≤ charge N * (‖lwSc b u i j‖ * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖) :=
        mul_le_mul_of_nonneg_left h1 (lw_charge_nonneg N)
    _ = charge N * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖ * ‖lwSc b u i j‖ := by ring

theorem lwQc_bound (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) :
    charge N * |lwQc b u i j| ≤ lwF b u i j * ‖lwSc b u i j‖ := by
  have h1 : |lwQc b u i j| ≤ ‖lwSc b u i j‖ * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖ :=
    abs_real_inner_le_norm _ _
  have h2 : lwF b u i j = charge N * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖ := rfl
  rw [h2]
  calc charge N * |lwQc b u i j| ≤ charge N * (‖lwSc b u i j‖ * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖) :=
        mul_le_mul_of_nonneg_left h1 (lw_charge_nonneg N)
    _ = charge N * ‖coreForce (coreRadius b.δ N) b.σ (lwDx b u i j)‖ * ‖lwSc b u i j‖ := by ring

/-! ### Nonnegativity of the summands -/

theorem lwFar_nonneg (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) :
    0 ≤ lwFar b es ab u i j := by
  unfold lwFar
  split_ifs
  · exact mul_nonneg (lw_lwF_nonneg _ _ _ _) (norm_nonneg _)
  · exact le_rfl
  · exact le_rfl

theorem lwMix_nonneg (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) :
    0 ≤ lwMix b es u i j := by
  unfold lwMix
  split_ifs
  · exact lw_lwF_nonneg _ _ _ _
  · exact le_rfl

theorem lwSm_nonneg (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) :
    0 ≤ lwSm b es ab u i j := by
  unfold lwSm pairAbs
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem lwCr_nonneg (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) :
    0 ≤ lwCr b es ab u i j := by
  unfold lwCr pairAbs
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem lwGr_nonneg (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) (i j : Fin N) :
    0 ≤ lwGr b es ab u i j := by
  unfold lwGr pairAbs
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl


/-! ### Reindexing the sums of the plan over ordered pairs -/

theorem largeSlice_eq (χ : ℝ → ℝ) (b : PhysicalBlock N) (ab : ℝ × ℝ) (u : ℝ) :
    largeSlice χ b ab (b.t₀+u) = charge N * ∑ i, ∑ j,
      (if i ∈ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then lwQn χ b u i j else 0) := by
  unfold largeSlice
  congr 1
  rw [sum_mem_ite (stepL b ab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Finset.sum_filter, sum_mem_ite (stepComp b ab i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ stepComp b ab i <;> by_cases hij : i < j <;> simp [hi, hj, hij, lwQn, lwSc, lwDx, pairScore, blockPath]
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]

theorem lw_inner_smul_comm (r : ℝ) (x y : Pos) : inner ℝ (r • x) y = r * inner ℝ y x := by
  rw [real_inner_smul_left, real_inner_comm]

theorem signedSlice_eq (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) :
    signedSlice b es u = charge N * ∑ i, ∑ j,
      (if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0) := by
  unfold signedSlice
  rw [Finset.mul_sum]
  rw [sum_mem_ite (blockActive b es u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Finset.sum_filter, sum_mem_ite (blockActive b es u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ blockActive b es u <;> by_cases hij : i < j <;>
      simp [hi, hj, hij, lwQc, lwSc, lwDx, blockPath, lw_inner_smul_comm]
  · simp [hi]

theorem sum_nested_filter (S : Finset (Fin N)) (g : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g i j =
      ∑ i, ∑ j, if (i ∈ S ∧ j ∈ S) ∧ i < j then g i j else 0 := by
  rw [sum_mem_ite S]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Finset.sum_filter, sum_mem_ite S]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> by_cases hij : i < j <;> simp [hi, hj, hij]
  · symm
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]

theorem farSlice_eq (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) :
    farSlice b es ab u = ∑ i, ∑ j, lwFar b es ab u i j := by
  unfold farSlice lwFar
  rw [sum_nested_filter (stepL b ab ∪ blockActive b es u)]
  rfl

theorem smallSlice_eq (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) :
    smallSlice b es ab u = ∑ i, ∑ j, lwSm b es ab u i j := by
  unfold smallSlice lwSm
  rw [sum_mem_ite (blockActive b es u \ stepL b ab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · have hi' : i ∈ blockActive b es u ∧ i ∉ stepL b ab := Finset.mem_sdiff.mp hi
    rw [Finset.sum_filter, sum_mem_ite (stepComp b ab i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ stepComp b ab i <;> by_cases hij : i < j <;>
      simp [hi', hj, hij]
  · have hn : ¬(i ∈ blockActive b es u ∧ i ∉ stepL b ab) := fun h => hi (Finset.mem_sdiff.mpr h)
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h2
    · exact absurd ⟨h2.1, h2.2.1⟩ hn
    · rfl

theorem mixedSlice_eq (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) :
    mixedSlice b es u = ∑ i, ∑ j, lwMix b es u i j := by
  unfold mixedSlice lwMix
  rw [sum_mem_ite (blockActive b es u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hi, lwF]
  · simp [hi]


theorem crossSlice_eq (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) :
    crossSlice b es ab u = ∑ i, ∑ j, lwCr b es ab u i j := by
  unfold crossSlice lwCr
  rw [sum_mem_ite (stepL b ab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ stepL b ab
  · rw [if_pos hi]
    by_cases hA : i ∈ blockActive b es u
    · rw [if_pos hA]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [if_neg (fun h => h.2.1 hA)]
    · rw [if_neg hA, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hc : j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
          pairDist (blockPath b u) i j ≤ groupRadius N
      · rw [if_pos hc, if_pos ⟨hi, hA, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
  · rw [if_neg hi]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => hi h.1)]

theorem groupSlice_eq (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) :
    groupSlice b es ab u = ∑ i, ∑ j, lwGr b es ab u i j := by
  unfold groupSlice lwGr
  rw [sum_mem_ite (stepL b ab)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ stepL b ab
  · rw [if_pos hi]
    by_cases hA : i ∈ blockActive b es u
    · rw [if_pos hA]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [if_neg (fun h => h.2.1 hA)]
    · rw [if_neg hA, sum_mem_ite ((launchGroup b.δ (blockInitial b) i).erase i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j ∈ launchGroup b.δ (blockInitial b) i ∧ j ≠ i
      · rw [if_pos (Finset.mem_erase.mpr ⟨h.2, h.1⟩), if_pos ⟨hi, hA, h.1, h.2⟩]
      · rw [if_neg (fun h' => h ⟨(Finset.mem_erase.mp h').2, (Finset.mem_erase.mp h').1⟩),
          if_neg (fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩)]
  · rw [if_neg hi]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => hi h.1)]

theorem lw_pair_sum_le (m : Fin N → Fin N → ℝ) (hm : ∀ i j, 0 ≤ m i j) :
    ∑ i, ∑ j, (if i < j then m i j + m j i else 0) ≤ ∑ i, ∑ j, m i j := by
  have hB : ∑ i, ∑ j, (if i < j then m j i else 0) = ∑ i, ∑ j, (if j < i then m i j else 0) := by
    rw [Finset.sum_comm]
  have h1 : ∑ i, ∑ j, (if i < j then m i j + m j i else 0) =
      ∑ i, ∑ j, (if i < j then m i j else 0) + ∑ i, ∑ j, (if i < j then m j i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · have : ¬ j < i := not_lt.mpr h.le
    simp [h, this]
  · simpa using hm i i
  · have : ¬ i < j := not_lt.mpr h.le
    simp [h, this]

theorem lw_one_le_logScale (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith [Real.exp_one_lt_d9]


/-! ### Pointwise bound -/

theorem lw_pointwise (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (ab : ℝ × ℝ) (u : ℝ) (Cs : ℝ) (hCs : 0 ≤ Cs) (hR : stepSide b.tuning N ≤ radiusR b.δ N)
    (hgR : stepSide b.tuning N ≤ groupRadius N) (hRpos : 0 < radiusR b.δ N)
    (hpr : ∀ i j, pairAbs b u i j ≤ Cs * lwF b u i j)
    (hnr : ∀ i j, pairDist (blockPath b u) i j ≤ stepSide b.tuning N → j ∈ stepComp b ab i) (i j : Fin N) :
    charge N * |(if i ∈ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then lwQn χ b u i j else 0) -
        (if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0)| ≤
      2 * lwFar b es ab u i j + Cs * (if i < j then lwMix b es u i j + lwMix b es u j i else 0) +
        lwSm b es ab u i j + lwCr b es ab u i j + lwGr b es ab u i j := by
  have hc := lw_charge_nonneg N
  have h0 := lwFar_nonneg b es ab u i j
  have h1 := lwSm_nonneg b es ab u i j
  have h2 := lwCr_nonneg b es ab u i j
  have h3 := lwGr_nonneg b es ab u i j
  have hX : 0 ≤ lwMix b es u i j + lwMix b es u j i :=
    add_nonneg (lwMix_nonneg _ _ _ _ _) (lwMix_nonneg _ _ _ _ _)
  by_cases hij : i < j
  · rw [if_pos hij]
    have hCX : 0 ≤ Cs * (lwMix b es u i j + lwMix b es u j i) := mul_nonneg hCs hX
    by_cases hP : i ∈ stepL b ab ∧ j ∈ stepComp b ab i
    · have hjL := stepL_closed b ab i j hP.1 hP.2
      rw [if_pos ⟨hP.1, hP.2, hij⟩]
      by_cases hQ : i ∈ blockActive b es u ∧ j ∈ blockActive b es u
      · rw [if_pos ⟨hQ.1, hQ.2, hij⟩]
        by_cases hnear : pairDist (blockPath b u) i j < stepSide b.tuning N
        · have hx : ‖lwDx b u i j‖ ≤ radiusR b.δ N := (le_of_lt hnear).trans hR
          have heq : lwQn χ b u i j = lwQc b u i j := by
            unfold lwQn lwQc
            rw [lw_nearForce_eq_core (N := N) χ hχ b.δ b.σ _ hx hRpos]
          rw [heq, sub_self, abs_zero, mul_zero]
          linarith
        · have hfar : stepSide b.tuning N ≤ pairDist (blockPath b u) i j := not_lt.mp hnear
          have hFa : lwFar b es ab u i j = lwF b u i j * ‖lwSc b u i j‖ := by
            unfold lwFar
            rw [if_pos ⟨⟨Finset.mem_union_left _ hP.1, Finset.mem_union_left _ hjL⟩, hij⟩, if_pos hfar]
          have hq1 := lwQn_bound χ hχ b u i j
          have hq2 := lwQc_bound b u i j
          have hsub : charge N * |lwQn χ b u i j - lwQc b u i j| ≤
              charge N * |lwQn χ b u i j| + charge N * |lwQc b u i j| := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (abs_sub _ _) hc
          linarith
      · rw [if_neg (fun h => hQ ⟨h.1, h.2.1⟩), sub_zero]
        by_cases hnear : pairDist (blockPath b u) i j < stepSide b.tuning N
        · have hx : ‖lwDx b u i j‖ ≤ radiusR b.δ N := (le_of_lt hnear).trans hR
          have heq : lwQn χ b u i j = lwQc b u i j := by
            unfold lwQn lwQc
            rw [lw_nearForce_eq_core (N := N) χ hχ b.δ b.σ _ hx hRpos]
          rw [heq, ← lw_pairAbs_eq]
          have hpa := hpr i j
          by_cases hA : i ∈ blockActive b es u
          · have hB : j ∉ blockActive b es u := fun h => hQ ⟨hA, h⟩
            have hmix : lwMix b es u i j = lwF b u i j := by
              unfold lwMix
              rw [if_pos ⟨hA, hB, hnear.le.trans hgR⟩]
            have hMj := lwMix_nonneg b es u j i
            have hle : Cs * lwF b u i j ≤ Cs * (lwMix b es u i j + lwMix b es u j i) := by
              rw [← hmix]
              exact mul_le_mul_of_nonneg_left (by linarith) hCs
            linarith
          · by_cases hB : j ∈ blockActive b es u
            · have hmix : lwMix b es u j i = lwF b u i j := by
                unfold lwMix
                rw [if_pos ⟨hB, hA, by rw [lw_pairDist_symm]; exact hnear.le.trans hgR⟩]
                exact lwF_symm b u i j
              have hMi := lwMix_nonneg b es u i j
              have hle : Cs * lwF b u i j ≤ Cs * (lwMix b es u i j + lwMix b es u j i) := by
                rw [← hmix]
                exact mul_le_mul_of_nonneg_left (by linarith) hCs
              linarith
            · by_cases hs : sameLaunchGroup b.δ (blockInitial b) i j
              · have hmem : j ∈ launchGroup b.δ (blockInitial b) i := by
                  unfold launchGroup
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
                have hg : lwGr b es ab u i j = pairAbs b u i j := by
                  unfold lwGr
                  rw [if_pos ⟨hP.1, hA, hmem, (ne_of_lt hij).symm⟩]
                linarith
              · have hcr : lwCr b es ab u i j = pairAbs b u i j := by
                  unfold lwCr
                  rw [if_pos ⟨hP.1, hA, hB, hs, hnear.le.trans hgR⟩]
                linarith
        · have hfar : stepSide b.tuning N ≤ pairDist (blockPath b u) i j := not_lt.mp hnear
          have hFa : lwFar b es ab u i j = lwF b u i j * ‖lwSc b u i j‖ := by
            unfold lwFar
            rw [if_pos ⟨⟨Finset.mem_union_left _ hP.1, Finset.mem_union_left _ hjL⟩, hij⟩, if_pos hfar]
          have hq1 := lwQn_bound χ hχ b u i j
          linarith
    · rw [if_neg (fun h => hP ⟨h.1, h.2.1⟩), zero_sub]
      by_cases hQ : i ∈ blockActive b es u ∧ j ∈ blockActive b es u
      · rw [if_pos ⟨hQ.1, hQ.2, hij⟩, abs_neg, ← lw_pairAbs_eq]
        by_cases hnear : pairDist (blockPath b u) i j < stepSide b.tuning N
        · have hcj := hnr i j hnear.le
          have hiL : i ∉ stepL b ab := fun h => hP ⟨h, hcj⟩
          have hsm : lwSm b es ab u i j = pairAbs b u i j := by
            unfold lwSm
            rw [if_pos ⟨hQ.1, hiL, hcj, hij⟩]
          linarith
        · have hfar : stepSide b.tuning N ≤ pairDist (blockPath b u) i j := not_lt.mp hnear
          have hFa : lwFar b es ab u i j = lwF b u i j * ‖lwSc b u i j‖ := by
            unfold lwFar
            rw [if_pos ⟨⟨Finset.mem_union_right _ hQ.1, Finset.mem_union_right _ hQ.2⟩, hij⟩, if_pos hfar]
          have hq := lwQc_bound b u i j
          rw [← lw_pairAbs_eq] at hq
          linarith
      · rw [if_neg (fun h => hQ ⟨h.1, h.2.1⟩), neg_zero, abs_zero, mul_zero]
        linarith
  · have hz1 : (if i ∈ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then lwQn χ b u i j else 0) = 0 :=
      if_neg (fun h => hij h.2.2)
    have hz2 : (if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0) = 0 :=
      if_neg (fun h => hij h.2.2)
    rw [hz1, hz2, sub_self, abs_zero, mul_zero, if_neg hij]
    simp only [mul_zero, add_zero]
    linarith


/-! ### The decomposition (LW2-6) -/

/-- (LW2-6) (CORRECTED 2026-12-24, found by W1: `stepSide ≤ radiusR` is a hypothesis, since `b.δ` is arbitrary and `N₀` cannot depend on it.) Pointwise decomposition (pure bookkeeping of finite sums, no estimates): for `N ≥ N₀` (so that `d = c₀ D ≤ gR` and `d < R = radiusR`, hence `nearForce x = coreForce x` for `‖x‖ ≤ d`), `u ∈ [ab.1-t₀, ab.2-t₀] ∩ [0,len]`:
`|largeSlice χ b ab (t₀+u) - signedSlice b es u| ≤ 2 farSlice + Cs mixedSlice + smallSlice + crossSlice + groupSlice`, `Cs` of LW2-5 (a). -/
theorem slice_decomposition (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cdata cdata : ℝ) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)), b.tuning = tuning → RepulsiveData T pad Cdata cdata b.f →
      stepSide b.tuning N ≤ radiusR b.δ N → 0 < b.σ → b.σ < 1 → b.initial ∈ goodInitial b.δ b.σ → ∀ ab : ℝ × ℝ, ∀ u ∈ Icc (ab.1 - b.t₀) (ab.2 - b.t₀), b.t₀ + u ∈ paddedWindow T pad → ab.1 ≤ ab.2 →
        |largeSlice χ b ab (b.t₀+u) - signedSlice b es u| ≤
          2 * farSlice b es ab u + Cs * mixedSlice b es u + smallSlice b es ab u + crossSlice b es ab u + groupSlice b es ab u := by
  obtain ⟨Cs, hCs, hpair⟩ := pair_abs_facts T pad Cdata cdata
  refine ⟨Cs, hCs, 2, fun N hN b es hbt hdata hR hσ0 hσ1 _hgood ab u hu hpad _hab => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hvalid : b.tuning.Valid := hbt ▸ ht
  have hD : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos hNr _
  have hd : 0 < stepSide b.tuning N := mul_pos hvalid.1 hD
  have hdD : stepSide b.tuning N ≤ spacingD N := mul_le_of_le_one_left hD.le hvalid.2.1
  have hlog : 1 ≤ logScale N := lw_one_le_logScale hN
  have hgR : stepSide b.tuning N ≤ groupRadius N := by
    unfold groupRadius; exact hdD.trans (le_mul_of_one_le_left hD.le hlog)
  have hRpos : 0 < radiusR b.δ N := by unfold radiusR; exact Real.rpow_pos_of_pos hNr _
  have hmem : b.t₀ + u ∈ Icc ab.1 ab.2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hpr : ∀ i j, pairAbs b u i j ≤ Cs * lwF b u i j :=
    fun i j => (hpair N hN1 b hdata hσ0 hσ1 u hpad i j).1
  have hnr : ∀ i j, pairDist (blockPath b u) i j ≤ stepSide b.tuning N → j ∈ stepComp b ab i := by
    intro i j hij
    rw [mem_stepComp_iff]
    exact near_same_component (fun s => particleFlow b.δ b.σ s b.initial) ab.1 ab.2 _ hd (b.t₀+u) hmem i j hij
  have hc := lw_charge_nonneg N
  rw [largeSlice_eq χ b ab u, signedSlice_eq b es u, farSlice_eq, mixedSlice_eq, smallSlice_eq,
    crossSlice_eq, groupSlice_eq]
  have hEq : charge N * ∑ i, ∑ j, (if i ∈ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then lwQn χ b u i j else 0) - charge N * ∑ i, ∑ j, (if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0) =
      ∑ i, ∑ j, charge N * ((if i ∈ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then lwQn χ b u i j else 0) - (if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0)) := by
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hpt : ∀ i j : Fin N, |charge N * ((if i ∈ stepL b ab ∧ j ∈ stepComp b ab i ∧ i < j then lwQn χ b u i j else 0) - (if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0))| ≤ (2 * lwFar b es ab u i j + Cs * (if i < j then lwMix b es u i j + lwMix b es u j i else 0) + lwSm b es ab u i j + lwCr b es ab u i j + lwGr b es ab u i j) := by
    intro i j
    rw [abs_mul, abs_of_nonneg hc]
    exact lw_pointwise χ hχ b es ab u Cs hCs.le hR hgR hRpos hpr hnr i j
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j) ?_
  · have hpm : Cs * ∑ i, ∑ j, (if i < j then lwMix b es u i j + lwMix b es u j i else 0) ≤
        Cs * ∑ i, ∑ j, lwMix b es u i j :=
      mul_le_mul_of_nonneg_left (lw_pair_sum_le (fun i j => lwMix b es u i j)
        (fun i j => lwMix_nonneg b es u i j)) hCs.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hpm]

end RepulsiveChaos.BlockTestSplit
