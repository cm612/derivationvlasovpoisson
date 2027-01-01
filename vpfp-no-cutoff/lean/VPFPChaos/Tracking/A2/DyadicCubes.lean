module

public import VPFPChaos.Tracking.A2.L1Operator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A2: a finite dyadic cube grid adapted to a box

For a natural `M > 0` we subdivide the box `[-M, M)^3` dyadically.  The file
contains the elementary geometry: measurability and volume of a cube, the
parent relation, disjointness of distinct cubes of a fixed level, and the
nesting property of cubes of different levels.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The side length of a level-`n` cube inside `[-M, M)^3`. -/
noncomputable def trkA2_cubeSide (M n : ℕ) : ℝ :=
  (2 * (M : ℝ)) / (2 : ℝ) ^ n

/-- The side length is positive when `M > 0`. -/
lemma trkA2_cubeSide_pos {M : ℕ} (hM : 0 < M) (n : ℕ) : 0 < trkA2_cubeSide M n := by
  unfold trkA2_cubeSide
  positivity

/-- Halving the side. -/
lemma trkA2_cubeSide_succ (M n : ℕ) :
    trkA2_cubeSide M (n + 1) = trkA2_cubeSide M n / 2 := by
  unfold trkA2_cubeSide
  rw [pow_succ]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]

/-- The outer box `[-M, M)^3`. -/
def trkA2_box (M : ℕ) : Set Pos :=
  {x : Pos | ∀ i : Fin 3, -((M : ℝ)) ≤ x i ∧ x i < (M : ℝ)}

/-- A level-`n` dyadic cube of the box `[-M, M)^3`, indexed by its position `k`. -/
noncomputable def trkA2_dyadicCube (M n : ℕ) (k : Fin 3 → Fin (2 ^ n)) : Set Pos :=
  {x : Pos | ∀ i : Fin 3,
    -((M : ℝ)) + ((k i : ℕ) : ℝ) * trkA2_cubeSide M n ≤ x i ∧
    x i < -((M : ℝ)) + (((k i : ℕ) : ℝ) + 1) * trkA2_cubeSide M n}

/-- Coordinate description as a box in `Fin 3 → ℝ`. -/
lemma trkA2_dyadicCube_eq_preimage (M n : ℕ) (k : Fin 3 → Fin (2 ^ n)) :
    trkA2_dyadicCube M n k =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 3 =>
        Ico (-((M : ℝ)) + ((k i : ℕ) : ℝ) * trkA2_cubeSide M n)
            (-((M : ℝ)) + (((k i : ℕ) : ℝ) + 1) * trkA2_cubeSide M n)) := by
  ext x
  simp only [trkA2_dyadicCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Ico]
  rfl

/-- The level-`0` cube is the whole box. -/
lemma trkA2_dyadicCube_zero (M : ℕ) (k : Fin 3 → Fin 1) :
    trkA2_dyadicCube M 0 k = trkA2_box M := by
  ext x
  simp only [trkA2_box, Set.mem_setOf_eq, trkA2_dyadicCube]
  have hk : ∀ i : Fin 3, (k i : ℕ) = 0 := by
    intro i
    have := (k i).isLt
    omega
  have hside : trkA2_cubeSide M 0 = 2 * (M : ℝ) := by
    unfold trkA2_cubeSide
    norm_num
  constructor
  · intro hx i
    have hi := hx i
    rw [hk i, hside] at hi
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at hi
    constructor <;> linarith [hi.1, hi.2]
  · intro hx i
    have hi := hx i
    rw [hk i, hside]
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    constructor <;> linarith [hi.1, hi.2]

/-- Measurability of a dyadic cube. -/
lemma trkA2_dyadicCube_measurable (M n : ℕ) (k : Fin 3 → Fin (2 ^ n)) :
    MeasurableSet (trkA2_dyadicCube M n k) := by
  rw [trkA2_dyadicCube_eq_preimage]
  have hmeas : Measurable (WithLp.ofLp : Pos → (Fin 3 → ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable
  refine hmeas (MeasurableSet.pi Set.countable_univ fun i _ => ?_)
  exact measurableSet_Ico

/-- Volume of a dyadic cube: `(side M n)^3`. -/
lemma trkA2_dyadicCube_volume {M : ℕ} (hM : 0 < M) (n : ℕ) (k : Fin 3 → Fin (2 ^ n)) :
    volume (trkA2_dyadicCube M n k) =
      ENNReal.ofReal ((trkA2_cubeSide M n) ^ 3) := by
  set s := trkA2_cubeSide M n with hsdef
  have hs : 0 ≤ s := (trkA2_cubeSide_pos hM n).le
  let a : Fin 3 → ℝ := fun i => -((M : ℝ)) + ((k i : ℕ) : ℝ) * s
  let b : Fin 3 → ℝ := fun i => -((M : ℝ)) + (((k i : ℕ) : ℝ) + 1) * s
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 => Ico (a i) (b i)
  have hS : MeasurableSet S :=
    MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ico)
  have hpre : trkA2_dyadicCube M n k = WithLp.ofLp ⁻¹' S := by
    rw [trkA2_dyadicCube_eq_preimage]
  have hmap := PiLp.volume_preserving_ofLp (Fin 3)
  have hmap_apply := Measure.map_apply hmap.measurable hS (μ := (volume : Measure Pos))
    (f := (WithLp.ofLp : Pos → (Fin 3 → ℝ)))
  rw [hmap.map_eq] at hmap_apply
  rw [hpre, ← hmap_apply]
  rw [Real.volume_pi_Ico]
  have hdiff : ∀ i : Fin 3, b i - a i = s := by
    intro i
    dsimp only [a, b]
    ring
  calc (∏ i : Fin 3, ENNReal.ofReal (b i - a i))
      = ∏ _i : Fin 3, ENNReal.ofReal s := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hdiff i]
    _ = ENNReal.ofReal s ^ (3 : ℕ) := by
        simp [Finset.prod_const, Fintype.card_fin]
    _ = ENNReal.ofReal (s ^ 3) := (ENNReal.ofReal_pow hs 3).symm

/-- Real volume of a dyadic cube. -/
lemma trkA2_dyadicCube_volume_toReal {M : ℕ} (hM : 0 < M) (n : ℕ)
    (k : Fin 3 → Fin (2 ^ n)) :
    (volume (trkA2_dyadicCube M n k)).toReal = (trkA2_cubeSide M n) ^ 3 := by
  rw [trkA2_dyadicCube_volume hM n k]
  have hs : 0 ≤ trkA2_cubeSide M n := (trkA2_cubeSide_pos hM n).le
  exact ENNReal.toReal_ofReal (pow_nonneg hs 3)

/-- Parent index: a level-`(n+1)` cube is contained in the level-`n` cube indexed by `k / 2`. -/
def trkA2_cubeParent (n : ℕ) (k : Fin 3 → Fin (2 ^ (n + 1))) :
    Fin 3 → Fin (2 ^ n) :=
  fun i => ⟨(k i : ℕ) / 2, by
    have hk : (k i : ℕ) < 2 * 2 ^ n := by
      calc (k i : ℕ) < 2 ^ (n + 1) := (k i).isLt
        _ = 2 * 2 ^ n := by rw [pow_succ]; ring
    exact Nat.div_lt_of_lt_mul hk⟩

/-- A level-`(n+1)` cube is contained in its parent level-`n` cube. -/
lemma trkA2_dyadicCube_subset_parent {M : ℕ} (hM : 0 < M) (n : ℕ)
    (k : Fin 3 → Fin (2 ^ (n + 1))) :
    trkA2_dyadicCube M (n + 1) k ⊆
      trkA2_dyadicCube M n (trkA2_cubeParent n k) := by
  intro x hx i
  have hxi := hx i
  set s := trkA2_cubeSide M (n + 1) with hsdef
  have hspos : 0 < s := trkA2_cubeSide_pos hM (n + 1)
  have hside : trkA2_cubeSide M n = 2 * s := by
    rw [hsdef, trkA2_cubeSide_succ]
    ring
  set K : ℕ := (k i : ℕ)
  set q : ℕ := K / 2
  have hlo : 2 * q ≤ K := by omega
  have hhi : K + 1 ≤ 2 * (q + 1) := by omega
  have hloR : ((2 * q : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhiR : ((K + 1 : ℕ) : ℝ) ≤ ((2 * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
  have hq_lo : ((q : ℕ) : ℝ) * trkA2_cubeSide M n = ((2 * q : ℕ) : ℝ) * s := by
    rw [hside]; push_cast; ring
  have hq_hi : (((q : ℕ) : ℝ) + 1) * trkA2_cubeSide M n =
      ((2 * (q + 1) : ℕ) : ℝ) * s := by
    rw [hside]; push_cast; ring
  have hlower : -((M : ℝ)) + ((q : ℕ) : ℝ) * trkA2_cubeSide M n ≤
      -((M : ℝ)) + ((K : ℕ) : ℝ) * s := by
    rw [hq_lo]
    have := mul_le_mul_of_nonneg_right hloR hspos.le
    linarith
  have hKchild : x i < -((M : ℝ)) + ((K + 1 : ℕ) : ℝ) * s := by
    have h2 := hxi.2
    have hcast : (((k i : ℕ) : ℝ) + 1) = ((K + 1 : ℕ) : ℝ) := by
      dsimp only [K]; norm_num
    rwa [hcast] at h2
  have hupper : -((M : ℝ)) + ((K + 1 : ℕ) : ℝ) * s ≤
      -((M : ℝ)) + (((q : ℕ) : ℝ) + 1) * trkA2_cubeSide M n := by
    rw [hq_hi]
    have := mul_le_mul_of_nonneg_right hhiR hspos.le
    linarith
  have hparentLo : ((trkA2_cubeParent n k i : ℕ) : ℝ) =
      ((q : ℕ) : ℝ) := by
    rfl
  have hparentHi : (((trkA2_cubeParent n k i : ℕ) : ℝ) + 1) =
      (((q : ℕ) : ℝ) + 1) := by
    rfl
  constructor
  · rw [hparentLo]
    exact le_trans hlower hxi.1
  · rw [hparentHi]
    exact lt_of_lt_of_le hKchild hupper

/-- Two level-`n` cubes with the same point have the same index. -/
lemma trkA2_dyadicCube_index_unique {M : ℕ} (hM : 0 < M) {n : ℕ}
    {k k' : Fin 3 → Fin (2 ^ n)} {x : Pos}
    (hx : x ∈ trkA2_dyadicCube M n k) (hx' : x ∈ trkA2_dyadicCube M n k') :
    k = k' := by
  have hs : 0 < trkA2_cubeSide M n := trkA2_cubeSide_pos hM n
  funext i
  apply Fin.ext
  have h1 := hx i
  have h2 := hx' i
  by_contra hne
  have hKne : (k i : ℕ) ≠ (k' i : ℕ) := hne
  rcases lt_or_gt_of_ne hKne with hlt | hgt
  · have hle : ((k i : ℕ) + 1) ≤ (k' i : ℕ) := Nat.succ_le_of_lt hlt
    have hleR : (((k i : ℕ) : ℝ) + 1) ≤ ((k' i : ℕ) : ℝ) := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hleR hs.le
    nlinarith [h1.2, h2.1]
  · have hle : ((k' i : ℕ) + 1) ≤ (k i : ℕ) := Nat.succ_le_of_lt hgt
    have hleR : (((k' i : ℕ) : ℝ) + 1) ≤ ((k i : ℕ) : ℝ) := by exact_mod_cast hle
    have hmul := mul_le_mul_of_nonneg_right hleR hs.le
    nlinarith [h1.1, h2.2]

/-- Distinct cubes of the same level are disjoint. -/
lemma trkA2_dyadicCube_disjoint_of_ne {M : ℕ} (hM : 0 < M) {n : ℕ}
    {k k' : Fin 3 → Fin (2 ^ n)} (hne : k ≠ k') :
    Disjoint (trkA2_dyadicCube M n k) (trkA2_dyadicCube M n k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hne (trkA2_dyadicCube_index_unique hM hx hx')

/-- Dyadic nesting: if a finer cube intersects a coarser cube, the finer cube is contained
in the coarser one. -/
lemma trkA2_dyadicCube_subset_of_inter {M : ℕ} (hM : 0 < M) {n m : ℕ} (hnm : n ≤ m)
    {k : Fin 3 → Fin (2 ^ n)} {k' : Fin 3 → Fin (2 ^ m)}
    (h : (trkA2_dyadicCube M m k' ∩ trkA2_dyadicCube M n k).Nonempty) :
    trkA2_dyadicCube M m k' ⊆ trkA2_dyadicCube M n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have aux : ∀ (d : ℕ) (k : Fin 3 → Fin (2 ^ n)) (k' : Fin 3 → Fin (2 ^ (n + d))),
      (trkA2_dyadicCube M (n + d) k' ∩ trkA2_dyadicCube M n k).Nonempty →
        trkA2_dyadicCube M (n + d) k' ⊆ trkA2_dyadicCube M n k := by
    intro d
    induction d with
    | zero =>
      intro k k' h
      obtain ⟨x, hx, hx'⟩ := h
      have hk := trkA2_dyadicCube_index_unique hM hx hx'
      subst hk
      exact subset_rfl
    | succ d ih =>
      intro k k' h
      obtain ⟨x, hx, hx'⟩ := h
      have hxpar : x ∈ trkA2_dyadicCube M (n + d) (trkA2_cubeParent (n + d) k') :=
        trkA2_dyadicCube_subset_parent hM (n + d) k' hx
      have hprev : (trkA2_dyadicCube M (n + d) (trkA2_cubeParent (n + d) k') ∩
          trkA2_dyadicCube M n k).Nonempty := ⟨x, hxpar, hx'⟩
      have hsub := ih k (trkA2_cubeParent (n + d) k') hprev
      exact (trkA2_dyadicCube_subset_parent hM (n + d) k').trans hsub
  exact aux d k k' h

/-- Cube type at levels `0, …, N` inside a box. -/
abbrev trkA2_Cube (N : ℕ) :=
  Σ n : Fin (N + 1), (Fin 3 → Fin (2 ^ (n : ℕ)))

/-- The set of a cube of type `trkA2_Cube N`. -/
noncomputable def trkA2_Cube.set (M : ℕ) {N : ℕ} (c : trkA2_Cube N) : Set Pos :=
  trkA2_dyadicCube M (c.1 : ℕ) c.2

/-- The level of a cube of type `trkA2_Cube N`. -/
def trkA2_Cube.level {N : ℕ} (c : trkA2_Cube N) : ℕ := (c.1 : ℕ)

end VPFPChaos.Tracking.A2
