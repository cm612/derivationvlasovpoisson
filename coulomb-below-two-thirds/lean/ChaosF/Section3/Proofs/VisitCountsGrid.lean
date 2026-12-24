module

public import ChaosF.Section3.Proofs.VisitTwo

/-! # Finite grids of visit tests (for `visit_counts`)

Grids of positions in `Pos = EuclideanSpace ℝ (Fin 3)` and of reals, with polynomial cardinality, and the finite
family `vc_Gam` of grid tests (reference paths and straight paths) which are `Ok`.  The approximation of an
`Ok` test by a grid test is in `VisitCountsDisc`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The grid point with integer coordinates `j` at mesh `ε`. -/
noncomputable def vc_pt (ε : ℝ) (j : Fin 3 → ℤ) : Pos :=
  WithLp.toLp 2 (fun i => ε * (j i : ℝ))

/-- Positions of the grid of mesh `ε` with coordinates in `[-n, n]`. -/
noncomputable def vc_vgrid (ε : ℝ) (n : ℕ) : Finset Pos :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n).image (vc_pt ε)

lemma vc_vgrid_card (ε : ℝ) (n : ℕ) : (vc_vgrid ε n).card ≤ (2 * n + 1) ^ 3 := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset]
  have hc : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  simp [hc]

/-- Every position of norm at most `R` is within `ε` of the grid `vc_vgrid ε (⌈R/ε⌉₊ + 1)`. -/
lemma vc_vgrid_approx {ε R : ℝ} (hε : 0 < ε) {x : Pos} (hx : ‖x‖ ≤ R) :
    ∃ g ∈ vc_vgrid ε (⌈R / ε⌉₊ + 1), ‖x - g‖ ≤ ε := by
  set n : ℕ := ⌈R / ε⌉₊ + 1 with hn
  have hround : ∀ i : Fin 3, |((round (x i / ε) : ℤ) : ℝ)| ≤ (n : ℝ) := by
    intro i
    have h1 : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx
    have h2 : |x i / ε| ≤ R / ε := by
      rw [abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right h1 hε.le
    have h3 := abs_sub_round (x i / ε)
    have h4 : (R / ε) ≤ (⌈R / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h5 : |((round (x i / ε) : ℤ) : ℝ)| ≤ |x i / ε| + 1 / 2 := by
      have h8 := abs_sub_abs_le_abs_sub ((round (x i / ε) : ℤ) : ℝ) (x i / ε)
      rw [abs_sub_comm] at h3
      linarith
    have h7 : (n : ℝ) = (⌈R / ε⌉₊ : ℝ) + 1 := by rw [hn]; push_cast; ring
    linarith
  set j : Fin 3 → ℤ := fun i => round (x i / ε) with hj
  have hmem : j ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(n : ℤ)) n := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have := hround i
    have hab := abs_le.1 this
    constructor
    · have : (-(n : ℤ) : ℝ) ≤ ((round (x i / ε) : ℤ) : ℝ) := by push_cast; linarith [hab.1]
      exact_mod_cast this
    · have : ((round (x i / ε) : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith [hab.2]
      exact_mod_cast this
  refine ⟨vc_pt ε j, Finset.mem_image_of_mem _ hmem, ?_⟩
  have hcoord : ∀ i : Fin 3, ‖(x - vc_pt ε j) i‖ ^ 2 ≤ ε ^ 2 / 4 := by
    intro i
    have h := abs_sub_round (x i / ε)
    have he : (x - vc_pt ε j) i = ε * (x i / ε - (round (x i / ε) : ℤ)) := by
      simp only [PiLp.sub_apply, vc_pt, hj]
      field_simp
    rw [he, Real.norm_eq_abs, sq_abs, mul_pow]
    have ht : (x i / ε - ((round (x i / ε) : ℤ) : ℝ)) ^ 2 ≤ 1 / 4 := by
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at h'
      norm_num at h'
      linarith
    have := mul_le_mul_of_nonneg_left ht (sq_nonneg ε)
    linarith
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(x - vc_pt ε j) i‖ ^ 2 ≤ ε ^ 2 := by
    rw [Fin.sum_univ_three]
    linarith [hcoord 0, hcoord 1, hcoord 2, sq_nonneg ε]
  calc Real.sqrt (∑ i, ‖(x - vc_pt ε j) i‖ ^ 2) ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ε := Real.sqrt_sq hε.le

/-- Real grid of mesh `ε` with `|j| ≤ n`, together with the top point `top`. -/
noncomputable def vc_rgrid (ε top : ℝ) (n : ℕ) : Finset ℝ :=
  insert top ((Finset.Icc (-(n : ℤ)) n).image fun j : ℤ => ε * (j : ℝ))

lemma vc_rgrid_card (ε top : ℝ) (n : ℕ) : (vc_rgrid ε top n).card ≤ 2 * n + 2 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have h := Finset.card_image_le (s := Finset.Icc (-(n : ℤ)) n) (f := fun j : ℤ => ε * (j : ℝ))
  rw [Int.card_Icc] at h
  omega

/-- Rounding down to the mesh: `ε ⌊x/ε⌋ ∈ [x - ε, x]`, a grid point when `|x| ≤ R`. -/
lemma vc_round_down {ε R : ℝ} (hε : 0 < ε) {x : ℝ} (hx : |x| ≤ R) :
    ∃ j : ℤ, |j| ≤ ((⌈R / ε⌉₊ + 1 : ℕ) : ℤ) ∧ ε * (j : ℝ) ≤ x ∧ x < ε * (j : ℝ) + ε := by
  set j := ⌊x / ε⌋ with hj
  refine ⟨j, ?_, ?_, ?_⟩
  · have h1 : x / ε ≤ R / ε := div_le_div_of_nonneg_right (le_abs_self x |>.trans hx) hε.le
    have h2 : -(R / ε) ≤ x / ε := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hx) hε.le
    have h3 : (j : ℝ) ≤ x / ε := Int.floor_le _
    have h4 : x / ε < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have h4' : (⌈R / ε⌉₊ : ℝ) ≥ R / ε := Nat.le_ceil _
    have hjabs : |(j : ℝ)| ≤ ((⌈R / ε⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast hjabs
  · have h3 : (j : ℝ) ≤ x / ε := Int.floor_le _
    rw [le_div_iff₀ hε] at h3
    linarith
  · have h4 : x / ε < (j : ℝ) + 1 := Int.lt_floor_add_one _
    rw [div_lt_iff₀ hε] at h4
    linarith

/-- Rounding up to the mesh: `ε ⌈x/ε⌉ ∈ [x, x + ε]`. -/
lemma vc_round_up {ε R : ℝ} (hε : 0 < ε) {x : ℝ} (hx : |x| ≤ R) :
    ∃ j : ℤ, |j| ≤ ((⌈R / ε⌉₊ + 1 : ℕ) : ℤ) ∧ x ≤ ε * (j : ℝ) ∧ ε * (j : ℝ) < x + ε := by
  set j := ⌈x / ε⌉ with hj
  refine ⟨j, ?_, ?_, ?_⟩
  · have h1 : x / ε ≤ R / ε := div_le_div_of_nonneg_right (le_abs_self x |>.trans hx) hε.le
    have h2 : -(R / ε) ≤ x / ε := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hx) hε.le
    have h3 : x / ε ≤ (j : ℝ) := Int.le_ceil _
    have h4 : (j : ℝ) < x / ε + 1 := Int.ceil_lt_add_one _
    have h4' : (⌈R / ε⌉₊ : ℝ) ≥ R / ε := Nat.le_ceil _
    have hjabs : |(j : ℝ)| ≤ ((⌈R / ε⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      rw [abs_le]; constructor <;> linarith
    exact_mod_cast hjabs
  · have h3 : x / ε ≤ (j : ℝ) := Int.le_ceil _
    rw [div_le_iff₀ hε] at h3
    linarith
  · have h4 : (j : ℝ) < x / ε + 1 := Int.ceil_lt_add_one _
    have : (j : ℝ) * ε < (x / ε + 1) * ε := mul_lt_mul_of_pos_right h4 hε
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
    linarith

/-- A test with a reference path, from grid data. -/
noncomputable def vc_testA (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (z : Phase) (s e B U : ℝ) : VisitTest :=
  ⟨fun u => ref φ t₀ u z, s, e - s, B, U⟩

/-- A test with a straight path, from grid data. -/
noncomputable def vc_testB (z : Phase) (s e B U : ℝ) : VisitTest :=
  ⟨fun u => (z.1 + u • z.2, z.2), s, e - s, B, U⟩

/-- The grid data: a position with its slab start, slab end, width and speed. -/
noncomputable def vc_P (ε top : ℝ) (n : ℕ) : Finset (Phase × ℝ × ℝ × ℝ × ℝ) :=
  (vc_vgrid ε n ×ˢ vc_vgrid ε n) ×ˢ
    (vc_rgrid ε top n ×ˢ vc_rgrid ε top n ×ˢ vc_rgrid ε top n ×ˢ vc_rgrid ε top n)

lemma vc_P_card (ε top : ℝ) (n : ℕ) :
    (vc_P ε top n).card ≤ ((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4 := by
  unfold vc_P
  simp only [Finset.card_product]
  have hz : (vc_vgrid ε n).card * (vc_vgrid ε n).card ≤ ((2 * n + 1) ^ 3) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (vc_vgrid_card ε n) (vc_vgrid_card ε n)
  have h := vc_rgrid_card ε top n
  have hr : (vc_rgrid ε top n).card * (vc_rgrid ε top n).card * (vc_rgrid ε top n).card *
      (vc_rgrid ε top n).card ≤ (2 * n + 2) ^ 4 := by
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h) h
    rw [show (2 * n + 2) ^ 4 = (2 * n + 2) * (2 * n + 2) * (2 * n + 2) * (2 * n + 2) by ring]
    exact h2
  calc (vc_vgrid ε n).card * (vc_vgrid ε n).card *
        ((vc_rgrid ε top n).card * ((vc_rgrid ε top n).card *
          ((vc_rgrid ε top n).card * (vc_rgrid ε top n).card)))
      = ((vc_vgrid ε n).card * (vc_vgrid ε n).card) *
          ((vc_rgrid ε top n).card * (vc_rgrid ε top n).card *
            (vc_rgrid ε top n).card * (vc_rgrid ε top n).card) := by ring
    _ ≤ ((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4 := Nat.mul_le_mul hz hr

/-- The finite family of grid tests: the `Ok` tests among the grid data (mesh `ε`, half-size `n`, slab top `top`). -/
noncomputable def vc_Gam (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (ε top : ℝ) (n : ℕ) : Finset VisitTest :=
  (((vc_P ε top n).image fun p => vc_testA φ t₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∪
    ((vc_P ε top n).image fun p => vc_testB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)).filter
    fun σ => σ.Ok φ t₀ N (m + 1)

lemma vc_Gam_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (ε top : ℝ) (n : ℕ) :
    (vc_Gam φ t₀ N m ε top n).card ≤ 2 * (((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4) := by
  unfold vc_Gam
  refine (Finset.card_filter_le _ _).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have hA := Finset.card_image_le (s := vc_P ε top n)
    (f := fun p => vc_testA φ t₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hB := Finset.card_image_le (s := vc_P ε top n)
    (f := fun p => vc_testB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hP := vc_P_card ε top n
  omega

end ChaosF.Proofs
