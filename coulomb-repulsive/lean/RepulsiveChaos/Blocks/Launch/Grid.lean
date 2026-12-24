module
public import RepulsiveChaos.Blocks.Launch.Omit

/-! Grid reduction for the launch group test (blueprint BLOCKS-PROOFS, LG5). Deterministic:
a finite grid of spatial mesh `groupRadius N` and time mesh `groupRadius N/(8N)` approximates any
`(u, x)` with `u ∈ [0,H]` up to `11 groupRadius N`. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- The spatial lattice point `r·k` in `ℝ³`. -/
noncomputable def gridPos (r : ℝ) (k : Fin 3 → ℤ) : Pos :=
  !₂[r * (k 0 : ℝ), r * (k 1 : ℝ), r * (k 2 : ℝ)]

lemma two_le_N_mul_groupRadius {N : ℕ} (hN : 2 ≤ N) : 2 ≤ (N:ℝ) * groupRadius N := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ((N:ℝ)^(-1/3:ℝ))^3 = (N:ℝ)^(-1:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hy3 : ((N:ℝ) * spacingD N)^3 = (N:ℝ)^2 := by
    rw [spacingD, mul_pow, h1, Real.rpow_neg_one]
    field_simp
  have hy0 : 0 ≤ (N:ℝ) * spacingD N := by
    unfold spacingD; positivity
  have hy32 : 3/2 ≤ (N:ℝ) * spacingD N := by
    by_contra h
    push Not at h
    have h4 : (4:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    have : ((N:ℝ) * spacingD N)^3 < (3/2)^3 :=
      pow_lt_pow_left₀ h hy0 (by norm_num)
    nlinarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hlogN : 2 * Real.log 2 ≤ logScale N := by
    unfold logScale
    rw [← hlog4]
    exact Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hr : (N:ℝ) * groupRadius N = logScale N * ((N:ℝ) * spacingD N) := by
    unfold groupRadius; ring
  rw [hr]
  nlinarith

lemma floor_round_abs (y : ℝ) : |y - (⌊y + 1/2⌋ : ℝ)| ≤ 1/2 := by
  have h1 := Int.floor_le (y + 1/2)
  have h2 := Int.lt_floor_add_one (y + 1/2)
  rw [abs_le]
  constructor <;> linarith

/-- Nearest lattice point: the rounding error is at most `7/8 r` in `ℝ³`. -/
lemma grid_round {r : ℝ} (hr : 0 < r) (x : Pos) :
    ‖x - gridPos r (fun j => ⌊x j / r + 1/2⌋)‖ ≤ 7/8 * r := by
  have hc : ∀ j : Fin 3, (x j - r * (⌊x j / r + 1/2⌋ : ℝ))^2 ≤ (r/2)^2 := by
    intro j
    have h := floor_round_abs (x j / r)
    have e : x j - r * (⌊x j / r + 1/2⌋ : ℝ) = r * (x j / r - (⌊x j / r + 1/2⌋ : ℝ)) := by
      field_simp
    rw [e, mul_pow]
    have h2 : (x j / r - (⌊x j / r + 1/2⌋ : ℝ))^2 ≤ (1/2)^2 := by
      have := sq_abs (x j / r - (⌊x j / r + 1/2⌋ : ℝ))
      nlinarith [abs_nonneg (x j / r - (⌊x j / r + 1/2⌋ : ℝ))]
    nlinarith [sq_nonneg r]
  have hsum : ‖x - gridPos r (fun j => ⌊x j / r + 1/2⌋)‖^2 ≤ (7/8 * r)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp [gridPos]
    nlinarith [hc 0, hc 1, hc 2, sq_nonneg r]
  have hnn : 0 ≤ ‖x - gridPos r (fun j => ⌊x j / r + 1/2⌋)‖ := norm_nonneg _
  nlinarith [hsum, hnn, hr]

/-- Time rounding: `t = min(⌈u/m⌉ m, H)` lies in `[0,H]`, is within `m` of `u`, and its index is `≤ ⌈H/m⌉`. -/
lemma time_round {u H m : ℝ} (hm : 0 < m) (hu0 : 0 ≤ u) (huH : u ≤ H) :
    ⌈u/m⌉₊ ≤ ⌈H/m⌉₊ ∧ 0 ≤ min ((⌈u/m⌉₊:ℝ)*m) H ∧ min ((⌈u/m⌉₊:ℝ)*m) H ≤ H ∧
      |min ((⌈u/m⌉₊:ℝ)*m) H - u| ≤ m := by
  have hH0 : 0 ≤ H := le_trans hu0 huH
  have hc1 : u/m ≤ (⌈u/m⌉₊:ℝ) := Nat.le_ceil _
  have hc2 : (⌈u/m⌉₊:ℝ) < u/m + 1 := Nat.ceil_lt_add_one (div_nonneg hu0 hm.le)
  have ha1 : u ≤ (⌈u/m⌉₊:ℝ)*m := by
    have := mul_le_mul_of_nonneg_right hc1 hm.le
    rwa [div_mul_cancel₀ _ hm.ne'] at this
  have ha2 : (⌈u/m⌉₊:ℝ)*m < u + m := by
    have := mul_lt_mul_of_pos_right hc2 hm
    rwa [add_mul, div_mul_cancel₀ _ hm.ne', one_mul] at this
  refine ⟨Nat.ceil_mono (div_le_div_of_nonneg_right huH hm.le), ?_, min_le_right _ _, ?_⟩
  · exact le_min (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈u/m⌉₊]) hH0
  · rcases le_total ((⌈u/m⌉₊:ℝ)*m) H with h | h
    · rw [min_eq_left h, abs_le]; constructor <;> linarith
    · rw [min_eq_right h, abs_le]; constructor <;> linarith

lemma poly_grid_bound {n : ℝ} (hn : 2 ≤ n) :
    (4*n^2+2) * (2*n^2+23)^3 ≤ n^20 := by
  have hn2 : 4 ≤ n^2 := by nlinarith
  have hA : 4*n^2+2 ≤ 5*n^2 := by linarith
  have hBc : 2*n^2+23 ≤ 9*n^2 := by linarith
  have hB3 : (2*n^2+23)^3 ≤ (9*n^2)^3 :=
    pow_le_pow_left₀ (by positivity) hBc 3
  have h12 : (2:ℝ)^12 ≤ n^12 := pow_le_pow_left₀ (by norm_num) hn 12
  calc (4*n^2+2) * (2*n^2+23)^3 ≤ (5*n^2) * (9*n^2)^3 :=
        mul_le_mul hA hB3 (by positivity) (by positivity)
    _ = 3645 * n^8 := by ring
    _ ≤ n^12 * n^8 := mul_le_mul_of_nonneg_right (by norm_num at h12; linarith) (by positivity)
    _ = n^20 := by ring

/-- (LG5) Grid reduction (deterministic): if `‖Z_i‖+‖v_i‖ ≤ N` for all `i`, the count of labels with `‖freePosition Z u i - x‖ ≤ 10 gR` at an ARBITRARY `(u,x)` with `u ∈ [0,H]`
is at most the count with `‖freePosition Z u' i - x'‖ ≤ 11 gR` at a point `(u',x')` of the grid `u' ∈ (gR/(2N)) ℤ ∩ [0,H]`, `x' ∈ (gR/(2N)) ℤ³ ∩ [-3N², 3N²]³`; the grid has `≤ N^C` points. -/
theorem ball_grid_reduction {N : ℕ} (hN : 2 ≤ N) (Z : Config N) (hZ : ∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) (δ : ℝ) :
    ∃ G : Finset (ℝ × Pos), (G.card:ℝ) ≤ (N:ℝ)^20 ∧ ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ∃ g ∈ G, g.1 ∈ Icc 0 (blockH N) ∧
      ∀ S : Finset (Fin N), (∀ i ∈ S, ‖freePosition Z u i-x‖ ≤ 10*groupRadius N) →
        ∀ i ∈ S, ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNr := two_le_N_mul_groupRadius hN
  have hr : 0 < groupRadius N := by
    have hpos : (0:ℝ) < N := by linarith
    have hlog : 0 < logScale N := Real.log_pos (by linarith)
    have hsp : 0 < spacingD N := Real.rpow_pos_of_pos hpos _
    unfold groupRadius
    exact mul_pos hlog hsp
  have hsp1 : spacingD N ≤ 1 := by
    unfold spacingD
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hH1 : blockH N ≤ 1 := by
    unfold blockH
    calc Real.sqrt (spacingD N) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsp1
      _ = 1 := Real.sqrt_one
  set r := groupRadius N with hr_def
  set H := blockH N with hH_def
  set m : ℝ := r / (8*N) with hm_def
  have hm : 0 < m := div_pos hr (by linarith)
  set B : ℕ := N^2 + 11 with hB
  have hB' : (B:ℝ) = (N:ℝ)^2 + 11 := by rw [hB]; push_cast; ring
  set J : ℕ := ⌈H/m⌉₊ with hJ
  set G : Finset (ℝ × Pos) :=
    ((Finset.range (J+1)) ×ˢ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(B:ℤ)) (B:ℤ))).image
      (fun p => (min ((p.1:ℝ)*m) H, gridPos r p.2)) with hG
  refine ⟨G, ?_, ?_⟩
  · -- counting
    have hI : (Finset.Icc (-(B:ℤ)) (B:ℤ)).card = 2*B+1 := by
      simp only [Int.card_Icc]; omega
    have hcard : G.card ≤ (J+1) * (2*B+1)^3 := by
      calc G.card ≤ ((Finset.range (J+1)) ×ˢ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(B:ℤ)) (B:ℤ))).card :=
            Finset.card_image_le
        _ = (J+1) * (2*B+1)^3 := by
            rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
            simp [hI]
    have hJr : (J:ℝ) + 1 ≤ 4*(N:ℝ)^2 + 2 := by
      have hHm : H/m ≤ 4*(N:ℝ)^2 := by
        rw [div_le_iff₀ hm]
        have e : 4*(N:ℝ)^2 * m = N*r/2 := by
          rw [hm_def]; field_simp; ring
        rw [e]; linarith
      have hlt : (J:ℝ) < H/m + 1 := Nat.ceil_lt_add_one (div_nonneg hH0 hm.le)
      linarith
    have hBr : ((2*B+1 : ℕ):ℝ) = 2*(N:ℝ)^2 + 23 := by
      push_cast; rw [hB']; ring
    calc (G.card:ℝ) ≤ (((J+1) * (2*B+1)^3 : ℕ):ℝ) := by exact_mod_cast hcard
      _ = ((J:ℝ)+1) * (((2*B+1:ℕ):ℝ))^3 := by push_cast; ring
      _ ≤ (4*(N:ℝ)^2+2) * (2*(N:ℝ)^2+23)^3 := by
          rw [hBr]; exact mul_le_mul_of_nonneg_right hJr (by positivity)
      _ ≤ (N:ℝ)^20 := poly_grid_bound hN'
  · intro u hu x
    by_cases hnear : ∃ i, ‖freePosition Z u i - x‖ ≤ 10*r
    · obtain ⟨i0, hi0⟩ := hnear
      have hu1 : u ≤ 1 := le_trans hu.2 hH1
      have hfree0 : ‖freePosition Z u i0‖ ≤ N := by
        unfold freePosition
        calc ‖(Z i0).1 + u • (Z i0).2‖ ≤ ‖(Z i0).1‖ + ‖u • (Z i0).2‖ := norm_add_le _ _
          _ = ‖(Z i0).1‖ + u * ‖(Z i0).2‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
          _ ≤ ‖(Z i0).1‖ + ‖(Z i0).2‖ := by nlinarith [norm_nonneg (Z i0).2]
          _ ≤ N := hZ i0
      have hxN : ‖x‖ ≤ N + 10*r := by
        have h := norm_sub_le (freePosition Z u i0) (freePosition Z u i0 - x)
        have e : freePosition Z u i0 - (freePosition Z u i0 - x) = x := by abel
        rw [e] at h
        linarith
      have hNr' : (N:ℝ)/r ≤ (N:ℝ)^2/2 := by
        rw [div_le_iff₀ hr]; nlinarith
      have hcoord : ∀ j : Fin 3, |x j / r| ≤ (N:ℝ)^2/2 + 10 := by
        intro j
        have h1 : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
        rw [Real.norm_eq_abs] at h1
        rw [abs_div, abs_of_pos hr]
        calc |x j| / r ≤ (N + 10*r) / r := div_le_div_of_nonneg_right (h1.trans hxN) hr.le
          _ = (N:ℝ)/r + 10 := by field_simp
          _ ≤ (N:ℝ)^2/2 + 10 := by linarith
      have hk : ∀ j : Fin 3, (⌊x j / r + 1/2⌋) ∈ Finset.Icc (-(B:ℤ)) (B:ℤ) := by
        intro j
        have h1 := Int.floor_le (x j / r + 1/2)
        have h2 := Int.lt_floor_add_one (x j / r + 1/2)
        have hb := abs_le.1 (hcoord j)
        rw [Finset.mem_Icc]
        constructor
        · have : ((-(B:ℤ) : ℤ) : ℝ) ≤ ((⌊x j / r + 1/2⌋ : ℤ) : ℝ) := by
            push_cast; rw [hB'] ; linarith [hb.1, sq_nonneg (N:ℝ)]
          exact_mod_cast this
        · have : ((⌊x j / r + 1/2⌋ : ℤ) : ℝ) ≤ ((B:ℤ) : ℝ) := by
            push_cast; rw [hB'] ; linarith [hb.2, sq_nonneg (N:ℝ)]
          exact_mod_cast this
      obtain ⟨hJle, ht0, ht1, htu⟩ := time_round hm hu.1 hu.2
      have hmem : (min ((⌈u/m⌉₊:ℝ)*m) H, gridPos r (fun j => ⌊x j / r + 1/2⌋)) ∈ G := by
        rw [hG]
        refine Finset.mem_image.2 ⟨(⌈u/m⌉₊, fun j => ⌊x j / r + 1/2⌋), ?_, rfl⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hJle),
          Fintype.mem_piFinset.2 (fun j => hk j)⟩
      refine ⟨_, hmem, ⟨ht0, ht1⟩, ?_⟩
      intro S hS i hi
      have hi0 := hS i hi
      dsimp only
      have hv : ‖(Z i).2‖ ≤ N := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hZ i)
      have hdiff : ‖freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i‖ ≤ r/8 := by
        have e : freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i
            = (min ((⌈u/m⌉₊:ℝ)*m) H - u) • (Z i).2 := by
          unfold freePosition; rw [sub_smul]; abel
        rw [e, norm_smul, Real.norm_eq_abs]
        calc |min ((⌈u/m⌉₊:ℝ)*m) H - u| * ‖(Z i).2‖ ≤ m * N :=
              mul_le_mul htu hv (norm_nonneg _) hm.le
          _ = r/8 := by rw [hm_def]; field_simp
      have hgrid := grid_round hr x
      have htri : freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - gridPos r (fun j => ⌊x j / r + 1/2⌋)
          = (freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i)
            + (freePosition Z u i - x) + (x - gridPos r (fun j => ⌊x j / r + 1/2⌋)) := by abel
      have a1 := norm_add_le ((freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i)
            + (freePosition Z u i - x)) (x - gridPos r (fun j => ⌊x j / r + 1/2⌋))
      have a2 := norm_add_le (freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i)
            (freePosition Z u i - x)
      rw [htri]
      linarith
    · refine ⟨(min (((0:ℕ):ℝ)*m) H, gridPos r 0), ?_, ⟨?_, min_le_right _ _⟩, ?_⟩
      · rw [hG]
        refine Finset.mem_image.2 ⟨(0, 0), ?_, rfl⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
          Fintype.mem_piFinset.2 (fun j => Finset.mem_Icc.2 ⟨by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp⟩)⟩
      · exact le_min (by simp) hH0
      · intro S hS i hi
        exact absurd ⟨i, hS i hi⟩ hnear


/-- Grid independent of the configuration (the grid is built from `N` only): the same covering
as `ball_grid_reduction`, with the grid fixed before `Z`. -/
theorem ball_grid_fixed {N : ℕ} (hN : 2 ≤ N) (δ : ℝ) :
    ∃ G : Finset (ℝ × Pos), (G.card:ℝ) ≤ (N:ℝ)^20 ∧ ∀ Z : Config N, (∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) →
      ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ∃ g ∈ G, g.1 ∈ Icc 0 (blockH N) ∧
      ∀ S : Finset (Fin N), (∀ i ∈ S, ‖freePosition Z u i-x‖ ≤ 10*groupRadius N) →
        ∀ i ∈ S, ‖freePosition Z g.1 i-g.2‖ ≤ 11*groupRadius N := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNr := two_le_N_mul_groupRadius hN
  have hr : 0 < groupRadius N := by
    have hpos : (0:ℝ) < N := by linarith
    have hlog : 0 < logScale N := Real.log_pos (by linarith)
    have hsp : 0 < spacingD N := Real.rpow_pos_of_pos hpos _
    unfold groupRadius
    exact mul_pos hlog hsp
  have hsp1 : spacingD N ≤ 1 := by
    unfold spacingD
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hH1 : blockH N ≤ 1 := by
    unfold blockH
    calc Real.sqrt (spacingD N) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsp1
      _ = 1 := Real.sqrt_one
  set r := groupRadius N with hr_def
  set H := blockH N with hH_def
  set m : ℝ := r / (8*N) with hm_def
  have hm : 0 < m := div_pos hr (by linarith)
  set B : ℕ := N^2 + 11 with hB
  have hB' : (B:ℝ) = (N:ℝ)^2 + 11 := by rw [hB]; push_cast; ring
  set J : ℕ := ⌈H/m⌉₊ with hJ
  set G : Finset (ℝ × Pos) :=
    ((Finset.range (J+1)) ×ˢ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(B:ℤ)) (B:ℤ))).image
      (fun p => (min ((p.1:ℝ)*m) H, gridPos r p.2)) with hG
  refine ⟨G, ?_, fun Z hZ => ?_⟩
  · -- counting
    have hI : (Finset.Icc (-(B:ℤ)) (B:ℤ)).card = 2*B+1 := by
      simp only [Int.card_Icc]; omega
    have hcard : G.card ≤ (J+1) * (2*B+1)^3 := by
      calc G.card ≤ ((Finset.range (J+1)) ×ˢ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(B:ℤ)) (B:ℤ))).card :=
            Finset.card_image_le
        _ = (J+1) * (2*B+1)^3 := by
            rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
            simp [hI]
    have hJr : (J:ℝ) + 1 ≤ 4*(N:ℝ)^2 + 2 := by
      have hHm : H/m ≤ 4*(N:ℝ)^2 := by
        rw [div_le_iff₀ hm]
        have e : 4*(N:ℝ)^2 * m = N*r/2 := by
          rw [hm_def]; field_simp; ring
        rw [e]; linarith
      have hlt : (J:ℝ) < H/m + 1 := Nat.ceil_lt_add_one (div_nonneg hH0 hm.le)
      linarith
    have hBr : ((2*B+1 : ℕ):ℝ) = 2*(N:ℝ)^2 + 23 := by
      push_cast; rw [hB']; ring
    calc (G.card:ℝ) ≤ (((J+1) * (2*B+1)^3 : ℕ):ℝ) := by exact_mod_cast hcard
      _ = ((J:ℝ)+1) * (((2*B+1:ℕ):ℝ))^3 := by push_cast; ring
      _ ≤ (4*(N:ℝ)^2+2) * (2*(N:ℝ)^2+23)^3 := by
          rw [hBr]; exact mul_le_mul_of_nonneg_right hJr (by positivity)
      _ ≤ (N:ℝ)^20 := poly_grid_bound hN'
  · intro u hu x
    by_cases hnear : ∃ i, ‖freePosition Z u i - x‖ ≤ 10*r
    · obtain ⟨i0, hi0⟩ := hnear
      have hu1 : u ≤ 1 := le_trans hu.2 hH1
      have hfree0 : ‖freePosition Z u i0‖ ≤ N := by
        unfold freePosition
        calc ‖(Z i0).1 + u • (Z i0).2‖ ≤ ‖(Z i0).1‖ + ‖u • (Z i0).2‖ := norm_add_le _ _
          _ = ‖(Z i0).1‖ + u * ‖(Z i0).2‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
          _ ≤ ‖(Z i0).1‖ + ‖(Z i0).2‖ := by nlinarith [norm_nonneg (Z i0).2]
          _ ≤ N := hZ i0
      have hxN : ‖x‖ ≤ N + 10*r := by
        have h := norm_sub_le (freePosition Z u i0) (freePosition Z u i0 - x)
        have e : freePosition Z u i0 - (freePosition Z u i0 - x) = x := by abel
        rw [e] at h
        linarith
      have hNr' : (N:ℝ)/r ≤ (N:ℝ)^2/2 := by
        rw [div_le_iff₀ hr]; nlinarith
      have hcoord : ∀ j : Fin 3, |x j / r| ≤ (N:ℝ)^2/2 + 10 := by
        intro j
        have h1 : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
        rw [Real.norm_eq_abs] at h1
        rw [abs_div, abs_of_pos hr]
        calc |x j| / r ≤ (N + 10*r) / r := div_le_div_of_nonneg_right (h1.trans hxN) hr.le
          _ = (N:ℝ)/r + 10 := by field_simp
          _ ≤ (N:ℝ)^2/2 + 10 := by linarith
      have hk : ∀ j : Fin 3, (⌊x j / r + 1/2⌋) ∈ Finset.Icc (-(B:ℤ)) (B:ℤ) := by
        intro j
        have h1 := Int.floor_le (x j / r + 1/2)
        have h2 := Int.lt_floor_add_one (x j / r + 1/2)
        have hb := abs_le.1 (hcoord j)
        rw [Finset.mem_Icc]
        constructor
        · have : ((-(B:ℤ) : ℤ) : ℝ) ≤ ((⌊x j / r + 1/2⌋ : ℤ) : ℝ) := by
            push_cast; rw [hB'] ; linarith [hb.1, sq_nonneg (N:ℝ)]
          exact_mod_cast this
        · have : ((⌊x j / r + 1/2⌋ : ℤ) : ℝ) ≤ ((B:ℤ) : ℝ) := by
            push_cast; rw [hB'] ; linarith [hb.2, sq_nonneg (N:ℝ)]
          exact_mod_cast this
      obtain ⟨hJle, ht0, ht1, htu⟩ := time_round hm hu.1 hu.2
      have hmem : (min ((⌈u/m⌉₊:ℝ)*m) H, gridPos r (fun j => ⌊x j / r + 1/2⌋)) ∈ G := by
        rw [hG]
        refine Finset.mem_image.2 ⟨(⌈u/m⌉₊, fun j => ⌊x j / r + 1/2⌋), ?_, rfl⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hJle),
          Fintype.mem_piFinset.2 (fun j => hk j)⟩
      refine ⟨_, hmem, ⟨ht0, ht1⟩, ?_⟩
      intro S hS i hi
      have hi0 := hS i hi
      dsimp only
      have hv : ‖(Z i).2‖ ≤ N := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hZ i)
      have hdiff : ‖freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i‖ ≤ r/8 := by
        have e : freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i
            = (min ((⌈u/m⌉₊:ℝ)*m) H - u) • (Z i).2 := by
          unfold freePosition; rw [sub_smul]; abel
        rw [e, norm_smul, Real.norm_eq_abs]
        calc |min ((⌈u/m⌉₊:ℝ)*m) H - u| * ‖(Z i).2‖ ≤ m * N :=
              mul_le_mul htu hv (norm_nonneg _) hm.le
          _ = r/8 := by rw [hm_def]; field_simp
      have hgrid := grid_round hr x
      have htri : freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - gridPos r (fun j => ⌊x j / r + 1/2⌋)
          = (freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i)
            + (freePosition Z u i - x) + (x - gridPos r (fun j => ⌊x j / r + 1/2⌋)) := by abel
      have a1 := norm_add_le ((freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i)
            + (freePosition Z u i - x)) (x - gridPos r (fun j => ⌊x j / r + 1/2⌋))
      have a2 := norm_add_le (freePosition Z (min ((⌈u/m⌉₊:ℝ)*m) H) i - freePosition Z u i)
            (freePosition Z u i - x)
      rw [htri]
      linarith
    · refine ⟨(min (((0:ℕ):ℝ)*m) H, gridPos r 0), ?_, ⟨?_, min_le_right _ _⟩, ?_⟩
      · rw [hG]
        refine Finset.mem_image.2 ⟨(0, 0), ?_, rfl⟩
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
          Fintype.mem_piFinset.2 (fun j => Finset.mem_Icc.2 ⟨by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp⟩)⟩
      · exact le_min (by simp) hH0
      · intro S hS i hi
        exact absurd ⟨i, hS i hi⟩ hnear


end RepulsiveChaos
