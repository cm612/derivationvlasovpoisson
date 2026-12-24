module

public import RieszChaos.Proofs.TbVol2

/-!
# Lattice of cube centres for the encounter lower bound (brief File 4, `TbGrid`)

The centres are the points `(k₁/m, k₂/m)` of the lattice `(1/m) ℤ⁶` (with `k₁, k₂ ∈ ℤ³`)
in a box of radius `N ≈ R m`. Distinct centres are at distance `≥ 1/m` (in the phase norm),
and every point of the ball `closedBall 0 R` is within `1/m` of a centre.
The cardinality of the lattice is `≤ (2R+5)⁶ m⁶`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

/-- The integer box of radius `N` in `ℤ³`. -/
noncomputable def tbIdx (N : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- The radius of the lattice box needed to cover the ball of radius `R` at spacing `1/m`. -/
noncomputable def tbN (R : ℝ) (m : ℕ) : ℕ := ⌈R * m⌉₊ + 1

/-- The lattice point `(k₁/m, k₂/m)` of `Phase`. -/
noncomputable def tbLatt (m : ℕ) (k : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Phase :=
  (WithLp.toLp 2 (fun i : Fin 3 => ((k.1 i : ℤ) : ℝ) / (m : ℝ)),
   WithLp.toLp 2 (fun i : Fin 3 => ((k.2 i : ℤ) : ℝ) / (m : ℝ)))

/-- The centres of the cube family: lattice points in the box of radius `tbN R m`. -/
noncomputable def tbCentres (R : ℝ) (m : ℕ) : Finset Phase :=
  ((tbIdx (tbN R m)) ×ˢ (tbIdx (tbN R m))).image (tbLatt m)

lemma tb_pos_coord_dist (x y : Pos) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  have := PiLp.dist_apply_le x y i
  rwa [Real.dist_eq] at this

/-- A point of `Pos` whose coordinates are bounded by `R` has norm at most `2R`. -/
lemma tb_norm_le_of_coords (x : Pos) {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, |x i| ≤ R) :
    ‖x‖ ≤ 2 * R := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have a0 : |x 0| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have a1 : |x 1| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have a2 : |x 2| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  simp only [sq_abs] at a0 a1 a2
  nlinarith

/-- Distinct lattice points are at distance at least `1/m`. -/
lemma tb_latt_dist {m : ℕ} (hm : 0 < m) (k k' : (Fin 3 → ℤ) × (Fin 3 → ℤ)) (hk : k ≠ k') :
    (1 : ℝ) / m ≤ dist (tbLatt m k) (tbLatt m k') := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ (x y : Fin 3 → ℤ) (i : Fin 3), x i ≠ y i →
      (1 : ℝ) / m ≤ dist (WithLp.toLp 2 (fun j : Fin 3 => ((x j : ℤ) : ℝ) / (m : ℝ)) : Pos)
        (WithLp.toLp 2 (fun j : Fin 3 => ((y j : ℤ) : ℝ) / (m : ℝ))) := by
    intro x y i hxy
    have h1 := tb_pos_coord_dist (WithLp.toLp 2 (fun j : Fin 3 => ((x j : ℤ) : ℝ) / (m : ℝ)))
      (WithLp.toLp 2 (fun j : Fin 3 => ((y j : ℤ) : ℝ) / (m : ℝ))) i
    simp only [WithLp.ofLp_toLp] at h1
    have hint : (1 : ℝ) ≤ |((x i : ℤ) : ℝ) - ((y i : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |x i - y i| := Int.one_le_abs (sub_ne_zero.mpr hxy)
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|x i - y i| : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      exact h2
    have hq : |((x i : ℤ) : ℝ) / (m : ℝ) - ((y i : ℤ) : ℝ) / (m : ℝ)| =
        |((x i : ℤ) : ℝ) - ((y i : ℤ) : ℝ)| / (m : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hmR]
    rw [hq] at h1
    have : (1 : ℝ) / m ≤ |((x i : ℤ) : ℝ) - ((y i : ℤ) : ℝ)| / m :=
      div_le_div_of_nonneg_right hint hmR.le
    linarith
  by_cases h1 : k.1 = k'.1
  · have h2 : k.2 ≠ k'.2 := fun h2 => hk (Prod.ext h1 h2)
    obtain ⟨i, hi⟩ : ∃ i, k.2 i ≠ k'.2 i := by
      by_contra hc; push Not at hc; exact h2 (funext hc)
    have := key k.2 k'.2 i hi
    exact le_trans this (by rw [Prod.dist_eq]; exact le_max_of_le_right le_rfl)
  · obtain ⟨i, hi⟩ : ∃ i, k.1 i ≠ k'.1 i := by
      by_contra hc; push Not at hc; exact h1 (funext hc)
    have := key k.1 k'.1 i hi
    exact le_trans this (by rw [Prod.dist_eq]; exact le_max_left _ _)

/-- Distinct centres are at distance at least `1/m`. -/
lemma tb_centres_sep {R : ℝ} {m : ℕ} (hm : 0 < m) {a b : Phase} (ha : a ∈ tbCentres R m)
    (hb : b ∈ tbCentres R m) (hab : a ≠ b) : (1 : ℝ) / m ≤ dist a b := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.mp hb
  exact tb_latt_dist hm k k' (fun h => hab (h ▸ rfl))

/-- The lattice covers the ball of radius `R` at distance `1/m`. -/
lemma tb_cover {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 0 < m) (p : Phase)
    (hp1 : ‖p.1‖ ≤ R) (hp2 : ‖p.2‖ ≤ R) :
    ∃ c ∈ tbCentres R m, dist p c ≤ 1 / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set N := tbN R m with hN
  have hNR : R * m + 1 ≤ (N : ℝ) := by
    rw [hN, tbN]; push_cast
    have := Nat.le_ceil (R * m); linarith
  -- rounding of one coordinate
  have round : ∀ x : Pos, ‖x‖ ≤ R → ∀ i : Fin 3,
      (-(N : ℤ) ≤ ⌊(m : ℝ) * x i + 1 / 2⌋ ∧ ⌊(m : ℝ) * x i + 1 / 2⌋ ≤ (N : ℤ)) ∧
        |(m : ℝ) * x i - (⌊(m : ℝ) * x i + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
    intro x hx i
    have hxi : |x i| ≤ R := le_trans (by simpa using PiLp.norm_apply_le x i) hx
    have hab := abs_le.mp hxi
    have hu1 : (m : ℝ) * x i ≤ m * R := mul_le_mul_of_nonneg_left hab.2 hmR.le
    have hu2 : -(m : ℝ) * R ≤ (m : ℝ) * x i := by
      have := mul_le_mul_of_nonneg_left hab.1 hmR.le; linarith
    have f1 := Int.floor_le ((m : ℝ) * x i + 1 / 2)
    have f2 := Int.lt_floor_add_one ((m : ℝ) * x i + 1 / 2)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (-(N : ℝ)) < (⌊(m : ℝ) * x i + 1 / 2⌋ : ℝ) := by linarith
      exact_mod_cast this.le
    · have : (⌊(m : ℝ) * x i + 1 / 2⌋ : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast this
    · rw [abs_le]; constructor <;> linarith
  -- the rounded integer point
  refine ⟨tbLatt m ((fun i => ⌊(m : ℝ) * p.1 i + 1 / 2⌋), (fun i => ⌊(m : ℝ) * p.2 i + 1 / 2⌋)),
    ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨((fun i => ⌊(m : ℝ) * p.1 i + 1 / 2⌋),
      (fun i => ⌊(m : ℝ) * p.2 i + 1 / 2⌋)), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · rw [tbIdx, Fintype.mem_piFinset]
      intro i; rw [Finset.mem_Icc]; exact (round p.1 hp1 i).1
    · rw [tbIdx, Fintype.mem_piFinset]
      intro i; rw [Finset.mem_Icc]; exact (round p.2 hp2 i).1
  · have hd1 : dist p.1 (WithLp.toLp 2 (fun i : Fin 3 =>
        ((⌊(m : ℝ) * p.1 i + 1 / 2⌋ : ℤ) : ℝ) / (m : ℝ))) ≤ 1 / m := by
      rw [EuclideanSpace.dist_eq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      simp only [Fin.sum_univ_three]
      have e : ∀ i : Fin 3, dist (p.1 i)
          (((⌊(m : ℝ) * p.1 i + 1 / 2⌋ : ℤ) : ℝ) / (m : ℝ)) ≤ 1 / (2 * m) := by
        intro i
        rw [Real.dist_eq]
        have hh := (round p.1 hp1 i).2
        have : p.1 i - ((⌊(m : ℝ) * p.1 i + 1 / 2⌋ : ℤ) : ℝ) / m =
            (((m : ℝ) * p.1 i) - ((⌊(m : ℝ) * p.1 i + 1 / 2⌋ : ℤ) : ℝ)) / m := by
          field_simp
        rw [this, abs_div, abs_of_pos hmR]
        rw [div_le_div_iff₀ hmR (by positivity)]
        nlinarith [hh]
      have s0 := e 0; have s1 := e 1; have s2 := e 2
      have q : ∀ i : Fin 3, dist (p.1 i) (((⌊(m : ℝ) * p.1 i + 1 / 2⌋ : ℤ) : ℝ) / (m : ℝ)) ^ 2
          ≤ (1 / (2 * m)) ^ 2 := fun i => pow_le_pow_left₀ dist_nonneg (e i) 2
      have hsum := add_le_add (add_le_add (q 0) (q 1)) (q 2)
      have hfin : (1 / (2 * (m : ℝ))) ^ 2 * 3 ≤ (1 / (m : ℝ)) ^ 2 := by
        rw [div_pow, div_pow]; field_simp; norm_num
      simp only [Fin.sum_univ_three] at hsum
      linarith
    have hd2 : dist p.2 (WithLp.toLp 2 (fun i : Fin 3 =>
        ((⌊(m : ℝ) * p.2 i + 1 / 2⌋ : ℤ) : ℝ) / (m : ℝ))) ≤ 1 / m := by
      rw [EuclideanSpace.dist_eq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      simp only [Fin.sum_univ_three]
      have e : ∀ i : Fin 3, dist (p.2 i)
          (((⌊(m : ℝ) * p.2 i + 1 / 2⌋ : ℤ) : ℝ) / (m : ℝ)) ≤ 1 / (2 * m) := by
        intro i
        rw [Real.dist_eq]
        have hh := (round p.2 hp2 i).2
        have : p.2 i - ((⌊(m : ℝ) * p.2 i + 1 / 2⌋ : ℤ) : ℝ) / m =
            (((m : ℝ) * p.2 i) - ((⌊(m : ℝ) * p.2 i + 1 / 2⌋ : ℤ) : ℝ)) / m := by
          field_simp
        rw [this, abs_div, abs_of_pos hmR]
        rw [div_le_div_iff₀ hmR (by positivity)]
        nlinarith [hh]
      have s0 := e 0; have s1 := e 1; have s2 := e 2
      have q : ∀ i : Fin 3, dist (p.2 i) (((⌊(m : ℝ) * p.2 i + 1 / 2⌋ : ℤ) : ℝ) / (m : ℝ)) ^ 2
          ≤ (1 / (2 * m)) ^ 2 := fun i => pow_le_pow_left₀ dist_nonneg (e i) 2
      have hsum := add_le_add (add_le_add (q 0) (q 1)) (q 2)
      have hfin : (1 / (2 * (m : ℝ))) ^ 2 * 3 ≤ (1 / (m : ℝ)) ^ 2 := by
        rw [div_pow, div_pow]; field_simp; norm_num
      simp only [Fin.sum_univ_three] at hsum
      linarith
    rw [Prod.dist_eq]
    exact max_le hd1 hd2

/-- The cardinality of the lattice of centres is at most `(2R+5)⁶ m⁶`. -/
lemma tb_centres_card {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 1 ≤ m) :
    ((tbCentres R m).card : ℝ) ≤ (2 * R + 5) ^ 6 * (m : ℝ) ^ 6 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcard : (tbIdx (tbN R m)).card = (2 * tbN R m + 1) ^ 3 := by
    simp [tbIdx, Fintype.card_piFinset, Int.card_Icc]
    omega
  have h1 : (tbCentres R m).card ≤ ((tbIdx (tbN R m)) ×ˢ (tbIdx (tbN R m))).card :=
    Finset.card_image_le
  rw [Finset.card_product, hcard] at h1
  have hN : (tbN R m : ℝ) ≤ R * m + 2 := by
    rw [tbN]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ R * m by positivity); linarith
  have hb : (2 * (tbN R m : ℝ) + 1) ≤ (2 * R + 5) * m := by nlinarith
  have h2 : ((tbCentres R m).card : ℝ) ≤ ((2 * (tbN R m : ℝ) + 1)) ^ 6 := by
    have : ((tbCentres R m).card : ℝ) ≤ (((2 * tbN R m + 1) ^ 3 * (2 * tbN R m + 1) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at this
    nlinarith
  calc ((tbCentres R m).card : ℝ) ≤ ((2 * (tbN R m : ℝ) + 1)) ^ 6 := h2
    _ ≤ ((2 * R + 5) * m) ^ 6 := pow_le_pow_left₀ (by positivity) hb 6
    _ = (2 * R + 5) ^ 6 * (m : ℝ) ^ 6 := by ring

/-- Centres lie in a ball of radius `2R + 4`. -/
lemma tb_centres_mem_ball {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 1 ≤ m) {a : Phase}
    (ha : a ∈ tbCentres R m) : a ∈ closedBall (0 : Phase) (2 * R + 4) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hk1, hk2⟩ := Finset.mem_product.mp hk
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (tbN R m : ℝ) ≤ R * m + 2 := by
    rw [tbN]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ R * m by positivity); linarith
  have bound : ∀ j : (Fin 3 → ℤ), j ∈ tbIdx (tbN R m) → ∀ i : Fin 3,
      |((j i : ℤ) : ℝ) / (m : ℝ)| ≤ R + 2 := by
    intro j hj i
    rw [tbIdx, Fintype.mem_piFinset] at hj
    have hji := Finset.mem_Icc.mp (hj i)
    have hA : |((j i : ℤ) : ℝ)| ≤ (tbN R m : ℝ) := by
      rw [abs_le]
      constructor
      · have : ((-(tbN R m : ℤ) : ℤ) : ℝ) ≤ ((j i : ℤ) : ℝ) := by exact_mod_cast hji.1
        push_cast at this; linarith
      · have : ((j i : ℤ) : ℝ) ≤ ((tbN R m : ℤ) : ℝ) := by exact_mod_cast hji.2
        push_cast at this; linarith
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < m), div_le_iff₀ (by linarith)]
    nlinarith
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  apply max_le
  · exact tb_norm_le_of_coords _ (by linarith) (fun i => bound _ hk1 i) |>.trans (by linarith)
  · exact tb_norm_le_of_coords _ (by linarith) (fun i => bound _ hk2 i) |>.trans (by linarith)

end RieszChaos
