module

public import ChaosF.Section3.Proofs.VisitCounts
public import ChaosF.Section3.Proofs.OneList
public import ChaosF.Section3.SamplingDefs

/-! # A sharp form of the two-visit means by subdivision (`meanSharp`, L2814-2830)

Each slab of a test is divided into equal pieces of length in `[D'/8, D'/4]`.  For two pieces at
distance `δ ≥ D'/2` the separation `D'' = max(D', δ)` makes the kernel comparable to `|u-u'|^{-3}`,
and the pairs of pieces at smaller distance carry no visit at separation `D'`.  The sum over the
pairs of pieces is bounded by `(27/8) meanSharp`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The number of pieces of a slab of length `ℓ` at the scale `D'`. -/
noncomputable def sg_n (ℓ D' : ℝ) : ℕ := if ℓ < D' / 8 then 1 else ⌊8 * ℓ / D'⌋₊

/-- The length of the pieces. -/
noncomputable def sg_h (ℓ D' : ℝ) : ℝ := ℓ / (sg_n ℓ D' : ℝ)

lemma sg_n_pos {ℓ D' : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D') : 1 ≤ sg_n ℓ D' := by
  unfold sg_n
  split_ifs with h
  · exact le_refl 1
  · apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ hD]
    push_neg at h
    linarith

lemma sg_h_pos {ℓ D' : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D') : 0 < sg_h ℓ D' := by
  unfold sg_h
  have h1 : (1 : ℝ) ≤ (sg_n ℓ D' : ℝ) := by exact_mod_cast sg_n_pos hℓ hD
  exact div_pos hℓ (by linarith)

lemma sg_n_mul {ℓ D' : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D') : (sg_n ℓ D' : ℝ) * sg_h ℓ D' = ℓ := by
  unfold sg_h
  have h1 : (1 : ℝ) ≤ (sg_n ℓ D' : ℝ) := by exact_mod_cast sg_n_pos hℓ hD
  field_simp

/-- The pieces are at most `D'/4` long. -/
lemma sg_h_le {ℓ D' : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D') : sg_h ℓ D' ≤ D' / 4 := by
  unfold sg_h sg_n
  split_ifs with h
  · simp only [Nat.cast_one, div_one]; linarith
  · have hx : 1 ≤ 8 * ℓ / D' := by rw [le_div_iff₀ hD]; push_neg at h; linarith
    have hf1 : (1 : ℝ) ≤ (⌊8 * ℓ / D'⌋₊ : ℝ) := by
      have : 1 ≤ ⌊8 * ℓ / D'⌋₊ := Nat.le_floor (by simpa using hx)
      exact_mod_cast this
    have hlt : 8 * ℓ / D' < (⌊8 * ℓ / D'⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpos : (0 : ℝ) < ⌊8 * ℓ / D'⌋₊ := by linarith
    rw [div_le_iff₀ hpos]
    rw [div_lt_iff₀ hD] at hlt
    have : 8 * ℓ < 2 * (⌊8 * ℓ / D'⌋₊ : ℝ) * D' := by
      have h2 : (⌊8 * ℓ / D'⌋₊ : ℝ) * D' * 2 ≥ (⌊8 * ℓ / D'⌋₊ : ℝ) * D' * 1 := by
        apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    nlinarith

/-- The pieces are at least `D'/8` long, unless there is a single piece. -/
lemma sg_h_ge {ℓ D' : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D') (h : D' / 8 ≤ ℓ) : D' / 8 ≤ sg_h ℓ D' := by
  unfold sg_h sg_n
  rw [if_neg (not_lt.2 h)]
  have hx : 1 ≤ 8 * ℓ / D' := by rw [le_div_iff₀ hD]; linarith
  have hf1 : 1 ≤ ⌊8 * ℓ / D'⌋₊ := Nat.le_floor (by simpa using hx)
  have hfl : (⌊8 * ℓ / D'⌋₊ : ℝ) ≤ 8 * ℓ / D' := Nat.floor_le (by positivity)
  have hpos : (0 : ℝ) < ⌊8 * ℓ / D'⌋₊ := by exact_mod_cast hf1
  rw [le_div_iff₀ hpos]
  rw [le_div_iff₀ hD] at hfl
  nlinarith

lemma sg_h_eq {ℓ D' : ℝ} (h : ℓ < D' / 8) : sg_h ℓ D' = ℓ := by
  unfold sg_h sg_n
  rw [if_pos h]
  simp

/-- The kernel of the sharp mean. -/
noncomputable def sg_F (D' : ℝ) (p : ℝ × ℝ) : ℝ :=
  if D' / 2 ≤ |p.1 - p.2| then (|p.1 - p.2| ^ 3)⁻¹ else 0

lemma sg_F_nonneg (D' : ℝ) (p : ℝ × ℝ) : 0 ≤ sg_F D' p := by
  unfold sg_F
  split_ifs
  · positivity
  · exact le_refl 0

lemma sg_F_meas (D' : ℝ) : Measurable (sg_F D') := by
  unfold sg_F
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le measurable_const (by fun_prop)
  · fun_prop

lemma sg_F_bdd {D' : ℝ} (hD : 0 < D') (p : ℝ × ℝ) : sg_F D' p ≤ ((D' / 2) ^ 3)⁻¹ := by
  unfold sg_F
  split_ifs with h
  · apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) h 3
  · positivity

lemma sg_F_integrableOn {D' : ℝ} (hD : 0 < D') (S : Set (ℝ × ℝ)) (hS : (volume : Measure (ℝ × ℝ)) S ≠ ⊤) :
    IntegrableOn (sg_F D') S := by
  refine Measure.integrableOn_of_bounded (M := ((D' / 2) ^ 3)⁻¹) hS (sg_F_meas D').aestronglyMeasurable ?_
  refine ae_of_all _ fun p => ?_
  rw [Real.norm_of_nonneg (sg_F_nonneg D' p)]
  exact sg_F_bdd hD p

/-- Fubini on a rectangle: the iterated interval integral is the integral over the product of the half-open intervals. -/
lemma sg_iter {D' a b c d : ℝ} (hD : 0 < D') (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ u in a..b, ∫ u' in c..d, sg_F D' (u, u') = ∫ p in Ioc a b ×ˢ Ioc c d, sg_F D' p := by
  have hfin : (volume : Measure (ℝ × ℝ)) (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hcd]
  rw [Measure.volume_eq_prod, setIntegral_prod]
  rw [← Measure.volume_eq_prod]
  exact sg_F_integrableOn hD _ hfin

/-- Covering of an interval by `n` consecutive intervals of length `h`. -/
lemma sg_cover {s h : ℝ} {n : ℕ} (hh : 0 < h) {x : ℝ} (hx : x ∈ Ioc s (s + n * h)) :
    ∃ i < n, x ∈ Ioc (s + i * h) (s + (i + 1) * h) := by
  obtain ⟨hxs, hxn⟩ := hx
  set y := (x - s) / h with hy
  have hy0 : 0 < y := div_pos (by linarith) hh
  have hyn : y ≤ n := by
    rw [hy, div_le_iff₀ hh]; linarith
  have hxy : x - s = y * h := by rw [hy]; field_simp
  set k := ⌈y⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 hy0
  have hkn : k ≤ n := Nat.ceil_le.2 hyn
  have hlow : ((k - 1 : ℕ) : ℝ) < y := by
    have h1 : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [h2]; linarith
  have hup : y ≤ (k : ℝ) := Nat.le_ceil y
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1]; simp
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have : (k - 1 : ℕ) * h < x - s := by
      rw [hxy]; exact mul_lt_mul_of_pos_right hlow hh
    rw [hcast] at this ⊢
    have e : (s + ((k : ℝ) - 1) * h) = s + ((k : ℝ) - 1) * h := rfl
    linarith [this]
  · rw [hcast]
    have : x - s ≤ (k : ℝ) * h := by rw [hxy]; exact mul_le_mul_of_nonneg_right hup hh.le
    have e : (k : ℝ) - 1 + 1 = k := by ring
    rw [e]; linarith

/-- Distances of two intervals `[a,b]`, `[c,d]`. -/
noncomputable def sg_δ (a b c d : ℝ) : ℝ := max (c - b) (a - d)

lemma sg_dist_lower {a b c d u u' : ℝ} (hu : u ∈ Icc a b) (hu' : u' ∈ Icc c d) :
    sg_δ a b c d ≤ |u - u'| := by
  unfold sg_δ
  apply max_le
  · exact le_abs.2 (Or.inr (by linarith [hu.2, hu'.1]))
  · exact le_abs.2 (Or.inl (by linarith [hu.1, hu'.2]))

lemma sg_dist_upper {a b c d u u' : ℝ} (hu : u ∈ Icc a b) (hu' : u' ∈ Icc c d) :
    |u - u'| ≤ sg_δ a b c d + (b - a) + (d - c) := by
  unfold sg_δ
  have h1 : c - b ≤ max (c - b) (a - d) := le_max_left _ _
  have h2 : a - d ≤ max (c - b) (a - d) := le_max_right _ _
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]

/-- Two pieces at distance `δ ≥ D'/2`: all their pairs have `D'/2 ≤ |u-u'| ≤ (3/2) max(D', δ)`. -/
lemma sg_good_bound {D' a b c d u u' : ℝ} (hgood : D' / 2 ≤ sg_δ a b c d) (hh : b - a ≤ D' / 4)
    (hh' : d - c ≤ D' / 4) (hu : u ∈ Icc a b) (hu' : u' ∈ Icc c d) :
    D' / 2 ≤ |u - u'| ∧ |u - u'| ≤ 3 / 2 * max D' (sg_δ a b c d) := by
  have hl := sg_dist_lower hu hu'
  have hup := sg_dist_upper (a := a) hu hu'
  have hM1 : D' ≤ max D' (sg_δ a b c d) := le_max_left _ _
  have hM2 : sg_δ a b c d ≤ max D' (sg_δ a b c d) := le_max_right _ _
  constructor
  · linarith
  · linarith

/-- Pieces at distance `δ < D'/2` cannot carry two visits at separation `D'`. -/
lemma sg_hit_good {D' a b c d u u' : ℝ} (hh : b - a ≤ D' / 4) (hh' : d - c ≤ D' / 4)
    (hu : u ∈ Icc a b) (hu' : u' ∈ Icc c d) (hD : D' ≤ |u - u'|) :
    D' / 2 ≤ sg_δ a b c d ∧ max D' (sg_δ a b c d) ≤ |u - u'| := by
  have hl := sg_dist_lower hu hu'
  have hup := sg_dist_upper (a := a) hu hu'
  constructor
  · by_contra hc
    push_neg at hc
    linarith
  · exact max_le hD hl

/-- The sharp comparison for one pair of pieces. -/
lemma sg_pair {D' a b c d : ℝ} (hD : 0 < D') (hab : a ≤ b) (hcd : c ≤ d) (hh : b - a ≤ D' / 4)
    (hh' : d - c ≤ D' / 4) (hgood : D' / 2 ≤ sg_δ a b c d) :
    (b - a) * (d - c) / (max D' (sg_δ a b c d)) ^ 3 ≤
      27 / 8 * ∫ p in Ioc a b ×ˢ Ioc c d, sg_F D' p := by
  set M := max D' (sg_δ a b c d) with hM
  have hMpos : 0 < M := lt_of_lt_of_le hD (le_max_left _ _)
  set cc := ((3 / 2 * M) ^ 3)⁻¹ with hcc
  have hvol : (volume : Measure (ℝ × ℝ)).real (Ioc a b ×ˢ Ioc c d) = (b - a) * (d - c) := by
    rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  have hfin : (volume : Measure (ℝ × ℝ)) (Ioc a b ×ˢ Ioc c d) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hpt : ∀ x ∈ Ioc a b ×ˢ Ioc c d, cc ≤ sg_F D' x := by
    rintro ⟨u, u'⟩ ⟨hu, hu'⟩
    have hu1 : u ∈ Icc a b := Ioc_subset_Icc_self hu
    have hu2 : u' ∈ Icc c d := Ioc_subset_Icc_self hu'
    obtain ⟨hl, hup⟩ := sg_good_bound hgood hh hh' hu1 hu2
    have hF : sg_F D' (u, u') = (|u - u'| ^ 3)⁻¹ := by
      unfold sg_F
      simp only
      rw [if_pos hl]
    rw [hF, hcc]
    have hpos : 0 < |u - u'| := lt_of_lt_of_le (by linarith) hl
    exact inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hup 3)
  have hint := setIntegral_ge_of_const_le_real (μ := (volume : Measure (ℝ × ℝ)))
    (measurableSet_Ioc.prod measurableSet_Ioc) hfin hpt (sg_F_integrableOn hD _ hfin)
  rw [hvol] at hint
  have hkey : (b - a) * (d - c) / M ^ 3 = 27 / 8 * (cc * ((b - a) * (d - c))) := by
    rw [hcc]; field_simp; ring
  rw [hkey]
  exact mul_le_mul_of_nonneg_left hint (by norm_num)

/-- The product of the `i`-th and `j`-th pieces. -/
def sg_P (s h s' h' : ℝ) (p : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ioc (s + (p.1 : ℝ) * h) (s + ((p.1 : ℝ) + 1) * h) ×ˢ Ioc (s' + (p.2 : ℝ) * h') (s' + ((p.2 : ℝ) + 1) * h')

lemma sg_Ioc_disj {s h : ℝ} (hh : 0 < h) {i j : ℕ} (hij : i < j) :
    Disjoint (Ioc (s + (i : ℝ) * h) (s + ((i : ℝ) + 1) * h)) (Ioc (s + (j : ℝ) * h) (s + ((j : ℝ) + 1) * h)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h := mul_le_mul_of_nonneg_right hij' hh.le
  linarith [hx.2, hy.1]

lemma sg_pieces_union {s h ℓ : ℝ} {n : ℕ} (hh : 0 < h) (hnh : (n : ℝ) * h = ℓ) :
    Ioc s (s + ℓ) = ⋃ i ∈ Finset.range n, Ioc (s + (i : ℝ) * h) (s + ((i : ℝ) + 1) * h) := by
  ext x
  simp only [mem_iUnion, Finset.mem_range]
  constructor
  · intro hx
    rw [← hnh] at hx
    obtain ⟨i, hi, hxi⟩ := sg_cover hh hx
    exact ⟨i, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
      linarith [hxi.1]
    · have hi' : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
      have : ((i : ℝ) + 1) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hi' hh.le
      rw [← hnh] at *
      linarith [hxi.2]

lemma sg_pieces_disjoint {s h s' h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (n n' : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range n ×ˢ Finset.range n' : Finset (ℕ × ℕ))) (sg_P s h s' h') := by
  intro p _ q _ hpq
  unfold sg_P
  rw [Function.onFun, Set.disjoint_prod]
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := by
      intro h2; exact hpq (Prod.ext h1 h2)
    right
    rcases Nat.lt_or_gt_of_ne h2 with hlt | hlt
    · exact sg_Ioc_disj hh' hlt
    · exact (sg_Ioc_disj hh' hlt).symm
  · left
    rcases Nat.lt_or_gt_of_ne h1 with hlt | hlt
    · exact sg_Ioc_disj hh hlt
    · exact (sg_Ioc_disj hh hlt).symm

lemma sg_P_vol {s h s' h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h') (p : ℕ × ℕ) :
    (volume : Measure (ℝ × ℝ)) (sg_P s h s' h' p) ≠ ⊤ ∧
      (volume : Measure (ℝ × ℝ)).real (sg_P s h s' h' p) = h * h' := by
  unfold sg_P
  have e1 : s + ((p.1 : ℝ) + 1) * h - (s + (p.1 : ℝ) * h) = h := by ring
  have e2 : s' + ((p.2 : ℝ) + 1) * h' - (s' + (p.2 : ℝ) * h') = h' := by ring
  constructor
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, e1, e2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      e1, e2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal hh']

lemma sg_len (s h : ℝ) (i : ℕ) : s + ((i : ℝ) + 1) * h - (s + (i : ℝ) * h) = h := by ring

lemma sg_ab (s h : ℝ) (i : ℕ) (hh : 0 ≤ h) : s + (i : ℝ) * h ≤ s + ((i : ℝ) + 1) * h := by
  have e : ((i : ℝ) + 1) * h = (i : ℝ) * h + h := by ring
  rw [e]; linarith

/-- The sum over the pairs of pieces of the sharp kernel. -/
lemma sg_sum {s ℓ s' ℓ' D' h h' : ℝ} {n n' : ℕ} (hD : 0 < D') (hh : 0 < h) (hh' : 0 < h')
    (hnh : (n : ℝ) * h = ℓ) (hnh' : (n' : ℝ) * h' = ℓ') (hhD : h ≤ D' / 4) (hhD' : h' ≤ D' / 4) :
    ∑ p ∈ Finset.range n ×ˢ Finset.range n',
        (if D' / 2 ≤ sg_δ (s + (p.1 : ℝ) * h) (s + ((p.1 : ℝ) + 1) * h) (s' + (p.2 : ℝ) * h') (s' + ((p.2 : ℝ) + 1) * h') then
          h * h' / (max D' (sg_δ (s + (p.1 : ℝ) * h) (s + ((p.1 : ℝ) + 1) * h) (s' + (p.2 : ℝ) * h')
            (s' + ((p.2 : ℝ) + 1) * h'))) ^ 3
        else 0)
      ≤ 27 / 8 * ∫ q in Ioc s (s + ℓ) ×ˢ Ioc s' (s' + ℓ'), sg_F D' q := by
  have hsubI : ∀ i ∈ Finset.range n, Ioc (s + (i : ℝ) * h) (s + ((i : ℝ) + 1) * h) ⊆ Ioc s (s + ℓ) := by
    intro i hi x hx
    rw [sg_pieces_union hh hnh]
    exact Set.mem_iUnion₂.2 ⟨i, hi, hx⟩
  have hsubI' : ∀ j ∈ Finset.range n', Ioc (s' + (j : ℝ) * h') (s' + ((j : ℝ) + 1) * h') ⊆ Ioc s' (s' + ℓ') := by
    intro j hj x hx
    rw [sg_pieces_union hh' hnh']
    exact Set.mem_iUnion₂.2 ⟨j, hj, hx⟩
  have hS : Ioc s (s + ℓ) ×ˢ Ioc s' (s' + ℓ') = ⋃ p ∈ Finset.range n ×ˢ Finset.range n', sg_P s h s' h' p := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy⟩
      have hx' : x ∈ ⋃ i ∈ Finset.range n, Ioc (s + (i : ℝ) * h) (s + ((i : ℝ) + 1) * h) := by
        rw [← sg_pieces_union hh hnh]; exact hx
      have hy' : y ∈ ⋃ j ∈ Finset.range n', Ioc (s' + (j : ℝ) * h') (s' + ((j : ℝ) + 1) * h') := by
        rw [← sg_pieces_union hh' hnh']; exact hy
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx'
      obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 hy'
      exact Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, ⟨hxi, hyj⟩⟩
    · intro hxy
      obtain ⟨⟨i, j⟩, hp, hmem⟩ := Set.mem_iUnion₂.1 hxy
      rw [Finset.mem_product] at hp
      exact ⟨hsubI i hp.1 hmem.1, hsubI' j hp.2 hmem.2⟩
  rw [hS, integral_biUnion_finset (Finset.range n ×ˢ Finset.range n') (s := sg_P s h s' h')
    (fun p _ => by unfold sg_P; exact measurableSet_Ioc.prod measurableSet_Ioc)
    (sg_pieces_disjoint hh hh' n n')
    (fun p _ => sg_F_integrableOn hD _ (sg_P_vol hh.le hh'.le p).1), Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨i, j⟩ _
  dsimp only
  split_ifs with hg
  · have hsp := sg_pair (a := s + (i : ℝ) * h) (b := s + ((i : ℝ) + 1) * h)
      (c := s' + (j : ℝ) * h') (d := s' + ((j : ℝ) + 1) * h') hD (sg_ab s h i hh.le)
      (sg_ab s' h' j hh'.le) (by rw [sg_len]; exact hhD) (by rw [sg_len]; exact hhD') hg
    rw [sg_len, sg_len] at hsp
    exact hsp
  · exact mul_nonneg (by norm_num) (setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
      fun q _ => sg_F_nonneg D' q)

/-! ## The pieces of a test -/

/-- The starting point of the `i`-th piece of a slab of length `ℓ`. -/
noncomputable def sg_a (τ : VisitTest) (D' : ℝ) (i : ℕ) : ℝ := τ.start + (i : ℝ) * sg_h τ.len D'

/-- The `i`-th piece of `τ`: the same path, width and speed, on a sub-slab of length `sg_h`. -/
noncomputable def sg_piece (τ : VisitTest) (D' : ℝ) (i : ℕ) : VisitTest :=
  ⟨τ.path, sg_a τ D' i, sg_h τ.len D', τ.B, τ.U⟩

/-- The distance of two pieces (the endpoints as in `sg_sum`). -/
noncomputable def sg_δp (τ τ' : VisitTest) (D' : ℝ) (p : ℕ × ℕ) : ℝ :=
  sg_δ (τ.start + (p.1 : ℝ) * sg_h τ.len D') (τ.start + ((p.1 : ℝ) + 1) * sg_h τ.len D')
    (τ'.start + (p.2 : ℝ) * sg_h τ'.len D') (τ'.start + ((p.2 : ℝ) + 1) * sg_h τ'.len D')

lemma sg_piece_endpoints (τ : VisitTest) (D' : ℝ) (i : ℕ) :
    sg_a τ D' i + sg_h τ.len D' = τ.start + ((i : ℝ) + 1) * sg_h τ.len D' := by
  unfold sg_a; ring

lemma sg_cover_Icc {s h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc s (s + n * h)) :
    ∃ i < n, x ∈ Icc (s + i * h) (s + i * h + h) := by
  by_cases he : x = s
  · refine ⟨0, hn, ?_, ?_⟩
    · simp [he]
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [he]; linarith
  · have hlt : s < x := lt_of_le_of_ne hx.1 (Ne.symm he)
    obtain ⟨i, hi, hxi⟩ := sg_cover hh (x := x) ⟨hlt, hx.2⟩
    refine ⟨i, hi, ?_, ?_⟩
    · exact hxi.1.le
    · have e : s + ((i : ℝ) + 1) * h = s + i * h + h := by ring
      have := hxi.2; rw [e] at this; exact this

lemma sg_pos_of_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} (hN : 2 ≤ N) {τ : VisitTest}
    (hτ : τ.Ok φ t₀ N m) : 0 < τ.len ∧ 0 < τ.U ∧ 0 < τ.B := by
  have hB := hτ.poly τ.B (by simp)
  have hU := hτ.poly τ.U (by simp)
  have hpos : (0 : ℝ) < (N : ℝ) ^ (-(m : ℝ)) := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    exact Real.rpow_pos_of_pos hN' _
  have hB0 : 0 < τ.B := lt_of_lt_of_le hpos hB.1
  have hU0 : 0 < τ.U := lt_of_lt_of_le hpos hU.1
  exact ⟨lt_of_lt_of_le (div_pos hB0 hU0) hτ.mesh, hU0, hB0⟩

lemma sg_n_mul' {ℓ D' : ℝ} (hℓ : 0 < ℓ) (hD : 0 < D') : (sg_n ℓ D' : ℝ) * sg_h ℓ D' = ℓ := sg_n_mul hℓ hD

lemma sg_piece_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} (hN : 2 ≤ N) {τ : VisitTest}
    (hτ : τ.Ok φ t₀ N m) {D' : ℝ} (hD : 0 < D') (hBU : τ.B / τ.U ≤ D' / 8) (i : ℕ) (hi : i < sg_n τ.len D') :
    (sg_piece τ D' i).Ok φ t₀ N m := by
  obtain ⟨hlen, hU0, hB0⟩ := sg_pos_of_ok hN hτ
  have hh : 0 < sg_h τ.len D' := sg_h_pos hlen hD
  have hnh := sg_n_mul hlen hD
  have hsl := hτ.slab
  refine ⟨hτ.path, ⟨?_, ?_⟩, ?_, hτ.poly⟩
  · have : 0 ≤ (i : ℝ) * sg_h τ.len D' := mul_nonneg (Nat.cast_nonneg _) hh.le
    show 0 ≤ τ.start + (i : ℝ) * sg_h τ.len D'
    linarith [hsl.1]
  · have hi' : (i : ℝ) + 1 ≤ (sg_n τ.len D' : ℝ) := by exact_mod_cast hi
    have : ((i : ℝ) + 1) * sg_h τ.len D' ≤ (sg_n τ.len D' : ℝ) * sg_h τ.len D' :=
      mul_le_mul_of_nonneg_right hi' hh.le
    show τ.start + (i : ℝ) * sg_h τ.len D' + sg_h τ.len D' ≤ 3 * sc eH N
    have e : τ.start + (i : ℝ) * sg_h τ.len D' + sg_h τ.len D' = τ.start + ((i : ℝ) + 1) * sg_h τ.len D' := by ring
    rw [e]
    linarith [hsl.2]
  · show τ.B / τ.U ≤ sg_h τ.len D'
    by_cases hl : τ.len < D' / 8
    · rw [sg_h_eq hl]; exact hτ.mesh
    · push_neg at hl
      exact hBU.trans (sg_h_ge hlen hD hl)

/-- A visit of a test is a visit of one of its pieces. -/
lemma sg_hit_piece {φ : ℝ → ℝ → Phase → Phase} {t₀ K : ℝ} {τ : VisitTest} {D' : ℝ} (hD : 0 < D')
    (hlen : 0 < τ.len) {u : ℝ} {z : Phase} (h : τ.Hit φ t₀ K u z) :
    ∃ i < sg_n τ.len D', (sg_piece τ D' i).Hit φ t₀ K u z := by
  obtain ⟨hu, hB, hU⟩ := h
  have hh : 0 < sg_h τ.len D' := sg_h_pos hlen hD
  have hn := sg_n_pos hlen hD
  have hnh := sg_n_mul hlen hD
  have hu' : u ∈ Icc τ.start (τ.start + (sg_n τ.len D' : ℝ) * sg_h τ.len D') := by
    rw [hnh]; exact hu
  obtain ⟨i, hi, hui⟩ := sg_cover_Icc hh hn hu'
  exact ⟨i, hi, hui, hB, hU⟩

/-- Visits of two pieces at separation `D'` form a good pair. -/
lemma sg_good_of_hit {φ : ℝ → ℝ → Phase → Phase} {t₀ K : ℝ} {τ τ' : VisitTest} {D' : ℝ} {i j : ℕ}
    {u u' : ℝ} {z z' : Phase} (hD : 0 < D') (hh : sg_h τ.len D' ≤ D' / 4) (hh' : sg_h τ'.len D' ≤ D' / 4)
    (hu : (sg_piece τ D' i).Hit φ t₀ K u z) (hu' : (sg_piece τ' D' j).Hit φ t₀ K u' z') (hD2 : D' ≤ |u - u'|) :
    D' / 2 ≤ sg_δp τ τ' D' (i, j) ∧ max D' (sg_δp τ τ' D' (i, j)) ≤ |u - u'| := by
  have e1 := sg_piece_endpoints τ D' i
  have e2 := sg_piece_endpoints τ' D' j
  have hu1 : u ∈ Icc (τ.start + (i : ℝ) * sg_h τ.len D') (τ.start + ((i : ℝ) + 1) * sg_h τ.len D') := by
    have h : u ∈ Icc (sg_a τ D' i) (sg_a τ D' i + sg_h τ.len D') := hu.1
    rw [e1] at h; unfold sg_a at h; exact h
  have hu2 : u' ∈ Icc (τ'.start + (j : ℝ) * sg_h τ'.len D') (τ'.start + ((j : ℝ) + 1) * sg_h τ'.len D') := by
    have h : u' ∈ Icc (sg_a τ' D' j) (sg_a τ' D' j + sg_h τ'.len D') := hu'.1
    rw [e2] at h; unfold sg_a at h; exact h
  unfold sg_δp
  apply sg_hit_good _ _ hu1 hu2 hD2
  · rw [sg_len]; exact hh
  · rw [sg_len]; exact hh'

/-- **`sg_one`**: the one-mark bound for two visits, with the sharp mean `meanSharp` (L2814-2830). -/
theorem sg_one (T pad Cf cf K : ℝ) (hK : 0 < K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase,
      ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ τ τ' : VisitTest,
        τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → ∀ D' : ℝ, 0 < D' → τ.B / τ.U ≤ D' / 8 → τ'.B / τ'.U ≤ D' / 8 →
        RepulsiveChaos.markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤ ENNReal.ofReal (C * τ.meanSharp D' τ') := by
  obtain ⟨Cv, hCv, N₁, hprob⟩ := visit_probability_proof T pad Cf cf K hK m
  refine ⟨27 / 8 * Cv, by positivity, N₁, ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht τ τ' hτ hτ' D' hD hBU hBU'
  have hP := (hprob f hf φ hφ N hN t₀ ht).2
  obtain ⟨hlen, hU, hB⟩ := sg_pos_of_ok hN2 hτ
  obtain ⟨hlen', hU', hB'⟩ := sg_pos_of_ok hN2 hτ'
  have hh : 0 < sg_h τ.len D' := sg_h_pos hlen hD
  have hh' : 0 < sg_h τ'.len D' := sg_h_pos hlen' hD
  have hhD : sg_h τ.len D' ≤ D' / 4 := sg_h_le hlen hD
  have hhD' : sg_h τ'.len D' ≤ D' / 4 := sg_h_le hlen' hD
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : Finset (ℕ × ℕ),
      T₂ = Finset.range (sg_n τ.len D') ×ˢ Finset.range (sg_n τ'.len D') := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ × ℕ → Set Phase, ∀ p, E p = {z | (sg_piece τ D' p.1).Hit₂ φ t₀ K
      (max D' (sg_δp τ τ' D' p)) (sg_piece τ' D' p.2) z z} := ⟨_, fun _ => rfl⟩
  have hcover : {z | τ.Hit₂ φ t₀ K D' τ' z z} ⊆ ⋃ p ∈ T₂, E p := by
    intro z hz
    obtain ⟨u, u', hD2, hu, hu'⟩ := hz
    obtain ⟨i, hi, hiu⟩ := sg_hit_piece hD hlen hu
    obtain ⟨j, hj, hju⟩ := sg_hit_piece hD hlen' hu'
    obtain ⟨-, hg2⟩ := sg_good_of_hit hD hhD hhD' hiu hju hD2
    rw [hT₂]
    refine Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, ?_⟩
    rw [hE]
    exact ⟨u, u', hg2, hiu, hju⟩
  have hE_bound : ∀ p ∈ T₂, RepulsiveChaos.markLaw f t₀ (E p) ≤ ENNReal.ofReal
      (Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) := by
    intro p hp
    rw [hT₂, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    by_cases hg : D' / 2 ≤ sg_δp τ τ' D' p
    · rw [if_pos hg]
      have hpiece := hP (sg_piece τ D' p.1) (sg_piece τ' D' p.2) (sg_piece_ok hN2 hτ hD hBU p.1 hp.1)
        (sg_piece_ok hN2 hτ' hD hBU' p.2 hp.2) (max D' (sg_δp τ τ' D' p)) (lt_of_lt_of_le hD (le_max_left _ _))
      rw [hE]
      refine hpiece.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [VisitTest.mean₂, sg_piece]
      ring
    · rw [if_neg hg, mul_zero, ENNReal.ofReal_zero]
      have hempty : E p = ∅ := by
        rw [hE]
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        obtain ⟨u, u', hD2, hu, hu'⟩ := hz
        exact hg (sg_good_of_hit hD hhD hhD' hu hu' (le_trans (le_max_left _ _) hD2)).1
      rw [hempty, measure_empty]
  have hint : ∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) =
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    sg_iter hD (by linarith) (by linarith)
  have hms : τ.meanSharp D' τ' = (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q := by
    unfold VisitTest.meanSharp; rw [hint]
  have hsumT : ∑ p ∈ T₂, (if D' / 2 ≤ sg_δp τ τ' D' p then
      sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) ≤
      27 / 8 * ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q := by
    rw [hT₂]
    exact sg_sum hD hh hh' (sg_n_mul hlen hD) (sg_n_mul hlen' hD) hhD hhD'
  have hKc : 0 ≤ τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hU.le hU'.le) (sq_nonneg _)) (sq_nonneg _)
  have hnn : ∀ p ∈ T₂, 0 ≤ Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) := by
    intro p _
    split_ifs
    · exact mul_nonneg (mul_nonneg hCv.le hKc)
        (div_nonneg (mul_nonneg hh.le hh'.le) (pow_nonneg (le_max_of_le_left hD.le) 3))
    · simp
  have hI0 : 0 ≤ ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D' q
  calc RepulsiveChaos.markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z}
      ≤ RepulsiveChaos.markLaw f t₀ (⋃ p ∈ T₂, E p) := measure_mono hcover
    _ ≤ ∑ p ∈ T₂, RepulsiveChaos.markLaw f t₀ (E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ T₂, ENNReal.ofReal (Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) :=
        Finset.sum_le_sum hE_bound
    _ = ENNReal.ofReal (∑ p ∈ T₂, Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) :=
        (ENNReal.ofReal_sum_of_nonneg hnn).symm
    _ ≤ ENNReal.ofReal ((27 / 8 * Cv) * τ.meanSharp D' τ') := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hms, ← Finset.mul_sum]
        have h1 : Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ∑ p ∈ T₂, (if D' / 2 ≤ sg_δp τ τ' D' p then
            sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) ≤
            Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * (27 / 8 * ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ
              Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) :=
          mul_le_mul_of_nonneg_left hsumT (mul_nonneg hCv.le hKc)
        calc Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ∑ p ∈ T₂, _ ≤ _ := h1
          _ = 27 / 8 * Cv * ((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
              ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) := by ring

/-- **`sg_group`**: the first conjunct of `GroupVisitMean` with the sharp mean `meanSharp`, under the
additional hypotheses `B/U ≤ D'/8` on both tests (the pieces of a test are then admissible). -/
theorem sg_group (hG : GroupVisitMean) (T pad Cf cf K c₁ : ℝ) (hK : 0 < K) (hc₁ : 0 < c₁) (m m₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase,
      ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ n : ℕ, n < m₀ → ∀ parent : Fin n → Fin (n + 1),
      (∀ u, (parent u).val < u.val + 1) →
      ∀ i₁ i₂ : Fin (n + 1), ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m →
        let μ := Measure.pi fun _ : Fin (n + 1) => markLaw f t₀
        let tree : Set (Fin (n + 1) → Phase) := {y | ∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)}
        ∀ D' : ℝ, sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' → τ.B / τ.U ≤ D' / 8 → τ'.B / τ'.U ≤ D' / 8 →
          (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)}) ≤
            ENNReal.ofReal (C * N * τ.meanSharp D' τ' * (N : ℝ) ^ (-c * n)) := by
  obtain ⟨C, c, hC, hc, N₀, hG'⟩ := hG T pad Cf cf K c₁ hK hc₁ m m₀
  refine ⟨27 / 8 * C, c, by positivity, hc, N₀, ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht n hn parent hpar i₁ i₂ τ τ' hτ hτ'
  intro μ tree D' hDle hBU hBU'
  have hD : 0 < D' := lt_of_lt_of_le (by unfold sc; positivity) hDle
  obtain ⟨hlen, hU, hB⟩ := sg_pos_of_ok hN2 hτ
  obtain ⟨hlen', hU', hB'⟩ := sg_pos_of_ok hN2 hτ'
  have hh : 0 < sg_h τ.len D' := sg_h_pos hlen hD
  have hh' : 0 < sg_h τ'.len D' := sg_h_pos hlen' hD
  have hhD : sg_h τ.len D' ≤ D' / 4 := sg_h_le hlen hD
  have hhD' : sg_h τ'.len D' ≤ D' / 4 := sg_h_le hlen' hD
  have hpc : ∀ i < sg_n τ.len D', (sg_piece τ D' i).Ok φ t₀ N m := fun i hi =>
    sg_piece_ok hN2 hτ hD hBU i hi
  have hpc' : ∀ j < sg_n τ'.len D', (sg_piece τ' D' j).Ok φ t₀ N m := fun j hj =>
    sg_piece_ok hN2 hτ' hD hBU' j hj
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : Finset (ℕ × ℕ),
      T₂ = Finset.range (sg_n τ.len D') ×ˢ Finset.range (sg_n τ'.len D') := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ × ℕ → Set (Fin (n + 1) → Phase), ∀ p, E p = tree ∩
      {y | (sg_piece τ D' p.1).Hit₂ φ t₀ K (max D' (sg_δp τ τ' D' p)) (sg_piece τ' D' p.2) (y i₁) (y i₂)} :=
    ⟨_, fun _ => rfl⟩
  have hcover : tree ∩ {y | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)} ⊆ ⋃ p ∈ T₂, E p := by
    rintro y ⟨hyt, hy⟩
    obtain ⟨u, u', hD2, hu, hu'⟩ := hy
    obtain ⟨i, hi, hiu⟩ := sg_hit_piece hD hlen hu
    obtain ⟨j, hj, hju⟩ := sg_hit_piece hD hlen' hu'
    obtain ⟨-, hg2⟩ := sg_good_of_hit hD hhD hhD' hiu hju hD2
    rw [hT₂]
    refine Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, ?_⟩
    rw [hE]
    exact ⟨hyt, u, u', hg2, hiu, hju⟩
  have hE_bound : ∀ p ∈ T₂, N ^ (n + 1) * μ (E p) ≤ ENNReal.ofReal
      ((C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) := by
    intro p hp
    rw [hT₂, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    by_cases hg : D' / 2 ≤ sg_δp τ τ' D' p
    · rw [if_pos hg]
      have key := hG' f hf φ hφ N hN hN2 t₀ ht n hn parent hpar i₁ i₂ (sg_piece τ D' p.1) (sg_piece τ' D' p.2)
        (hpc _ hp.1) (hpc' _ hp.2)
      have hpiece := key.1 (max D' (sg_δp τ τ' D' p)) (le_trans hDle (le_max_left _ _))
      rw [hE]
      refine hpiece.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [VisitTest.mean₂, sg_piece]
      ring
    · rw [if_neg hg, mul_zero, ENNReal.ofReal_zero]
      have hempty : E p = ∅ := by
        rw [hE]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hz
        obtain ⟨u, u', hD2, hu, hu'⟩ := hz
        exact hg (sg_good_of_hit hD hhD hhD' hu hu' (le_trans (le_max_left _ _) hD2)).1
      rw [hempty, measure_empty, mul_zero]
  have hint : ∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) =
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    sg_iter hD (by linarith) (by linarith)
  have hms : τ.meanSharp D' τ' = (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q := by
    unfold VisitTest.meanSharp; rw [hint]
  have hsumT : ∑ p ∈ T₂, (if D' / 2 ≤ sg_δp τ τ' D' p then
      sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) ≤
      27 / 8 * ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q := by
    rw [hT₂]
    exact sg_sum hD hh hh' (sg_n_mul hlen hD) (sg_n_mul hlen' hD) hhD hhD'
  have hKc : 0 ≤ τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hU.le hU'.le) (sq_nonneg _)) (sq_nonneg _)
  have hK0 : 0 ≤ C * N * (N : ℝ) ^ (-c * n) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hnn : ∀ p ∈ T₂, 0 ≤ (C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) := by
    intro p _
    split_ifs
    · exact mul_nonneg (mul_nonneg hK0 hKc)
        (div_nonneg (mul_nonneg hh.le hh'.le) (pow_nonneg (le_max_of_le_left hD.le) 3))
    · simp
  have hI0 : 0 ≤ ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D' q
  calc (N : ℝ≥0∞) ^ (n + 1) * μ (tree ∩ {y | τ.Hit₂ φ t₀ K D' τ' (y i₁) (y i₂)})
      ≤ (N : ℝ≥0∞) ^ (n + 1) * μ (⋃ p ∈ T₂, E p) := by gcongr
    _ ≤ (N : ℝ≥0∞) ^ (n + 1) * ∑ p ∈ T₂, μ (E p) := by
        gcongr
        exact measure_biUnion_finset_le _ _
    _ = ∑ p ∈ T₂, (N : ℝ≥0∞) ^ (n + 1) * μ (E p) := Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ T₂, ENNReal.ofReal ((C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) :=
        Finset.sum_le_sum hE_bound
    _ = ENNReal.ofReal (∑ p ∈ T₂, (C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) :=
        (ENNReal.ofReal_sum_of_nonneg hnn).symm
    _ ≤ ENNReal.ofReal ((27 / 8 * C) * N * τ.meanSharp D' τ' * (N : ℝ) ^ (-c * n)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hms]
        have h1 : ∑ p ∈ T₂, (C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
            (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)
            = (C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
              ∑ p ∈ T₂, (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) := by
          rw [Finset.mul_sum]
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hsumT (mul_nonneg hK0 hKc)
        have h3 : (C * N * (N : ℝ) ^ (-c * n)) * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
              (27 / 8 * ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q)
            = (27 / 8 * C) * N * ((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
              ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) * (N : ℝ) ^ (-c * n) := by ring
        linarith [h2, h3]

end ChaosF.Proofs
