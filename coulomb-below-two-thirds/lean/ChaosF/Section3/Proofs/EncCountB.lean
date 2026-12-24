module

public import ChaosF.Section3.Proofs.EncCountA
public import ChaosF.Setting.Sanity

/-! # Part F, Section 3: the pair estimate of the test functions (prefix `ec_`)

Pure algebra of the symmetrised pair sums, and additivity of the derivative functional `ec_G` in the acceleration. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- Symmetrisation of a double sum over the ordered pairs of a finite set. -/
lemma ec_pair_sym {E ι : Type*} [AddCommGroup E] [LinearOrder ι] (S : Finset ι) (g : ι → E → ℝ) (k : ι → ι → E)
    (hg : ∀ l a, g l (-a) = -g l a) (hk : ∀ i l, k l i = -k i l) :
    ∑ i ∈ S, ∑ l ∈ S.erase i, g i (k i l) =
      ∑ i ∈ S, ∑ l ∈ S.filter (fun l => i < l), (g i (k i l) - g l (k i l)) := by
  classical
  set Q : ι → ι → ℝ := fun i l => if l = i then 0 else g i (k i l) with hQ
  set R : ι → ι → ℝ := fun i l => if i < l then g i (k i l) - g l (k i l) else 0 with hR
  have hL : ∀ i, ∑ l ∈ S.erase i, g i (k i l) = ∑ l ∈ S, Q i l := by
    intro i
    rw [← Finset.sum_erase S (f := Q i) (a := i) (by simp [hQ])]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [hQ, if_neg (Finset.ne_of_mem_erase hl)]
  have hRS : ∀ i, ∑ l ∈ S.filter (fun l => i < l), (g i (k i l) - g l (k i l)) = ∑ l ∈ S, R i l := by
    intro i
    rw [Finset.sum_filter]
  have key : ∀ i l, i < l → Q i l + Q l i = R i l + R l i := by
    intro i l h
    have hne : l ≠ i := h.ne'
    have hne' : i ≠ l := h.ne
    have h' : ¬ l < i := not_lt.2 h.le
    simp only [hQ, hR, if_neg hne, if_neg hne', if_pos h, if_neg h', hk i l, hg]
    ring
  have hpt : ∀ i l, Q i l + Q l i = R i l + R l i := by
    intro i l
    rcases lt_trichotomy i l with h | rfl | h
    · exact key i l h
    · simp [hQ, hR]
    · have := key l i h
      linarith
  have hsum2 : ∑ i ∈ S, ∑ l ∈ S, Q i l = ∑ i ∈ S, ∑ l ∈ S, R i l := by
    have e1 : ∑ i ∈ S, ∑ l ∈ S, Q i l = ∑ i ∈ S, ∑ l ∈ S, Q l i := Finset.sum_comm
    have e2 : ∑ i ∈ S, ∑ l ∈ S, R i l = ∑ i ∈ S, ∑ l ∈ S, R l i := Finset.sum_comm
    have e3 : ∑ i ∈ S, ∑ l ∈ S, (Q i l + Q l i) = ∑ i ∈ S, ∑ l ∈ S, (R i l + R l i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hpt i l
    simp only [Finset.sum_add_distrib] at e3
    linarith
  calc ∑ i ∈ S, ∑ l ∈ S.erase i, g i (k i l) = ∑ i ∈ S, ∑ l ∈ S, Q i l :=
        Finset.sum_congr rfl fun i _ => hL i
    _ = ∑ i ∈ S, ∑ l ∈ S, R i l := hsum2
    _ = _ := Finset.sum_congr rfl fun i _ => (hRS i).symm

/-- The charge is nonnegative. -/
lemma ec_charge_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  positivity

/-- `ec_G` is additive in the acceleration. -/
lemma ec_G_add (Hs Wr u : ℝ) (c z : Phase) (a b : Pos) :
    ec_G Hs Wr c z u (a + b) = ec_G Hs Wr c z u a + ec_G Hs Wr c z u b := by
  unfold ec_G
  have h : Wr⁻¹ • ((-(u / Hs) • (a + b), a + b) : Phase) =
      Wr⁻¹ • ((-(u / Hs) • a, a) : Phase) + Wr⁻¹ • ((-(u / Hs) • b, b) : Phase) := by
    refine Prod.ext ?_ ?_ <;> simp [smul_add]
  rw [h, map_add]

/-- `ec_G` vanishes at the zero acceleration. -/
lemma ec_G_zero_acc (Hs Wr u : ℝ) (c z : Phase) : ec_G Hs Wr c z u 0 = 0 := by
  unfold ec_G
  have h : Wr⁻¹ • ((-(u / Hs) • (0 : Pos), (0 : Pos)) : Phase) = 0 := by simp
  rw [h, map_zero]

/-- `ec_G` is odd in the acceleration. -/
lemma ec_G_neg (Hs Wr u : ℝ) (c z : Phase) (a : Pos) : ec_G Hs Wr c z u (-a) = -ec_G Hs Wr c z u a := by
  have h := ec_G_add Hs Wr u c z a (-a)
  rw [add_neg_cancel, ec_G_zero_acc] at h
  linarith

/-- `ec_G` is additive over finite sums of accelerations. -/
lemma ec_G_sum {ι : Type*} (Hs Wr u : ℝ) (c z : Phase) (s : Finset ι) (a : ι → Pos) :
    ec_G Hs Wr c z u (∑ l ∈ s, a l) = ∑ l ∈ s, ec_G Hs Wr c z u (a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ec_G_zero_acc]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ec_G_add, ih]

/-- The reference radius `R₁` is positive. -/
lemma ec_R1_pos (D : Block N) (hN : 2 ≤ N) : 0 < D.par.R1 N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos hNpos _
  unfold Sparse.Params.R1
  exact mul_pos (Real.rpow_pos_of_pos hNpos _) hW

/-- The sets before the entries are monotone in the entry number. -/
lemma ec_before_mono {D : Block N} {H : Entries N} {n m : ℕ} (h : n ≤ m) : H.before D n ⊆ H.before D m := by
  intro x hx
  unfold Entries.before at hx ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  rcases hx with hx | ⟨k, hk, hxk⟩
  · exact Or.inl hx
  · exact Or.inr ⟨k, lt_of_lt_of_le hk (min_le_min_right _ h), hxk⟩

/-- Before the time `t' < t_α`, the labels of `before n` and of `before α` with entry at most `t'` agree. -/
lemma ec_members_eq {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {α n : ℕ}
    (hαn : α ≤ n) (hαl : α < H.len) {t' : ℝ} (ht' : t' < H.time α) :
    (H.before D n).filter (fun i => H.entry D i ≤ t') = (H.before D α).filter (fun i => H.entry D i ≤ t') := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨?_, hle⟩
    unfold Entries.before at hx ⊢
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
    rcases hx with hO | ⟨k, hk, hxk⟩
    · exact Or.inl hO
    · by_cases hkα : k < α
      · exact Or.inr ⟨k, lt_min hkα (lt_trans hkα hαl), hxk⟩
      · push_neg at hkα
        have hkl : k < H.len := lt_of_lt_of_le hk (min_le_right _ _)
        have h1 := hH.mono α k hkα hkl
        have h2 := ec_entry_ge hH hD hkl hxk
        linarith
  · rintro ⟨hx, hle⟩
    exact ⟨ec_before_mono hαn hx, hle⟩

/-- The level before the entry `n` agrees with the level before the entry `α`, at the times `u < t_α`. -/
lemma ec_level_eq {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {α n : ℕ}
    (hαn : α ≤ n) (hαl : α < H.len) {u : ℝ} (hu : u < H.time α) (z : Phase) :
    Sparse.level D.par (H.before D n) (H.entry D) D.γ u z = Sparse.level D.par (H.before D α) (H.entry D) D.γ u z := by
  have hm : ∀ t', t' ≤ u → Sparse.members (H.before D n) (H.entry D) t' =
      Sparse.members (H.before D α) (H.entry D) t' := fun t' ht' => ec_members_eq hH hD hαn hαl (lt_of_le_of_lt ht' hu)
  have hC1 : ∀ V c, Sparse.Crowded1 D.par (H.before D n) (H.entry D) D.γ u V c ↔
      Sparse.Crowded1 D.par (H.before D α) (H.entry D) D.γ u V c := by
    intro V c
    unfold Sparse.Crowded1
    constructor
    · rintro ⟨h1, h2, h3, t', ht', hc⟩
      refine ⟨h1, h2, h3, t', ht', ?_⟩
      rw [← hm t' ht'.2]
      exact hc
    · rintro ⟨h1, h2, h3, t', ht', hc⟩
      refine ⟨h1, h2, h3, t', ht', ?_⟩
      rw [hm t' ht'.2]
      exact hc
  have hC2 : ∀ V a c, Sparse.Crowded2 D.par (H.before D n) (H.entry D) D.γ u V a c ↔
      Sparse.Crowded2 D.par (H.before D α) (H.entry D) D.γ u V a c := by
    intro V a c
    unfold Sparse.Crowded2
    constructor
    · rintro ⟨h1, h2, h3, h4, t', ht', ht'u, hc⟩
      refine ⟨h1, h2, h3, h4, t', ht', ht'u, ?_⟩
      rw [← hm t' ht'u]
      exact hc
    · rintro ⟨h1, h2, h3, h4, t', ht', ht'u, hc⟩
      refine ⟨h1, h2, h3, h4, t', ht', ht'u, ?_⟩
      rw [hm t' ht'u]
      exact hc
  unfold Sparse.level
  congr 1
  ext r
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ((h | ⟨V, c, h1, h2⟩) | ⟨V, a, c, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨V, c, (hC1 V c).1 h1, h2⟩)
    · exact Or.inr ⟨V, a, c, (hC2 V a c).1 h1, h2⟩
  · rintro ((h | ⟨V, c, h1, h2⟩) | ⟨V, a, c, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨V, c, (hC1 V c).2 h1, h2⟩)
    · exact Or.inr ⟨V, a, c, (hC2 V a c).2 h1, h2⟩

/-- The transported marks of two labels at a time `u ≤ 2 Hs` are within `3 relSize`. -/
lemma ec_mark_diff_le (Hs u : ℝ) (hHs : 0 < Hs) (hu0 : 0 ≤ u) (hu : u ≤ 2 * Hs) (z z' : Phase) :
    ‖Sparse.mark Hs 0 u z - Sparse.mark Hs 0 u z'‖ ≤ 3 * Sparse.relSize Hs z z' := by
  have hfst : Sparse.mark Hs 0 u z - Sparse.mark Hs 0 u z' =
      (Hs⁻¹ • ((z.1 - z'.1) - u • (z.2 - z'.2)), z.2 - z'.2) := by
    refine Prod.ext ?_ ?_
    · simp only [Sparse.mark, Prod.fst_sub, Prod.snd_sub, sub_zero]
      module
    · simp only [Sparse.mark, Prod.fst_sub, Prod.snd_sub]
  have hq : u * Hs⁻¹ ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hu (inv_nonneg.2 hHs.le)
    rwa [mul_assoc, mul_inv_cancel₀ hHs.ne', mul_one] at this
  have hd1 : 0 ≤ ‖z.1 - z'.1‖ := norm_nonneg _
  have hd2 : 0 ≤ ‖z.2 - z'.2‖ := norm_nonneg _
  have hrel : Sparse.relSize Hs z z' = ‖z.2 - z'.2‖ + ‖z.1 - z'.1‖ / Hs := rfl
  have hfirst : ‖Hs⁻¹ • ((z.1 - z'.1) - u • (z.2 - z'.2))‖ ≤ 3 * Sparse.relSize Hs z z' := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hHs).le, hrel]
    have h1 : ‖(z.1 - z'.1) - u • (z.2 - z'.2)‖ ≤ ‖z.1 - z'.1‖ + u * ‖z.2 - z'.2‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hu0]
    have h2 : Hs⁻¹ * ‖(z.1 - z'.1) - u • (z.2 - z'.2)‖ ≤ Hs⁻¹ * (‖z.1 - z'.1‖ + u * ‖z.2 - z'.2‖) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hHs.le)
    have h3 : Hs⁻¹ * (‖z.1 - z'.1‖ + u * ‖z.2 - z'.2‖) = ‖z.1 - z'.1‖ * Hs⁻¹ + (u * Hs⁻¹) * ‖z.2 - z'.2‖ := by ring
    have h4 : (u * Hs⁻¹) * ‖z.2 - z'.2‖ ≤ 2 * ‖z.2 - z'.2‖ := mul_le_mul_of_nonneg_right hq hd2
    have h5 : ‖z.1 - z'.1‖ / Hs = ‖z.1 - z'.1‖ * Hs⁻¹ := div_eq_mul_inv _ _
    have h6 : 0 ≤ ‖z.1 - z'.1‖ * Hs⁻¹ := mul_nonneg hd1 (inv_nonneg.2 hHs.le)
    rw [h5]
    nlinarith
  rw [hfst, Prod.norm_def]
  apply max_le
  · exact hfirst
  · have : 0 ≤ ‖z.1 - z'.1‖ / Hs := div_nonneg hd1 hHs.le
    rw [hrel]
    linarith

/-- The bound `min(d, W_r)/W_r² ≤ 12 min(rel, K)/K²` when `W_r ≤ K ≤ 2 W_r` and `d ≤ 3 rel`. -/
lemma ec_min_bound {d rel K Wr : ℝ} (hWr : 0 < Wr) (hK1 : Wr ≤ K) (hK2 : K ≤ 2 * Wr) (hrel : 0 ≤ rel)
    (hd : d ≤ 3 * rel) : min d Wr / Wr ^ 2 ≤ 12 * (min rel K / K ^ 2) := by
  have hKpos : 0 < K := lt_of_lt_of_le hWr hK1
  have hm0 : 0 ≤ min rel K := le_min hrel hKpos.le
  have hA : min d Wr ≤ 3 * min rel K := by
    have hB : min d Wr ≤ 3 * min rel Wr := by
      rcases le_total rel Wr with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith)
    have hC : min rel Wr ≤ min rel K := le_min (min_le_left _ _) ((min_le_right _ _).trans hK1)
    linarith
  have h4 : 1 / Wr ^ 2 ≤ 4 / K ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc min d Wr / Wr ^ 2 = min d Wr * (1 / Wr ^ 2) := by rw [mul_one_div]
    _ ≤ (3 * min rel K) * (1 / Wr ^ 2) :=
        mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ (3 * min rel K) * (4 / K ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 12 * (min rel K / K ^ 2) := by ring

/-- **The pair estimate.** For a pair `i < l` of labels, the sum over the encounter entries `α ∈ 𝒜` (all with `u < t_α`) of the
difference of the derivatives of the test functions is bounded by the pair term of `sparseSum` at the radius `R ≥ 2 W_r`. -/
lemma ec_pair_sum {L L2 : ℝ} (hL0 : 0 ≤ L) (hL20 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖)
    {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (hL3 : 3 ≤ logScale N ^ 2) {cA C₁ : ℝ} {mA : ℕ} (hA : D.par.Admissible N cA C₁ mA)
    {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (𝒜 : Finset ℕ) (jj : ℕ → Fin N)
    (h𝒜 : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ D.grp (H.rep α) ∧ ¬ H.Marked D α (H.time α) (jj α))
    {R : ℝ} (hR : 2 * sc eWr N ≤ R) {i l : Fin N} :
    |∑ α ∈ 𝒜, (ec_G (sc eH N) (sc eWr N) (Sparse.mark (sc eH N) 0 0 (D.γ 0 (jj α)))
          (Sparse.mark (sc eH N) 0 u (D.γ u i)) u (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)) -
        ec_G (sc eH N) (sc eWr N) (Sparse.mark (sc eH N) 0 0 (D.γ 0 (jj α)))
          (Sparse.mark (sc eH N) 0 u (D.γ u l)) u (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)))| ≤
      48 * (L2 + 2 * L) * (if Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i l ≤ R then
        Sparse.pairF D.ζ D.ε (D.γ u) i l * min (Sparse.relSize (sc eH N) (D.γ u i) (D.γ u l))
          (Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i l) /
          (Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i l) ^ 2 else 0) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
  have hW : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have hpar := ec_par_pos D hN
  have hR1 := ec_R1_pos D hN
  have hq := ec_charge_nonneg N
  set v : Pos := charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1) with hv
  set pF : ℝ := Sparse.pairF D.ζ D.ε (D.γ u) i l with hpF
  set mi : Phase := Sparse.mark (sc eH N) 0 u (D.γ u i) with hmi
  set ml : Phase := Sparse.mark (sc eH N) 0 u (D.γ u l) with hml
  set cc : ℕ → Phase := fun α => Sparse.mark (sc eH N) 0 0 (D.γ 0 (jj α)) with hcc
  set K : ℝ := Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i l with hK
  set rel : ℝ := Sparse.relSize (sc eH N) (D.γ u i) (D.γ u l) with hrel
  have hpF0 : 0 ≤ pF := by
    rw [hpF, Sparse.pairF]
    exact mul_nonneg hq (norm_nonneg _)
  have hvn : ‖v‖ = pF := by
    rw [hv, hpF, Sparse.pairF, norm_smul, Real.norm_of_nonneg hq]
  have hu2 : ∀ α ∈ 𝒜, u ≤ 2 * sc eH N := fun α hα =>
    ((h𝒜 α hα).2.2.1.le.trans (hH.range α (h𝒜 α hα).2.1).2).trans hD.range.2
  have hterm : ∀ α ∈ 𝒜, ‖ec_G (sc eH N) (sc eWr N) (cc α) mi u v - ec_G (sc eH N) (sc eWr N) (cc α) ml u v‖ ≤
      2 * (L2 + 2 * L) * min ‖mi - ml‖ (sc eWr N) / (sc eWr N) ^ 2 * pF := by
    intro α hα
    have h := ec_G_bound_two hL0 hL20 hL hL2 (cc α) mi ml v hHs hW hu0 (hu2 α hα)
    rw [hvn] at h
    exact h
  have hzero : ∀ α ∈ 𝒜, ¬ (‖mi - cc α‖ ≤ 10 * sc eWr N ∨ ‖ml - cc α‖ ≤ 10 * sc eWr N) →
      ec_G (sc eH N) (sc eWr N) (cc α) mi u v - ec_G (sc eH N) (sc eWr N) (cc α) ml u v = 0 := by
    intro α _ hnot
    push_neg at hnot
    rw [ec_G_zero (cc α) mi v hW hnot.1, ec_G_zero (cc α) ml v hW hnot.2, sub_self]
  have hcard : (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N ∨ ‖ml - cc α‖ ≤ 10 * sc eWr N)).card ≤ 2 := by
    have hsub : 𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N ∨ ‖ml - cc α‖ ≤ 10 * sc eWr N) ⊆
        𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N) ∪ 𝒜.filter (fun α => ‖ml - cc α‖ ≤ 10 * sc eWr N) := by
      intro α hα
      rw [Finset.mem_filter] at hα
      rw [Finset.mem_union]
      rcases hα.2 with h | h
      · exact Or.inl (Finset.mem_filter.2 ⟨hα.1, h⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨hα.1, h⟩)
    have c1 : (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact ec_eq_of_close hH hD hN (h𝒜 a ha.1).2.1 (h𝒜 b hb.1).2.1 (h𝒜 a ha.1).2.2.2.1 (h𝒜 b hb.1).2.2.2.1 ha.2 hb.2
    have c2 : (𝒜.filter (fun α => ‖ml - cc α‖ ≤ 10 * sc eWr N)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      exact ec_eq_of_close hH hD hN (h𝒜 a ha.1).2.1 (h𝒜 b hb.1).2.1 (h𝒜 a ha.1).2.2.2.1 (h𝒜 b hb.1).2.2.2.1 ha.2 hb.2
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  set B : ℝ := 2 * (L2 + 2 * L) * min ‖mi - ml‖ (sc eWr N) / (sc eWr N) ^ 2 * pF with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h1 : 0 ≤ 2 * (L2 + 2 * L) := by linarith
    have h2 : 0 ≤ min ‖mi - ml‖ (sc eWr N) := le_min (norm_nonneg _) hW.le
    exact mul_nonneg (div_nonneg (mul_nonneg h1 h2) (sq_nonneg _)) hpF0
  have hsumabs : |∑ α ∈ 𝒜, (ec_G (sc eH N) (sc eWr N) (cc α) mi u v - ec_G (sc eH N) (sc eWr N) (cc α) ml u v)| ≤ 2 * B := by
    calc _ ≤ ∑ α ∈ 𝒜, |ec_G (sc eH N) (sc eWr N) (cc α) mi u v - ec_G (sc eH N) (sc eWr N) (cc α) ml u v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α ∈ 𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N ∨ ‖ml - cc α‖ ≤ 10 * sc eWr N),
            |ec_G (sc eH N) (sc eWr N) (cc α) mi u v - ec_G (sc eH N) (sc eWr N) (cc α) ml u v| := by
          rw [Finset.sum_filter_of_ne]
          intro α hα hne
          by_contra hc
          exact hne (by rw [hzero α hα hc, abs_zero])
      _ ≤ (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N ∨ ‖ml - cc α‖ ≤ 10 * sc eWr N)).card • B := by
          apply Finset.sum_le_card_nsmul
          intro α hα
          rw [Finset.mem_filter] at hα
          rw [(Real.norm_eq_abs _).symm]
          exact hterm α hα.1
      _ ≤ 2 * B := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
  have hK1 : sc eWr N ≤ K :=
    le_min (sl_ge D.par (H.before D n) (H.entry D) D.γ u mi hpar.1 hpar.2.1 hR1)
      (sl_ge D.par (H.before D n) (H.entry D) D.γ u ml hpar.1 hpar.2.1 hR1)
  by_cases hT : (𝒜.filter (fun α => ‖mi - cc α‖ ≤ 10 * sc eWr N ∨ ‖ml - cc α‖ ≤ 10 * sc eWr N)).Nonempty
  · obtain ⟨α₀, hα₀⟩ := hT
    rw [Finset.mem_filter] at hα₀
    obtain ⟨hα₀𝒜, hact⟩ := hα₀
    have hα₀n : α₀ ≤ n := (h𝒜 α₀ hα₀𝒜).1.le
    have hlev : K ≤ 2 * sc eWr N := by
      rcases hact with h | h
      · have h1 := ec_level hH hD hN hL3 hA (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.2.2 hu0 (h𝒜 α₀ hα₀𝒜).2.2.1 h
        have h2 := ec_level_eq hH hD hα₀n (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.1 mi
        calc K ≤ Sparse.level D.par (H.before D n) (H.entry D) D.γ u mi := min_le_left _ _
          _ = Sparse.level D.par (H.before D α₀) (H.entry D) D.γ u mi := h2
          _ ≤ 2 * D.par.Wr := h1
          _ = 2 * sc eWr N := rfl
      · have h1 := ec_level hH hD hN hL3 hA (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.2.2 hu0 (h𝒜 α₀ hα₀𝒜).2.2.1 h
        have h2 := ec_level_eq hH hD hα₀n (h𝒜 α₀ hα₀𝒜).2.1 (h𝒜 α₀ hα₀𝒜).2.2.1 ml
        calc K ≤ Sparse.level D.par (H.before D n) (H.entry D) D.γ u ml := min_le_right _ _
          _ = Sparse.level D.par (H.before D α₀) (H.entry D) D.γ u ml := h2
          _ ≤ 2 * D.par.Wr := h1
          _ = 2 * sc eWr N := rfl
    have hdist : ‖mi - ml‖ ≤ 3 * rel :=
      ec_mark_diff_le (sc eH N) u hHs hu0 (hu2 α₀ hα₀𝒜) (D.γ u i) (D.γ u l)
    have hrel0 : 0 ≤ rel := add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hHs.le)
    have hmin := ec_min_bound (d := ‖mi - ml‖) (rel := rel) (K := K) hW hK1 hlev hrel0 hdist
    have hKR : K ≤ R := hlev.trans (by linarith)
    rw [if_pos hKR]
    have hB_le : B ≤ 2 * (L2 + 2 * L) * (12 * (min rel K / K ^ 2)) * pF := by
      rw [hB]
      have h3 : 2 * (L2 + 2 * L) * min ‖mi - ml‖ (sc eWr N) / (sc eWr N) ^ 2 =
          2 * (L2 + 2 * L) * (min ‖mi - ml‖ (sc eWr N) / (sc eWr N) ^ 2) := by ring
      rw [h3]
      apply mul_le_mul_of_nonneg_right _ hpF0
      exact mul_le_mul_of_nonneg_left hmin (by linarith)
    calc _ ≤ 2 * B := hsumabs
      _ ≤ 2 * (2 * (L2 + 2 * L) * (12 * (min rel K / K ^ 2)) * pF) := mul_le_mul_of_nonneg_left hB_le (by norm_num)
      _ = 48 * (L2 + 2 * L) * (pF * min rel K / K ^ 2) := by ring
  · have hz : ∑ α ∈ 𝒜, (ec_G (sc eH N) (sc eWr N) (cc α) mi u v - ec_G (sc eH N) (sc eWr N) (cc α) ml u v) = 0 :=
      Finset.sum_eq_zero fun α hα => hzero α hα (fun hc => hT ⟨α, Finset.mem_filter.2 ⟨hα, hc⟩⟩)
    rw [hz, abs_zero]
    apply mul_nonneg (mul_nonneg (by norm_num) (by linarith))
    split_ifs
    · exact div_nonneg (mul_nonneg hpF0 (le_min (add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hHs.le))
        (by linarith))) (sq_nonneg _)
    · exact le_refl 0

/-- A sum of terms bounded by `M`, of which at most one is not zero, is bounded by `M`. -/
lemma ec_sum_act (𝒜 : Finset ℕ) (G : ℕ → ℝ) (act : ℕ → Prop) [DecidablePred act] {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ α ∈ 𝒜, |G α| ≤ M) (hz : ∀ α ∈ 𝒜, ¬ act α → G α = 0) (hc : (𝒜.filter act).card ≤ 1) :
    |∑ α ∈ 𝒜, G α| ≤ M := by
  calc |∑ α ∈ 𝒜, G α| ≤ ∑ α ∈ 𝒜, |G α| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α ∈ 𝒜.filter act, |G α| := by
        rw [Finset.sum_filter_of_ne]
        intro α hα hne
        by_contra hc'
        exact hne (by rw [hz α hα hc', abs_zero])
    _ ≤ (𝒜.filter act).card • M := Finset.sum_le_card_nsmul _ _ _ (fun α hα => hG α (Finset.mem_filter.1 hα).1)
    _ ≤ M := by
        rw [nsmul_eq_mul]
        have : ((𝒜.filter act).card : ℝ) ≤ 1 := by exact_mod_cast hc
        nlinarith

/-- The derivative of the test function as a sum over the other labels. -/
lemma ec_gi_eq_sum (D : Block N) (Hs Wr : ℝ) (c : Phase) (i : Fin N) (u : ℝ) :
    ec_gi D Hs Wr c i u = ∑ l ∈ Finset.univ.erase i,
      ec_G Hs Wr c (Sparse.mark Hs 0 u (D.γ u i)) u (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)) := by
  unfold ec_gi
  rw [Finset.smul_sum, ec_G_sum]

/-- Splitting the other labels into those of `S` and those outside `S`. -/
lemma ec_split_erase {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (f : Fin N → ℝ) :
    ∑ l ∈ Finset.univ.erase i, f l = ∑ l ∈ S.erase i, f l + ∑ l ∈ (Finset.univ.erase i).filter (fun l => l ∉ S), f l := by
  classical
  have hf : (Finset.univ.erase i).filter (fun l => l ∈ S) = S.erase i := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l => l ∈ S), hf]

/-- The lower bound `W_r ≤ K_ij` for the pair level. -/
lemma ec_K_ge (D : Block N) (H : Entries N) (hN : 2 ≤ N) (A : Finset (Fin N)) (u : ℝ) (i l : Fin N) :
    sc eWr N ≤ Sparse.pairLevel D.par A (H.entry D) D.γ u i l := by
  have hpar := ec_par_pos D hN
  have hR1 := ec_R1_pos D hN
  exact le_min (sl_ge D.par A (H.entry D) D.γ u _ hpar.1 hpar.2.1 hR1)
    (sl_ge D.par A (H.entry D) D.γ u _ hpar.1 hpar.2.1 hR1)

/-- The centre of the encounter entry `α`. -/
noncomputable def ec_cen (D : Block N) (jj : ℕ → Fin N) (α : ℕ) : Phase :=
  Sparse.mark (sc eH N) 0 0 (D.γ 0 (jj α))

/-- The internal derivative of the label `i` at the centre `c`, with the force of `l`. -/
noncomputable def ec_Gl (D : Block N) (u : ℝ) (c : Phase) (i l : Fin N) : ℝ :=
  ec_G (sc eH N) (sc eWr N) c (Sparse.mark (sc eH N) 0 u (D.γ u i)) u
    (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))

/-- The derivative of the label `l` at the centre `c`, with the force of `i` on `l`. -/
noncomputable def ec_Gr (D : Block N) (u : ℝ) (c : Phase) (i l : Fin N) : ℝ :=
  ec_G (sc eH N) (sc eWr N) c (Sparse.mark (sc eH N) 0 u (D.γ u l)) u
    (charge N • coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))

/-- The integrand of the pair term of `sparseSum` at the radius `R`. -/
noncomputable def ec_T (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) (i j : Fin N) : ℝ :=
  if Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j ≤ R then
    Sparse.pairF D.ζ D.ε (D.γ u) i j * min (Sparse.relSize (sc eH N) (D.γ u i) (D.γ u j))
      (Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j) /
      (Sparse.pairLevel D.par (H.before D n) (H.entry D) D.γ u i j) ^ 2
  else 0

/-- Splitting the other labels for `i ∈ S`: those of `S` and those outside `S`. -/
lemma ec_split_erase2 {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) (f : Fin N → ℝ) :
    ∑ l ∈ Finset.univ.erase i, f l = ∑ l ∈ S.erase i, f l + ∑ l ∈ Finset.univ.filter (fun l => l ∉ S), f l := by
  rw [ec_split_erase hi f]
  congr 1
  congr 1
  ext l
  constructor
  · intro hl
    obtain ⟨_, h⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  · intro hl
    obtain ⟨_, h⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun e => h (by rw [e]; exact hi), Finset.mem_univ _⟩, h⟩

/-- The external part for one label: the sum over the encounter entries is bounded by the external force. -/
lemma ec_ext_i {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L) {D : Block N} {H : Entries N}
    (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N) {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (𝒜 : Finset ℕ)
    (jj : ℕ → Fin N)
    (h𝒜 : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ D.grp (H.rep α) ∧ ¬ H.Marked D α (H.time α) (jj α))
    (i : Fin N) (E : Finset (Fin N)) :
    |∑ α ∈ 𝒜, ∑ l ∈ E, ec_Gl D u (ec_cen D jj α) i l| ≤
      2 * L / sc eWr N * ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
  have hW : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have hq := ec_charge_nonneg N
  have hL' : 0 ≤ 2 * L / sc eWr N := div_nonneg (by linarith) hW.le
  have hu2 : ∀ α ∈ 𝒜, u ≤ 2 * sc eH N := fun α hα =>
    ((h𝒜 α hα).2.2.1.le.trans (hH.range α (h𝒜 α hα).2.1).2).trans hD.range.2
  set w : Pos := charge N • ∑ l ∈ E, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1) with hw
  have hsum : ∀ α, ∑ l ∈ E, ec_Gl D u (ec_cen D jj α) i l =
      ec_G (sc eH N) (sc eWr N) (ec_cen D jj α) (Sparse.mark (sc eH N) 0 u (D.γ u i)) u w := by
    intro α
    unfold ec_Gl
    rw [hw, Finset.smul_sum, ec_G_sum]
  rw [Finset.sum_congr rfl (fun α _ => hsum α)]
  have hnorm : ‖w‖ ≤ ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := by
    rw [hw, norm_smul, Real.norm_of_nonneg hq]
    calc charge N * ‖∑ l ∈ E, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)‖
        ≤ charge N * ∑ l ∈ E, ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq
      _ = ∑ l ∈ E, charge N * ‖coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1)‖ := Finset.mul_sum _ _ _
      _ = ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := by
          apply Finset.sum_congr rfl
          intro l _
          unfold Sparse.pairF
          rfl
  have hc : (𝒜.filter (fun α => ‖Sparse.mark (sc eH N) 0 u (D.γ u i) - ec_cen D jj α‖ ≤ 10 * sc eWr N)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact ec_eq_of_close hH hD hN (h𝒜 a ha.1).2.1 (h𝒜 b hb.1).2.1 (h𝒜 a ha.1).2.2.2.1 (h𝒜 b hb.1).2.2.2.1 ha.2 hb.2
  calc _ ≤ 2 * L / sc eWr N * ‖w‖ := by
        apply ec_sum_act 𝒜 (fun α => ec_G (sc eH N) (sc eWr N) (ec_cen D jj α)
          (Sparse.mark (sc eH N) 0 u (D.γ u i)) u w) (fun α => ‖Sparse.mark (sc eH N) 0 u (D.γ u i) - ec_cen D jj α‖ ≤ 10 * sc eWr N)
          (mul_nonneg hL' (norm_nonneg _))
        · intro α hα
          rw [← Real.norm_eq_abs]
          exact ec_G_bound_one hL0 hL _ _ w hHs hW hu0 (hu2 α hα)
        · intro α _ hnot
          exact ec_G_zero _ _ _ hW (not_le.1 hnot)
        · exact hc
    _ ≤ 2 * L / sc eWr N * ∑ l ∈ E, Sparse.pairF D.ζ D.ε (D.γ u) i l := mul_le_mul_of_nonneg_left hnorm hL'

/-- **The point estimate (item b4).** At a time `u < t_α` for all `α ∈ 𝒜`, the sum over the entries of the derivatives over the
current set is bounded by the pair term of `sparseSum` and by the external term of `extB`. -/
lemma ec_point {L L2 : ℝ} (hL0 : 0 ≤ L) (hL20 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2 : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖)
    {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (hL3 : 3 ≤ logScale N ^ 2) {cA C₁ : ℝ} {mA : ℕ} (hA : D.par.Admissible N cA C₁ mA)
    {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (𝒜 : Finset ℕ) (jj : ℕ → Fin N)
    (h𝒜 : ∀ α ∈ 𝒜, α < n ∧ α < H.len ∧ u < H.time α ∧ jj α ∈ D.grp (H.rep α) ∧ ¬ H.Marked D α (H.time α) (jj α))
    {R : ℝ} (hR : 2 * sc eWr N ≤ R) (hS : H.cur D u ⊆ H.before D n) :
    ∑ α ∈ 𝒜, ∑ i ∈ H.cur D u, ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u ≤
      48 * (L2 + 2 * L) * (∑ i ∈ H.before D n, ∑ j ∈ H.before D n, if i < j then ec_T D H n R u i j else 0) +
      2 * L / sc eWr N * ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u),
        Sparse.pairF D.ζ D.ε (D.γ u) i j := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hHs : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
  have hW : 0 < sc eWr N := Real.rpow_pos_of_pos hNpos _
  have hq := ec_charge_nonneg N
  have hT0 : ∀ i j, 0 ≤ ec_T D H n R u i j := by
    intro i j
    unfold ec_T
    split_ifs with h
    · have hpF : 0 ≤ Sparse.pairF D.ζ D.ε (D.γ u) i j := by
        unfold Sparse.pairF
        exact mul_nonneg hq (norm_nonneg _)
      exact div_nonneg (mul_nonneg hpF (le_min (add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hHs.le))
        (le_trans hW.le (ec_K_ge D H hN _ u i j)))) (sq_nonneg _)
    · exact le_refl 0
  have hg0 : ∀ i j, 0 ≤ (if i < j then 48 * (L2 + 2 * L) * ec_T D H n R u i j else 0) := by
    intro i j
    split_ifs
    · exact mul_nonneg (by linarith) (hT0 i j)
    · exact le_refl 0
  -- the pair symmetrisation, for each entry
  have hA1 : ∀ α ∈ 𝒜, ∑ i ∈ H.cur D u, ∑ l ∈ (H.cur D u).erase i, ec_Gl D u (ec_cen D jj α) i l =
      ∑ i ∈ H.cur D u, ∑ l ∈ H.cur D u,
        (if i < l then ec_Gl D u (ec_cen D jj α) i l - ec_Gr D u (ec_cen D jj α) i l else 0) := by
    intro α _
    have hk : ∀ i l : Fin N, coreForce D.ζ D.ε ((D.γ u l).1 - (D.γ u i).1) =
        -coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1) := by
      intro i l
      rw [← coreForce_neg, neg_sub]
    have h := ec_pair_sym (H.cur D u)
      (fun i a => ec_G (sc eH N) (sc eWr N) (ec_cen D jj α) (Sparse.mark (sc eH N) 0 u (D.γ u i)) u (charge N • a))
      (fun i l => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u l).1))
      (fun l a => by simp only [smul_neg, ec_G_neg]) hk
    simp only [Finset.sum_filter] at h
    exact h
  -- the internal part
  have hI1 : |∑ α ∈ 𝒜, ∑ i ∈ H.cur D u, ∑ l ∈ (H.cur D u).erase i, ec_Gl D u (ec_cen D jj α) i l| ≤
      48 * (L2 + 2 * L) * ∑ i ∈ H.before D n, ∑ j ∈ H.before D n, (if i < j then ec_T D H n R u i j else 0) := by
    rw [Finset.sum_congr rfl hA1]
    calc _ = |∑ i ∈ H.cur D u, ∑ l ∈ H.cur D u, ∑ α ∈ 𝒜,
          (if i < l then ec_Gl D u (ec_cen D jj α) i l - ec_Gr D u (ec_cen D jj α) i l else 0)| := by
          congr 1
          calc _ = ∑ i ∈ H.cur D u, ∑ α ∈ 𝒜, ∑ l ∈ H.cur D u,
                (if i < l then ec_Gl D u (ec_cen D jj α) i l - ec_Gr D u (ec_cen D jj α) i l else 0) := Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ i ∈ H.cur D u, |∑ l ∈ H.cur D u, ∑ α ∈ 𝒜,
          (if i < l then ec_Gl D u (ec_cen D jj α) i l - ec_Gr D u (ec_cen D jj α) i l else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ H.cur D u, ∑ l ∈ H.cur D u, |∑ α ∈ 𝒜,
          (if i < l then ec_Gl D u (ec_cen D jj α) i l - ec_Gr D u (ec_cen D jj α) i l else 0)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ H.cur D u, ∑ l ∈ H.cur D u, (if i < l then 48 * (L2 + 2 * L) * ec_T D H n R u i l else 0) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro l _
          by_cases h : i < l
          · simp only [h, ite_true]
            exact ec_pair_sum hL0 hL20 hL hL2 hH hD hN hL3 hA hu0 𝒜 jj h𝒜 hR
          · simp [h]
      _ ≤ ∑ i ∈ H.before D n, ∑ l ∈ H.before D n, (if i < l then 48 * (L2 + 2 * L) * ec_T D H n R u i l else 0) := by
          calc _ ≤ ∑ i ∈ H.cur D u, ∑ l ∈ H.before D n, (if i < l then 48 * (L2 + 2 * L) * ec_T D H n R u i l else 0) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hS (fun l _ _ => hg0 i l)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => Finset.sum_nonneg fun l _ => hg0 i l)
      _ = 48 * (L2 + 2 * L) * ∑ i ∈ H.before D n, ∑ j ∈ H.before D n, (if i < j then ec_T D H n R u i j else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i < j <;> simp [h]
  -- the external part
  have hI2 : |∑ α ∈ 𝒜, ∑ i ∈ H.cur D u, ∑ l ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ec_Gl D u (ec_cen D jj α) i l| ≤
      2 * L / sc eWr N * ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u),
        Sparse.pairF D.ζ D.ε (D.γ u) i j := by
    calc _ = |∑ i ∈ H.cur D u, ∑ α ∈ 𝒜, ∑ l ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ec_Gl D u (ec_cen D jj α) i l| := by
          rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ H.cur D u, |∑ α ∈ 𝒜, ∑ l ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ec_Gl D u (ec_cen D jj α) i l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ H.cur D u, 2 * L / sc eWr N * ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u),
          Sparse.pairF D.ζ D.ε (D.γ u) i j :=
          Finset.sum_le_sum fun i _ => ec_ext_i hL0 hL hH hD hN hu0 𝒜 jj h𝒜 i _
      _ = _ := (Finset.mul_sum _ _ _).symm
  -- splitting the sum
  have hsplit : ∑ α ∈ 𝒜, ∑ i ∈ H.cur D u, ec_gi D (sc eH N) (sc eWr N) (ec_cen D jj α) i u =
      ∑ α ∈ 𝒜, ∑ i ∈ H.cur D u, ∑ l ∈ (H.cur D u).erase i, ec_Gl D u (ec_cen D jj α) i l +
      ∑ α ∈ 𝒜, ∑ i ∈ H.cur D u, ∑ l ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ec_Gl D u (ec_cen D jj α) i l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ec_gi_eq_sum]
    exact ec_split_erase2 hi (fun l => ec_Gl D u (ec_cen D jj α) i l)
  rw [hsplit]
  exact (add_le_add (le_abs_self _) (le_abs_self _)).trans (add_le_add hI1 hI2)

end ChaosF.Proofs
