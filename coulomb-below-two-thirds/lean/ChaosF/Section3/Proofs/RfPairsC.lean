module

public import ChaosF.Section3.Proofs.RfPairsA

/-! # Part F, Section 3: the pointwise class decomposition of `rf_pr_point` (FILE RfPairsP, prefix `rf_pp_`)

The labels `l ≠ i` are split into the classes `C0`, `C1`, `C2`, `C3` (decided in this order) and each class is
bounded by one of the coefficients `rf_pr_c1`, `rf_pr_c2`, `rf_pr_c3` or by `8 η/J²`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-! ## Classes -/

/-- Class `C0`: both heights are `J` and the relative speed of the pair is `≤ W/J`. -/
abbrev rf_pp_p0 (P : rf_Par) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ) (i l : Fin N) (s : ℝ) : Prop :=
  P.J ≤ H i s ∧ P.J ≤ H l s ∧ P.J * rf_pr_dv γ i l s ≤ P.W

/-- The height of `i` is the minimum of the two heights (used for `C1`). -/
abbrev rf_pp_p1 (P : rf_Par) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ) (i l : Fin N) (s : ℝ) : Prop :=
  H i s ≤ H l s ∧ H i s * rf_pr_dv γ i l s ≤ P.W

/-- The height of `l` is the minimum (used for `C2`). -/
abbrev rf_pp_p2 (P : rf_Par) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ) (i l : Fin N) (s : ℝ) : Prop :=
  H l s * rf_pr_dv γ i l s ≤ P.W

/-- Class `C0` of the labels `l ≠ i`. -/
noncomputable def rf_pp_C0 (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (i : Fin N) (s : ℝ) : Finset (Fin N) :=
  (A.erase i).filter fun l => rf_pp_p0 P γ H i l s

/-- Class `C1`: not `C0`, and the height of `i` is the minimum with `i` short. -/
noncomputable def rf_pp_C1 (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (i : Fin N) (s : ℝ) : Finset (Fin N) :=
  ((A.erase i).filter fun l => ¬ rf_pp_p0 P γ H i l s).filter fun l => rf_pp_p1 P γ H i l s

/-- Class `C2`: not `C0`, not `C1`, and the speed condition with the height of `l`. -/
noncomputable def rf_pp_C2 (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (i : Fin N) (s : ℝ) : Finset (Fin N) :=
  (((A.erase i).filter fun l => ¬ rf_pp_p0 P γ H i l s).filter fun l => ¬ rf_pp_p1 P γ H i l s).filter
    fun l => rf_pp_p2 P γ H i l s

/-- Class `C3`: the remaining labels. -/
noncomputable def rf_pp_C3 (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (i : Fin N) (s : ℝ) : Finset (Fin N) :=
  (((A.erase i).filter fun l => ¬ rf_pp_p0 P γ H i l s).filter fun l => ¬ rf_pp_p1 P γ H i l s).filter
    fun l => ¬ rf_pp_p2 P γ H i l s

/-- The summand of `rf_pr_c2` at the scale `2^a` (the label `l` short, `i ∈ G(q,l)`). -/
noncomputable def rf_pp_t2 (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (i l : Fin N) (a : ℕ) (s : ℝ) : ℝ :=
  if rf_isShort P A T H ((2 : ℝ) ^ a) l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) ∧
      i ∈ rf_pr_G P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) l then
    2 * P.lam * Sparse.mu (rf_pr_dist γ i l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s * ((2 : ℝ) ^ a * P.τ0 / 16)) / P.ε)
  else 0

/-- The summand of `rf_pr_c3` at the scales `2^a`, `2^b`. -/
noncomputable def rf_pp_t3 (P : rf_Par) (T : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (H : Fin N → ℝ → ℝ)
    (i l : Fin N) (a : ℤ) (b : ℕ) (s : ℝ) : ℝ :=
  if rf_isKin P A γ T H ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) i l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) then
    2 * P.lam / (2 : ℝ) ^ b
  else 0

lemma rf_pp_mem_C0 {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ} {i l : Fin N} {s : ℝ} :
    l ∈ rf_pp_C0 P A γ H i s ↔ l ∈ A.erase i ∧ rf_pp_p0 P γ H i l s :=
  Finset.mem_filter

lemma rf_pp_mem_C1 {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ} {i l : Fin N} {s : ℝ} :
    l ∈ rf_pp_C1 P A γ H i s ↔ (l ∈ A.erase i ∧ ¬ rf_pp_p0 P γ H i l s) ∧ rf_pp_p1 P γ H i l s := by
  unfold rf_pp_C1
  rw [Finset.mem_filter, Finset.mem_filter]

lemma rf_pp_mem_C2 {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ} {i l : Fin N} {s : ℝ} :
    l ∈ rf_pp_C2 P A γ H i s ↔ ((l ∈ A.erase i ∧ ¬ rf_pp_p0 P γ H i l s) ∧ ¬ rf_pp_p1 P γ H i l s) ∧
      rf_pp_p2 P γ H i l s := by
  unfold rf_pp_C2
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]

lemma rf_pp_mem_C3 {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ} {i l : Fin N} {s : ℝ} :
    l ∈ rf_pp_C3 P A γ H i s ↔ ((l ∈ A.erase i ∧ ¬ rf_pp_p0 P γ H i l s) ∧ ¬ rf_pp_p1 P γ H i l s) ∧
      ¬ rf_pp_p2 P γ H i l s := by
  unfold rf_pp_C3
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]

/-! ## Elementary lemmas -/

lemma rf_pp_tau {P : rf_Par} (hP : rf_ParOK P) : 0 < P.τ0 :=
  div_pos hP.ε_pos hP.W_pos

lemma rf_pp_mu_nn {P : rf_Par} (hP : rf_ParOK P) (γ : ℝ → Config N) (i l : Fin N) (c : ℝ) :
    0 ≤ Sparse.mu (rf_pr_dist γ i l c / P.ε) := by
  unfold rf_pr_dist
  exact rf_pr_mu_nonneg hP _ _

lemma rf_pp_natK {x : ℝ} {K a : ℕ} (hx : (2 : ℝ) ^ a ≤ x) (hxK : x ≤ 2 ^ K) : a ≤ K := by
  by_contra hc
  have h1 : K + 1 ≤ a := Nat.lt_of_not_le hc
  have h2 : (2 : ℝ) ^ (K + 1) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h1
  have h3 : (2 : ℝ) ^ (K + 1) = 2 ^ K * 2 := pow_succ _ _
  have h4 : (0 : ℝ) < 2 ^ K := by positivity
  linarith

lemma rf_pp_zK {x : ℝ} {K : ℕ} {a : ℤ} (hx : (2 : ℝ) ^ a ≤ x) (hxK : x ≤ 2 ^ K) : a ≤ K := by
  have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (K : ℤ) := by rw [zpow_natCast]; linarith
  have h2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  omega

lemma rf_pp_zlow {x : ℝ} {K : ℕ} {a : ℤ} (hx : (2 : ℝ) ^ (-(K : ℤ)) ≤ x) (hxK : x < 2 ^ (a + 1)) :
    -(K : ℤ) ≤ a := by
  have h1 : (2 : ℝ) ^ (-(K : ℤ)) < (2 : ℝ) ^ (a + 1) := lt_of_le_of_lt hx hxK
  have h2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  omega

lemma rf_pp_mu_lb {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) (h : x ≤ y + c) :
    Sparse.mu y / (1 + c) ≤ Sparse.mu x := by
  unfold Sparse.mu
  have h1 : 0 < 1 + x := by linarith
  have e : (1 + y)⁻¹ / (1 + c) = ((1 + y) * (1 + c))⁻¹ := by rw [mul_inv, div_eq_mul_inv]
  rw [e]
  apply inv_anti₀ h1
  nlinarith [mul_nonneg hy hc]

lemma rf_pp_v_le {Xm T : ℝ} {γ : ℝ → Config N} (hX : ∀ i, ∀ u ∈ Icc 0 T, ‖γ u i‖ ≤ Xm)
    {s : ℝ} (hsT : s ∈ Icc 0 T) (i l : Fin N) :
    ‖(γ s i).2 - (γ s l).2‖ ≤ 2 * Xm ∧ ‖(γ s i).1 - (γ s l).1‖ ≤ 2 * Xm := by
  have h1 := norm_sub_le (γ s i).2 (γ s l).2
  have h2 := norm_sub_le (γ s i).1 (γ s l).1
  have h3 := norm_snd_le (γ s i)
  have h4 := norm_snd_le (γ s l)
  have h5 := norm_fst_le (γ s i)
  have h6 := norm_fst_le (γ s l)
  have h7 := hX i s hsT
  have h8 := hX l s hsT
  constructor <;> linarith

lemma rf_pp_c1_nonneg {P : rf_Par} {T : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) (h : ℝ) (q : ℤ) (i : Fin N) : 0 ≤ rf_pr_c1 P T A γ H h q i := by
  unfold rf_pr_c1
  split_ifs
  · exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (by norm_num) hP.lam_pos.le)
      (rf_pp_mu_nn hP γ i l _)
  · exact le_rfl

lemma rf_pp_c2_nonneg {P : rf_Par} {T : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) (h : ℝ) (q : ℤ) (i : Fin N) : 0 ≤ rf_pr_c2 P T A γ H h q i := by
  unfold rf_pr_c2
  refine Finset.sum_nonneg fun l _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) hP.lam_pos.le) (rf_pp_mu_nn hP γ i l _)
  · exact le_rfl

lemma rf_pp_t2_nonneg {P : rf_Par} {T : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) (i l : Fin N) (a : ℕ) (s : ℝ) : 0 ≤ rf_pp_t2 P T A γ H i l a s := by
  unfold rf_pp_t2
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) hP.lam_pos.le) (rf_pp_mu_nn hP γ i l _)
  · exact le_rfl

lemma rf_pp_t3_nonneg {P : rf_Par} {T : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {H : Fin N → ℝ → ℝ}
    (hP : rf_ParOK P) (i l : Fin N) (a : ℤ) (b : ℕ) (s : ℝ) : 0 ≤ rf_pp_t3 P T A γ H i l a b s := by
  unfold rf_pp_t3
  split_ifs
  · exact div_nonneg (mul_nonneg (by norm_num) hP.lam_pos.le) (by positivity)
  · exact le_rfl

lemma rf_pp_dist_nn (γ : ℝ → Config N) (i l : Fin N) (c : ℝ) : 0 ≤ rf_pr_dist γ i l c :=
  norm_nonneg _

lemma rf_pp_cell_bounds {τ0 h s : ℝ} {q : ℤ} (hs : s ∈ rf_cell τ0 h q) :
    (q : ℝ) * (h * τ0 / 16) ≤ s ∧ s < ((q : ℝ) + 1) * (h * τ0 / 16) := by
  unfold rf_cell at hs
  exact hs

lemma rf_pp_left_mem {τ0 h : ℝ} (hpos : 0 < h * τ0) (q : ℤ) :
    (q : ℝ) * (h * τ0 / 16) ∈ Icc ((q : ℝ) * (h * τ0 / 16)) (((q : ℝ) + 1) * (h * τ0 / 16)) := by
  have h16 : 0 < h * τ0 / 16 := div_pos hpos (by norm_num)
  have e : ((q : ℝ) + 1) * (h * τ0 / 16) = (q : ℝ) * (h * τ0 / 16) + h * τ0 / 16 := by ring
  exact ⟨le_refl _, by linarith⟩

/-- The separation changes by `ε/8` on a cell: the ratio of the Cauchy kernels is at most `2`. -/
lemma rf_pp_mu_cmp {P : rf_Par} (hP : rf_ParOK P) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x - y| ≤ P.ε / 8) : Sparse.mu (x / P.ε) ≤ 2 * Sparse.mu (y / P.ε) := by
  have hε := hP.ε_pos
  have hratio : |x / P.ε - y / P.ε| ≤ 1 / 8 := by
    rw [← sub_div, abs_div, abs_of_pos hε, div_le_iff₀ hε]
    linarith
  exact (rf_pr_mu_two (div_nonneg hx hε.le) (div_nonneg hy hε.le) hratio).1

/-- Lipschitz bound of the distance of two labels on an interval where their relative speed is `≤ C`. -/
lemma rf_pp_lip {ζ : ℝ → ℝ} {P : rf_Par} {γ : ℝ → Config N} {T : ℝ}
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (i l : Fin N) {a b C : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hv : ∀ z ∈ Icc a b, ‖(γ z i).2 - (γ z l).2‖ ≤ C)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |rf_pr_dist γ i l x - rf_pr_dist γ i l y| ≤ C * |x - y| := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hder : ∀ z ∈ Icc a b, HasDerivWithinAt (fun v => (γ v i).1 - (γ v l).1) ((γ z i).2 - (γ z l).2)
      (Icc a b) z := fun z hz =>
    ((hsys.position i (Finset.mem_univ _) z (hsub hz)).sub
      (hsys.position l (Finset.mem_univ _) z (hsub hz))).mono hsub
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => (γ v i).1 - (γ v l).1) (f' := fun z => (γ z i).2 - (γ z l).2) (C := C) hder hv
    (convex_Icc a b) hx hy
  have hm' : ‖(γ y i).1 - (γ y l).1 - ((γ x i).1 - (γ x l).1)‖ ≤ C * ‖y - x‖ := hm
  have h3 : ‖y - x‖ = |x - y| := by rw [Real.norm_eq_abs, abs_sub_comm]
  have h4 := norm_sub_rev ((γ x i).1 - (γ x l).1) ((γ y i).1 - (γ y l).1)
  have h1 := abs_norm_sub_norm_le ((γ x i).1 - (γ x l).1) ((γ y i).1 - (γ y l).1)
  rw [h3] at hm'
  unfold rf_pr_dist
  linarith

/-- Class `C1`: the coefficient at the scale `2^a` of the short cell of `s` (with `a` from `hi`). -/
lemma rf_pp_c1 {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hH : rf_Heights ζ P A γ T H) {i : Fin N} (hi : i ∈ A) {s : ℝ} (hs : s ∈ rf_central P T) {K : ℕ}
    (hJK : P.J ≤ 2 ^ K) :
    ∑ l ∈ rf_pp_C1 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤
      ∑ a ∈ Finset.range (K + 1), rf_pr_c1 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := by
  have hlam := hP.lam_pos
  have hτ := rf_pp_tau hP
  rcases (rf_pp_C1 P A γ H i s).eq_empty_or_nonempty with hE | ⟨l0, hl0⟩
  · rw [hE, Finset.sum_empty]
    exact Finset.sum_nonneg fun a _ => rf_pp_c1_nonneg hP _ _ _
  have hi1 := (hH.range i hi s hs).1
  have hiJ := (hH.range i hi s hs).2
  have hC1 : ∀ l ∈ rf_pp_C1 P A γ H i s, l ∈ A.erase i ∧ H i s ≤ H l s ∧ H i s * rf_pr_dv γ i l s ≤ P.W ∧
      ¬ (P.J ≤ H i s ∧ P.J ≤ H l s ∧ P.J * rf_pr_dv γ i l s ≤ P.W) := by
    intro l hl
    obtain ⟨⟨hA, hn⟩, hp1⟩ := rf_pp_mem_C1.1 hl
    exact ⟨hA, hp1.1, hp1.2, hn⟩
  have hiltJ : H i s < P.J := by
    obtain ⟨_, hle, hpv, hn⟩ := hC1 l0 hl0
    rcases lt_or_eq_of_le hiJ with h | h
    · exact h
    · exact (hn ⟨h.symm.le, by linarith, by rw [← h]; exact hpv⟩).elim
  obtain ⟨a, ha1, ha2⟩ := exists_nat_pow_near hi1 (by norm_num : (1 : ℝ) < 2)
  have haK : a ≤ K := rf_pp_natK ha1 (le_of_lt (lt_of_lt_of_le hiltJ hJK))
  have hpos : (0 : ℝ) < 2 ^ a := by positivity
  have hsq : s ∈ rf_cell P.τ0 ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) :=
    rf_pr_mem_cell (mul_pos hpos hτ)
  have hshort : rf_isShort P A T H ((2 : ℝ) ^ a) i (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) :=
    ⟨hi, s, hsq, hs, ha1, by rw [pow_succ] at ha2; linarith, hiltJ⟩
  have hvC : ∀ l ∈ rf_pp_C1 P A γ H i s, rf_pr_dv γ i l s ≤ P.W / 2 ^ a := by
    intro l hl
    obtain ⟨_, _, hpv, _⟩ := hC1 l hl
    rw [le_div_iff₀ hpos]
    have hv0 : 0 ≤ rf_pr_dv γ i l s := norm_nonneg _
    have := mul_le_mul_of_nonneg_left ha1 hv0
    linarith
  have hterm : ∀ l ∈ rf_pp_C1 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤
      2 * P.lam * Sparse.mu (rf_pr_dist γ i l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s * ((2 : ℝ) ^ a * P.τ0 / 16)) / P.ε) := by
    intro l hl
    obtain ⟨hA, hle, _, _⟩ := hC1 l hl
    have hlA : l ∈ A := (Finset.mem_erase.1 hA).2
    have hsep := rf_pr_sep hζ hP hsys hH hi hlA hpos (ha1.trans hiJ) hsq hs ha1 hsq hs (ha1.trans hle)
      (hvC l hl) ⟨(rf_pp_cell_bounds hsq).1, (rf_pp_cell_bounds hsq).2.le⟩
      (rf_pp_left_mem (mul_pos hpos hτ) _)
    have := mul_le_mul_of_nonneg_left (rf_pp_mu_cmp hP (rf_pp_dist_nn γ i l s)
      (rf_pp_dist_nn γ i l _) hsep) hlam.le
    linarith
  have hsubG : rf_pp_C1 P A γ H i s ⊆ rf_pr_G P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := by
    intro l hl
    obtain ⟨hA, hle, _, _⟩ := hC1 l hl
    exact Finset.mem_filter.2 ⟨hA, s, hsq, hs, ha1.trans hle, hvC l hl⟩
  calc ∑ l ∈ rf_pp_C1 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)
      ≤ ∑ l ∈ rf_pp_C1 P A γ H i s, 2 * P.lam * Sparse.mu (rf_pr_dist γ i l
          (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s * ((2 : ℝ) ^ a * P.τ0 / 16)) / P.ε) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ l ∈ rf_pr_G P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i, 2 * P.lam *
          Sparse.mu (rf_pr_dist γ i l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s * ((2 : ℝ) ^ a * P.τ0 / 16)) / P.ε) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubG fun l _ _ =>
          mul_nonneg (mul_nonneg (by norm_num) hlam.le) (rf_pp_mu_nn hP γ i l _)
    _ = rf_pr_c1 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := by
        rw [rf_pr_c1, if_pos hshort]
    _ ≤ ∑ a' ∈ Finset.range (K + 1), rf_pr_c1 P T A γ H ((2 : ℝ) ^ a') (rf_pr_cell P.τ0 ((2 : ℝ) ^ a') s) i :=
        Finset.single_le_sum (f := fun a' => rf_pr_c1 P T A γ H ((2 : ℝ) ^ a') (rf_pr_cell P.τ0 ((2 : ℝ) ^ a') s) i)
          (fun a' _ => rf_pp_c1_nonneg hP _ _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le haK))

/-- Class `C2`: the coefficient of the short labels `l` at the scales `2^{a_l}`, summed over `a`. -/
lemma rf_pp_c2 {ζ : ℝ → ℝ} {P : rf_Par} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} {H : Fin N → ℝ → ℝ}
    (hζ : Cutoff ζ) (hP : rf_ParOK P) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0))
    (hH : rf_Heights ζ P A γ T H) {i : Fin N} (hi : i ∈ A) {s : ℝ} (hs : s ∈ rf_central P T) {K : ℕ}
    (hJK : P.J ≤ 2 ^ K) :
    ∑ l ∈ rf_pp_C2 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤
      ∑ a ∈ Finset.range (K + 1), rf_pr_c2 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := by
  have hlam := hP.lam_pos
  have hτ := rf_pp_tau hP
  rcases (rf_pp_C2 P A γ H i s).eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]
    exact Finset.sum_nonneg fun a _ => rf_pp_c2_nonneg hP _ _ _
  have hC2 : ∀ l ∈ rf_pp_C2 P A γ H i s, l ∈ A.erase i ∧ H l s < H i s ∧ H l s * rf_pr_dv γ i l s ≤ P.W := by
    intro l hl
    obtain ⟨⟨⟨hA, _⟩, hn1⟩, hp2⟩ := rf_pp_mem_C2.1 hl
    refine ⟨hA, ?_, hp2⟩
    by_contra hc
    have hle : H i s ≤ H l s := not_lt.1 hc
    have hv0 : 0 ≤ rf_pr_dv γ i l s := norm_nonneg _
    have hW' : P.W < H i s * rf_pr_dv γ i l s := not_le.1 (fun hcc => hn1 ⟨hle, hcc⟩)
    have := mul_le_mul_of_nonneg_right hle hv0
    linarith
  have hlJ : ∀ l ∈ rf_pp_C2 P A γ H i s, H l s < P.J := fun l hl =>
    lt_of_lt_of_le (hC2 l hl).2.1 (hH.range i hi s hs).2
  have hpt : ∀ l ∈ rf_pp_C2 P A γ H i s, ∃ a ∈ Finset.range (K + 1),
      P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε) ≤ rf_pp_t2 P T A γ H i l a s := by
    intro l hl
    obtain ⟨hA, hlhi, hpv⟩ := hC2 l hl
    have hlA : l ∈ A := (Finset.mem_erase.1 hA).2
    have hlJ' := hlJ l hl
    obtain ⟨a, ha1, ha2⟩ := exists_nat_pow_near (hH.range l hlA s hs).1 (by norm_num : (1 : ℝ) < 2)
    have haK : a ≤ K := rf_pp_natK ha1 (le_of_lt (lt_of_lt_of_le hlJ' hJK))
    have hpos : (0 : ℝ) < 2 ^ a := by positivity
    have hsq : s ∈ rf_cell P.τ0 ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) :=
      rf_pr_mem_cell (mul_pos hpos hτ)
    have hv0 : 0 ≤ rf_pr_dv γ i l s := norm_nonneg _
    have hvl : rf_pr_dv γ i l s ≤ P.W / 2 ^ a := by
      rw [le_div_iff₀ hpos]
      have := mul_le_mul_of_nonneg_left ha1 hv0
      linarith
    have hvli : rf_pr_dv γ l i s ≤ P.W / 2 ^ a := by
      have e : rf_pr_dv γ l i s = rf_pr_dv γ i l s := by unfold rf_pr_dv; exact norm_sub_rev _ _
      rw [e]
      exact hvl
    have hsep := rf_pr_sep hζ hP hsys hH hi hlA hpos (ha1.trans hlJ'.le) hsq hs (ha1.trans hlhi.le) hsq hs ha1
      hvl ⟨(rf_pp_cell_bounds hsq).1, (rf_pp_cell_bounds hsq).2.le⟩ (rf_pp_left_mem (mul_pos hpos hτ) _)
    have hGi : i ∈ rf_pr_G P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) l :=
      Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hA).symm, hi⟩, s, hsq, hs,
        ha1.trans hlhi.le, hvli⟩
    have hshort : rf_isShort P A T H ((2 : ℝ) ^ a) l (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) :=
      ⟨hlA, s, hsq, hs, ha1, by rw [pow_succ] at ha2; linarith, hlJ'⟩
    refine ⟨a, Finset.mem_range.2 (Nat.lt_succ_of_le haK), ?_⟩
    unfold rf_pp_t2
    rw [if_pos (And.intro hshort hGi)]
    have := mul_le_mul_of_nonneg_left (rf_pp_mu_cmp hP (rf_pp_dist_nn γ i l s)
      (rf_pp_dist_nn γ i l _) hsep) hlam.le
    linarith
  calc ∑ l ∈ rf_pp_C2 P A γ H i s, P.lam * Sparse.mu (rf_pr_dist γ i l s / P.ε)
      ≤ ∑ l ∈ rf_pp_C2 P A γ H i s, ∑ a ∈ Finset.range (K + 1), rf_pp_t2 P T A γ H i l a s := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨a, ha, hle⟩ := hpt l hl
        exact hle.trans (Finset.single_le_sum (f := fun a => rf_pp_t2 P T A γ H i l a s)
          (fun a _ => rf_pp_t2_nonneg hP i l a s) ha)
    _ ≤ ∑ l ∈ A.erase i, ∑ a ∈ Finset.range (K + 1), rf_pp_t2 P T A γ H i l a s :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (hC2 l hl).1)
          fun l _ _ => Finset.sum_nonneg fun a _ => rf_pp_t2_nonneg hP i l a s
    _ = ∑ a ∈ Finset.range (K + 1), ∑ l ∈ A.erase i, rf_pp_t2 P T A γ H i l a s := Finset.sum_comm
    _ = ∑ a ∈ Finset.range (K + 1), rf_pr_c2 P T A γ H ((2 : ℝ) ^ a) (rf_pr_cell P.τ0 ((2 : ℝ) ^ a) s) i := rfl

end ChaosF.Proofs
