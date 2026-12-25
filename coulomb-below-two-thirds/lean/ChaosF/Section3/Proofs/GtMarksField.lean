module

public import ChaosF.Section3.Proofs.GtMarks

/-! # Part F, Section 3: the field `marks` from the grid test (`gg_marks`, File 4, part 2)

`gmk_field`: if the grid tests `σ ∈ Γ` each see fewer than `gt_b` labels outside `O`, then the
launch marks outside `O'` (`O ⊆ O'`) within `20000 L² V` of a centre `c` are at most
`C L⁴⁰ markMean`. A centre `c` is replaced by a grid point `g` of mesh `10000 L² V`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gmk_vgrid_mono (ε : ℝ) {n m : ℕ} (h : n ≤ m) : vc_vgrid ε n ⊆ vc_vgrid ε m := by
  unfold vc_vgrid
  apply Finset.image_subset_image
  intro j hj
  rw [Fintype.mem_piFinset] at hj ⊢
  intro i
  have hi := hj i
  rw [Finset.mem_Icc] at hi ⊢
  have hm : (n : ℤ) ≤ m := by exact_mod_cast h
  constructor <;> linarith [hi.1, hi.2]

lemma gmk_approx (ε R : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ⌈R / ε⌉₊ + 1 ≤ M) (x : Pos)
    (hx : ‖x‖ ≤ R) : ∃ g ∈ vc_vgrid ε M, ‖x - g‖ ≤ ε := by
  obtain ⟨g, hg, hd⟩ := vc_vgrid_approx hε hx
  exact ⟨g, gmk_vgrid_mono ε hM hg, hd⟩

lemma gmk_qnum (G HV V L : ℝ) (hG : 0 ≤ G) (hHV : 0 ≤ HV) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    G * ((HV * (30000 * L ^ 2 * V)) ^ 3 * (min 1 (30000 * L ^ 2 * V)) ^ 3) ≤
      |G| * (30000 ^ 6 * (L ^ 12 * (HV ^ 3 * V ^ 6))) := by
  have hρ : 0 ≤ 30000 * L ^ 2 * V := by
    have : 0 ≤ L ^ 2 := sq_nonneg L
    exact mul_nonneg (mul_nonneg (by norm_num) this) hV
  have hm : (min 1 (30000 * L ^ 2 * V)) ^ 3 ≤ (30000 * L ^ 2 * V) ^ 3 :=
    pow_le_pow_left₀ (le_min zero_le_one hρ) (min_le_right _ _) 3
  have hA : 0 ≤ (HV * (30000 * L ^ 2 * V)) ^ 3 := pow_nonneg (mul_nonneg hHV hρ) 3
  have h3 : (HV * (30000 * L ^ 2 * V)) ^ 3 * (min 1 (30000 * L ^ 2 * V)) ^ 3 ≤
      (HV * (30000 * L ^ 2 * V)) ^ 3 * (30000 * L ^ 2 * V) ^ 3 :=
    mul_le_mul_of_nonneg_left hm hA
  have hpos : 0 ≤ 30000 ^ 6 * (L ^ 12 * (HV ^ 3 * V ^ 6)) := by
    have : 0 ≤ L ^ 12 := pow_nonneg hL 12
    have : 0 ≤ HV ^ 3 * V ^ 6 := mul_nonneg (pow_nonneg hHV 3) (pow_nonneg hV 6)
    positivity
  calc G * ((HV * (30000 * L ^ 2 * V)) ^ 3 * (min 1 (30000 * L ^ 2 * V)) ^ 3)
      ≤ G * ((HV * (30000 * L ^ 2 * V)) ^ 3 * (30000 * L ^ 2 * V) ^ 3) :=
        mul_le_mul_of_nonneg_left h3 hG
    _ = G * (30000 ^ 6 * (L ^ 12 * (HV ^ 3 * V ^ 6))) := by ring
    _ ≤ |G| * (30000 ^ 6 * (L ^ 12 * (HV ^ 3 * V ^ 6))) :=
        mul_le_mul_of_nonneg_right (le_abs_self G) hpos

/-- The norm of a difference is at most the sum of the norms. -/
lemma gmk_norm_of_sub_le (x y : Pos) (r : ℝ) (h : ‖x - y‖ ≤ r) : ‖y‖ ≤ ‖x‖ + r := by
  have := norm_sub_le x (x - y)
  rw [sub_sub_cancel] at this
  linarith

/-- Pure numerics: the centre bound `D(N+3L²) + L² + 20000 L² V ≤ 200000(C₁+1)N⁵`. -/
lemma gmk_num_c (C₁ N L V : ℝ) (hC₁ : 1 ≤ C₁) (hN : 1 ≤ N) (hL0 : 0 ≤ L) (hL : L ≤ 2 * N)
    (hV0 : 0 ≤ V) (hV : V ≤ (2 * C₁ + 1) * N) :
    (2 * C₁ + 2) * N ^ 3 * (N + 3 * L ^ 2) + L ^ 2 + 20000 * L ^ 2 * V ≤ 200000 * (C₁ + 1) * N ^ 5 := by
  have hN0 : 0 ≤ N := by linarith
  have hL2 : L ^ 2 ≤ 4 * N ^ 2 := by nlinarith
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have h1 : N + 3 * L ^ 2 ≤ 13 * N ^ 2 := by nlinarith
  have h2 : (2 * C₁ + 2) * N ^ 3 * (N + 3 * L ^ 2) ≤ (2 * C₁ + 2) * N ^ 3 * (13 * N ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : L ^ 2 * V ≤ (4 * N ^ 2) * ((2 * C₁ + 1) * N) :=
    mul_le_mul hL2 hV hV0 (by positivity)
  have h4 : 20000 * L ^ 2 * V ≤ 20000 * ((4 * N ^ 2) * ((2 * C₁ + 1) * N)) := by
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 20000)
    linarith [this, show 20000 * L ^ 2 * V = 20000 * (L ^ 2 * V) by ring]
  have h5 : N ^ 3 ≤ N ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have h6 : N ^ 2 ≤ N ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have h7 : L ^ 2 ≤ 4 * N ^ 5 := by nlinarith
  have h8 : (0 : ℝ) ≤ N ^ 5 := by positivity
  have h9 : (0 : ℝ) ≤ C₁ * N ^ 5 := by nlinarith
  nlinarith [h2, h4, h5, h7, h8, h9]

/-- Pure numerics: `1 ≤ N ε` for `ε = 10000 L² V`. -/
lemma gmk_num_eps (N L V W : ℝ) (hN : 1 ≤ N) (hL : 1 ≤ L) (hW : 1 / N ≤ W) (hWV : W ≤ V) :
    1 ≤ N * (10000 * L ^ 2 * V) := by
  have hN0 : 0 < N := by linarith
  have hNW : 1 ≤ N * W := by
    have := mul_le_mul_of_nonneg_left hW hN0.le
    rwa [mul_one_div_cancel hN0.ne'] at this
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hV : W ≤ V := hWV
  have hVpos : 0 ≤ V := le_trans (by nlinarith) hWV
  have h1 : 10000 * W ≤ 10000 * L ^ 2 * V := by
    have : W ≤ L ^ 2 * V := le_trans hWV (le_mul_of_one_le_left hVpos hL2)
    linarith
  nlinarith

/-- Pure numerics: `Rc/ε ≤ 200000(C₁+1)N⁶` when `1 ≤ N ε`. -/
lemma gmk_num_M (C₁ N ε : ℝ) (hC₁ : 1 ≤ C₁) (hN : 1 ≤ N) (hε : 0 < ε) (hεN : 1 ≤ N * ε) :
    200000 * (C₁ + 1) * N ^ 5 / ε ≤ 200000 * (C₁ + 1) * N ^ 6 := by
  rw [div_le_iff₀ hε]
  have hc : (0 : ℝ) ≤ 200000 * (C₁ + 1) * N ^ 5 := by
    have : (0 : ℝ) ≤ N := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left hεN hc
  nlinarith

/-- Pure numerics: the final count inequality. -/
lemma gmk_final_num (E K L X c Nq logN : ℝ) (hE : 0 ≤ E) (hK : 0 ≤ K) (hL : 1 ≤ L) (hX : 0 ≤ X)
    (hlog : logN ≤ L) (hNq : Nq ≤ K * L ^ 12 * X) (hc : c < E * Nq + 84 * logN + 2) :
    c ≤ (E * K + 87) * L ^ 40 * (1 + X) := by
  have hL0 : 0 ≤ L := by linarith
  have hP12 : L ^ 12 ≤ L ^ 40 := pow_le_pow_right₀ hL (by norm_num)
  have hP1 : L ≤ L ^ 40 := le_self_pow₀ hL (by norm_num)
  have hP0 : 1 ≤ L ^ 40 := one_le_pow₀ hL
  have hKX : K * L ^ 12 * X ≤ K * L ^ 40 * X := by
    have : K * L ^ 12 ≤ K * L ^ 40 := mul_le_mul_of_nonneg_left hP12 hK
    exact mul_le_mul_of_nonneg_right this hX
  have h1 : E * Nq ≤ E * (K * L ^ 40 * X) :=
    mul_le_mul_of_nonneg_left (hNq.trans hKX) hE
  have h2 : 84 * logN + 2 ≤ 86 * L ^ 40 := by linarith
  have e : (E * K + 87) * L ^ 40 * (1 + X) = E * K * L ^ 40 * X + E * K * L ^ 40 + 87 * L ^ 40 + 87 * L ^ 40 * X := by
    ring
  have p1 : 0 ≤ E * K * L ^ 40 := mul_nonneg (mul_nonneg hE hK) (by positivity)
  have p2 : 0 ≤ 87 * L ^ 40 * X := mul_nonneg (by positivity) hX
  have e2 : E * (K * L ^ 40 * X) = E * K * L ^ 40 * X := by ring
  linarith

/-- The grid field for the launch marks. -/
lemma gmk_field (Cf cf : ℝ) (hgm0 : 0 ≤ gm_Cb Cf cf) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (N : ℕ) (hN2 : 2 ≤ N)
    (β : ℝ) (k : ℝ) (hk1 : likelihoodScale N ≤ k) (hk2 : k ≤ C₁ * likelihoodScale N)
    (Z : Config N) (O O' : Finset (Fin N)) (hOO : O ⊆ O')
    (hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N)
    (hcnt : ∀ σ ∈ gmk_Gam C₁ N, ((univ.filter fun j => j ∉ O ∧ Z j ∈ gmk_set β N k σ).card : ℝ) <
      gt_b N 84 (gmk_q Cf cf β N k σ))
    (V : ℝ) (hV : (params β N k).IsSize N V) (n : ℕ) (hn : n * (params β N k).HV N V ≤ 3 * sc eH N)
    (c : Phase) :
    ((Sparse.near (live O' fun _ => True) ((params β N k).HV N V) (n * (params β N k).HV N V) 0
      (20000 * logScale N ^ 2 * V) c Z).card : ℝ) ≤
      (Real.exp 2 * (|gm_Cb Cf cf| * 30000 ^ 6) + 87) * logScale N ^ 40 * markMean (params β N k) N V := by
  obtain ⟨hL1, hLlog, hL2⟩ := gt_L_facts N hN2
  obtain ⟨l, hlV, hl_le, hVm⟩ := gmk_size β C₁ hC₁ N hN2 k hk1 hk2 V hV
  subst hlV
  obtain ⟨H1, H2, W1, W2, -, -, -, -, -, -⟩ := gmk_basic N hN2
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hWr : 0 < sc eWr N := lt_of_lt_of_le (by positivity) W1
  have hV0 : 0 < 2 ^ l * sc eWr N := by positivity
  have hHV := gmk_HV_pos β N hN1 k _ hV0
  have hHVlow := gmk_HV β C₁ hC₁ N hN2 k _ hV0 hVm
  have hD0 : 0 < (2 * C₁ + 2) * (N : ℝ) ^ 3 := by
    have : 0 < 2 * C₁ + 2 := by linarith
    exact mul_pos this (pow_pos hN0 3)
  have hmM : 0 ≤ markMean (params β N k) N (2 ^ l * sc eWr N) := by
    unfold markMean
    have h1 : 0 ≤ (N : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N) ^ 3 * (2 ^ l * sc eWr N) ^ 6 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hHV.le 3)) (pow_nonneg hV0.le 6)
    linarith
  have hX0 : 0 ≤ (N : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N) ^ 3 * (2 ^ l * sc eWr N) ^ 6 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hHV.le 3)) (pow_nonneg hV0.le 6)
  rcases (Finset.eq_empty_or_nonempty (Sparse.near (live O' fun _ => True)
      ((params β N k).HV N (2 ^ l * sc eWr N)) ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc eWr N)) c Z)) with hemp | ⟨i, hi⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hA : 0 ≤ (Real.exp 2 * (|gm_Cb Cf cf| * 30000 ^ 6) + 87) := by
      have := Real.exp_pos 2
      have : 0 ≤ |gm_Cb Cf cf| * 30000 ^ 6 := by positivity
      nlinarith
    have hB : 0 ≤ logScale N ^ 40 := by positivity
    exact mul_nonneg (mul_nonneg hA hB) hmM
  have hi' := Finset.mem_filter.1 hi
  have hiO' : i ∉ O' := by
    have h := hi'.1
    unfold live at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1
  have hspi := hsp i hiO'
  have hsH : (n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N) ≤ 3 := by
    have h3 : (n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N) ≤ 3 * sc eH N := hn
    linarith
  have hmk := gmk_mark_fst ((params β N k).HV N (2 ^ l * sc eWr N))
    ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) hHV (Z i) ((2 * C₁ + 2) * (N : ℝ) ^ 3) (N : ℝ) (logScale N ^ 2)
    hHVlow (mul_nonneg (Nat.cast_nonneg n) hHV.le) hsH ((norm_fst_le _).trans hspi.2) hspi.1
    hN0.le (sq_nonneg _) hD0
  obtain ⟨hmk1, hmk2⟩ := hmk
  have hV2 : 2 ^ l * sc eWr N ≤ (2 * C₁ + 1) * N := by
    have e : (2 * C₁ + 1) * (N : ℝ) = 2 * C₁ * N + N := by ring
    linarith
  have hnum := gmk_num_c C₁ N (logScale N) (2 ^ l * sc eWr N) hC₁ hNr (by linarith) hL2 hV0.le hV2
  have hρ0 : 0 ≤ 20000 * logScale N ^ 2 * (2 ^ l * sc eWr N) := by positivity
  have hm1 : ‖(Sparse.mark ((params β N k).HV N (2 ^ l * sc eWr N))
      ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0 (Z i)).1 - c.1‖ ≤
      20000 * logScale N ^ 2 * (2 ^ l * sc eWr N) := by
    have := (norm_fst_le _).trans hi'.2
    rwa [Prod.fst_sub] at this
  have hm2 : ‖(Sparse.mark ((params β N k).HV N (2 ^ l * sc eWr N))
      ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0 (Z i)).2 - c.2‖ ≤
      20000 * logScale N ^ 2 * (2 ^ l * sc eWr N) := by
    have := (norm_snd_le _).trans hi'.2
    rwa [Prod.snd_sub] at this
  have hc1 : ‖c.1‖ ≤ 200000 * (C₁ + 1) * (N : ℝ) ^ 5 := by
    have h1 := gmk_norm_of_sub_le _ _ _ hm1
    have h2 : 0 ≤ logScale N ^ 2 := sq_nonneg _
    linarith
  have hc2 : ‖c.2‖ ≤ 200000 * (C₁ + 1) * (N : ℝ) ^ 5 := by
    have h1 := gmk_norm_of_sub_le _ _ _ hm2
    have h2 : 0 ≤ logScale N ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (2 * C₁ + 2) * (N : ℝ) ^ 3 * ((N : ℝ) + 3 * logScale N ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hN0.le 3)) (by positivity)
    linarith
  have hε0 : 0 < gmk_eps N l := by
    unfold gmk_eps
    exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) hV0
  have hεN : 1 ≤ (N : ℝ) * gmk_eps N l :=
    gmk_num_eps _ _ _ _ hNr hL1 W1 (le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num)))
  have hMM : ⌈200000 * (C₁ + 1) * (N : ℝ) ^ 5 / gmk_eps N l⌉₊ + 1 ≤ gmk_M C₁ N := by
    have hq := gmk_num_M C₁ N (gmk_eps N l) hC₁ hNr hε0 hεN
    have hc := Nat.ceil_mono hq
    unfold gmk_M
    omega
  obtain ⟨g1, hg1, hd1⟩ := gmk_approx (gmk_eps N l) _ hε0 (gmk_M C₁ N) hMM c.1 hc1
  obtain ⟨g2, hg2, hd2⟩ := gmk_approx (gmk_eps N l) _ hε0 (gmk_M C₁ N) hMM c.2 hc2
  have hl_lt : l < gmk_Lmax C₁ N := by
    have h1 : (l : ℝ) ≤ C₁ * (N : ℝ) ^ 2 + 1 := hl_le
    have h2 : C₁ * (N : ℝ) ^ 2 ≤ (⌈C₁ * (N : ℝ) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (l : ℝ) < ((⌈C₁ * (N : ℝ) ^ 2⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
    unfold gmk_Lmax
    exact_mod_cast h3
  have hn_lt : n < gmk_Nsl C₁ N := by
    have h1 : (n : ℝ) ≤ 3 * (2 * C₁ + 2) * (N : ℝ) ^ 3 := by
      have := gmk_slab_le n _ _ (sc eH N) hD0 hHVlow H2 hn
      linarith
    have h2 : 3 * (2 * C₁ + 2) * (N : ℝ) ^ 3 ≤ (⌈3 * (2 * C₁ + 2) * (N : ℝ) ^ 3⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (n : ℝ) < ((⌈3 * (2 * C₁ + 2) * (N : ℝ) ^ 3⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    unfold gmk_Nsl
    exact_mod_cast h3
  have hσΓ : ((l, n), (g1, g2)) ∈ gmk_Gam C₁ N := by
    unfold gmk_Gam
    exact Finset.mem_biUnion.2 ⟨(l, n), Finset.mem_product.2 ⟨Finset.mem_range.2 hl_lt,
      Finset.mem_range.2 hn_lt⟩, Finset.mem_image.2 ⟨(g1, g2), Finset.mem_product.2 ⟨hg1, hg2⟩, rfl⟩⟩
  have hcg : ‖c - (g1, g2)‖ ≤ gmk_eps N l := by
    rw [Prod.norm_def]
    exact max_le hd1 hd2
  have hsub : Sparse.near (live O' fun _ => True) ((params β N k).HV N (2 ^ l * sc eWr N))
      ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc eWr N)) c Z ⊆
      univ.filter fun j => j ∉ O ∧ Z j ∈ gmk_set β N k ((l, n), (g1, g2)) := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    have hjO' : j ∉ O' := by
      have h := hj'.1
      unfold live at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hjO => hjO' (hOO hjO), ?_⟩
    show ‖Sparse.mark ((params β N k).HV N (2 ^ l * sc eWr N))
      ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0 (Z j) - (g1, g2)‖ ≤
      30000 * logScale N ^ 2 * (2 ^ l * sc eWr N)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Sparse.mark ((params β N k).HV N (2 ^ l * sc eWr N))
        ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0 (Z j)) c (g1, g2)
    have h1 := hj'.2
    unfold gmk_eps at hcg
    linarith
  have hcard : ((Sparse.near (live O' fun _ => True) ((params β N k).HV N (2 ^ l * sc eWr N))
      ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc eWr N)) c Z).card : ℝ) ≤
      ((univ.filter fun j => j ∉ O ∧ Z j ∈ gmk_set β N k ((l, n), (g1, g2))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc := hcnt _ hσΓ
  have hρ : 0 ≤ 30000 * logScale N ^ 2 * (2 ^ l * sc eWr N) := by positivity
  have hq0 : 0 ≤ gmk_q Cf cf β N k ((l, n), (g1, g2)) := by
    unfold gmk_q
    exact mul_nonneg hgm0 (mul_nonneg (pow_nonneg (mul_nonneg hHV.le hρ) 3)
      (pow_nonneg (le_min zero_le_one hρ) 3))
  have hgb := gt_b_lt N hN2 84 _ (by norm_num) hq0
  have hqb : gmk_q Cf cf β N k ((l, n), (g1, g2)) ≤
      |gm_Cb Cf cf| * (30000 ^ 6 * (logScale N ^ 12 * (((params β N k).HV N (2 ^ l * sc eWr N)) ^ 3 *
        (2 ^ l * sc eWr N) ^ 6))) :=
    gmk_qnum (gm_Cb Cf cf) _ _ (logScale N) hgm0 hHV.le (by linarith) hV0.le
  have hNq : (N : ℝ) * gmk_q Cf cf β N k ((l, n), (g1, g2)) ≤
      (|gm_Cb Cf cf| * 30000 ^ 6) * logScale N ^ 12 *
        ((N : ℝ) * ((params β N k).HV N (2 ^ l * sc eWr N)) ^ 3 * (2 ^ l * sc eWr N) ^ 6) :=
    le_of_le_of_eq (mul_le_mul_of_nonneg_left hqb hN0.le) (by ring)
  have hcN : ((Sparse.near (live O' fun _ => True) ((params β N k).HV N (2 ^ l * sc eWr N))
      ((n : ℝ) * (params β N k).HV N (2 ^ l * sc eWr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc eWr N)) c Z).card : ℝ) <
      Real.exp 2 * ((N : ℝ) * gmk_q Cf cf β N k ((l, n), (g1, g2))) + 84 * Real.log N + 2 :=
    lt_of_le_of_lt hcard (lt_trans hc hgb)
  unfold markMean
  exact gmk_final_num (Real.exp 2) (|gm_Cb Cf cf| * 30000 ^ 6) (logScale N) _ _ _ _
    (Real.exp_pos 2).le (by positivity) (by linarith) (by positivity) hLlog hNq hcN

end ChaosF.Proofs
