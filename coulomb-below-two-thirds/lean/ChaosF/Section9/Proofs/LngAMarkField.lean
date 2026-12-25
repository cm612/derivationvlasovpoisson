module

public import ChaosF.Section9.Proofs.LngAMarkGrid

/-! # Pointwise long mark estimates from the grid

Specialisation of the Section 3 launch-mark argument to the long scales (L10040–10056). -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open S3 S9

/-- The grid field for the launch marks. -/
lemma lngA_mk_field (Cf cf : ℝ) (hgm0 : 0 ≤ gm_Cb Cf cf) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (N : ℕ) (hN2 : 2 ≤ N)
    (β : ℝ) (k : ℝ) (hk1 : likelihoodScale N ≤ k) (hk2 : k ≤ C₁ * likelihoodScale N)
    (Z : Config N) (O O' : Finset (Fin N)) (hOO : O ⊆ O')
    (hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N)
    (hcnt : ∀ σ ∈ lngA_mk_Gam C₁ N, ((univ.filter fun j => j ∉ O ∧ Z j ∈ lngA_mk_set β N k σ).card : ℝ) <
      gt_b N 84 (lngA_mk_q Cf cf β N k σ))
    (V : ℝ) (hV : (lngA_par β N k).IsSize N V) (n : ℕ) (hn : n * (lngA_par β N k).HV N V ≤ 3 * sc xT N)
    (c : Phase) :
    ((Sparse.near (live O' fun _ => True) ((lngA_par β N k).HV N V) (n * (lngA_par β N k).HV N V) 0
      (20000 * logScale N ^ 2 * V) c Z).card : ℝ) ≤
      (Real.exp 2 * (|gm_Cb Cf cf| * 30000 ^ 6) + 87) * logScale N ^ 40 * markMean (lngA_par β N k) N V := by
  obtain ⟨hL1, hLlog, hL2⟩ := gt_L_facts N hN2
  obtain ⟨l, hlV, hl_le, hVm⟩ := lngA_mk_size β C₁ hC₁ N hN2 k hk1 hk2 V hV
  subst hlV
  obtain ⟨H1, H2, W1, W2, -, -, -, -, -, -⟩ := lngA_mk_basic N hN2
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hWr : 0 < sc xr N := lt_of_lt_of_le (by positivity) W1
  have hV0 : 0 < 2 ^ l * sc xr N := by positivity
  have hHV := lngA_mk_HV_pos β N hN1 k _ hV0
  have hHVlow := lngA_mk_HV β C₁ hC₁ N hN2 k _ hV0 hVm
  have hD0 : 0 < (2 * C₁ + 2) * (N : ℝ) ^ 3 := by
    have : 0 < 2 * C₁ + 2 := by linarith
    exact mul_pos this (pow_pos hN0 3)
  have hmM : 0 ≤ markMean (lngA_par β N k) N (2 ^ l * sc xr N) := by
    unfold markMean
    have h1 : 0 ≤ (N : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N) ^ 3 * (2 ^ l * sc xr N) ^ 6 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hHV.le 3)) (pow_nonneg hV0.le 6)
    linarith
  have hX0 : 0 ≤ (N : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N) ^ 3 * (2 ^ l * sc xr N) ^ 6 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hHV.le 3)) (pow_nonneg hV0.le 6)
  rcases (Finset.eq_empty_or_nonempty (Sparse.near (live O' fun _ => True)
      ((lngA_par β N k).HV N (2 ^ l * sc xr N)) ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc xr N)) c Z)) with hemp | ⟨i, hi⟩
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
  have hsH : (n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N) ≤ 3 := by
    have h3 : (n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N) ≤ 3 * sc xT N := hn
    linarith
  have hmk := gmk_mark_fst ((lngA_par β N k).HV N (2 ^ l * sc xr N))
    ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) hHV (Z i) ((2 * C₁ + 2) * (N : ℝ) ^ 3) (N : ℝ) (logScale N ^ 2)
    hHVlow (mul_nonneg (Nat.cast_nonneg n) hHV.le) hsH ((norm_fst_le _).trans hspi.2) hspi.1
    hN0.le (sq_nonneg _) hD0
  obtain ⟨hmk1, hmk2⟩ := hmk
  have hV2 : 2 ^ l * sc xr N ≤ (2 * C₁ + 1) * N := by
    have e : (2 * C₁ + 1) * (N : ℝ) = 2 * C₁ * N + N := by ring
    linarith
  have hnum := gmk_num_c C₁ N (logScale N) (2 ^ l * sc xr N) hC₁ hNr (by linarith) hL2 hV0.le hV2
  have hρ0 : 0 ≤ 20000 * logScale N ^ 2 * (2 ^ l * sc xr N) := by positivity
  have hm1 : ‖(Sparse.mark ((lngA_par β N k).HV N (2 ^ l * sc xr N))
      ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0 (Z i)).1 - c.1‖ ≤
      20000 * logScale N ^ 2 * (2 ^ l * sc xr N) := by
    have := (norm_fst_le _).trans hi'.2
    rwa [Prod.fst_sub] at this
  have hm2 : ‖(Sparse.mark ((lngA_par β N k).HV N (2 ^ l * sc xr N))
      ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0 (Z i)).2 - c.2‖ ≤
      20000 * logScale N ^ 2 * (2 ^ l * sc xr N) := by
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
  have hε0 : 0 < lngA_mk_eps N l := by
    unfold lngA_mk_eps
    exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2)) hV0
  have hεN : 1 ≤ (N : ℝ) * lngA_mk_eps N l :=
    gmk_num_eps _ _ _ _ hNr hL1 W1 (le_mul_of_one_le_left hWr.le (one_le_pow₀ (by norm_num)))
  have hMM : ⌈200000 * (C₁ + 1) * (N : ℝ) ^ 5 / lngA_mk_eps N l⌉₊ + 1 ≤ gmk_M C₁ N := by
    have hq := gmk_num_M C₁ N (lngA_mk_eps N l) hC₁ hNr hε0 hεN
    have hc := Nat.ceil_mono hq
    unfold gmk_M
    omega
  obtain ⟨g1, hg1, hd1⟩ := gmk_approx (lngA_mk_eps N l) _ hε0 (gmk_M C₁ N) hMM c.1 hc1
  obtain ⟨g2, hg2, hd2⟩ := gmk_approx (lngA_mk_eps N l) _ hε0 (gmk_M C₁ N) hMM c.2 hc2
  have hl_lt : l < gmk_Lmax C₁ N := by
    have h1 : (l : ℝ) ≤ C₁ * (N : ℝ) ^ 2 + 1 := hl_le
    have h2 : C₁ * (N : ℝ) ^ 2 ≤ (⌈C₁ * (N : ℝ) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (l : ℝ) < ((⌈C₁ * (N : ℝ) ^ 2⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
    unfold gmk_Lmax
    exact_mod_cast h3
  have hn_lt : n < gmk_Nsl C₁ N := by
    have h1 : (n : ℝ) ≤ 3 * (2 * C₁ + 2) * (N : ℝ) ^ 3 := by
      have := gmk_slab_le n _ _ (sc xT N) hD0 hHVlow H2 hn
      linarith
    have h2 : 3 * (2 * C₁ + 2) * (N : ℝ) ^ 3 ≤ (⌈3 * (2 * C₁ + 2) * (N : ℝ) ^ 3⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : (n : ℝ) < ((⌈3 * (2 * C₁ + 2) * (N : ℝ) ^ 3⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    unfold gmk_Nsl
    exact_mod_cast h3
  have hσΓ : ((l, n), (g1, g2)) ∈ lngA_mk_Gam C₁ N := by
    unfold lngA_mk_Gam
    exact Finset.mem_biUnion.2 ⟨(l, n), Finset.mem_product.2 ⟨Finset.mem_range.2 hl_lt,
      Finset.mem_range.2 hn_lt⟩, Finset.mem_image.2 ⟨(g1, g2), Finset.mem_product.2 ⟨hg1, hg2⟩, rfl⟩⟩
  have hcg : ‖c - (g1, g2)‖ ≤ lngA_mk_eps N l := by
    rw [Prod.norm_def]
    exact max_le hd1 hd2
  have hsub : Sparse.near (live O' fun _ => True) ((lngA_par β N k).HV N (2 ^ l * sc xr N))
      ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc xr N)) c Z ⊆
      univ.filter fun j => j ∉ O ∧ Z j ∈ lngA_mk_set β N k ((l, n), (g1, g2)) := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    have hjO' : j ∉ O' := by
      have h := hj'.1
      unfold live at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact h.1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hjO => hjO' (hOO hjO), ?_⟩
    show ‖Sparse.mark ((lngA_par β N k).HV N (2 ^ l * sc xr N))
      ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0 (Z j) - (g1, g2)‖ ≤
      30000 * logScale N ^ 2 * (2 ^ l * sc xr N)
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (Sparse.mark ((lngA_par β N k).HV N (2 ^ l * sc xr N))
        ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0 (Z j)) c (g1, g2)
    have h1 := hj'.2
    unfold lngA_mk_eps at hcg
    linarith
  have hcard : ((Sparse.near (live O' fun _ => True) ((lngA_par β N k).HV N (2 ^ l * sc xr N))
      ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc xr N)) c Z).card : ℝ) ≤
      ((univ.filter fun j => j ∉ O ∧ Z j ∈ lngA_mk_set β N k ((l, n), (g1, g2))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc := hcnt _ hσΓ
  have hρ : 0 ≤ 30000 * logScale N ^ 2 * (2 ^ l * sc xr N) := by positivity
  have hq0 : 0 ≤ lngA_mk_q Cf cf β N k ((l, n), (g1, g2)) := by
    unfold lngA_mk_q
    exact mul_nonneg hgm0 (mul_nonneg (pow_nonneg (mul_nonneg hHV.le hρ) 3)
      (pow_nonneg (le_min zero_le_one hρ) 3))
  have hgb := gt_b_lt N hN2 84 _ (by norm_num) hq0
  have hqb : lngA_mk_q Cf cf β N k ((l, n), (g1, g2)) ≤
      |gm_Cb Cf cf| * (30000 ^ 6 * (logScale N ^ 12 * (((lngA_par β N k).HV N (2 ^ l * sc xr N)) ^ 3 *
        (2 ^ l * sc xr N) ^ 6))) :=
    gmk_qnum (gm_Cb Cf cf) _ _ (logScale N) hgm0 hHV.le (by linarith) hV0.le
  have hNq : (N : ℝ) * lngA_mk_q Cf cf β N k ((l, n), (g1, g2)) ≤
      (|gm_Cb Cf cf| * 30000 ^ 6) * logScale N ^ 12 *
        ((N : ℝ) * ((lngA_par β N k).HV N (2 ^ l * sc xr N)) ^ 3 * (2 ^ l * sc xr N) ^ 6) :=
    le_of_le_of_eq (mul_le_mul_of_nonneg_left hqb hN0.le) (by ring)
  have hcN : ((Sparse.near (live O' fun _ => True) ((lngA_par β N k).HV N (2 ^ l * sc xr N))
      ((n : ℝ) * (lngA_par β N k).HV N (2 ^ l * sc xr N)) 0
      (20000 * logScale N ^ 2 * (2 ^ l * sc xr N)) c Z).card : ℝ) <
      Real.exp 2 * ((N : ℝ) * lngA_mk_q Cf cf β N k ((l, n), (g1, g2))) + 84 * Real.log N + 2 :=
    lt_of_le_of_lt hcard (lt_trans hc hgb)
  unfold markMean
  exact gmk_final_num (Real.exp 2) (|gm_Cb Cf cf| * 30000 ^ 6) (logScale N) _ _ _ _
    (Real.exp_pos 2).le (by positivity) (by linarith) (by positivity) hLlog hNq hcN

end ChaosF.Proofs
