module

public import ChaosF.Section4.Proofs.SttFa
public import ChaosF.Section4.Proofs.PrcCell

/-! # `signed_to_triple`, P7 (second part): counting the pairs and triples of one dyadic cell -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF

/-- The relation of the slow pairs with `pr ≤ r`, `pu ≤ u`. -/
def stt_Rel {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (r u : ℝ) (i j : Fin N) : Prop :=
  i ≠ j ∧ ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖(Z j).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (Z i) (Z j) ≤ r ∧ I.pu E back (Z i) (Z j) ≤ u

/-- The neighbours of `i` outside `D`. -/
noncomputable def stt_nb {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (D : Finset (Fin N)) (r u : ℝ) (i : Fin N) :
    Finset (Fin N) := univ.filter fun j => j ∉ D ∧ stt_Rel E I back Z r u i j

/-- The row degrees on all dyadic cells, after removing few labels. -/
def stt_StarAt {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (C : ℝ) (m : ℕ) : Prop :=
  ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
    ∀ α < prcGrid N, ∀ β < prcGrid N, prcHyp (E.ε N) I.h (logScale N) α β → ∀ i ∉ D, ‖(Z i).2‖ ≤ logScale N ^ 2 →
      ((stt_nb E I back Z D (prcR (E.ε N) α) (prcU (E.ε N) I.h α β) i).card : ℝ) ≤
        C * logScale N ^ m * ((N : ℝ) * (I.h * prcR (E.ε N) α ^ 2 * prcU (E.ε N) I.h α β ^ 4) + 1)

lemma stt_pr_symm {N : ℕ} (E : Env) (I : Step N) (back : Bool) (z z' : Phase) : I.pr E back z z' = I.pr E back z' z := by
  unfold Step.pr; congr 1; refine Set.image_congr fun u _ => ?_; rw [norm_sub_rev]

lemma stt_pu_symm {N : ℕ} (E : Env) (I : Step N) (back : Bool) (z z' : Phase) : I.pu E back z z' = I.pu E back z' z := by
  unfold Step.pu; rw [norm_sub_rev, stt_pr_symm]

lemma stt_Rel_symm {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {r u : ℝ} {i j : Fin N}
    (h : stt_Rel E I back Z r u i j) : stt_Rel E I back Z r u j i :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [stt_pr_symm]; exact h.2.2.2.1, by rw [stt_pu_symm]; exact h.2.2.2.2⟩

/-- Degrees for all admissible `(r,u)`. -/
def stt_DegAt {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (D : Finset (Fin N)) (K : ℝ) : Prop :=
  ∀ r u, PrcAdm E I I.h r u → ∀ i ∉ D, ‖(Z i).2‖ ≤ logScale N ^ 2 →
    ((stt_nb E I back Z D r u i).card : ℝ) ≤ K * ((N : ℝ) * (I.h * r ^ 2 * u ^ 4) + 1)

lemma stt_deg_of {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {D : Finset (Fin N)} {C : ℝ} {m : ℕ}
    (hs : PrcCellScales E I) (hC : 0 ≤ C)
    (h : ∀ α < prcGrid N, ∀ β < prcGrid N, prcHyp (E.ε N) I.h (logScale N) α β → ∀ i ∉ D, ‖(Z i).2‖ ≤ logScale N ^ 2 →
      ((stt_nb E I back Z D (prcR (E.ε N) α) (prcU (E.ε N) I.h α β) i).card : ℝ) ≤
        C * logScale N ^ m * ((N : ℝ) * (I.h * prcR (E.ε N) α ^ 2 * prcU (E.ε N) I.h α β ^ 4) + 1)) :
    stt_DegAt E I back Z D (64 * (C * logScale N ^ m)) := by
  intro r u ⟨h1, h2, h3, h4⟩ i hi hsl
  have hL := prc_logScale_ge_one hs.two_le
  have hh := hs.h_pos
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hs.two_le
    linarith)) hs.eps_lower
  have hr : r ≤ 1 / 2 := by
    have h' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * logScale N ^ 2 by nlinarith) hh.le
    linarith [hs.h_small]
  obtain ⟨hhyp, hR1, hR2, hU1, hU2⟩ := prc_grid_hyp (L := logScale N) hεpos hh h1 hr h3 h4
  obtain ⟨hα, hβ⟩ := prc_cell_idx hs h1 h2 h3 h4
  have hsub : stt_nb E I back Z D r u i ⊆ stt_nb E I back Z D (prcR (E.ε N) (prcIdx (E.ε N) r))
      (prcU (E.ε N) I.h (prcIdx (E.ε N) r) (prcIdx (E.ε N / I.h) u)) i := by
    intro j hj
    obtain ⟨_, hjD, hrel⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨mem_univ _, hjD, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1.trans hR1, hrel.2.2.2.2.trans hU1⟩
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ((h _ hα _ hβ hhyp i hi hsl).trans ?_)
  have hr0 : 0 ≤ r := hεpos.le.trans h1
  have hu0 : 0 ≤ u := (div_nonneg hr0 hh.le).trans h3
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg hC (pow_nonneg (by linarith) _)
  have hpow := prc_pow_le (R := prcR (E.ε N) (prcIdx (E.ε N) r)) (r := r)
    (U := prcU (E.ε N) I.h (prcIdx (E.ε N) r) (prcIdx (E.ε N / I.h) u)) (u := u)
    (hr0.trans hR1) hR2 (hu0.trans hU1) hU2 hh.le
  have h0 : (0:ℝ) ≤ N * (I.h * r ^ 2 * u ^ 4) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hh.le (sq_nonneg _)) (pow_nonneg hu0 _))
  have h5 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) N)
  refine (mul_le_mul_of_nonneg_left (show (N : ℝ) * (I.h * prcR (E.ε N) (prcIdx (E.ε N) r) ^ 2 *
      prcU (E.ε N) I.h (prcIdx (E.ε N) r) (prcIdx (E.ε N / I.h) u) ^ 4) + 1 ≤
        64 * ((N : ℝ) * (I.h * r ^ 2 * u ^ 4) + 1) by linarith) hCL).trans_eq (by ring)

/-- `#pairs ≤ (number of first labels) × degree`. -/
lemma stt_card_pairs {N : ℕ} (P : Finset (Fin N × Fin N)) (A : Finset (Fin N)) (nb : Fin N → Finset (Fin N)) (K : ℝ)
    (hP : ∀ x ∈ P, x.1 ∈ A ∧ x.2 ∈ nb x.1) (hK : ∀ i ∈ A, ((nb i).card : ℝ) ≤ K) :
    (P.card : ℝ) ≤ A.card * K := by
  have h : P ⊆ A.biUnion fun i => (nb i).image fun j => (i, j) := by
    intro x hx
    exact mem_biUnion.2 ⟨x.1, (hP x hx).1, mem_image.2 ⟨x.2, (hP x hx).2, rfl⟩⟩
  have h1 : P.card ≤ ∑ i ∈ A, (nb i).card :=
    (Finset.card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))
  calc (P.card : ℝ) ≤ ∑ i ∈ A, ((nb i).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _i ∈ A, K := sum_le_sum hK
    _ = A.card * K := by rw [sum_const, nsmul_eq_mul]

/-- **Pairs of one cell**, from the pair covering and the degrees. -/
theorem stt_count_pairs {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {D S : Finset (Fin N)} {K C : ℝ} {m : ℕ}
    (hs : PrcCellScales E I) (hC : 0 ≤ C) (hK : 0 ≤ K) (hcov : PrcPairAt E I back Z C m) (hdeg : stt_DegAt E I back Z D K)
    (hSD : ∀ i ∈ S, i ∉ D) (hsl : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2)
    {r u : ℝ} (hadm : PrcAdm E I I.h r u) (hbig : likelihoodScale N < (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4))
    (P : Finset (Fin N × Fin N))
    (hP : ∀ x ∈ P, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧ I.pr E back (Z x.1) (Z x.2) ≤ I.h ∧
      I.pr E back (Z x.1) (Z x.2) ≤ 2 * r ∧ I.pu E back (Z x.1) (Z x.2) ≤ 2 * u ∧
      I.pu E back (Z x.1) (Z x.2) ≤ 2 * logScale N ^ 2) :
    (P.card : ℝ) ≤ 20000 * K * (C * logScale N ^ m + 1) * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  have hL := prc_logScale_ge_one hs.two_le
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  have hh := hs.h_pos
  have hεpos : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hs.two_le
    linarith)) hs.eps_lower
  have hr0 : 0 ≤ r := hεpos.le.trans h1
  have hu0 : 0 ≤ u := (div_nonneg hr0 hh.le).trans h3
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  set R := min (2 * r) I.h with hRd
  set U := min (2 * u) (2 * logScale N ^ 2) with hUd
  have hR1 : E.ε N ≤ R := le_min (by linarith) (h1.trans h2)
  have hRr : R ≤ 2 * r := min_le_left _ _
  have hRh : R ≤ I.h := min_le_right _ _
  have hUu : U ≤ 2 * u := min_le_left _ _
  have hUL : U ≤ 2 * logScale N ^ 2 := min_le_right _ _
  have hR0 : 0 ≤ R := hεpos.le.trans hR1
  have hRU : R / I.h ≤ U := by
    refine le_min ?_ ?_
    · refine (div_le_div_of_nonneg_right hRr hh.le).trans ?_
      rw [mul_div_assoc]; linarith
    · have h := (div_le_one hh).2 hRh
      linarith
  have hU0 : 0 ≤ U := (div_nonneg hR0 hh.le).trans hRU
  have hadm' : PrcAdm E I I.h R U := ⟨hR1, hRh, hRU, hUL⟩
  set E0 := (N : ℝ) * (I.h * r ^ 2 * u ^ 4) with hE0
  set X := (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) with hX
  have hXE : X = N * E0 := by rw [hX, hE0]; ring
  have hE00 : 0 ≤ E0 := mul_nonneg hN0 (mul_nonneg (mul_nonneg hh.le (sq_nonneg _)) (pow_nonneg hu0 _))
  have hX0 : 0 ≤ X := by rw [hXE]; exact mul_nonneg hN0 hE00
  have hpow := prc_pow_le hR0 hRr hU0 hUu hh.le
  have hER : (N : ℝ) * (I.h * R ^ 2 * U ^ 4) ≤ 64 * E0 := by
    have := mul_le_mul_of_nonneg_left hpow hN0
    exact this.trans_eq (by rw [hE0]; ring)
  have hXR : (N : ℝ) ^ 2 * (I.h * R ^ 2 * U ^ 4) ≤ 64 * X := by
    have := mul_le_mul_of_nonneg_left hpow (sq_nonneg (N : ℝ))
    exact this.trans_eq (by rw [hX]; ring)
  have hmem : ∀ x ∈ P, x.1 ∈ S ∧ x.2 ∈ stt_nb E I back Z D R U x.1 := by
    intro x hx
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hP x hx
    exact ⟨a1, mem_filter.2 ⟨mem_univ _, hSD _ a2, a3, hsl _ a1, hsl _ a2, le_min a5 a4, le_min a6 a7⟩⟩
  have hnb (i : Fin N) (hi : i ∈ S) : ((stt_nb E I back Z D R U i).card : ℝ) ≤ K * (64 * E0 + 1) :=
    (hdeg R U hadm' i (hSD i hi) (hsl i hi)).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg hC (pow_nonneg (by linarith) _)
  have hrhs : 20000 * K * (C * logScale N ^ m + 1) * X =
      20000 * (K * (C * logScale N ^ m * X) + K * X) := by ring
  have hKX : 0 ≤ K * X := mul_nonneg hK hX0
  have hKCX : 0 ≤ K * (C * logScale N ^ m * X) := mul_nonneg hK (mul_nonneg hCL hX0)
  rw [hrhs]
  rcases le_or_gt 1 E0 with hE1 | hE1
  · have h := stt_card_pairs P S _ (K * (64 * E0 + 1)) hmem hnb
    have hS : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin N)
    have h' : (S.card : ℝ) * (K * (64 * E0 + 1)) ≤ N * (K * (65 * E0)) :=
      mul_le_mul hS (mul_le_mul_of_nonneg_left (by linarith) hK) (mul_nonneg hK (by positivity)) hN0
    refine h.trans (h'.trans ?_)
    have e : (N : ℝ) * (K * (65 * E0)) = 65 * (K * X) := by rw [hXE]; ring
    rw [e]
    linarith
  · obtain ⟨O, hOc, hOm⟩ := hcov R U hR1 (by
      have h' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * logScale N ^ 2 by linarith) hh.le
      linarith [hs.h_small]) hRU hUL
    have hO : (O.card : ℝ) ≤ C * logScale N ^ m * (65 * X) :=
      hOc.trans (mul_le_mul_of_nonneg_left (by linarith) hCL)
    set A := S ∩ O with hA
    have hsub : P ⊆ (P.filter fun x => x.1 ∈ O) ∪ (P.filter fun x => x.2 ∈ O) := by
      intro x hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hP x hx
      rcases hOm x.1 x.2 a3 (hsl _ a1) (hsl _ a2) (le_min a5 a4) (le_min a6 a7) with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
    have hAK : ∀ i ∈ A, ((stt_nb E I back Z D R U i).card : ℝ) ≤ K * 65 := fun i hi =>
      (hnb i (mem_inter.1 hi).1).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    have h1' := stt_card_pairs (P.filter fun x => x.1 ∈ O) A _ (K * 65) (fun x hx => by
      obtain ⟨hx, hxO⟩ := mem_filter.1 hx
      exact ⟨mem_inter.2 ⟨(hmem x hx).1, hxO⟩, (hmem x hx).2⟩) hAK
    have h2' := stt_card_pairs ((P.filter fun x => x.2 ∈ O).image Prod.swap) A _ (K * 65) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hx, hxO⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hP x hx
      have hrel : stt_Rel E I back Z R U x.1 x.2 := (mem_filter.1 (hmem x hx).2).2.2
      exact ⟨mem_inter.2 ⟨a2, hxO⟩, mem_filter.2 ⟨mem_univ _, hSD _ a1, stt_Rel_symm hrel⟩⟩) hAK
    rw [Finset.card_image_of_injective _ Prod.swap_injective] at h2'
    have hAc : (A.card : ℝ) * (K * 65) ≤ C * logScale N ^ m * (65 * X) * (K * 65) :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (Finset.card_le_card inter_subset_right)).trans hO) (by positivity)
    have hc : (P.card : ℝ) ≤ (P.filter fun x => x.1 ∈ O).card + (P.filter fun x => x.2 ∈ O).card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have e : C * logScale N ^ m * (65 * X) * (K * 65) = 4225 * (K * (C * logScale N ^ m * X)) := by ring
    linarith

/-- `#triples` through the first label. -/
lemma stt_card_triples {N : ℕ} (T : Finset (Fin N × Fin N × Fin N)) (A : Finset (Fin N)) (na nb : Fin N → Finset (Fin N))
    (Ka Kb : ℝ) (hKa : 0 ≤ Ka)
    (hT : ∀ x ∈ T, x.1 ∈ A ∧ x.2.1 ∈ na x.1 ∧ x.2.2 ∈ nb x.1) (ha : ∀ i ∈ A, ((na i).card : ℝ) ≤ Ka)
    (hb : ∀ i ∈ A, ((nb i).card : ℝ) ≤ Kb) : (T.card : ℝ) ≤ A.card * (Ka * Kb) := by
  have h : T ⊆ A.biUnion fun i => ((na i) ×ˢ (nb i)).image fun y => (i, y) := by
    intro x hx
    exact mem_biUnion.2 ⟨x.1, (hT x hx).1, mem_image.2 ⟨x.2, mem_product.2 (hT x hx).2, rfl⟩⟩
  have h1 : T.card ≤ ∑ i ∈ A, (na i).card * (nb i).card :=
    (Finset.card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (card_product _ _).le))
  calc (T.card : ℝ) ≤ ∑ i ∈ A, ((na i).card : ℝ) * (nb i).card := by exact_mod_cast h1
    _ ≤ ∑ _i ∈ A, Ka * Kb := sum_le_sum fun i hi => mul_le_mul (ha i hi) (hb i hi) (Nat.cast_nonneg _) hKa
    _ = A.card * (Ka * Kb) := by rw [sum_const, nsmul_eq_mul]

/-- **Triples of one cell** whose second leg has bounded degrees, from the triple covering. -/
theorem stt_count_triples {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {D S O : Finset (Fin N)}
    {Ra Ua Rb Ub Ka Kb : ℝ} (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (hSD : ∀ i ∈ S, i ∉ D)
    (ha : ∀ i ∈ S, ((stt_nb E I back Z D Ra Ua i).card : ℝ) ≤ Ka)
    (hb : ∀ i ∈ S, ((stt_nb E I back Z D Rb Ub i).card : ℝ) ≤ Kb)
    (T : Finset (Fin N × Fin N × Fin N))
    (hT : ∀ x ∈ T, x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∈ S ∧ stt_Rel E I back Z Ra Ua x.1 x.2.1 ∧ stt_Rel E I back Z Rb Ub x.1 x.2.2 ∧
      (x.1 ∈ O ∨ x.2.1 ∈ O ∨ x.2.2 ∈ O)) :
    (T.card : ℝ) ≤ 3 * O.card * (Ka * Kb) := by
  have hOS : ((S ∩ O).card : ℝ) ≤ O.card := Nat.cast_le.2 (Finset.card_le_card inter_subset_right)
  have hnbmem {r u : ℝ} {i j : Fin N} (hj : j ∈ S) (h : stt_Rel E I back Z r u i j) : j ∈ stt_nb E I back Z D r u i :=
    mem_filter.2 ⟨mem_univ _, hSD _ hj, h⟩
  have h1 : ((T.filter fun x => x.1 ∈ O).card : ℝ) ≤ O.card * (Ka * Kb) := by
    refine (stt_card_triples _ (S ∩ O) _ _ Ka Kb hKa (fun x hx => ?_) (fun i hi => ha i (mem_inter.1 hi).1)
      (fun i hi => hb i (mem_inter.1 hi).1)).trans (mul_le_mul_of_nonneg_right hOS (mul_nonneg hKa hKb))
    obtain ⟨hx, hxO⟩ := mem_filter.1 hx
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := hT x hx
    exact ⟨mem_inter.2 ⟨a1, hxO⟩, hnbmem a2 a4, hnbmem a3 a5⟩
  -- the other two legs: the triples are determined by the label in `O`, then `i`, then the third label
  have hgen (R1 U1 R2 U2 K1 K2 : ℝ) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
      (h1b : ∀ i ∈ S, ((stt_nb E I back Z D R1 U1 i).card : ℝ) ≤ K1)
      (h2b : ∀ i ∈ S, ((stt_nb E I back Z D R2 U2 i).card : ℝ) ≤ K2)
      (V : Finset (Fin N × Fin N × Fin N))
      (hV : ∀ y ∈ V, y.1 ∈ S ∧ y.1 ∈ O ∧ y.2.1 ∈ S ∧ y.2.2 ∈ S ∧ stt_Rel E I back Z R1 U1 y.2.1 y.1 ∧
        stt_Rel E I back Z R2 U2 y.2.1 y.2.2) : (V.card : ℝ) ≤ O.card * (K1 * K2) := by
    have h : V ⊆ (S ∩ O).biUnion fun j => (stt_nb E I back Z D R1 U1 j).biUnion fun i =>
        if i ∈ S then (stt_nb E I back Z D R2 U2 i).image fun k => (j, i, k) else ∅ := by
      intro y hy
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hV y hy
      refine mem_biUnion.2 ⟨y.1, mem_inter.2 ⟨a1, a2⟩, mem_biUnion.2 ⟨y.2.1, hnbmem a3 (stt_Rel_symm a5), ?_⟩⟩
      rw [if_pos a3]
      exact mem_image.2 ⟨y.2.2, hnbmem a4 a6, rfl⟩
    have hin (j : Fin N) (hj : j ∈ S ∩ O) : (((stt_nb E I back Z D R1 U1 j).biUnion fun i =>
        if i ∈ S then (stt_nb E I back Z D R2 U2 i).image fun k => (j, i, k) else ∅).card : ℝ) ≤ K1 * K2 := by
      have hc := card_biUnion_le (s := stt_nb E I back Z D R1 U1 j) (t := fun i =>
        if i ∈ S then (stt_nb E I back Z D R2 U2 i).image fun k => (j, i, k) else ∅)
      refine (Nat.cast_le.2 hc).trans ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum (g := fun _ => K2) fun i _ => ?_).trans ?_
      · split_ifs with hiS
        · exact (Nat.cast_le.2 card_image_le).trans (h2b i hiS)
        · simpa using hK2
      · rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h1b j (mem_inter.1 hj).1) hK2
    refine (Nat.cast_le.2 ((Finset.card_le_card h).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum hin).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hOS (mul_nonneg hK1 hK2)
  have h2 : ((T.filter fun x => x.2.1 ∈ O).card : ℝ) ≤ O.card * (Ka * Kb) := by
    have h := hgen Ra Ua Rb Ub Ka Kb hKa hKb ha hb ((T.filter fun x => x.2.1 ∈ O).image fun x => (x.2.1, x.1, x.2.2)) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hx, hxO⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := hT x hx
      exact ⟨a2, hxO, a1, a3, a4, a5⟩)
    rwa [Finset.card_image_of_injective] at h
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.2.1 (Prod.ext hxy.1 hxy.2.2)
  have h3 : ((T.filter fun x => x.2.2 ∈ O).card : ℝ) ≤ O.card * (Ka * Kb) := by
    have h := hgen Rb Ub Ra Ua Kb Ka hKb hKa hb ha ((T.filter fun x => x.2.2 ∈ O).image fun x => (x.2.2, x.1, x.2.1)) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hx, hxO⟩ := mem_filter.1 hx
      obtain ⟨a1, a2, a3, a4, a5, _⟩ := hT x hx
      exact ⟨a3, hxO, a1, a2, a5, a4⟩)
    rw [mul_comm Kb] at h
    rwa [Finset.card_image_of_injective] at h
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.2.1 (Prod.ext hxy.2.2 hxy.1)
  have hsub : T ⊆ (T.filter fun x => x.1 ∈ O) ∪ (T.filter fun x => x.2.1 ∈ O) ∪ (T.filter fun x => x.2.2 ∈ O) := by
    intro x hx
    rcases (hT x hx).2.2.2.2.2 with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h⟩)
  have hc : (T.card : ℝ) ≤ (T.filter fun x => x.1 ∈ O).card + (T.filter fun x => x.2.1 ∈ O).card +
      (T.filter fun x => x.2.2 ∈ O).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  linarith

/-- Summation over cells. -/
lemma stt_cell_sum {α κ : Type*} [DecidableEq κ] (Q : Finset α) (cell : α → κ) (𝒞 : Finset κ) (w : α → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hmaps : ∀ x ∈ Q, cell x ∈ 𝒞) (h : ∀ x₀ ∈ Q, ∑ x ∈ Q.filter (fun x => cell x = cell x₀), w x ≤ M) :
    ∑ x ∈ Q, w x ≤ 𝒞.card * M := by
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum (g := fun _ => M) fun c _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
  by_cases hne : (Q.filter fun x => cell x = c).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨h1, h2⟩ := mem_filter.1 hx₀
    rw [← h2]
    exact h x₀ h1
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, sum_empty]
    exact hM

end ChaosF.Proofs
