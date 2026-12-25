module

public import ChaosF.Section4.Proofs.SttFb

/-! # `signed_to_triple`, P7 (third part): the sums over the dyadic cells -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF

/-- The cell of a pair of marks. -/
noncomputable def stt_cl {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (i j : Fin N) : ℕ × ℕ :=
  (prcIdx (E.ε N) (I.pr E back (Z i) (Z j)), prcIdx (E.ε N / I.h) (I.pu E back (Z i) (Z j)))

/-- The data of the cell sums: after removing the labels of the tests. -/
structure stt_Cells {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S : Finset (Fin N)) (C K : ℝ) (m : ℕ) : Prop where
  hs : PrcCellScales E I
  hC : 1 ≤ C
  hK : 1 ≤ K
  pairs : PrcPairAt E I back Z C m
  triples : PrcTripleAt E I back Z C m
  deg : ∃ D, stt_DegAt E I back Z D K ∧ ∀ i ∈ S, i ∉ D
  slow : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2
  bigP : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.pr E back (Z i) (Z j) ≤ I.h →
    likelihoodScale N < (N : ℝ) ^ 2 * (I.h * I.pr E back (Z i) (Z j) ^ 2 * I.pu E back (Z i) (Z j) ^ 4)
  bigT : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.pr E back (Z i) (Z j) ≤ I.h → I.pr E back (Z i) (Z k) ≤ Step.dFlat N →
    likelihoodScale N < (N : ℝ) ^ 3 * ((I.h * I.pr E back (Z i) (Z j) ^ 2 * I.pu E back (Z i) (Z j) ^ 4) *
      (I.h * I.pr E back (Z i) (Z k) ^ 2 * I.pu E back (Z i) (Z k) ^ 4))
  flat : Step.dFlat N ≤ I.h
  small : (N : ℝ) * I.h * Step.dFlat N ^ 2 ≤ 1

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {S : Finset (Fin N)} {C K : ℝ} {m : ℕ}

/-- The constant of the pair counts. -/
noncomputable def stt_Cn (N : ℕ) (C K : ℝ) (m : ℕ) : ℝ := 20000 * K * (C * logScale N ^ m + 1)

lemma stt_adm (h : stt_Cells E I back Z S C K m) {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S)
    (hp : I.pr E back (Z i) (Z j) ≤ I.h) :
    PrcAdm E I I.h (I.pr E back (Z i) (Z j)) (I.pu E back (Z i) (Z j)) := by
  obtain ⟨f1, f2, f3⟩ := prc_cell_pair_facts h.hs (Z i) (Z j) (h.slow _ hi) (h.slow _ hj) hp
  exact ⟨f1, hp, f2, f3⟩

lemma stt_eps_pos (h : stt_Cells E I back Z S C K m) : 0 < E.ε N :=
  lt_of_lt_of_le (inv_pos.2 (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast h.hs.two_le
    linarith)) h.hs.eps_lower

lemma stt_adm_pos (h : stt_Cells E I back Z S C K m) {d r u : ℝ} (ha : PrcAdm E I d r u) : 0 < r ∧ 0 < u := by
  have hr : 0 < r := lt_of_lt_of_le (stt_eps_pos h) ha.1
  exact ⟨hr, lt_of_lt_of_le (div_pos hr h.hs.h_pos) ha.2.2.1⟩

lemma stt_same_cell (h : stt_Cells E I back Z S C K m) {d d' r u r₀ u₀ : ℝ} (ha : PrcAdm E I d r u) (ha₀ : PrcAdm E I d' r₀ u₀)
    (hc : (prcIdx (E.ε N) r, prcIdx (E.ε N / I.h) u) = (prcIdx (E.ε N) r₀, prcIdx (E.ε N / I.h) u₀)) :
    (r ≤ 2 * r₀ ∧ r₀ ≤ 2 * r) ∧ (u ≤ 2 * u₀ ∧ u₀ ≤ 2 * u) := by
  have he := stt_eps_pos h
  have hh := h.hs.h_pos
  simp only [Prod.mk.injEq] at hc
  refine ⟨prc_cell_bounds he ha.1 ha₀.1 hc.1, prc_cell_bounds (div_pos he hh) ?_ ?_ hc.2⟩
  · exact (div_le_div_of_nonneg_right ha.1 hh.le).trans ha.2.2.1
  · exact (div_le_div_of_nonneg_right ha₀.1 hh.le).trans ha₀.2.2.1

lemma stt_Cn_nonneg (h : stt_Cells E I back Z S C K m) : 0 ≤ stt_Cn N C K m := by
  have hL := prc_logScale_ge_one h.hs.two_le
  have := h.hC
  have := h.hK
  have : 0 ≤ C * logScale N ^ m := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  unfold stt_Cn
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)

lemma stt_grid_sq (h : stt_Cells E I back Z S C K m) :
    ((range (prcGrid N) ×ˢ range (prcGrid N)).card : ℝ) ≤ 16 * logScale N ^ 2 := by
  have hL := prc_logScale_ge_one h.hs.two_le
  have hg := prc_grid_le hL
  have hg0 : (0:ℝ) ≤ prcGrid N := Nat.cast_nonneg _
  rw [card_product, card_range]
  push_cast
  nlinarith

lemma stt_cl_mem (h : stt_Cells E I back Z S C K m) {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S) (hp : I.pr E back (Z i) (Z j) ≤ I.h) :
    stt_cl E I back Z i j ∈ range (prcGrid N) ×ˢ range (prcGrid N) := by
  obtain ⟨f1, f2, f3, f4⟩ := stt_adm h hi hj hp
  obtain ⟨g1, g2⟩ := prc_cell_idx h.hs f1 f2 f3 f4
  exact mem_product.2 ⟨mem_range.2 g1, mem_range.2 g2⟩

/-- The pairs of the cell of `x₀` are at most `C_n N² h r₀² u₀⁴`. -/
lemma stt_count_cell (h : stt_Cells E I back Z S C K m) {i₀ j₀ : Fin N} (hi : i₀ ∈ S) (hj : j₀ ∈ S) (hne : i₀ ≠ j₀)
    (hp : I.pr E back (Z i₀) (Z j₀) ≤ I.h) (P : Finset (Fin N × Fin N))
    (hP : ∀ x ∈ P, x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧ I.pr E back (Z x.1) (Z x.2) ≤ I.h ∧
      stt_cl E I back Z x.1 x.2 = stt_cl E I back Z i₀ j₀) :
    (P.card : ℝ) ≤ stt_Cn N C K m *
      ((N : ℝ) ^ 2 * (I.h * I.pr E back (Z i₀) (Z j₀) ^ 2 * I.pu E back (Z i₀) (Z j₀) ^ 4)) := by
  obtain ⟨D, hdeg, hSD⟩ := h.deg
  have ha₀ := stt_adm h hi hj hp
  refine stt_count_pairs h.hs (by linarith [h.hC]) (by linarith [h.hK]) h.pairs hdeg hSD h.slow ha₀
    (h.bigP _ hi _ hj hne hp) P fun x hx => ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := hP x hx
  have ha := stt_adm h a1 a2 a4
  obtain ⟨c1, c2⟩ := stt_same_cell h ha ha₀ a5
  exact ⟨a1, a2, a3, a4, c1.1, c2.1, ha.2.2.2⟩

lemma stt_charge_N (h : stt_Cells E I back Z S C K m) : (N : ℝ) * charge N = 1 := by
  have h2 := h.hs.two_le
  have : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  exact mul_inv_cancel₀ this

/-- The ordered pairs of `S` with `pr ≤ d`. -/
noncomputable def stt_Q (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S : Finset (Fin N)) (d : ℝ) : Finset (Fin N × Fin N) :=
  (S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ I.pr E back (Z x.1) (Z x.2) ≤ d

lemma stt_mem_Q {d : ℝ} {x : Fin N × Fin N} (hx : x ∈ stt_Q E I back Z S d) :
    x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧ I.pr E back (Z x.1) (Z x.2) ≤ d := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  exact ⟨(mem_product.1 h1).1, (mem_product.1 h1).2, h2.1, h2.2⟩

/-- **The sum of `b²/u`** over the pairs with `pr ≤ h`. -/
theorem stt_sum_w (h : stt_Cells E I back Z S C K m) :
    ∑ x ∈ stt_Q E I back Z S I.h, I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2)
      ≤ 16 * logScale N ^ 2 * (64 * stt_Cn N C K m * logScale N ^ 2 * I.h) := by
  have hL := prc_logScale_ge_one h.hs.two_le
  have hh := h.hs.h_pos
  have hC0 := stt_Cn_nonneg h
  have hM : 0 ≤ 64 * stt_Cn N C K m * logScale N ^ 2 * I.h :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _)) hh.le
  refine (stt_cell_sum _ (fun x => stt_cl E I back Z x.1 x.2) (range (prcGrid N) ×ˢ range (prcGrid N)) _ _ hM
    (fun x hx => ?_) (fun x₀ hx₀ => ?_)).trans (mul_le_mul_of_nonneg_right (stt_grid_sq h) hM)
  · obtain ⟨a1, a2, _, a4⟩ := stt_mem_Q hx
    exact stt_cl_mem h a1 a2 a4
  obtain ⟨b1, b2, b3, b4⟩ := stt_mem_Q hx₀
  have ha₀ := stt_adm h b1 b2 b4
  obtain ⟨hr0, hu0⟩ := stt_adm_pos h ha₀
  set r := I.pr E back (Z x₀.1) (Z x₀.2) with hr
  set u := I.pu E back (Z x₀.1) (Z x₀.2) with hu
  have hf : 0 ≤ (charge N / (r * u)) ^ 2 / u := div_nonneg (sq_nonneg _) hu0.le
  set P := (stt_Q E I back Z S I.h).filter fun x => stt_cl E I back Z x.1 x.2 = stt_cl E I back Z x₀.1 x₀.2 with hPd
  have hcount : (P.card : ℝ) ≤ stt_Cn N C K m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) := by
    refine stt_count_cell h b1 b2 b3 b4 P fun x hx => ?_
    obtain ⟨hx, hc⟩ := mem_filter.1 hx
    obtain ⟨a1, a2, a3, a4⟩ := stt_mem_Q hx
    exact ⟨a1, a2, a3, a4, hc⟩
  have hval : ∀ x ∈ P, I.pb E back (Z x.1) (Z x.2) ^ 2 / I.pu E back (Z x.1) (Z x.2) ≤ 32 * ((charge N / (r * u)) ^ 2 / u) := by
    intro x hx
    obtain ⟨hx, hc⟩ := mem_filter.1 hx
    obtain ⟨a1, a2, a3, a4⟩ := stt_mem_Q hx
    have ha := stt_adm h a1 a2 a4
    obtain ⟨c1, c2⟩ := stt_same_cell h ha ha₀ hc
    obtain ⟨p1, p2⟩ := stt_adm_pos h ha
    exact prc_cell_w2 p1 p2 hr0 hu0 c1.2 c2.2
  refine (sum_le_card_nsmul P _ _ hval).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num) hf)).trans ?_
  have hq := stt_charge_N h
  have e : stt_Cn N C K m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) * (32 * ((charge N / (r * u)) ^ 2 / u)) =
      32 * stt_Cn N C K m * I.h * u * ((N:ℝ) * charge N) ^ 2 := by
    field_simp
  rw [e, hq, one_pow, mul_one]
  have h1 := mul_le_mul_of_nonneg_left ha₀.2.2.2 (show 0 ≤ 32 * stt_Cn N C K m * I.h from
    mul_nonneg (mul_nonneg (by norm_num) hC0) hh.le)
  exact h1.trans_eq (by ring)

/-- **The sum of `b`** over the pairs with `pr ≤ d♭`. -/
theorem stt_sum_b (h : stt_Cells E I back Z S C K m) :
    ∑ x ∈ stt_Q E I back Z S (Step.dFlat N), I.pb E back (Z x.1) (Z x.2)
      ≤ 16 * logScale N ^ 2 * (32 * stt_Cn N C K m * logScale N ^ 6 * ((N:ℝ) * I.h * Step.dFlat N)) := by
  have hL := prc_logScale_ge_one h.hs.two_le
  have hh := h.hs.h_pos
  have hC0 := stt_Cn_nonneg h
  have hd0 : 0 ≤ Step.dFlat N := by unfold Step.dFlat scd powScale; positivity
  have hNhd : 0 ≤ (N:ℝ) * I.h * Step.dFlat N := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le) hd0
  have hM : 0 ≤ 32 * stt_Cn N C K m * logScale N ^ 6 * ((N:ℝ) * I.h * Step.dFlat N) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0) (pow_nonneg (by linarith) _)) hNhd
  refine (stt_cell_sum _ (fun x => stt_cl E I back Z x.1 x.2) (range (prcGrid N) ×ˢ range (prcGrid N)) _ _ hM
    (fun x hx => ?_) (fun x₀ hx₀ => ?_)).trans (mul_le_mul_of_nonneg_right (stt_grid_sq h) hM)
  · obtain ⟨a1, a2, _, a4⟩ := stt_mem_Q hx
    exact stt_cl_mem h a1 a2 (a4.trans h.flat)
  obtain ⟨b1, b2, b3, b4⟩ := stt_mem_Q hx₀
  have ha₀ := stt_adm h b1 b2 (b4.trans h.flat)
  obtain ⟨hr0, hu0⟩ := stt_adm_pos h ha₀
  set r := I.pr E back (Z x₀.1) (Z x₀.2) with hr
  set u := I.pu E back (Z x₀.1) (Z x₀.2) with hu
  have hq0 : 0 ≤ charge N := inv_nonneg.2 (Nat.cast_nonneg _)
  have hf : 0 ≤ charge N / (r * u) := div_nonneg hq0 (mul_nonneg hr0.le hu0.le)
  set P := (stt_Q E I back Z S (Step.dFlat N)).filter fun x => stt_cl E I back Z x.1 x.2 = stt_cl E I back Z x₀.1 x₀.2 with hPd
  have hcount : (P.card : ℝ) ≤ stt_Cn N C K m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) := by
    refine stt_count_cell h b1 b2 b3 (b4.trans h.flat) P fun x hx => ?_
    obtain ⟨hx, hc⟩ := mem_filter.1 hx
    obtain ⟨a1, a2, a3, a4⟩ := stt_mem_Q hx
    exact ⟨a1, a2, a3, a4.trans h.flat, hc⟩
  have hval : ∀ x ∈ P, I.pb E back (Z x.1) (Z x.2) ≤ 4 * (charge N / (r * u)) := by
    intro x hx
    obtain ⟨hx, hc⟩ := mem_filter.1 hx
    obtain ⟨a1, a2, a3, a4⟩ := stt_mem_Q hx
    have ha := stt_adm h a1 a2 (a4.trans h.flat)
    obtain ⟨c1, c2⟩ := stt_same_cell h ha ha₀ hc
    obtain ⟨p1, p2⟩ := stt_adm_pos h ha
    unfold Step.pb
    have h4 : r * u ≤ 4 * (I.pr E back (Z x.1) (Z x.2) * I.pu E back (Z x.1) (Z x.2)) :=
      (mul_le_mul c1.2 c2.2 hu0.le (by positivity)).trans_eq (by ring)
    rw [mul_div_assoc', div_le_div_iff₀ (mul_pos p1 p2) (mul_pos hr0 hu0)]
    exact (mul_le_mul_of_nonneg_left h4 hq0).trans_eq (by ring)
  refine (sum_le_card_nsmul P _ _ hval).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num) hf)).trans ?_
  have hq := stt_charge_N h
  have e : stt_Cn N C K m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) * (4 * (charge N / (r * u))) =
      4 * stt_Cn N C K m * ((N:ℝ) * I.h * (r * u ^ 3)) * ((N:ℝ) * charge N) := by
    field_simp
  rw [e, hq, mul_one]
  have hu3 : u ^ 3 ≤ (2 * logScale N ^ 2) ^ 3 := pow_le_pow_left₀ hu0.le ha₀.2.2.2 3
  have h1 := mul_le_mul b4 hu3 (pow_nonneg hu0.le 3) hd0
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * stt_Cn N C K m * ((N:ℝ) * I.h) from
    mul_nonneg (mul_nonneg (by norm_num) hC0) (mul_nonneg (Nat.cast_nonneg _) hh.le))
  exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))

end ChaosF.Proofs
