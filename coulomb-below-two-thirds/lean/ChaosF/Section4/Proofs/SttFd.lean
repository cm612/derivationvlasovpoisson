module

public import ChaosF.Section4.Proofs.SttFc

/-! # `signed_to_triple`, P7 (fourth part): the sum over the triples -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF

variable {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {S : Finset (Fin N)} {C K : ℝ} {m : ℕ}

/-- The triples: `pr_{ij} ≤ h`, `pr_{ik} ≤ d♭`. -/
noncomputable def stt_T (E : Env) (I : Step N) (back : Bool) (Z : Config N) (S : Finset (Fin N)) : Finset (Fin N × Fin N × Fin N) :=
  (S ×ˢ S ×ˢ S).filter fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
    I.pr E back (Z x.1) (Z x.2.1) ≤ I.h ∧ I.pr E back (Z x.1) (Z x.2.2) ≤ Step.dFlat N

lemma stt_mem_T {x : Fin N × Fin N × Fin N} (hx : x ∈ stt_T E I back Z S) :
    x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∈ S ∧ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2 ∧
      I.pr E back (Z x.1) (Z x.2.1) ≤ I.h ∧ I.pr E back (Z x.1) (Z x.2.2) ≤ Step.dFlat N := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  obtain ⟨a, b⟩ := mem_product.1 h1
  exact ⟨a, (mem_product.1 b).1, (mem_product.1 b).2, h2⟩

/-- The constant of the triple counts. -/
noncomputable def stt_Ct (N : ℕ) (C K : ℝ) (m : ℕ) : ℝ :=
  65 * K * stt_Cn N C K m + 10 ^ 10 * (C * logScale N ^ m) * K ^ 2 * logScale N ^ 8

lemma stt_count_cell3 (h : stt_Cells E I back Z S C K m) (x₀ : Fin N × Fin N × Fin N) (hx₀ : x₀ ∈ stt_T E I back Z S)
    (T : Finset (Fin N × Fin N × Fin N))
    (hT : ∀ x ∈ T, x ∈ stt_T E I back Z S ∧ stt_cl E I back Z x.1 x.2.1 = stt_cl E I back Z x₀.1 x₀.2.1 ∧
      stt_cl E I back Z x.1 x.2.2 = stt_cl E I back Z x₀.1 x₀.2.2) :
    (T.card : ℝ) ≤ stt_Ct N C K m *
      (((N : ℝ) ^ 2 * (I.h * I.pr E back (Z x₀.1) (Z x₀.2.2) ^ 2 * I.pu E back (Z x₀.1) (Z x₀.2.2) ^ 4)) *
        ((N : ℝ) * (I.h * I.pr E back (Z x₀.1) (Z x₀.2.1) ^ 2 * I.pu E back (Z x₀.1) (Z x₀.2.1) ^ 4))) := by
  obtain ⟨b1, b2, b3, n1, n2, n3, p1, p2⟩ := stt_mem_T hx₀
  obtain ⟨D, hdeg, hSD⟩ := h.deg
  have ha₀ := stt_adm h b1 b2 p1
  have hb₀ := stt_adm h b1 b3 (p2.trans h.flat)
  have hbigT := h.bigT _ b1 _ b2 _ b3 n1 n2 n3 p1 p2
  obtain ⟨hr0, hu0⟩ := stt_adm_pos h ha₀
  obtain ⟨hr0', hu0'⟩ := stt_adm_pos h hb₀
  set r := I.pr E back (Z x₀.1) (Z x₀.2.1) with hr
  set u := I.pu E back (Z x₀.1) (Z x₀.2.1) with hu
  set r' := I.pr E back (Z x₀.1) (Z x₀.2.2) with hr'
  set u' := I.pu E back (Z x₀.1) (Z x₀.2.2) with hu'
  have hL := prc_logScale_ge_one h.hs.two_le
  have hL2 : 1 ≤ logScale N ^ 2 := by nlinarith
  have hh := h.hs.h_pos
  have hC1 := h.hC
  have hK1 := h.hK
  have hCn := stt_Cn_nonneg h
  have hCL : 0 ≤ C * logScale N ^ m := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  set X := (N : ℝ) ^ 2 * (I.h * r' ^ 2 * u' ^ 4) with hX
  set Y := (N : ℝ) * (I.h * r ^ 2 * u ^ 4) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hXY : likelihoodScale N < X * Y := hbigT.trans_eq (by rw [hX, hY]; ring)
  have hXY0 : 0 ≤ X * Y := mul_nonneg hX0 hY0
  -- the admissible corners of the two cells
  have hcorner {r u : ℝ} (ha : PrcAdm E I I.h r u) :
      ∃ R U : ℝ, PrcAdm E I I.h R U ∧ R ≤ 1 / 2 ∧ 0 ≤ R ∧ 0 ≤ U ∧ I.h * R ^ 2 * U ^ 4 ≤ 64 * (I.h * r ^ 2 * u ^ 4) ∧
        R = min (2 * r) I.h ∧ U = min (2 * u) (2 * logScale N ^ 2) := by
    obtain ⟨h1, h2, h3, h4⟩ := ha
    have hr0 : 0 < r := lt_of_lt_of_le (stt_eps_pos h) h1
    have hu0 : 0 ≤ u := (div_nonneg hr0.le hh.le).trans h3
    have hR1 : E.ε N ≤ min (2 * r) I.h := le_min (by linarith) (h1.trans h2)
    have hR0 : 0 ≤ min (2 * r) I.h := (stt_eps_pos h).le.trans hR1
    have hRU : min (2 * r) I.h / I.h ≤ min (2 * u) (2 * logScale N ^ 2) := by
      refine le_min ?_ ?_
      · refine (div_le_div_of_nonneg_right (min_le_left _ _) hh.le).trans ?_
        rw [mul_div_assoc]; linarith
      · have := (div_le_one hh).2 (min_le_right (2 * r) I.h)
        linarith
    have hU0 : 0 ≤ min (2 * u) (2 * logScale N ^ 2) := (div_nonneg hR0 hh.le).trans hRU
    refine ⟨_, _, ⟨hR1, min_le_right _ _, hRU, min_le_right _ _⟩, ?_, hR0, hU0,
      prc_pow_le hR0 (min_le_left _ _) hU0 (min_le_left _ _) hh.le, rfl, rfl⟩
    have h' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * logScale N ^ 2 by linarith) hh.le
    exact (min_le_right _ _).trans (by linarith [h.hs.h_small])
  obtain ⟨R, U, hadm, hRh, hR0, hU0, hpow, hRd, hUd⟩ := hcorner ha₀
  obtain ⟨R', U', hadm', hRh', hR0', hU0', hpow', hRd', hUd'⟩ := hcorner hb₀
  -- membership of the triples in the neighbourhoods of the corners
  have hmem : ∀ x ∈ T, x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2 ∈ S ∧ stt_Rel E I back Z R U x.1 x.2.1 ∧
      stt_Rel E I back Z R' U' x.1 x.2.2 := by
    intro x hx
    obtain ⟨hxT, c1, c2⟩ := hT x hx
    obtain ⟨a1, a2, a3, m1, m2, m3, q1, q2⟩ := stt_mem_T hxT
    have ha := stt_adm h a1 a2 q1
    have hb := stt_adm h a1 a3 (q2.trans h.flat)
    obtain ⟨d1, d2⟩ := stt_same_cell h ha ha₀ c1
    obtain ⟨e1, e2⟩ := stt_same_cell h hb hb₀ c2
    refine ⟨a1, a2, a3, ⟨m1, h.slow _ a1, h.slow _ a2, ?_, ?_⟩, ⟨m2, h.slow _ a1, h.slow _ a3, ?_, ?_⟩⟩
    · rw [hRd]; exact le_min d1.1 q1
    · rw [hUd]; exact le_min d2.1 ha.2.2.2
    · rw [hRd']; exact le_min e1.1 (q2.trans h.flat)
    · rw [hUd']; exact le_min e2.1 hb.2.2.2
  have hYR : (N : ℝ) * (I.h * R ^ 2 * U ^ 4) ≤ 64 * Y :=
    (mul_le_mul_of_nonneg_left hpow hN0).trans_eq (by rw [hY]; ring)
  have hrhs : stt_Ct N C K m * (X * Y) = 65 * K * stt_Cn N C K m * (X * Y) +
      10 ^ 10 * (C * logScale N ^ m) * K ^ 2 * logScale N ^ 8 * (X * Y) := by unfold stt_Ct; ring
  have hfirst : 0 ≤ 65 * K * stt_Cn N C K m * (X * Y) :=
    mul_nonneg (mul_nonneg (by linarith) hCn) hXY0
  have hsecond : 0 ≤ 10 ^ 10 * (C * logScale N ^ m) * K ^ 2 * logScale N ^ 8 * (X * Y) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCL) (sq_nonneg _)) (pow_nonneg (by linarith) _)) hXY0
  rw [hrhs]
  rcases le_or_gt 1 Y with hY1 | hY1
  · set P := T.image fun x => (x.1, x.2.2) with hPd
    have hPc : (P.card : ℝ) ≤ stt_Cn N C K m * X := by
      refine stt_count_cell h b1 b3 n2 (p2.trans h.flat) P fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨hxT, c1, c2⟩ := hT x hx
      obtain ⟨a1, a2, a3, m1, m2, m3, q1, q2⟩ := stt_mem_T hxT
      exact ⟨a1, a3, m2, q2.trans h.flat, c2⟩
    have hsub : T ⊆ P.biUnion fun y => (stt_nb E I back Z D R U y.1).image fun j => (y.1, j, y.2) := by
      intro x hx
      obtain ⟨a1, a2, a3, ra, _⟩ := hmem x hx
      exact mem_biUnion.2 ⟨(x.1, x.2.2), mem_image.2 ⟨x, hx, rfl⟩,
        mem_image.2 ⟨x.2.1, mem_filter.2 ⟨mem_univ _, hSD _ a2, ra⟩, rfl⟩⟩
    have hdegP : ∀ y ∈ P, (((stt_nb E I back Z D R U y.1).image fun j => (y.1, j, y.2)).card : ℝ) ≤ K * (65 * Y) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have a1 := (hmem x hx).1
      refine (Nat.cast_le.2 card_image_le).trans ((hdeg R U hadm _ (hSD _ a1) (h.slow _ a1)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
    have h1 : (T.card : ℝ) ≤ P.card * (K * (65 * Y)) := by
      refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans card_biUnion_le)).trans ?_
      rw [Nat.cast_sum, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hdegP
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hPc (mul_nonneg (by linarith : (0:ℝ) ≤ K) (by positivity)))
    have e : stt_Cn N C K m * X * (K * (65 * Y)) = 65 * K * stt_Cn N C K m * (X * Y) := by ring
    linarith
  · obtain ⟨O, hOc, hOm⟩ := h.triples R U R' U' hadm.1 hRh hadm.2.2.1 hadm.2.2.2 hadm'.1 hRh' hadm'.2.2.1 hadm'.2.2.2
    have hOb : (O.card : ℝ) ≤ C * logScale N ^ m * (4097 * (X * Y)) := by
      refine hOc.trans (mul_le_mul_of_nonneg_left ?_ hCL)
      have h1 := mul_le_mul hpow hpow' (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (N:ℝ)^3 by positivity)
      have e : (N:ℝ)^3 * (64 * (I.h * r ^ 2 * u ^ 4) * (64 * (I.h * r' ^ 2 * u' ^ 4))) = 4096 * (X * Y) := by
        rw [hX, hY]; ring
      linarith
    have hKa : ∀ i ∈ S, ((stt_nb E I back Z D R U i).card : ℝ) ≤ K * 65 := fun i hi =>
      (hdeg R U hadm i (hSD i hi) (h.slow i hi)).trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hEb : (N : ℝ) * (I.h * R' ^ 2 * U' ^ 4) ≤ 1024 * logScale N ^ 8 := by
      have hr2 : R' ≤ 2 * Step.dFlat N := by
        rw [hRd']; exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left p2 (by norm_num))
      have hu2 : U' ≤ 2 * logScale N ^ 2 := by rw [hUd']; exact min_le_right _ _
      have h1 := pow_le_pow_left₀ hR0' hr2 2
      have h2 := pow_le_pow_left₀ hU0' hu2 4
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hN0 hh.le)
      have h5 := mul_le_mul_of_nonneg_right h.small (show (0:ℝ) ≤ 64 * logScale N ^ 8 by positivity)
      have e : (N:ℝ) * I.h * ((2 * Step.dFlat N) ^ 2 * (2 * logScale N ^ 2) ^ 4) =
          (N:ℝ) * I.h * Step.dFlat N ^ 2 * (64 * logScale N ^ 8) := by ring
      have h6 : 0 ≤ logScale N ^ 8 := pow_nonneg (by linarith) _
      calc (N : ℝ) * (I.h * R' ^ 2 * U' ^ 4) = (N:ℝ) * I.h * (R' ^ 2 * U' ^ 4) := by ring
        _ ≤ _ := h4
        _ ≤ 1024 * logScale N ^ 8 := by rw [e]; linarith
    have hKb : ∀ i ∈ S, ((stt_nb E I back Z D R' U' i).card : ℝ) ≤ K * (1025 * logScale N ^ 8) := fun i hi => by
      refine (hdeg R' U' hadm' i (hSD i hi) (h.slow i hi)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have : 1 ≤ logScale N ^ 8 := one_le_pow₀ hL
      linarith
    have h1 := stt_count_triples (O := O) (D := D) (mul_nonneg (show (0:ℝ) ≤ K by linarith) (by norm_num : (0:ℝ) ≤ 65))
      (mul_nonneg (show (0:ℝ) ≤ K by linarith) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1025) (pow_nonneg (by linarith : (0:ℝ) ≤ logScale N) 8)))
      hSD hKa hKb T (fun x hx => by
        obtain ⟨a1, a2, a3, ra, rb⟩ := hmem x hx
        exact ⟨a1, a2, a3, ra, rb, hOm x.1 x.2.1 x.2.2 ra.1 rb.1 (stt_mem_T (hT x hx).1).2.2.2.2.2.1
          ra.2.1 ra.2.2.1 rb.2.2.1 ra.2.2.2.1 ra.2.2.2.2 rb.2.2.2.1 rb.2.2.2.2⟩)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOb (by norm_num : (0:ℝ) ≤ 3))
      (show 0 ≤ K * 65 * (K * (1025 * logScale N ^ 8)) from
        mul_nonneg (mul_nonneg (by linarith) (by norm_num))
          (mul_nonneg (by linarith) (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _))))
    have e : 3 * (C * logScale N ^ m * (4097 * (X * Y))) * (K * 65 * (K * (1025 * logScale N ^ 8))) =
        818887875 * ((C * logScale N ^ m) * K ^ 2 * logScale N ^ 8 * (X * Y)) := by ring
    have h3 : 0 ≤ (C * logScale N ^ m) * K ^ 2 * logScale N ^ 8 * (X * Y) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCL (sq_nonneg _)) (pow_nonneg (by linarith) _)) hXY0
    linarith

/-- **The sum of `b_{ij} b_{ik} / r_{ij}`** over the triples. -/
theorem stt_sum_bb (h : stt_Cells E I back Z S C K m) :
    ∑ x ∈ stt_T E I back Z S, I.pb E back (Z x.1) (Z x.2.1) * I.pb E back (Z x.1) (Z x.2.2) / I.pr E back (Z x.1) (Z x.2.1)
      ≤ 256 * logScale N ^ 4 * (2048 * stt_Ct N C K m * logScale N ^ 12 * ((N:ℝ) * I.h ^ 2 * Step.dFlat N)) := by
  have hL := prc_logScale_ge_one h.hs.two_le
  have hh := h.hs.h_pos
  have hd0 : 0 ≤ Step.dFlat N := by unfold Step.dFlat scd powScale; positivity
  have hCn := stt_Cn_nonneg h
  have hC1 := h.hC
  have hK1 := h.hK
  have hCt : 0 ≤ stt_Ct N C K m := by
    unfold stt_Ct
    refine add_nonneg (mul_nonneg (by linarith) hCn) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)))
      (sq_nonneg _)) (pow_nonneg (by linarith) _)
  have hNhd : 0 ≤ (N:ℝ) * I.h ^ 2 * Step.dFlat N := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hd0
  have hM : 0 ≤ 2048 * stt_Ct N C K m * logScale N ^ 12 * ((N:ℝ) * I.h ^ 2 * Step.dFlat N) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCt) (pow_nonneg (by linarith) _)) hNhd
  set 𝒢 := range (prcGrid N) ×ˢ range (prcGrid N) with h𝒢
  have hgrid : (((𝒢 ×ˢ 𝒢).card : ℕ) : ℝ) ≤ 256 * logScale N ^ 4 := by
    rw [card_product]
    push_cast
    have h1 := stt_grid_sq h
    rw [← h𝒢] at h1
    have := mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
    exact this.trans_eq (by ring)
  refine (stt_cell_sum _ (fun x => (stt_cl E I back Z x.1 x.2.1, stt_cl E I back Z x.1 x.2.2)) (𝒢 ×ˢ 𝒢) _ _ hM
    (fun x hx => ?_) (fun x₀ hx₀ => ?_)).trans (mul_le_mul_of_nonneg_right hgrid hM)
  · obtain ⟨a1, a2, a3, _, _, _, q1, q2⟩ := stt_mem_T hx
    exact mem_product.2 ⟨stt_cl_mem h a1 a2 q1, stt_cl_mem h a1 a3 (q2.trans h.flat)⟩
  obtain ⟨b1, b2, b3, n1, n2, n3, p1, p2⟩ := stt_mem_T hx₀
  have ha₀ := stt_adm h b1 b2 p1
  have hb₀ := stt_adm h b1 b3 (p2.trans h.flat)
  obtain ⟨hr0, hu0⟩ := stt_adm_pos h ha₀
  obtain ⟨hr0', hu0'⟩ := stt_adm_pos h hb₀
  set P := (stt_T E I back Z S).filter fun x => (stt_cl E I back Z x.1 x.2.1, stt_cl E I back Z x.1 x.2.2) =
    (stt_cl E I back Z x₀.1 x₀.2.1, stt_cl E I back Z x₀.1 x₀.2.2) with hPd
  have hcount := stt_count_cell3 h x₀ hx₀ P fun x hx => by
    obtain ⟨hx, hc⟩ := mem_filter.1 hx
    exact ⟨hx, (Prod.mk.injEq _ _ _ _).mp hc⟩
  set r := I.pr E back (Z x₀.1) (Z x₀.2.1) with hr
  set u := I.pu E back (Z x₀.1) (Z x₀.2.1) with hu
  set r' := I.pr E back (Z x₀.1) (Z x₀.2.2) with hr'
  set u' := I.pu E back (Z x₀.1) (Z x₀.2.2) with hu'
  have hq0 : 0 ≤ charge N := inv_nonneg.2 (Nat.cast_nonneg _)
  have hf : 0 ≤ charge N / (r * u) * (charge N / (r' * u')) / r :=
    div_nonneg (mul_nonneg (div_nonneg hq0 (mul_nonneg hr0.le hu0.le)) (div_nonneg hq0 (mul_nonneg hr0'.le hu0'.le))) hr0.le
  have hval : ∀ x ∈ P, I.pb E back (Z x.1) (Z x.2.1) * I.pb E back (Z x.1) (Z x.2.2) / I.pr E back (Z x.1) (Z x.2.1)
      ≤ 32 * (charge N / (r * u) * (charge N / (r' * u')) / r) := by
    intro x hx
    obtain ⟨hx, hc⟩ := mem_filter.1 hx
    obtain ⟨c1, c2⟩ := (Prod.mk.injEq _ _ _ _).mp hc
    obtain ⟨a1, a2, a3, _, _, _, q1, q2⟩ := stt_mem_T hx
    have ha := stt_adm h a1 a2 q1
    have hb := stt_adm h a1 a3 (q2.trans h.flat)
    obtain ⟨d1, d2⟩ := stt_same_cell h ha ha₀ c1
    obtain ⟨e1, e2⟩ := stt_same_cell h hb hb₀ c2
    obtain ⟨s1, s2⟩ := stt_adm_pos h ha
    obtain ⟨t1, t2⟩ := stt_adm_pos h hb
    have hbd {r u s v : ℝ} (hr : 0 < r) (hu : 0 < u) (hs : 0 < s) (hv : 0 < v) (h1 : r ≤ 2 * s) (h2 : u ≤ 2 * v) :
        charge N / (s * v) ≤ 4 * (charge N / (r * u)) := by
      have h4 : r * u ≤ 4 * (s * v) := (mul_le_mul h1 h2 hu.le (by positivity)).trans_eq (by ring)
      rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hs hv) (mul_pos hr hu)]
      exact (mul_le_mul_of_nonneg_left h4 hq0).trans_eq (by ring)
    unfold Step.pb
    set s := I.pr E back (Z x.1) (Z x.2.1)
    set v := I.pu E back (Z x.1) (Z x.2.1)
    set s' := I.pr E back (Z x.1) (Z x.2.2)
    set v' := I.pu E back (Z x.1) (Z x.2.2)
    have g1 := hbd hr0 hu0 s1 s2 d1.2 d2.2
    have g2 := hbd hr0' hu0' t1 t2 e1.2 e2.2
    have g3 : (s)⁻¹ ≤ 2 * r⁻¹ := by
      rw [show 2 * r⁻¹ = (r / 2)⁻¹ by rw [inv_div, div_eq_mul_inv]]
      exact inv_anti₀ (by positivity) (by linarith [d1.2])
    have g4 := mul_le_mul g1 g2 (div_nonneg hq0 (mul_nonneg t1.le t2.le))
      (mul_nonneg (by norm_num) (div_nonneg hq0 (mul_nonneg hr0.le hu0.le)))
    have g5 := mul_le_mul g4 g3 (inv_nonneg.2 s1.le)
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hq0 (mul_nonneg hr0.le hu0.le)))
        (mul_nonneg (by norm_num) (div_nonneg hq0 (mul_nonneg hr0'.le hu0'.le))))
    rw [div_eq_mul_inv]
    exact g5.trans_eq (by ring)
  refine (sum_le_card_nsmul P _ _ hval).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (mul_nonneg (by norm_num) hf)).trans ?_
  have hq := stt_charge_N h
  have e : stt_Ct N C K m * ((N : ℝ) ^ 2 * (I.h * r' ^ 2 * u' ^ 4) * ((N : ℝ) * (I.h * r ^ 2 * u ^ 4))) *
      (32 * (charge N / (r * u) * (charge N / (r' * u')) / r)) =
      32 * stt_Ct N C K m * ((N:ℝ) * I.h ^ 2 * (r' * (u' ^ 3 * u ^ 3))) * ((N:ℝ) * charge N) ^ 2 := by
    field_simp
  rw [e, hq, one_pow, mul_one]
  have hu3 : u ^ 3 ≤ (2 * logScale N ^ 2) ^ 3 := pow_le_pow_left₀ hu0.le ha₀.2.2.2 3
  have hu3' : u' ^ 3 ≤ (2 * logScale N ^ 2) ^ 3 := pow_le_pow_left₀ hu0'.le hb₀.2.2.2 3
  have h1 := mul_le_mul p2 (mul_le_mul hu3' hu3 (pow_nonneg hu0.le 3) (pow_nonneg (by positivity) 3))
    (mul_nonneg (pow_nonneg hu0'.le 3) (pow_nonneg hu0.le 3)) hd0
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 32 * stt_Ct N C K m * ((N:ℝ) * I.h ^ 2) from
    mul_nonneg (mul_nonneg (by norm_num) hCt) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  exact le_trans (le_of_eq (by ring)) (h2.trans_eq (by ring))

end ChaosF.Proofs
