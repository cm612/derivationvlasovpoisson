module

public import ChaosF.Section3.Proofs.LnTot

/-! # The pointwise estimates behind `la_line_action` (plan LnF, items f0 to f3)

Per time, with `χ_i = la_cw` on the labels of `near(10V)` (`≥ κ = exp(-20)`), `F_ij = la_F`, `w_ij` the velocity difference,
`d_ij = ε + |x_ij|`, `s² = q/ε`: each pair satisfies `F d ≤ 16 s²`, which gives the three pointwise bounds for the
integrands of `LineAction` in terms of `K`, `Pd`, `Pr` (`la_KS`, `la_PdS`, `la_PrS`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- f0: the weight `la_cw` is at least `exp(-20)` on the labels whose transported mark is within `10V` of the centre. -/
lemma lf_cw_ge {H V a t : ℝ} (hV : 0 < V) (c z : Phase) (hz : ‖mark H a t z - c‖ ≤ 10 * V) :
    Real.exp (-20) ≤ la_cw H V a c t z := by
  have h1 : ‖(mark H a t z).1 - c.1‖ ≤ 10 * V := by
    have := norm_fst_le (mark H a t z - c)
    simp only [Prod.fst_sub] at this
    linarith
  have h2 : ‖z.2 - c.2‖ ≤ 10 * V := by
    have := norm_snd_le (mark H a t z - c)
    have e : (mark H a t z - c).2 = z.2 - c.2 := rfl
    rw [e] at this
    linarith
  have hP : ‖la_P H V a c t z‖ ≤ 10 := by
    unfold la_P
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hV)]
    rw [inv_mul_le_iff₀ hV]
    linarith
  have hQ : ‖la_Q V c z‖ ≤ 10 := by
    unfold la_Q
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hV)]
    rw [inv_mul_le_iff₀ hV]
    linarith
  have hS : la_Sig H V a c t z ≤ 20 := by
    unfold la_Sig
    have hP0 := norm_nonneg (la_P H V a c t z)
    have hQ0 := norm_nonneg (la_Q V c z)
    rw [show (20 : ℝ) = √(400) by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  unfold la_cw la_chi
  apply Real.exp_le_exp.mpr
  linarith

/-- The pair bound `F (ε + r) ≤ 16 q/ε` for the kernel `la_F`. -/
lemma lf_F_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (v : Pos) :
    la_F ζ q ε v * (ε + ‖v‖) ≤ 16 * (q / ε) := by
  set X := q / ε with hXd
  have hq' : q = X * ε := by rw [hXd]; field_simp
  have hX0 : 0 ≤ X := div_nonneg hq hε.le
  rcases le_total ε ‖v‖ with h | h
  · have hr : 0 < ‖v‖ := lt_of_lt_of_le hε h
    rw [la_F_big hζ hε h]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hsub : 0 ≤ 16 * ‖v‖ ^ 2 - ε ^ 2 - ε * ‖v‖ := by nlinarith
    rw [hq']
    nlinarith [mul_nonneg hX0 hsub]
  · have hF := la_F_le_eps hζ hq hε v
    have hd : 0 ≤ ε + ‖v‖ := by positivity
    calc la_F ζ q ε v * (ε + ‖v‖) ≤ 8 * q / ε ^ 2 * (ε + ‖v‖) := mul_le_mul_of_nonneg_right hF hd
      _ ≤ 8 * q / ε ^ 2 * (2 * ε) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * (q / ε) := by field_simp; ring

/-- The elementary inequality `F w ≤ s (4F + w²/d)` when `F d ≤ 16 s²`. -/
lemma lf_pair_le {F d w s : ℝ} (hF : 0 ≤ F) (hd : 0 < d) (hs : 0 ≤ s) (hFd : F * d ≤ 16 * s ^ 2) :
    F * w ≤ s * (4 * F + w ^ 2 / d) := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0
    have hF0 : F * d = 0 := le_antisymm (by simpa using hFd) (mul_nonneg hF hd.le)
    have : F = 0 := (mul_eq_zero.1 hF0).resolve_right hd.ne'
    subst this
    simp
  · have key : F * w * d ≤ s * (4 * (F * d) + w ^ 2) := by
      nlinarith [sq_nonneg (2 * s * w - F * d), mul_nonneg (mul_nonneg hF hd.le) (sub_nonneg.2 hFd)]
    have e : s * (4 * F + w ^ 2 / d) = s * (4 * (F * d) + w ^ 2) / d := by
      field_simp
    rw [e, le_div_iff₀ hd]
    linarith

/-- The pair bound on the far pairs `|w| ≥ V/2`: `F w ≤ (32 s²/V) w²/d`. -/
lemma lf_pair_big {F d w s V : ℝ} (hF : 0 ≤ F) (hd : 0 < d) (hw : 0 ≤ w) (hV : 0 < V) (hVw : V / 2 ≤ w)
    (hFd : F * d ≤ 16 * s ^ 2) : F * w ≤ 32 * s ^ 2 / V * (w ^ 2 / d) := by
  have e : 32 * s ^ 2 / V * (w ^ 2 / d) = (32 * s ^ 2 * w ^ 2) / (V * d) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : F * w * V ≤ F * w * (2 * w) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hF hw)
  have h2 : F * w * V * d ≤ F * w * (2 * w) * d := mul_le_mul_of_nonneg_right h1 hd.le
  have h4 : 2 * w ^ 2 * (F * d) ≤ 2 * w ^ 2 * (16 * s ^ 2) := mul_le_mul_of_nonneg_left hFd (by positivity)
  nlinarith [h2, h4]

/-- Sums over a subset with nonnegative summands (two indices). -/
lemma lf_sub2 {ι : Type*} {I A : Finset ι} (hIA : I ⊆ A) {g : ι → ι → ℝ} (hg : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ g i j) :
    ∑ i ∈ I, ∑ j ∈ I, g i j ≤ ∑ i ∈ A, ∑ j ∈ A, g i j := by
  calc ∑ i ∈ I, ∑ j ∈ I, g i j ≤ ∑ i ∈ I, ∑ j ∈ A, g i j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg hIA fun j hj hjI => hg i (hIA hi) j hj
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, g i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hIA fun i hi hiI => Finset.sum_nonneg fun j hj => hg i hi j hj

/-- Sums over a subset with nonnegative summands (three indices). -/
lemma lf_sub3 {ι : Type*} {I A : Finset ι} (hIA : I ⊆ A) {g : ι → ι → ι → ℝ}
    (hg : ∀ i ∈ A, ∀ j ∈ A, ∀ l ∈ A, 0 ≤ g i j l) :
    ∑ i ∈ I, ∑ j ∈ I, ∑ l ∈ I, g i j l ≤ ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, g i j l := by
  calc ∑ i ∈ I, ∑ j ∈ I, ∑ l ∈ I, g i j l ≤ ∑ i ∈ I, ∑ j ∈ I, ∑ l ∈ A, g i j l :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum_of_subset_of_nonneg hIA fun l hl hlI => hg i (hIA hi) j (hIA hj) l hl
    _ ≤ ∑ i ∈ I, ∑ j ∈ A, ∑ l ∈ A, g i j l :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg hIA fun j hj hjI =>
          Finset.sum_nonneg fun l hl => hg i (hIA hi) j hj l hl
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, ∑ l ∈ A, g i j l :=
        Finset.sum_le_sum_of_subset_of_nonneg hIA fun i hi hiI =>
          Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun l hl => hg i hi j hj l hl

/-- Removing one label from a sum. -/
lemma lf_erase_sum {I : Finset (Fin N)} (i : Fin N) (g : Fin N → ℝ) :
    ∑ j ∈ I.erase i, g j = ∑ j ∈ I, if i ≠ j then g j else 0 := by
  rw [← Finset.filter_ne' I i, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma lf_mu (ε r : ℝ) (hε : 0 < ε) : mu (r / ε) = la_mu ε r := by
  unfold mu la_mu
  rw [show 1 + r / ε = (ε + r) / ε by field_simp, inv_div]

/-- Claim 1 pointwise: the close pairs of `I` with the weight `s`. -/
lemma lf_claim1 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε H V a t κ : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (c : Phase)
    {A I : Finset (Fin N)} (hIA : I ⊆ A) (z : Fin N → Phase) (hκ : 0 < κ)
    (hχ : ∀ i ∈ I, κ ≤ la_cw H V a c t (z i)) :
    ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i < j), la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
      ≤ κ⁻¹ ^ 2 * (Real.sqrt (q / ε) * (4 * la_PdS ζ q ε H V a c t z A + la_KS H V a c t ε z A)) := by
  set s := Real.sqrt (q / ε) with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = q / ε := Real.sq_sqrt (div_nonneg hq hε.le)
  set G : Fin N → Fin N → ℝ := fun i j => if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j) *
    (s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) else 0
    with hG_def
  have hG0 : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ G i j := by
    intro i _ j _
    simp only [hG_def]
    split_ifs
    · have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq ((z i).1 - (z j).1)
      refine mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _)) (mul_nonneg hs ?_)
      exact add_nonneg (by linarith) (by positivity)
    · exact le_rfl
  have hsum : ∑ i ∈ A, ∑ j ∈ A, G i j = s * (4 * la_PdS ζ q ε H V a c t z A + la_KS H V a c t ε z A) := by
    have hG : ∀ i j, G i j = s * (4 * (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j) *
        la_F ζ q ε ((z i).1 - (z j).1) else 0) + (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j) *
        (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0)) := by
      intro i j
      simp only [hG_def]
      split_ifs <;> ring
    simp only [hG, la_PdS, la_KS, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hpt : ∀ i ∈ I, ∑ j ∈ I.filter (fun j => i < j), la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
      ≤ κ⁻¹ ^ 2 * ∑ j ∈ I, G i j := by
    intro i hi
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i < j
    · have hne : i ≠ j := ne_of_lt hij
      rw [if_pos hij]
      have hGij : G i j = la_cw H V a c t (z i) * la_cw H V a c t (z j) *
          (s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) := by
        simp only [hG_def, if_pos hne]
      have hd : 0 < ε + ‖(z i).1 - (z j).1‖ := by positivity
      have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq ((z i).1 - (z j).1)
      have hFd : la_F ζ q ε ((z i).1 - (z j).1) * (ε + ‖(z i).1 - (z j).1‖) ≤ 16 * s ^ 2 := by
        rw [hs2]; exact lf_F_bound hζ hq hε _
      have hP := lf_pair_le (w := ‖(z i).2 - (z j).2‖) hF hd hs hFd
      have hκχ : κ * κ ≤ la_cw H V a c t (z i) * la_cw H V a c t (z j) :=
        mul_le_mul (hχ i hi) (hχ j hj) hκ.le ((hκ.le).trans (hχ i hi))
      have e1 : κ⁻¹ ^ 2 * (κ * κ) = 1 := by field_simp
      have hc : 1 ≤ κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z j)) :=
        e1 ▸ mul_le_mul_of_nonneg_left hκχ (by positivity)
      have hB : 0 ≤ s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) :=
        mul_nonneg hs (add_nonneg (by linarith) (by positivity))
      rw [hGij]
      calc la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
          ≤ s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) := hP
        _ = 1 * (s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) :=
            (one_mul _).symm
        _ ≤ (κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z j))) *
            (s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) :=
            mul_le_mul_of_nonneg_right hc hB
        _ = κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z j) *
            (s * (4 * la_F ζ q ε ((z i).1 - (z j).1) + ‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)))) := by
            ring
    · rw [if_neg hij]
      have hGn : 0 ≤ G i j := hG0 i (hIA hi) j (hIA hj)
      exact mul_nonneg (by positivity) hGn
  calc ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i < j), la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
      ≤ ∑ i ∈ I, κ⁻¹ ^ 2 * ∑ j ∈ I, G i j := Finset.sum_le_sum hpt
    _ = κ⁻¹ ^ 2 * ∑ i ∈ I, ∑ j ∈ I, G i j := by rw [Finset.mul_sum]
    _ ≤ κ⁻¹ ^ 2 * ∑ i ∈ A, ∑ j ∈ A, G i j :=
        mul_le_mul_of_nonneg_left (lf_sub2 hIA hG0) (by positivity)
    _ = κ⁻¹ ^ 2 * (s * (4 * la_PdS ζ q ε H V a c t z A + la_KS H V a c t ε z A)) := by rw [hsum]

/-- Claim 2 pointwise: the far close pairs of `I` with the weight `s²`. -/
lemma lf_claim2 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε H V a t κ : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hV : 0 < V)
    (c : Phase) {A I : Finset (Fin N)} (hIA : I ⊆ A) (z : Fin N → Phase) (hκ : 0 < κ)
    (hχ : ∀ i ∈ I, κ ≤ la_cw H V a c t (z i)) :
    ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i < j ∧ V / 2 ≤ ‖(z i).2 - (z j).2‖),
        la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
      ≤ κ⁻¹ ^ 2 * (32 * (q / ε) / V * la_KS H V a c t ε z A) := by
  set s := Real.sqrt (q / ε) with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = q / ε := Real.sq_sqrt (div_nonneg hq hε.le)
  set G : Fin N → Fin N → ℝ := fun i j => if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j) *
    (32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) else 0 with hG_def
  have hcw0 : ∀ i, 0 ≤ la_cw H V a c t (z i) := fun i => la_cw_nonneg H V a c t (z i)
  have hG0 : ∀ i ∈ A, ∀ j ∈ A, 0 ≤ G i j := by
    intro i _ j _
    simp only [hG_def]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hcw0 i) (hcw0 j))
        (mul_nonneg (div_nonneg (by positivity) hV.le) (by positivity))
    · exact le_rfl
  have hsum : ∑ i ∈ A, ∑ j ∈ A, G i j = 32 * s ^ 2 / V * la_KS H V a c t ε z A := by
    have hG : ∀ i j, G i j = 32 * s ^ 2 / V * (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j) *
        (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) else 0) := by
      intro i j
      simp only [hG_def]
      split_ifs <;> ring
    simp only [hG, la_KS, Finset.mul_sum]
  have hpt : ∀ i ∈ I, ∑ j ∈ I.filter (fun j => i < j ∧ V / 2 ≤ ‖(z i).2 - (z j).2‖),
      la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖ ≤ κ⁻¹ ^ 2 * ∑ j ∈ I, G i j := by
    intro i hi
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i < j ∧ V / 2 ≤ ‖(z i).2 - (z j).2‖
    · have hne : i ≠ j := ne_of_lt hij.1
      rw [if_pos hij]
      have hGij : G i j = la_cw H V a c t (z i) * la_cw H V a c t (z j) *
          (32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) := by
        simp only [hG_def, if_pos hne]
      have hd : 0 < ε + ‖(z i).1 - (z j).1‖ := by positivity
      have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq ((z i).1 - (z j).1)
      have hFd : la_F ζ q ε ((z i).1 - (z j).1) * (ε + ‖(z i).1 - (z j).1‖) ≤ 16 * s ^ 2 := by
        rw [hs2]; exact lf_F_bound hζ hq hε _
      have hP := lf_pair_big (w := ‖(z i).2 - (z j).2‖) (V := V) hF hd (norm_nonneg _) hV hij.2 hFd
      have hκχ : κ * κ ≤ la_cw H V a c t (z i) * la_cw H V a c t (z j) :=
        mul_le_mul (hχ i hi) (hχ j hj) hκ.le ((hκ.le).trans (hχ i hi))
      have e1 : κ⁻¹ ^ 2 * (κ * κ) = 1 := by field_simp
      have hc : 1 ≤ κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z j)) :=
        e1 ▸ mul_le_mul_of_nonneg_left hκχ (by positivity)
      have hB : 0 ≤ 32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) :=
        mul_nonneg (div_nonneg (by positivity) hV.le) (by positivity)
      rw [hGij]
      calc la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
          ≤ 32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)) := hP
        _ = 1 * (32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) :=
            (one_mul _).symm
        _ ≤ (κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z j))) *
            (32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖))) :=
            mul_le_mul_of_nonneg_right hc hB
        _ = κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z j) *
            (32 * s ^ 2 / V * (‖(z i).2 - (z j).2‖ ^ 2 / (ε + ‖(z i).1 - (z j).1‖)))) := by ring
    · rw [if_neg hij]
      exact mul_nonneg (by positivity) (hG0 i (hIA hi) j (hIA hj))
  calc ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i < j ∧ V / 2 ≤ ‖(z i).2 - (z j).2‖),
        la_F ζ q ε ((z i).1 - (z j).1) * ‖(z i).2 - (z j).2‖
      ≤ ∑ i ∈ I, κ⁻¹ ^ 2 * ∑ j ∈ I, G i j := Finset.sum_le_sum hpt
    _ = κ⁻¹ ^ 2 * ∑ i ∈ I, ∑ j ∈ I, G i j := by rw [Finset.mul_sum]
    _ ≤ κ⁻¹ ^ 2 * ∑ i ∈ A, ∑ j ∈ A, G i j :=
        mul_le_mul_of_nonneg_left (lf_sub2 hIA hG0) (by positivity)
    _ = κ⁻¹ ^ 2 * (32 * s ^ 2 / V * la_KS H V a c t ε z A) := by rw [hsum]
    _ = κ⁻¹ ^ 2 * (32 * (q / ε) / V * la_KS H V a c t ε z A) := by rw [hs2]

/-- Claim 3 pointwise: the mixing sum over `I`, with the pair and pressure sums over `A`. -/
lemma lf_claim3 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε H V a t κ : ℝ} (hq : 0 < q) (hε : 0 < ε) (c : Phase)
    {A I : Finset (Fin N)} (hIA : I ⊆ A) (z : Fin N → Phase) (hκ : 0 < κ)
    (hχ : ∀ i ∈ I, κ ≤ la_cw H V a c t (z i))
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (z i).1 = (z j).1 → i = j) (n₀ : ℕ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, ‖(z i).1 - (z j).1‖ ≤ 2 ^ n₀ * ε) :
    ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ l ∈ I.erase i, mu (‖(z i).1 - (z j).1‖ / ε) * la_F ζ q ε ((z i).1 - (z l).1)
      ≤ κ⁻¹ ^ 2 * (1776 * (1 + (n₀ : ℝ)) * (la_PdS ζ q ε H V a c t z A + la_PrS ζ q ε H V a c t z A)) := by
  have hinjI : ∀ x ∈ I, ∀ y ∈ I, (fun i => (z i).1) x = (fun i => (z i).1) y → x = y :=
    fun x hx y hy h => hinj x (hIA hx) y (hIA hy) h
  have hmix := la_mix_sum (x := fun i => (z i).1) hζ hq hε n₀ hinjI hd
  have hL : ∑ i ∈ I, ∑ j ∈ I.erase i, ∑ l ∈ I.erase i, mu (‖(z i).1 - (z j).1‖ / ε) * la_F ζ q ε ((z i).1 - (z l).1)
      = ∑ i ∈ I, ∑ j ∈ I, ∑ l ∈ I, (if i ≠ j ∧ i ≠ l then
          la_mu ε ‖(z i).1 - (z j).1‖ * la_F ζ q ε ((z i).1 - (z l).1) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lf_erase_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ne_eq, not_false_eq_true, true_and, if_true, lf_erase_sum, lf_mu _ _ hε]
  have h1 : ∑ i ∈ I, ∑ l ∈ I, (if i ≠ l then la_F ζ q ε ((z i).1 - (z l).1) else 0)
      ≤ κ⁻¹ ^ 2 * la_PdS ζ q ε H V a c t z A := by
    have hG : ∀ i ∈ A, ∀ l ∈ A, 0 ≤ κ⁻¹ ^ 2 * (if i ≠ l then la_cw H V a c t (z i) * la_cw H V a c t (z l) *
        la_F ζ q ε ((z i).1 - (z l).1) else 0) := by
      intro i _ l _
      split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _)
          (la_cw_nonneg H V a c t _)) (la_F_nonneg (ζ := ζ) (ε := ε) hq.le _))
      · simp
    calc ∑ i ∈ I, ∑ l ∈ I, (if i ≠ l then la_F ζ q ε ((z i).1 - (z l).1) else 0)
        ≤ ∑ i ∈ I, ∑ l ∈ I, κ⁻¹ ^ 2 * (if i ≠ l then la_cw H V a c t (z i) * la_cw H V a c t (z l) *
            la_F ζ q ε ((z i).1 - (z l).1) else 0) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
          by_cases hil : i ≠ l
          · rw [if_pos hil, if_pos hil]
            have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq.le ((z i).1 - (z l).1)
            have hκχ : κ * κ ≤ la_cw H V a c t (z i) * la_cw H V a c t (z l) :=
              mul_le_mul (hχ i hi) (hχ l hl) hκ.le ((hκ.le).trans (hχ i hi))
            have e1 : κ⁻¹ ^ 2 * (κ * κ) = 1 := by field_simp
            have hc : 1 ≤ κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z l)) :=
              e1 ▸ mul_le_mul_of_nonneg_left hκχ (by positivity)
            have hm := mul_le_mul_of_nonneg_right hc hF
            have e2 : κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z l) *
                la_F ζ q ε ((z i).1 - (z l).1)) = κ⁻¹ ^ 2 * (la_cw H V a c t (z i) * la_cw H V a c t (z l)) *
                la_F ζ q ε ((z i).1 - (z l).1) := by ring
            linarith
          · rw [if_neg hil, if_neg hil]; simp
        _ ≤ ∑ i ∈ A, ∑ l ∈ A, κ⁻¹ ^ 2 * (if i ≠ l then la_cw H V a c t (z i) * la_cw H V a c t (z l) *
            la_F ζ q ε ((z i).1 - (z l).1) else 0) := lf_sub2 hIA hG
        _ = κ⁻¹ ^ 2 * la_PdS ζ q ε H V a c t z A := by
          unfold la_PdS
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have h2 : la_T3 ζ q ε (fun i => (z i).1) I ≤ κ⁻¹ ^ 2 * la_PrS ζ q ε H V a c t z A := by
    set g : Fin N → Fin N → Fin N → ℝ := fun i m n => κ⁻¹ ^ 2 * (if i ≠ n ∧ i ≠ m ∧ n ≠ m then
      la_cw H V a c t (z n) * la_cw H V a c t (z i) * la_p ζ q ε (z i).1 (z m).1 (z n).1 else 0) with hg_def
    have hg0 : ∀ i ∈ A, ∀ m ∈ A, ∀ n ∈ A, 0 ≤ g i m n := by
      intro i hi m hm n hn
      simp only [hg_def]
      refine mul_nonneg (by positivity) ?_
      split_ifs with hc
      · have hp := la_p_nonneg (ζ := ζ) (q := q) (ε := ε) hq.le hε
          (P := (z i).1) (S := (z m).1) (R := (z n).1)
          (fun e => hc.2.1 (hinj i hi m hm e)) (fun e => hc.1 (hinj i hi n hn e))
          (fun e => hc.2.2 (hinj m hm n hn e).symm)
        have hC := la_cw_nonneg H V a c t (z n)
        have hC' := la_cw_nonneg H V a c t (z i)
        exact mul_nonneg (mul_nonneg hC hC') hp
      · exact le_rfl
    have hT : ∀ i ∈ I, ∀ m ∈ I, ∀ n ∈ I, (if i ≠ m ∧ i ≠ n ∧ m ≠ n then la_p ζ q ε (z i).1 (z m).1 (z n).1 else 0)
        ≤ g i m n := by
      intro i hi m hm n hn
      simp only [hg_def]
      by_cases hc : i ≠ n ∧ i ≠ m ∧ n ≠ m
      · have hc' : i ≠ m ∧ i ≠ n ∧ m ≠ n := ⟨hc.2.1, hc.1, fun e => hc.2.2 e.symm⟩
        rw [if_pos hc', if_pos hc]
        have hp := la_p_nonneg (ζ := ζ) (q := q) (ε := ε) hq.le hε
          (P := (z i).1) (S := (z m).1) (R := (z n).1)
          (fun e => hc'.1 (hinj i (hIA hi) m (hIA hm) e)) (fun e => hc'.2.1 (hinj i (hIA hi) n (hIA hn) e))
          (fun e => hc'.2.2 (hinj m (hIA hm) n (hIA hn) e))
        have hκχ : κ * κ ≤ la_cw H V a c t (z n) * la_cw H V a c t (z i) :=
          mul_le_mul (hχ n hn) (hχ i hi) hκ.le ((hκ.le).trans (hχ n hn))
        have e1 : κ⁻¹ ^ 2 * (κ * κ) = 1 := by field_simp
        have hc1 : 1 ≤ κ⁻¹ ^ 2 * (la_cw H V a c t (z n) * la_cw H V a c t (z i)) :=
          e1 ▸ mul_le_mul_of_nonneg_left hκχ (by positivity)
        calc la_p ζ q ε (z i).1 (z m).1 (z n).1 = 1 * la_p ζ q ε (z i).1 (z m).1 (z n).1 := (one_mul _).symm
          _ ≤ (κ⁻¹ ^ 2 * (la_cw H V a c t (z n) * la_cw H V a c t (z i))) * la_p ζ q ε (z i).1 (z m).1 (z n).1 :=
              mul_le_mul_of_nonneg_right hc1 hp
          _ = κ⁻¹ ^ 2 * (la_cw H V a c t (z n) * la_cw H V a c t (z i) * la_p ζ q ε (z i).1 (z m).1 (z n).1) := by
              ring
      · have hc' : ¬ (i ≠ m ∧ i ≠ n ∧ m ≠ n) := fun h => hc ⟨h.2.1, h.1, fun e => h.2.2 e.symm⟩
        rw [if_neg hc', if_neg hc]
        simp
    have hPr : ∑ i ∈ A, ∑ m ∈ A, ∑ n ∈ A, g i m n = κ⁻¹ ^ 2 * la_PrS ζ q ε H V a c t z A := by
      simp only [hg_def, la_PrS, Finset.mul_sum]
    unfold la_T3 la_hT
    calc ∑ i ∈ I, ∑ m ∈ I, ∑ n ∈ I, (if i ≠ m ∧ i ≠ n ∧ m ≠ n then la_p ζ q ε ((fun i => (z i).1) i)
            ((fun i => (z i).1) m) ((fun i => (z i).1) n) else 0)
        ≤ ∑ i ∈ I, ∑ m ∈ I, ∑ n ∈ I, g i m n :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hT i hi m hm n hn
      _ ≤ ∑ i ∈ A, ∑ m ∈ A, ∑ n ∈ A, g i m n := lf_sub3 hIA hg0
      _ = κ⁻¹ ^ 2 * la_PrS ζ q ε H V a c t z A := hPr
  rw [hL]
  refine le_trans hmix ?_
  have hc0 : 0 ≤ 1776 * (1 + (n₀ : ℝ)) := by positivity
  calc 1776 * (1 + (n₀ : ℝ)) * (∑ i ∈ I, ∑ l ∈ I, (if i ≠ l then la_F ζ q ε ((z i).1 - (z l).1) else 0)
          + la_T3 ζ q ε (fun i => (z i).1) I)
      ≤ 1776 * (1 + (n₀ : ℝ)) * (κ⁻¹ ^ 2 * la_PdS ζ q ε H V a c t z A + κ⁻¹ ^ 2 * la_PrS ζ q ε H V a c t z A) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0
    _ = κ⁻¹ ^ 2 * (1776 * (1 + (n₀ : ℝ)) * (la_PdS ζ q ε H V a c t z A + la_PrS ζ q ε H V a c t z A)) := by ring

/-- The exponent `n₀` of the mixing sum: `2^{n₀} ≥ 2 N^{2m}`. -/
lemma lf_n0 (N m : ℕ) (hN : 2 ≤ N) :
    2 * (N : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) := by
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast h1
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : (2 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  calc 2 * (N : ℝ) ^ (2 * m) ≤ (N : ℝ) ^ (2 * m + 2) := by
        rw [pow_add]; nlinarith [pow_nonneg hN0 (2 * m)]
    _ ≤ ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ (2 * m + 2) := pow_le_pow_left₀ hN0 h2.le _
    _ = (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) := by rw [← pow_mul]; ring_nf

/-- f3: the distances of the labels of `I` are at most `2^{n₀} ε`. -/
lemma lf_dist {m : ℕ} {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : (N : ℝ) ^ (-(m : ℝ)) ≤ ε) {x y : Pos}
    (hx : ‖x‖ ≤ (N : ℝ) ^ (m : ℝ)) (hy : ‖y‖ ≤ (N : ℝ) ^ (m : ℝ)) :
    ‖x - y‖ ≤ 2 ^ ((2 * m + 2) * (Nat.log 2 N + 1)) * ε := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hP : 0 < (N : ℝ) ^ m := by positivity
  rw [Real.rpow_natCast] at hx hy
  have hm : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  rw [hm] at hε
  have hεP : 1 ≤ ε * (N : ℝ) ^ m := by
    have := mul_le_mul_of_nonneg_right hε hP.le
    rwa [inv_mul_cancel₀ hP.ne'] at this
  have hn := lf_n0 N m hN
  have hN2 : (N : ℝ) ^ (2 * m) = (N : ℝ) ^ m * (N : ℝ) ^ m := by rw [← pow_add]; ring_nf
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) := by positivity
  have h3 : (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) ≤
      (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) * (ε * (N : ℝ) ^ m) := le_mul_of_one_le_right hpow hεP
  have h1 : 2 * (N : ℝ) ^ m * (N : ℝ) ^ m ≤ (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) * ε * (N : ℝ) ^ m := by
    calc 2 * (N : ℝ) ^ m * (N : ℝ) ^ m = 2 * (N : ℝ) ^ (2 * m) := by rw [hN2]; ring
      _ ≤ (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) := hn
      _ ≤ _ := by linarith [h3]
  have key : 2 * (N : ℝ) ^ m ≤ (2 : ℝ) ^ ((2 * m + 2) * (Nat.log 2 N + 1)) * ε :=
    le_of_mul_le_mul_right h1 hP
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ 2 * (N : ℝ) ^ m := by linarith
    _ ≤ _ := key

end ChaosF.Proofs
