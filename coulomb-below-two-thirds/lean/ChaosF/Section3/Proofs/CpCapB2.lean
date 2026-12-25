module

public import ChaosF.Section3.Proofs.CpCapA
public import ChaosF.Section3.Proofs.CpCapB1
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.DpOk

/-! # Part F, Section 3: `capacity_of`, bounds for the sources (FILE CpCapB2, prefix `cp_cap_`)

The box bounds of the reference path, the norm of the clamped source path, the floor bound of the
witness velocity, and the eventual inequalities between the scales. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma cp_cap_mem_window {T pad t₀ tf : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hp : 0 < pad) (hpad : tf < pad)
    {v : ℝ} (hv : v ∈ Icc 0 tf) : t₀ + v ∈ paddedWindow T pad :=
  ⟨by linarith [ht₀.1, hv.1], by linarith [ht₀.2, hv.2]⟩

/-- The reference path stays in a box of size `N³` for the positions and `2N²` for the velocities on `[0,t]`. -/
lemma cp_cap_bar_box {T pad Cv : ℝ} {f : ℝ → Phase → ℝ}
    (hEC : ∀ x ∈ paddedWindow T pad, ∀ z : Pos, ‖E f x z‖ ≤ Cv) (hCv0 : 0 < Cv) (hp : 0 < pad)
    (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2) (hCv : Cv ≤ (N : ℝ) ^ 2) (hN3 : (3 : ℝ) ≤ N)
    {t : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Fin N) :
    ∀ u ∈ Icc 0 t, ‖(D.bar u j).1‖ ≤ (N : ℝ) ^ 3 ∧ ‖(D.bar u j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
  have hm0 : D.t₀ ∈ paddedWindow T pad := by
    have h := cp_cap_mem_window hD.start hp hpad (v := 0) ⟨le_rfl, hD.range.1⟩
    rwa [add_zero] at h
  have hz : D.bar 0 j = D.γ 0 j := by
    unfold Block.bar ref
    rw [add_zero]
    exact hD.flow.self D.t₀ hm0 (D.γ 0 j)
  have h0 : ‖D.γ 0 j‖ ≤ (N : ℝ) ^ 2 := hbox j
  have hEb : ∀ v ∈ Icc 0 t, ‖E f (D.t₀ + v) (D.bar v j).1‖ ≤ Cv := fun v hv =>
    hEC _ (cp_cap_mem_window hD.start hp hpad ⟨hv.1, hv.2.trans ht⟩) _
  have hd2 : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun v => (D.bar v j).2)
      (E f (D.t₀ + x) (D.bar x j).1) (Icc 0 t) x := fun x hx =>
    (mx_bar_snd_hasDeriv D hD hpad j ⟨hx.1, hx.2.trans ht⟩).hasDerivWithinAt
  have hv2 : ∀ y ∈ Icc 0 t, ‖(D.bar y j).2 - (D.bar 0 j).2‖ ≤ Cv * ‖y - 0‖ := fun y hy =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => (D.bar v j).2)
      (f' := fun x => E f (D.t₀ + x) (D.bar x j).1) (s := Icc 0 t) hd2 hEb (convex_Icc 0 t)
      ⟨le_rfl, ht0⟩ hy
  have hy1 : ∀ y ∈ Icc 0 t, ‖y - 0‖ ≤ 1 := fun y hy => by
    rw [sub_zero, Real.norm_of_nonneg hy.1]; linarith [hy.2]
  have hb2 : ∀ y ∈ Icc 0 t, ‖(D.bar y j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro y hy
    have h1 := hv2 y hy
    have h2 := norm_sub_norm_le (D.bar y j).2 (D.bar 0 j).2
    have h3 : Cv * ‖y - 0‖ ≤ Cv := mul_le_of_le_one_right hCv0.le (hy1 y hy)
    have h4 : ‖(D.bar 0 j).2‖ ≤ (N : ℝ) ^ 2 := by
      rw [hz]; exact (norm_snd_le _).trans h0
    linarith
  have hd1 : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun v => (D.bar v j).1) ((D.bar x j).2) (Icc 0 t) x :=
    fun x hx => (mx_bar_hasDeriv D hD hpad j ⟨hx.1, hx.2.trans ht⟩).hasDerivWithinAt
  intro y hy
  have hv1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => (D.bar v j).1)
    (f' := fun x => (D.bar x j).2) (s := Icc 0 t) hd1 hb2 (convex_Icc 0 t) ⟨le_rfl, ht0⟩ hy
  have hy' := hy1 y hy
  have hA : 2 * (N : ℝ) ^ 2 * ‖y - 0‖ ≤ 2 * (N : ℝ) ^ 2 := mul_le_of_le_one_right (by positivity) hy'
  have hB : ‖(D.bar 0 j).1‖ ≤ (N : ℝ) ^ 2 := by
    rw [hz]; exact (norm_fst_le _).trans h0
  have h1 : ‖(D.bar y j).1‖ ≤ ‖(D.bar y j).1 - (D.bar 0 j).1‖ + ‖(D.bar 0 j).1‖ := by
    linarith [norm_sub_norm_le (D.bar y j).1 (D.bar 0 j).1]
  have hN3' : 3 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    nlinarith
  refine ⟨?_, hb2 y hy⟩
  nlinarith

/-- The clamped source path is bounded by `3 N³ ≤ N⁶` when positions are bounded by `N³`. -/
lemma cp_cap_Xf_norm (D : Block N) (t s : ℝ) (j : Fin N)
    (ht0 : 0 ≤ t) (hs : s ∈ Icc 0 t)
    (hbarN : ∀ x ∈ Icc 0 t, ‖(D.bar x j).1‖ ≤ (N : ℝ) ^ 3)
    (hγN : ∀ x ∈ Icc 0 t, ‖(D.γ x j).1‖ ≤ (N : ℝ) ^ 3) (hN3 : (3 : ℝ) ≤ N) (u : ℝ) :
    ‖cp_cap_Xf D t s j u‖ ≤ (N : ℝ) ^ (2 * 3) := by
  unfold cp_cap_Xf mx_X
  have hc : max 0 (min u t) ∈ Icc 0 t := cp_cap_clamp_mem ht0 le_rfl
  have hm : min (max 0 (min u t)) s ∈ Icc 0 t :=
    ⟨le_min hc.1 hs.1, (min_le_right _ _).trans hs.2⟩
  have h1 := hbarN _ hc
  have h2 := hγN _ hm
  have h3 := hbarN _ hm
  have hA := norm_add_le ((D.bar (max 0 (min u t)) j).1)
    ((D.γ (min (max 0 (min u t)) s) j).1 - (D.bar (min (max 0 (min u t)) s) j).1)
  have hB := norm_sub_le ((D.γ (min (max 0 (min u t)) s) j).1)
    ((D.bar (min (max 0 (min u t)) s) j).1)
  have hN6 : 3 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ (2 * 3) := by
    have e : (N : ℝ) ^ (2 * 3) = (N : ℝ) ^ 3 * (N : ℝ) ^ 3 := by ring
    rw [e]
    have h9 : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h3' : (3 : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith
    have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3' this]
  linarith

/-- The witness velocity: a label whose velocity lies in the floor cell of `e` is within `w` of `w • (mx_pt e).2`. -/
lemma cp_cap_floor_vel {w : ℝ} (hw : 0 < w) (e : cp_Lat) (p : Pos)
    (hp : ∀ c : Fin 3, ⌊p c / w⌋ = e.2 c) : ‖p - w • (mx_pt e).2‖ ≤ w := by
  have hm2 : ∀ c : Fin 3, (mx_pt e).2 c = (e.2 c : ℝ) + 1 / 2 := fun c => by
    simp [mx_pt, mx_lat]
  have hq : ∀ c : Fin 3, |((w⁻¹ • p) - (mx_pt e).2) c| ≤ 1 / 2 := by
    intro c
    rw [PiLp.sub_apply, hm2 c, PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact cp_cap_floor_bound _ _ (hp c)
  have hn := cp_cap_norm_sq_le _ hq
  have hq1 : ‖(w⁻¹ • p) - (mx_pt e).2‖ ≤ 1 := by
    nlinarith [norm_nonneg ((w⁻¹ • p) - (mx_pt e).2)]
  have hsplit : p - w • (mx_pt e).2 = w • ((w⁻¹ • p) - (mx_pt e).2) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  rw [hsplit, norm_smul, Real.norm_of_nonneg hw.le]
  exact mul_le_of_le_one_right hw.le hq1

/-- The eventual inequalities between the scales and the constants. -/
lemma cp_cap_scale (Cv CΛ pad : ℝ) (hpad : 0 < pad) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    2 * sc eH N < pad ∧ 2 * sc eH N ≤ 1 / 8 ∧ 2 * Cv * sc eH N ≤ sc eW N ∧
    64 * |CΛ| * logScale N * sc (eD EStar) N ≤ sc eW N ∧ Cv ≤ (N : ℝ) ∧ 3 ≤ N := by
  have hH : eH < 0 := by unfold eH eta; norm_num
  have hHW : eH - eW < 0 := by unfold eH eW eta; norm_num
  have hDW : eD EStar - eW < 0 := by unfold eD ed0 EStar eP eW eta; norm_num
  obtain ⟨A, hA⟩ := dpo_log_pow 0 (4 / pad) eH hH
  obtain ⟨B, hB⟩ := dpo_log_pow 0 16 eH hH
  obtain ⟨C, hC⟩ := dpo_log_pow 0 (2 * |Cv|) (eH - eW) hHW
  obtain ⟨D', hD'⟩ := dpo_log_pow 1 (64 * |CΛ|) (eD EStar - eW) hDW
  refine ⟨max (max (max A B) (max C D')) (max ⌈Cv⌉₊ 3), fun N hN => ?_⟩
  have hA' := hA N ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN)))
  have hB' := hB N ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN)))
  have hC' := hC N ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
  have hD'' := hD' N ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN)))
  have hN3 : 3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hCN : Cv ≤ (N : ℝ) := by
    have h1 : ⌈Cv⌉₊ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    exact (Nat.le_ceil Cv).trans (by exact_mod_cast h1)
  have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hxpos : (0 : ℝ) < N := by linarith
  have hXH : 0 < (N : ℝ) ^ eH := Real.rpow_pos_of_pos hxpos _
  have hXW : 0 < (N : ℝ) ^ eW := Real.rpow_pos_of_pos hxpos _
  have eHsplit : (N : ℝ) ^ eH = (N : ℝ) ^ (eH - eW) * (N : ℝ) ^ eW := by
    rw [← Real.rpow_add hxpos]; ring_nf
  have eDsplit : (N : ℝ) ^ (eD EStar) = (N : ℝ) ^ (eD EStar - eW) * (N : ℝ) ^ eW := by
    rw [← Real.rpow_add hxpos]; ring_nf
  simp only [pow_zero, pow_one, mul_one, one_mul] at hA' hB' hC' hD''
  have hLpos : 0 ≤ logScale N := by
    unfold logScale
    exact Real.log_nonneg (by linarith)
  have hsc : ∀ e : ℝ, sc e N = (N : ℝ) ^ e := fun _ => rfl
  simp only [hsc]
  refine ⟨?_, ?_, ?_, ?_, hCN, hN3⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpad] at hA'
    linarith
  · linarith
  · have h1 : Cv * (N : ℝ) ^ eH ≤ |Cv| * (N : ℝ) ^ eH :=
      mul_le_mul_of_nonneg_right (le_abs_self Cv) hXH.le
    have h2 : 2 * |Cv| * (N : ℝ) ^ (eH - eW) * (N : ℝ) ^ eW ≤ 1 * (N : ℝ) ^ eW :=
      mul_le_mul_of_nonneg_right hC' hXW.le
    rw [eHsplit] at h1 ⊢
    nlinarith
  · have h2 : 64 * |CΛ| * logScale N * (N : ℝ) ^ (eD EStar - eW) * (N : ℝ) ^ eW ≤
        1 * (N : ℝ) ^ eW := mul_le_mul_of_nonneg_right hD'' hXW.le
    rw [eDsplit]
    nlinarith
