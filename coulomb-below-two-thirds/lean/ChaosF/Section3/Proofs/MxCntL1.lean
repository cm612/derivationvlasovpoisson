module

public import ChaosF.Section3.Proofs.MxCntA
public import ChaosF.Section3.Proofs.MxLineA
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.MxNum

/-! # Part F, Section 3: the count of the sources along a line, file 1 (FILE MxCntL1, prefix `mxl_`)

Window counts `mxl_win` of the labels which, at some time of a window, are close to a phase `z` (the tubes of the
reference tests), and the reference paths compared with straight lines: `mxl_vel_diff` (velocity, error
`2 C_f (s-u)`) and `mxl_ref_diff` (position, error `2 C_f (s-u)^2`), with `C_f` the bound of the field. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The labels of the class `κ` outside `O` which, at some time of the window `I`, are within `W` of `z` in position
and within `16 U` of `z` in speed (the reference paths of `z` and of the label). -/
noncomputable def mxl_set (D : Block N) (κ : Cls) (I : Set ℝ) (W U : ℝ) (z : Phase) : Finset (Fin N) :=
  Finset.univ.filter fun j => D.kind j = κ ∧ j ∉ D.O ∧ ∃ s ∈ I,
    ‖(ref D.φ D.t₀ s z).1 - (D.bar s j).1‖ ≤ W ∧ ‖(ref D.φ D.t₀ s z).2 - (D.bar s j).2‖ ≤ 16 * U

lemma mxl_sub (D : Block N) (κ : Cls) (Q : Fin N → Prop) (hQ : ∀ j, D.kind j = κ → j ∉ D.O → Q j)
    (I : Set ℝ) (W W' U : ℝ) (z : Phase) (hW : W ≤ W') :
    mxl_set D κ I W U z ⊆ tubeCount D.φ D.t₀ (D.γ 0) (live D.O Q) I W' U z := by
  intro j hj
  obtain ⟨-, hk, hO, s, hs, h1, h2⟩ := Finset.mem_filter.1 hj
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hO, hQ j hk hO⟩, s, hs, h1.trans hW, h2⟩

lemma mxl_sc_le (N : ℕ) (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sc; exact Real.rpow_le_rpow_of_exponent_le hN1 h

/-- The window count at one dyadic level `U = 2^l sc(eWr)`, on a window of length at most `hh / U`. -/
theorem mxl_win {m₀ m₁ : ℕ} {K CR : ℝ} (D : Block N) (hR : D.Ready T pad Cf cf m₀ m₁ K CR f) (κ : Cls) (l : ℕ)
    (u₁ u₂ : ℝ) (hN1 : 1 ≤ N) (hU5 : 2 ^ l * sc eWr N ≤ (N : ℝ) ^ 5) (hu₁ : u₁ ∈ Icc 0 (3 * sc eH N))
    (hu₂ : u₂ ∈ Icc u₁ (3 * sc eH N)) (hlen : u₂ - u₁ ≤ mx_hh N κ / (2 ^ l * sc eWr N)) (z : Phase)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7) :
    ((mxl_set D κ (Icc u₁ u₂) (10000 * mx_width N κ (2 ^ l * sc eWr N)) (2 ^ l * sc eWr N) z).card : ℝ)
      ≤ CR * logScale N := by
  have hkeq : ∀ j, D.kind j = cls D.φ D.t₀ (D.γ 0) m₀ D.O j := fun j => by
    unfold Block.kind; rw [hR.m₀_eq]
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hUpos : 0 < 2 ^ l * sc eWr N := mul_pos (by positivity) (mx_sc_pos _ N hNp)
  have hwd : 0 < (2 : ℝ) ^ l * sc eWr N := hUpos
  cases κ with
  | primary =>
    have hT := hR.ref.tracks_alpha (2 * cStar) (Or.inr rfl) eWr (by simp) l hU5 u₁ hu₁ u₂ hu₂ hlen z hz
    have hα : eb + 2 * cStar / 2 * eP = eb + cStar * eP := by ring
    have hmx : mx_width N .primary (2 ^ l * sc eWr N) ≤ min (sc (eh0 - 2 * cStar * eP) N)
        (sc (eb + 2 * cStar / 2 * eP) N / min ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ)) 1) := by
      refine le_of_eq ?_
      show min (sc (eh0 - 2 * cStar * eP) N) (0 + sc (eb + cStar * eP) N / min 1 ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ))) =
        min (sc (eh0 - 2 * cStar * eP) N) (sc (eb + 2 * cStar / 2 * eP) N / min ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ)) 1)
      rw [hα, zero_add, min_comm (1 : ℝ) ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ))]
    have hsub := mxl_sub D .primary (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .primary)
      (fun j hk _ => (hkeq j).symm.trans hk) (Icc u₁ u₂) (10000 * mx_width N .primary (2 ^ l * sc eWr N))
      (10000 * min (sc (eh0 - 2 * cStar * eP) N) (sc (eb + 2 * cStar / 2 * eP) N / min ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ)) 1))
      (2 ^ l * sc eWr N) z (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT
  | medium =>
    have hT := hR.ref.tracks_mid eWr (by simp) l hU5 u₁ hu₁ u₂ hu₂ (by
      refine le_trans hlen (div_le_div_of_nonneg_right (mxl_sc_le N hN1 ?_) hUpos.le)
      exact (mx_exps .medium).2.2.1) z hz
    have hmx : mx_width N .medium (2 ^ l * sc eWr N) ≤ midWidth N (2 ^ l * sc eWr N) := le_rfl
    have hsub := mxl_sub D .medium (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .medium)
      (fun j hk _ => (hkeq j).symm.trans hk) (Icc u₁ u₂) (10000 * mx_width N .medium (2 ^ l * sc eWr N))
        (10000 * midWidth N (2 ^ l * sc eWr N))
      (2 ^ l * sc eWr N) z (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT
  | secondary =>
    have hexp : eh0 - aStar * eP ≤ eh0 := by norm_num [aStar, eP, eta]
    have hT := hR.ref.tracks .secondary eWr (by simp) l hU5 u₁ hu₁ u₂ hu₂ (by
      refine le_trans hlen (div_le_div_of_nonneg_right ?_ hUpos.le)
      exact mxl_sc_le N hN1 hexp) z hz
    have hmx : mx_width N .secondary (2 ^ l * sc eWr N) ≤ tubeWidth N (sc ebs N) (2 ^ l * sc eWr N) := by
      show min (sc (eh0 - aStar * eP) N) (0 + sc ebs N / min 1 ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ))) ≤
        min (sc eh0 N) (sc ebs N / min ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ)) 1)
      rw [zero_add, min_comm (1 : ℝ) ((2 ^ l * sc eWr N) ^ (3 / 2 : ℝ))]
      exact le_min (le_trans (min_le_left _ _) (mxl_sc_le N hN1 hexp)) (min_le_right _ _)
    have hsub := mxl_sub D .secondary
      (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .secondary ∧ ¬ AddMedium D.φ D.t₀ (D.γ 0) m₀ D.O j)
      (fun j hk hO => ⟨(hkeq j).symm.trans hk, fun hA => hA.1 (mx_cls_sec _ _ _ _ _ j ((hkeq j).symm.trans hk))⟩)
      (Icc u₁ u₂) (10000 * mx_width N .secondary (2 ^ l * sc eWr N))
      (10000 * tubeWidth N (sc ebs N) (2 ^ l * sc eWr N)) (2 ^ l * sc eWr N) z
      (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT

/-- Derivative of the reference path (position and velocity) at a time of the window `[0, 3 H]`. -/
lemma mxl_shift_mem (D : Block N) (hD : D.Physical T pad f) {r : ℝ} (hr : r ∈ Icc 0 (3 * sc eH N))
    (hpad : 3 * sc eH N < pad) : D.t₀ + r ∈ paddedWindow T pad := by
  have hH := mx_sc_nonneg eH N
  exact ⟨by linarith [hD.start.1, hr.1], by linarith [hD.start.2, hr.2]⟩

lemma mxl_ref_deriv (D : Block N) (hD : D.Physical T pad f) {r : ℝ} (hr : r ∈ Icc 0 (3 * sc eH N))
    (hpad : 3 * sc eH N < pad) (z : Phase) :
    HasDerivAt (fun s => (ref D.φ D.t₀ s z).1) (ref D.φ D.t₀ r z).2 r ∧
    HasDerivAt (fun s => (ref D.φ D.t₀ s z).2) (E f (D.t₀ + r) (ref D.φ D.t₀ r z).1) r := by
  have hm0 : D.t₀ ∈ paddedWindow T pad := by
    have h := mxl_shift_mem D hD (r := 0) ⟨le_rfl, by linarith [mx_sc_nonneg eH N]⟩ hpad
    simpa using h
  have hmx := mxl_shift_mem D hD hr hpad
  have h1 := hD.flow.deriv D.t₀ hm0 (D.t₀ + r) hmx z
  have h2 : HasDerivAt (fun u : ℝ => D.t₀ + u) 1 r := by
    simpa using (hasDerivAt_id r).const_add D.t₀
  have h3 := h1.scomp r h2
  constructor
  · have h4 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r h3
    simpa [Function.comp_def, ref] using h4
  · have h4 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt r h3
    simpa [Function.comp_def, ref] using h4

lemma mxl_range {u s : ℝ} (hu : u ∈ Icc 0 (3 * sc eH N)) (hs : s ∈ Icc u (3 * sc eH N)) {r : ℝ} (hr : r ∈ Icc u s) :
    r ∈ Icc 0 (3 * sc eH N) := ⟨le_trans hu.1 hr.1, hr.2.trans hs.2⟩

/-- The velocity of two reference paths changes at most by `2 C_f` times the elapsed time. -/
lemma mxl_vel_diff (D : Block N) (hD : D.Physical T pad f) (hC : ChaosData T pad Cf cf f)
    {u s : ℝ} (hu : u ∈ Icc 0 (3 * sc eH N)) (hs : s ∈ Icc u (3 * sc eH N))
    (hpad : 3 * sc eH N < pad) (z y : Phase) :
    ‖((ref D.φ D.t₀ s z).2 - (ref D.φ D.t₀ s y).2) - ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2)‖
      ≤ 2 * Cf * (s - u) := by
  have hacc : ∀ r ∈ Icc u s, HasDerivWithinAt (fun r => (ref D.φ D.t₀ r z).2 - (ref D.φ D.t₀ r y).2)
      (E f (D.t₀ + r) (ref D.φ D.t₀ r z).1 - E f (D.t₀ + r) (ref D.φ D.t₀ r y).1) (Icc u s) r := fun r hr =>
    (((mxl_ref_deriv D hD (mxl_range hu hs hr) hpad z).2).sub
      ((mxl_ref_deriv D hD (mxl_range hu hs hr) hpad y).2)).hasDerivWithinAt
  have hbd : ∀ r ∈ Icc u s, ‖E f (D.t₀ + r) (ref D.φ D.t₀ r z).1 - E f (D.t₀ + r) (ref D.φ D.t₀ r y).1‖ ≤ 2 * Cf := by
    intro r hr
    have h1 := rg_E_bound hC (mxl_shift_mem D hD (mxl_range hu hs hr) hpad) (ref D.φ D.t₀ r z)
    have h2 := rg_E_bound hC (mxl_shift_mem D hD (mxl_range hu hs hr) hpad) (ref D.φ D.t₀ r y)
    have h3 := norm_sub_le (E f (D.t₀ + r) (ref D.φ D.t₀ r z).1) (E f (D.t₀ + r) (ref D.φ D.t₀ r y).1)
    linarith
  have hsu : 0 ≤ s - u := sub_nonneg.2 hs.1
  have key : ‖(ref D.φ D.t₀ s z).2 - (ref D.φ D.t₀ s y).2 - ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2)‖
      ≤ 2 * Cf * ‖s - u‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hacc hbd (convex_Icc u s)
      (⟨le_rfl, hs.1⟩ : u ∈ Icc u s) (⟨hs.1, le_rfl⟩ : s ∈ Icc u s)
  rw [Real.norm_of_nonneg hsu] at key
  exact key

/-- The position of two reference paths differs from the straight line by at most `2 C_f (s-u)^2`. -/
lemma mxl_ref_diff (D : Block N) (hD : D.Physical T pad f) (hC : ChaosData T pad Cf cf f)
    {u s : ℝ} (hu : u ∈ Icc 0 (3 * sc eH N)) (hs : s ∈ Icc u (3 * sc eH N))
    (hpad : 3 * sc eH N < pad) (z y : Phase) :
    ‖((ref D.φ D.t₀ s z).1 - (ref D.φ D.t₀ s y).1) - ((ref D.φ D.t₀ u z).1 - (ref D.φ D.t₀ u y).1)
        - (s - u) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2)‖ ≤ 2 * Cf * (s - u) * (s - u) := by
  have hsu : 0 ≤ s - u := sub_nonneg.2 hs.1
  have hd : ∀ r ∈ Icc u s, HasDerivWithinAt
      (fun r => ((ref D.φ D.t₀ r z).1 - (ref D.φ D.t₀ r y).1) - (r - u) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2))
      (((ref D.φ D.t₀ r z).2 - (ref D.φ D.t₀ r y).2) - (1 : ℝ) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2))
      (Icc u s) r := fun r hr => by
    have h1 := ((mxl_ref_deriv D hD (mxl_range hu hs hr) hpad z).1).sub
      ((mxl_ref_deriv D hD (mxl_range hu hs hr) hpad y).1)
    have h2 : HasDerivAt (fun r : ℝ => (r - u) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2))
        ((1 : ℝ) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2)) r :=
      ((hasDerivAt_id' r).sub_const u).smul_const _
    exact (h1.sub h2).hasDerivWithinAt
  have hCf0 : 0 ≤ Cf :=
    le_trans (norm_nonneg _) (rg_E_bound hC (mxl_shift_mem D hD (r := 0) ⟨le_rfl, by linarith [mx_sc_nonneg eH N]⟩ hpad)
      (ref D.φ D.t₀ 0 z))
  have hbd : ∀ r ∈ Icc u s, ‖((ref D.φ D.t₀ r z).2 - (ref D.φ D.t₀ r y).2) - (1 : ℝ) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2)‖
      ≤ 2 * Cf * (s - u) := by
    intro r hr
    have hr' : r ∈ Icc u (3 * sc eH N) := ⟨hr.1, hr.2.trans hs.2⟩
    have hv := mxl_vel_diff D hD hC hu hr' hpad z y
    have hr2 : r - u ≤ s - u := by linarith [hr.2]
    rw [one_smul]
    calc _ ≤ 2 * Cf * (r - u) := hv
      _ ≤ 2 * Cf * (s - u) := mul_le_mul_of_nonneg_left hr2 (by linarith)
  have key : ‖(((ref D.φ D.t₀ s z).1 - (ref D.φ D.t₀ s y).1) - (s - u) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2))
      - (((ref D.φ D.t₀ u z).1 - (ref D.φ D.t₀ u y).1) - (u - u) • ((ref D.φ D.t₀ u z).2 - (ref D.φ D.t₀ u y).2))‖
      ≤ 2 * Cf * (s - u) * ‖s - u‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Icc u s)
      (⟨le_rfl, hs.1⟩ : u ∈ Icc u s) (⟨hs.1, le_rfl⟩ : s ∈ Icc u s)
  rw [Real.norm_of_nonneg hsu, sub_self, zero_smul, sub_zero] at key
  convert key using 2
  abel

end ChaosF.Proofs
