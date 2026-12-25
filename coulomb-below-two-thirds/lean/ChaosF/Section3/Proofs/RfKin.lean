module

public import ChaosF.Section3.Proofs.RfBase

/-! # Part F, Section 3: the kinetic piece (FILE RfKin, prefix `rf_kn_`, theorem `rf_kin_piece_T0`)

A kinetic instance `(i, l, cell q)` at the scale `h` has, on its cell, relative speed `≥ W/(3h)` and separation `≤ 3Rε`; so it
contributes `≥ W ε min(1,1/h)/144` to the pair integral `Work.pairs` at radius `3Rε`.  The cells of one pair are disjoint, the
unordered pairs are counted once by `Work.pairs`, and `rf_KinProp` bounds the total.

The statement `rf_kinStmt` is proved here under the extra hypothesis `0 ≤ T` (see the report): for `T < 0` and `Kn < 0` with no
instances the claimed bound `0 ≤ 2000 Kn R max(1,h)` is not implied by the hypotheses. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {ζ : ℝ → ℝ} {T : ℝ} {γ : ℝ → Config N}

/-- The velocity of `i` near the witness moves by at most `W/(100h)`. -/
lemma rf_kn_vel_close {P : rf_Par} (hζ : Cutoff ζ) (hP : rf_ParOK P) {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ}
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    {i : Fin N} (hi : i ∈ A) {h t x : ℝ} (hh : 0 < h) (hhH : h ≤ H i t) (ht : t ∈ rf_central P T)
    (hx : x ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16)) :
    ‖(γ x i).2 - (γ t i).2‖ ≤ P.W / (100 * h) := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hHJ : H i t ≤ P.J := (hH.range i hi t ht).2
  have hHτ : H i t * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hHJ hτ0.le
  have hJ0 : 0 ≤ P.J * P.τ0 := mul_nonneg (by linarith [hP.one_le_J]) hτ0.le
  have hc1 : 3 * P.J * P.τ0 ≤ t := ht.1
  have hc2 : t ≤ T - 3 * P.J * P.τ0 := ht.2
  have hhτ : h * P.τ0 ≤ H i t * P.τ0 := mul_le_mul_of_nonneg_right hhH hτ0.le
  have hHτ0 : 0 ≤ H i t * P.τ0 := mul_nonneg (by linarith) hτ0.le
  have ha : 0 ≤ t - H i t * P.τ0 / 2 := by linarith
  have hb : t + H i t * P.τ0 / 2 ≤ T := by linarith
  have hxI : x ∈ Icc (t - H i t * P.τ0 / 2) (t + H i t * P.τ0 / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have htI : t ∈ Icc (t - H i t * P.τ0 / 2) (t + H i t * P.τ0 / 2) :=
    ⟨by linarith, by linarith⟩
  have key := rf_vel_osc hζ hP.ε_pos hsys i (a := t - H i t * P.τ0 / 2) (b := t + H i t * P.τ0 / 2)
    ha hb hxI htI
  have hosc := hH.osc i hi t ht
  calc ‖(γ x i).2 - (γ t i).2‖ ≤ P.W / (100 * H i t) := key.trans hosc
    _ ≤ P.W / (100 * h) := div_le_div_of_nonneg_left hP.W_pos.le (by linarith) (by linarith)

/-- The relative velocity of a pair moves by at most `W/(50h)` on the window of the witness. -/
lemma rf_kn_dv_close {P : rf_Par} (hζ : Cutoff ζ) (hP : rf_ParOK P) {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ}
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    {i l : Fin N} (hi : i ∈ A) (hl : l ∈ A) {h t : ℝ} (hh : 0 < h) (hHi : h ≤ H i t) (hHl : h ≤ H l t)
    (ht : t ∈ rf_central P T) {x : ℝ} (hx : x ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16)) :
    ‖((γ x i).2 - (γ x l).2) - ((γ t i).2 - (γ t l).2)‖ ≤ P.W / (50 * h) := by
  have h1 := rf_kn_vel_close hζ hP hsys hH hi hh hHi ht hx
  have h2 := rf_kn_vel_close hζ hP hsys hH hl hh hHl ht hx
  have e : ((γ x i).2 - (γ x l).2) - ((γ t i).2 - (γ t l).2)
      = ((γ x i).2 - (γ t i).2) - ((γ x l).2 - (γ t l).2) := by abel
  rw [e]
  have e2 : P.W / (50 * h) = P.W / (100 * h) + P.W / (100 * h) := by ring
  rw [e2]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- The interval `[t - hτ/16, t + hτ/16]` of a central witness lies in `[0,T]`. -/
lemma rf_kn_seg {P : rf_Par} (hP : rf_ParOK P) {h t : ℝ} (hh : 0 < h) (hhJ : h ≤ P.J)
    (ht : t ∈ rf_central P T) :
    Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16) ⊆ Icc 0 T := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hhτ : h * P.τ0 ≤ P.J * P.τ0 := mul_le_mul_of_nonneg_right hhJ hτ0.le
  have hJ0 : 0 ≤ P.J * P.τ0 := mul_nonneg (by linarith [hP.one_le_J]) hτ0.le
  have hc1 : 3 * P.J * P.τ0 ≤ t := ht.1
  have hc2 : t ≤ T - 3 * P.J * P.τ0 := ht.2
  intro s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The relative position moves by at most `ε/8` on the window of the witness. -/
lemma rf_kn_pos_close {P : rf_Par} (hζ : Cutoff ζ) (hP : rf_ParOK P) {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ}
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    {i l : Fin N} (hi : i ∈ A) (hl : l ∈ A) {h t : ℝ} (hh : 0 < h) (hHi : h ≤ H i t) (hHl : h ≤ H l t)
    (ht : t ∈ rf_central P T) (hvt : ‖(γ t i).2 - (γ t l).2‖ ≤ P.W / h) {x : ℝ}
    (hx : x ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16)) :
    ‖((γ x i).1 - (γ x l).1) - ((γ t i).1 - (γ t l).1)‖ ≤ P.ε / 8 := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hhJ : h ≤ P.J := hHi.trans (hH.range i hi t ht).2
  have hseg := rf_kn_seg hP hh hhJ ht
  have hWh : 0 ≤ P.W / h := div_nonneg hP.W_pos.le hh.le
  have hh0 : h ≠ 0 := hh.ne'
  have hW0 : P.W ≠ 0 := hP.W_pos.ne'
  have hd : ∀ s ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16),
      HasDerivWithinAt (fun u => (γ u i).1 - (γ u l).1) ((γ s i).2 - (γ s l).2)
        (Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16)) s := by
    intro s hs
    exact ((hsys.position i (Finset.mem_univ i) s (hseg hs)).sub
      (hsys.position l (Finset.mem_univ l) s (hseg hs))).mono hseg
  have hb : ∀ s ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16),
      ‖(γ s i).2 - (γ s l).2‖ ≤ 2 * (P.W / h) := by
    intro s hs
    have h1 := rf_kn_dv_close hζ hP hsys hH hi hl hh hHi hHl ht hs
    have h2 := norm_add_le (((γ s i).2 - (γ s l).2) - ((γ t i).2 - (γ t l).2)) ((γ t i).2 - (γ t l).2)
    have e : ((γ s i).2 - (γ s l).2) - ((γ t i).2 - (γ t l).2) + ((γ t i).2 - (γ t l).2)
        = (γ s i).2 - (γ s l).2 := by abel
    rw [e] at h2
    have e2 : P.W / (50 * h) = (1 / 50) * (P.W / h) := by ring
    linarith
  have htI : t ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16) := by
    have : 0 ≤ h * P.τ0 := mul_nonneg hh.le hτ0.le
    exact ⟨by linarith, by linarith⟩
  have hconv : ‖((γ x i).1 - (γ x l).1) - ((γ t i).1 - (γ t l).1)‖
      ≤ 2 * (P.W / h) * ‖x - t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (γ u i).1 - (γ u l).1)
      (f' := fun s => (γ s i).2 - (γ s l).2) (C := 2 * (P.W / h)) hd (fun s hs => hb s hs)
      (convex_Icc _ _) htI hx
  have hxt : ‖x - t‖ ≤ h * P.τ0 / 16 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have e4 : 2 * (P.W / h) * (h * P.τ0 / 16) = P.ε / 8 := by
    unfold rf_Par.τ0
    field_simp
    ring
  calc ‖((γ x i).1 - (γ x l).1) - ((γ t i).1 - (γ t l).1)‖ ≤ 2 * (P.W / h) * ‖x - t‖ := hconv
    _ ≤ 2 * (P.W / h) * (h * P.τ0 / 16) := mul_le_mul_of_nonneg_left hxt (by linarith)
    _ = P.ε / 8 := e4

/-- The lower bound of the cell: `Wε min(1,1/h)/144 ≤ (hτ0/16) min((W/3h)², W·W/3h)`. -/
lemma rf_kn_cell_lb {P : rf_Par} (hP : rf_ParOK P) {h : ℝ} (hh : 0 < h) :
    P.W * P.ε * min 1 (1 / h) / 144 ≤
      (h * P.τ0 / 16) * min ((P.W / (3 * h)) ^ 2) (P.W * (P.W / (3 * h))) := by
  have hW := hP.W_pos
  have hε := hP.ε_pos
  have hWε : 0 ≤ P.W * P.ε := (mul_pos hW hε).le
  have hh0 : h ≠ 0 := hh.ne'
  have hW0 : P.W ≠ 0 := hW.ne'
  have hτ : 0 ≤ h * P.τ0 / 16 := div_nonneg (mul_nonneg hh.le (div_pos hε hW).le) (by norm_num)
  have e1 : (h * P.τ0 / 16) * (P.W / (3 * h)) ^ 2 = P.W * P.ε / (144 * h) := by
    unfold rf_Par.τ0
    field_simp
    ring
  have e2 : (h * P.τ0 / 16) * (P.W * (P.W / (3 * h))) = P.W * P.ε / 48 := by
    unfold rf_Par.τ0
    field_simp
    ring
  rw [mul_min_of_nonneg _ _ hτ]
  apply le_min
  · rw [e1]
    have hm : min 1 (1 / h) ≤ 1 / h := min_le_right _ _
    calc P.W * P.ε * min 1 (1 / h) / 144 ≤ P.W * P.ε * (1 / h) / 144 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hm hWε
      _ = P.W * P.ε / (144 * h) := by field_simp
  · rw [e2]
    have hm : min 1 (1 / h) ≤ 1 := min_le_left _ _
    calc P.W * P.ε * min 1 (1 / h) / 144 ≤ P.W * P.ε * 1 / 144 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hm hWε
      _ ≤ P.W * P.ε / 48 := by linarith

/-- The pointwise lower bound of the pair integrand on the cell of a kinetic instance. -/
lemma rf_kn_pt {P : rf_Par} (hζ : Cutoff ζ) (hP : rf_ParOK P) {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ}
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    {i l : Fin N} (hi : i ∈ A) (hl : l ∈ A) {h R : ℝ} (hh : 0 < h) (hhJ : h ≤ P.J) (hR : 1 ≤ R)
    {q : ℤ} {t : ℝ} (ht : t ∈ rf_cell P.τ0 h q) (hc : t ∈ rf_central P T) (hHi : h ≤ H i t)
    (hHl : h ≤ H l t) (hv1 : P.W / (2 * h) < ‖(γ t i).2 - (γ t l).2‖)
    (hv2 : ‖(γ t i).2 - (γ t l).2‖ ≤ P.W / h)
    (hx : 1 + ‖(γ t i).1 - (γ t l).1‖ / P.ε < 2 * R) :
    ∀ u ∈ rf_cell P.τ0 h q, min ((P.W / (3 * h)) ^ 2) (P.W * (P.W / (3 * h))) ≤
      (if ‖(γ u i).1 - (γ u l).1‖ ≤ 3 * R * P.ε then
        min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.W * ‖(γ u i).2 - (γ u l).2‖) else 0) := by
  intro u hu
  have hcs := rf_cell_sub hP hh hhJ ht hc
  have hu' : u ∈ Icc (t - h * P.τ0 / 16) (t + h * P.τ0 / 16) := hcs.1 ⟨hu.1, hu.2.le⟩
  have hW := hP.W_pos
  have hε := hP.ε_pos
  have hWh : 0 ≤ P.W / h := div_nonneg hW.le hh.le
  have hdv := rf_kn_dv_close hζ hP hsys hH hi hl hh hHi hHl hc hu'
  have tri := norm_sub_le ((γ u i).2 - (γ u l).2)
    (((γ u i).2 - (γ u l).2) - ((γ t i).2 - (γ t l).2))
  rw [sub_sub_cancel] at tri
  have e1 : P.W / (2 * h) = (1 / 2) * (P.W / h) := by ring
  have e2 : P.W / (50 * h) = (1 / 50) * (P.W / h) := by ring
  have e3 : P.W / (3 * h) = (1 / 3) * (P.W / h) := by ring
  have hlow : P.W / (3 * h) ≤ ‖(γ u i).2 - (γ u l).2‖ := by linarith
  have hA : 0 ≤ P.W / (3 * h) := div_nonneg hW.le (by linarith)
  have hxt : ‖(γ t i).1 - (γ t l).1‖ < (2 * R - 1) * P.ε := by
    have h1 : ‖(γ t i).1 - (γ t l).1‖ / P.ε < 2 * R - 1 := by linarith
    exact (div_lt_iff₀ hε).1 h1
  have hpc := rf_kn_pos_close hζ hP hsys hH hi hl hh hHi hHl hc hv2 hu'
  have tri2 := norm_add_le ((γ t i).1 - (γ t l).1)
    (((γ u i).1 - (γ u l).1) - ((γ t i).1 - (γ t l).1))
  have e6 : (γ t i).1 - (γ t l).1 + (((γ u i).1 - (γ u l).1) - ((γ t i).1 - (γ t l).1))
      = (γ u i).1 - (γ u l).1 := by abel
  rw [e6] at tri2
  have hRε : 0 ≤ R * P.ε := mul_nonneg (by linarith) hε.le
  have hxu : ‖(γ u i).1 - (γ u l).1‖ ≤ 3 * R * P.ε := by
    have e7 : 3 * R * P.ε = 3 * (R * P.ε) := by ring
    have e8 : (2 * R - 1) * P.ε = 2 * (R * P.ε) - P.ε := by ring
    linarith
  rw [if_pos hxu]
  apply le_min
  · exact (min_le_left _ _).trans (pow_le_pow_left₀ hA hlow 2)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlow hW.le)

/-- Two cells of the same length `c` containing a point have the same index. -/
lemma rf_kn_cell_eq {c : ℝ} (hc : 0 < c) {q q' : ℤ} {u : ℝ}
    (hq : u ∈ Ico ((q : ℝ) * c) (((q : ℝ) + 1) * c))
    (hq' : u ∈ Ico ((q' : ℝ) * c) (((q' : ℝ) + 1) * c)) : q = q' := by
  have a1 : (q : ℝ) < (q' : ℝ) + 1 := by
    by_contra hcon
    have hle : (q' : ℝ) + 1 ≤ q := not_lt.1 hcon
    have := mul_le_mul_of_nonneg_right hle hc.le
    linarith [hq.1, hq'.2]
  have a2 : (q' : ℝ) < (q : ℝ) + 1 := by
    by_contra hcon
    have hle : (q : ℝ) + 1 ≤ q' := not_lt.1 hcon
    have := mul_le_mul_of_nonneg_right hle hc.le
    linarith [hq'.1, hq.2]
  have b1 : q < q' + 1 := by exact_mod_cast a1
  have b2 : q' < q + 1 := by exact_mod_cast a2
  omega

/-- `min(1,1/h) · max(1,h) = 1`. -/
lemma rf_kn_mM {h : ℝ} (hh : 0 < h) : min 1 (1 / h) * max 1 h = 1 := by
  rcases le_total h 1 with h1 | h1
  · have h2 : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
    rw [min_eq_left h2, max_eq_left h1]
    norm_num
  · have h2 : 1 / h ≤ 1 := by rw [div_le_iff₀ hh]; linarith
    rw [min_eq_right h2, max_eq_right h1]
    field_simp

/-- A kinetic instance is also one for the swapped pair. -/
lemma rf_kn_swap {P : rf_Par} {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ} {h R : ℝ} {i l : Fin N} {q : ℤ}
    (hk : rf_isKin P A γ T H h R i l q) : rf_isKin P A γ T H h R l i q := by
  unfold rf_isKin at hk ⊢
  obtain ⟨hi, hl, hne, t, ht, hc, hHi, hHl, hv1, hv2, hx⟩ := hk
  refine ⟨hl, hi, hne.symm, t, ht, hc, hHl, hHi, ?_, ?_, ?_⟩
  · rw [norm_sub_rev]; exact hv1
  · rw [norm_sub_rev]; exact hv2
  · rw [norm_sub_rev]; exact hx

/-- The pair integrand at radius `R'` is integrable on `[0,T]`. -/
lemma rf_kn_int {P : rf_Par} (hP : rf_ParOK P)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (i l : Fin N) (R' : ℝ) :
    IntegrableOn (fun u => if ‖(γ u i).1 - (γ u l).1‖ ≤ R' then
      min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.W * ‖(γ u i).2 - (γ u l).2‖) else 0) (Icc 0 T) := by
  have hv : ContinuousOn (fun u => ‖(γ u i).2 - (γ u l).2‖) (Icc 0 T) :=
    ((rf_vel_contOn hsys i).sub (rf_vel_contOn hsys l)).norm
  have hx : ContinuousOn (fun u => ‖(γ u i).1 - (γ u l).1‖) (Icc 0 T) :=
    ((rf_pos_contOn hsys i).sub (rf_pos_contOn hsys l)).norm
  have hF : ContinuousOn (fun u => min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.W * ‖(γ u i).2 - (γ u l).2‖))
      (Icc 0 T) :=
    continuous_min.comp_continuousOn ((hv.pow 2).prodMk (continuousOn_const.mul hv))
  have hcl : IsClosed (Icc 0 T ∩ (fun u => ‖(γ u i).1 - (γ u l).1‖) ⁻¹' Iic R') :=
    hx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  refine ((hF.integrableOn_compact isCompact_Icc).indicator hcl.measurableSet).congr_fun ?_
    measurableSet_Icc
  intro u hu
  by_cases hxu : ‖(γ u i).1 - (γ u l).1‖ ≤ R'
  · simp [hu, hxu]
  · simp [hu, hxu]

/-- The lower bound of the pair integral by the number of kinetic instances (unordered pairs `i < l`). -/
lemma rf_kn_lower {P : rf_Par} (hζ : Cutoff ζ) (hP : rf_ParOK P) {A : Finset (Fin N)} {H : Fin N → ℝ → ℝ}
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0)) (hH : rf_Heights ζ P A γ T H)
    (hT : 0 ≤ T) {h R : ℝ} (hh : 0 < h) (hhJ : h ≤ P.J) (hR : 1 ≤ R) (S : Finset (Fin N × Fin N × ℤ))
    (hS : ∀ p ∈ S, p.1 < p.2.1 ∧ rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) :
    (S.card : ℝ) * (P.W * P.ε * min 1 (1 / h) / 144) ≤
      Work.pairs (fun _ => A) T (fun u i l => if ‖(γ u i).1 - (γ u l).1‖ ≤ 3 * R * P.ε then
        min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.W * ‖(γ u i).2 - (γ u l).2‖) else 0) := by
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hc0 : 0 < h * P.τ0 / 16 := div_pos (mul_pos hh hτ0) (by norm_num)
  set G : ℝ → Fin N → Fin N → ℝ := fun u i l => if ‖(γ u i).1 - (γ u l).1‖ ≤ 3 * R * P.ε then
    min (‖(γ u i).2 - (γ u l).2‖ ^ 2) (P.W * ‖(γ u i).2 - (γ u l).2‖) else 0 with hG
  have hGnn : ∀ u i l, 0 ≤ G u i l := by
    intro u i l
    simp only [hG]
    split_ifs
    · exact le_min (sq_nonneg _) (mul_nonneg hP.W_pos.le (norm_nonneg _))
    · exact le_rfl
  have hGint : ∀ i l : Fin N, IntegrableOn (fun u => G u i l) (Icc 0 T) :=
    fun i l => rf_kn_int hP hsys i l (3 * R * P.ε)
  have hsubcell : ∀ p ∈ S, rf_cell P.τ0 h p.2.2 ⊆ Icc 0 T := by
    intro p hp u hu
    obtain ⟨-, hk⟩ := hS p hp
    unfold rf_isKin at hk
    obtain ⟨-, -, -, t, ht, hc, -⟩ := hk
    have hcs := rf_cell_sub hP hh hhJ ht hc
    exact ⟨le_trans hcs.2.1 hu.1, le_trans hu.2.le hcs.2.2⟩
  have hcellbd : ∀ p ∈ S, P.W * P.ε * min 1 (1 / h) / 144 ≤
      ∫ u in rf_cell P.τ0 h p.2.2, G u p.1 p.2.1 := by
    intro p hp
    obtain ⟨-, hk⟩ := hS p hp
    unfold rf_isKin at hk
    obtain ⟨hi, hl, -, t, ht, hc, hHi, hHl, hv1, hv2, hx⟩ := hk
    have hpt := rf_kn_pt hζ hP hsys hH hi hl hh hhJ hR ht hc hHi hHl hv1 hv2 hx
    have hsub := hsubcell p hp
    have hint : IntegrableOn (fun u => G u p.1 p.2.1) (rf_cell P.τ0 h p.2.2) :=
      (hGint p.1 p.2.1).mono_set hsub
    have hfin : volume (rf_cell P.τ0 h p.2.2) ≠ ⊤ := by
      unfold rf_cell
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    have hb := setIntegral_ge_of_const_le (by unfold rf_cell; exact measurableSet_Ico) hfin
      (fun u hu => hpt u hu) hint
    have hvol : volume.real (rf_cell P.τ0 h p.2.2) = h * P.τ0 / 16 := by
      unfold rf_cell
      simp only [Measure.real, Real.volume_Ico]
      rw [ENNReal.toReal_ofReal]
      · ring
      · nlinarith
    rw [hvol, smul_eq_mul] at hb
    calc P.W * P.ε * min 1 (1 / h) / 144
        ≤ (h * P.τ0 / 16) * min ((P.W / (3 * h)) ^ 2) (P.W * (P.W / (3 * h))) :=
          rf_kn_cell_lb hP hh
      _ ≤ ∫ u in rf_cell P.τ0 h p.2.2, G u p.1 p.2.1 := hb
  have hWP : Work.pairs (fun _ => A) T G =
      ∫ u in Icc 0 T, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l := by
    show ∫ u in (0 : ℝ)..T, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l = _
    rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]
  have hFint : IntegrableOn (fun u => ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l) (Icc 0 T) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => hGint i l
  have hpt : ∀ u ∈ Icc 0 T, ∑ p ∈ S, (rf_cell P.τ0 h p.2.2).indicator (fun v => G v p.1 p.2.1) u ≤
      ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l := by
    intro u _
    have e1 : ∑ p ∈ S, (rf_cell P.τ0 h p.2.2).indicator (fun v => G v p.1 p.2.1) u =
        ∑ p ∈ S.filter (fun p => u ∈ rf_cell P.τ0 h p.2.2), G u p.1 p.2.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : u ∈ rf_cell P.τ0 h p.2.2 <;> simp [Set.indicator_apply, hp]
    rw [e1]
    have hinj : Set.InjOn (fun p : Fin N × Fin N × ℤ => (p.1, p.2.1))
        ↑(S.filter (fun p => u ∈ rf_cell P.τ0 h p.2.2)) := by
      intro p hp p' hp' he
      simp only [Prod.mk.injEq] at he
      have hq := rf_kn_cell_eq (c := h * P.τ0 / 16) hc0 (q := p.2.2) (q' := p'.2.2)
        (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hp').2
      exact Prod.ext he.1 (Prod.ext he.2 hq)
    have e2 : ∑ p ∈ S.filter (fun p => u ∈ rf_cell P.τ0 h p.2.2), G u p.1 p.2.1 =
        ∑ x ∈ (S.filter (fun p => u ∈ rf_cell P.τ0 h p.2.2)).image (fun p : Fin N × Fin N × ℤ => (p.1, p.2.1)),
          G u x.1 x.2 := by
      rw [Finset.sum_image hinj]
    have e3 : ∑ x ∈ (S.filter (fun p => u ∈ rf_cell P.τ0 h p.2.2)).image
          (fun p : Fin N × Fin N × ℤ => (p.1, p.2.1)), G u x.1 x.2 ≤
        ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 < x.2), G u x.1 x.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        have hpS := (Finset.mem_filter.1 hp).1
        obtain ⟨hlt, hk⟩ := hS p hpS
        unfold rf_isKin at hk
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hk.1, hk.2.1⟩, hlt⟩
      · intro x _ _
        exact hGnn u x.1 x.2
    have e4 : ∑ x ∈ (A ×ˢ A).filter (fun x => x.1 < x.2), G u x.1 x.2 =
        ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l := by
      simp only [Finset.sum_filter, Finset.sum_product]
    rw [e2]
    exact e3.trans e4.le
  have hsum1 : ∑ p ∈ S, ∫ u in rf_cell P.τ0 h p.2.2, G u p.1 p.2.1 =
      ∫ u in Icc 0 T, ∑ p ∈ S, (rf_cell P.τ0 h p.2.2).indicator (fun v => G v p.1 p.2.1) u := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [setIntegral_indicator (by unfold rf_cell; exact measurableSet_Ico),
        Set.inter_eq_right.2 (hsubcell p hp)]
    · intro p _
      exact (hGint p.1 p.2.1).indicator (by unfold rf_cell; exact measurableSet_Ico)
  have hsum2 : ∫ u in Icc 0 T, ∑ p ∈ S, (rf_cell P.τ0 h p.2.2).indicator (fun v => G v p.1 p.2.1) u ≤
      ∫ u in Icc 0 T, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l :=
    setIntegral_mono_on
      (integrable_finsetSum _ fun p _ => (hGint p.1 p.2.1).indicator
        (by unfold rf_cell; exact measurableSet_Ico))
      hFint measurableSet_Icc hpt
  calc (S.card : ℝ) * (P.W * P.ε * min 1 (1 / h) / 144)
      = ∑ _p ∈ S, P.W * P.ε * min 1 (1 / h) / 144 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, ∫ u in rf_cell P.τ0 h p.2.2, G u p.1 p.2.1 :=
        Finset.sum_le_sum fun p hp => hcellbd p hp
    _ = ∫ u in Icc 0 T, ∑ p ∈ S, (rf_cell P.τ0 h p.2.2).indicator (fun v => G v p.1 p.2.1) u := hsum1
    _ ≤ ∫ u in Icc 0 T, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l), G u i l := hsum2
    _ = Work.pairs (fun _ => A) T G := hWP.symm

/-- `RfKin` (`rf_kinStmt`) under the extra hypothesis `0 ≤ T` (for `T < 0` the statement is not implied, see the report). -/
theorem rf_kin_piece_T0 :
    ∀ (N : ℕ) (ζ : ℝ → ℝ) (P : rf_Par) (A : Finset (Fin N)) (γ : ℝ → Config N) (T : ℝ) (H : Fin N → ℝ → ℝ)
      (B : rf_Box) (J0 k C1 Ea ev Xm Kn : ℝ) (K : ℕ), Cutoff ζ → rf_Num N P B J0 k C1 Ea ev Xm K →
      Sparse.IsSystem ζ P.ε Finset.univ 0 T γ (fun _ _ => 0) → rf_Heights ζ P A γ T H →
      rf_KinProp P A γ T Kn → 0 ≤ T →
      ∀ h R : ℝ, 0 < h → h ≤ P.J → 1 ≤ R → ∀ S : Finset (Fin N × Fin N × ℤ),
        (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) → (S.card : ℝ) ≤ 2000 * Kn * R * max 1 h := by
  intro N ζ P A γ T H B J0 k C1 Ea ev Xm Kn K hζ hnum hsys hH hKin hT h R hh hhJ hR S hS
  have hP := hnum.par
  have hW := hP.W_pos
  have hε := hP.ε_pos
  have hQ : 0 < P.W * P.ε := mul_pos hW hε
  set S₁ := S.filter (fun p => p.1 < p.2.1) with hS₁
  set S₂ := S.filter (fun p => ¬ p.1 < p.2.1) with hS₂
  have hsplit : S₁.card + S₂.card = S.card := Finset.card_filter_add_card_filter_not _
  have hsplitR : (S₁.card : ℝ) + S₂.card = S.card := by exact_mod_cast hsplit
  let sw : Fin N × Fin N × ℤ → Fin N × Fin N × ℤ := fun p => (p.2.1, p.1, p.2.2)
  have swinj : Function.Injective sw := by
    intro p p' he
    simp only [sw, Prod.mk.injEq] at he
    exact Prod.ext he.2.1 (Prod.ext he.1 he.2.2)
  have hS₂card : ((S₂.image sw).card : ℝ) = S₂.card := by
    rw [Finset.card_image_of_injective _ swinj]
  have hA₁ : ∀ p ∈ S₁, p.1 < p.2.1 ∧ rf_isKin P A γ T H h R p.1 p.2.1 p.2.2 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    exact ⟨hp'.2, hS p hp'.1⟩
  have hA₂ : ∀ p ∈ S₂.image sw, p.1 < p.2.1 ∧ rf_isKin P A γ T H h R p.1 p.2.1 p.2.2 := by
    intro p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hp
    have hp0' := Finset.mem_filter.1 hp0
    have hk := hS p0 hp0'.1
    have hne : p0.1 ≠ p0.2.1 := by
      unfold rf_isKin at hk
      exact hk.2.2.1
    have hlt : p0.2.1 < p0.1 := lt_of_le_of_ne (not_lt.1 hp0'.2) (Ne.symm hne)
    exact ⟨hlt, rf_kn_swap hk⟩
  have b1 := rf_kn_lower hζ hP hsys hH hT hh hhJ hR S₁ hA₁
  have b2 := rf_kn_lower hζ hP hsys hH hT hh hhJ hR (S₂.image sw) hA₂
  have hR1 : P.ε ≤ 3 * R * P.ε := by nlinarith
  have hK := hKin (3 * R * P.ε) hR1
  have e : (S.card : ℝ) * (P.W * P.ε * min 1 (1 / h) / 144) =
      (S₁.card : ℝ) * (P.W * P.ε * min 1 (1 / h) / 144) +
        ((S₂.image sw).card : ℝ) * (P.W * P.ε * min 1 (1 / h) / 144) := by
    rw [hS₂card, ← hsplitR]
    ring
  have key : (S.card : ℝ) * (P.W * P.ε * min 1 (1 / h) / 144) ≤ 2 * (Kn * P.W * (3 * R * P.ε)) := by
    linarith [b1, b2, hK, e]
  have key2 : (S.card : ℝ) * min 1 (1 / h) ≤ 864 * Kn * R := by
    have k1 : ((S.card : ℝ) * min 1 (1 / h)) * (P.W * P.ε) ≤ (864 * Kn * R) * (P.W * P.ε) := by
      nlinarith [key]
    exact le_of_mul_le_mul_right k1 hQ
  have hM0 : 0 ≤ max 1 h := le_trans zero_le_one (le_max_left _ _)
  have hmM := rf_kn_mM hh
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hcard : (S.card : ℝ) ≤ 864 * Kn * R * max 1 h := by
    have e1 : (S.card : ℝ) = ((S.card : ℝ) * min 1 (1 / h)) * max 1 h := by
      rw [mul_assoc, hmM, mul_one]
    rw [e1]
    exact mul_le_mul_of_nonneg_right key2 hM0
  have hX : 0 ≤ Kn * R * max 1 h := by linarith
  linarith

end ChaosF.Proofs
