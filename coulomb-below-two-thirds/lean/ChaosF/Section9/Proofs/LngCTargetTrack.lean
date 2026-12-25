module

public import ChaosF.Section9.Proofs.LngBMotion

/-! # Position tracking for one window after the attainment time -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

private lemma lngC_att_nonneg {N : ℕ} (D : Block N) (H : Entries N)
    (hD : 0 ≤ D.tf) (a : ℝ) (i : Fin N) : 0 ≤ att D H a i := by
  unfold att
  refine le_csInf ⟨D.tf + 1, Or.inl (mem_singleton _)⟩ ?_
  rintro t (ht | ht)
  · rw [mem_singleton_iff.mp ht]
    linarith
  · exact ht.1.1

theorem lngC_target_track {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} {P : Pm} (hr : Ready P D T pad Cf cf f) (hpad : D.tf < pad)
    {H : Entries N} {i : Fin N} {C : ℝ} (_hC : 0 < C)
    (hreg : ∀ u ∈ Icc 0 D.tf, u ≤ entry D H i →
      ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ 2 * sc xD N ∧
      ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) i →
        ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ C * sc (xT + x) N)
    {x u : ℝ} (hx : x ∈ Icc xe xD) (hu : u ∈ Icc 0 D.tf) (he : u ≤ entry D H i)
    (ht : u ≤ att D H (sc x N) i + sc (xT + x - xD) N) :
    ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ (C + 2) * sc (xT + x) N := by
  let a := att D H (sc x N) i
  let X := fun v => (D.γ v i).1 - (D.bar v i).1
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs (y : ℝ) : 0 ≤ sc y N := Real.rpow_nonneg hn.le _
  change ‖X u‖ ≤ _
  by_cases h : u ≤ a
  · exact ((hreg u hu he).2 x hx h).trans (mul_le_mul_of_nonneg_right (by linarith) (hs _))
  have hau : a ≤ u := (lt_of_not_ge h).le
  have ha₀ : 0 ≤ a := lngC_att_nonneg D H hr.physical.range.1 (sc x N) i
  have ha : a ∈ Icc 0 D.tf := ⟨ha₀, hau.trans hu.2⟩
  have hpre : ‖X a‖ ≤ C * sc (xT + x) N := (hreg a ha (hau.trans he)).2 x hx le_rfl
  have hvD (v : ℝ) (hv : v ∈ Icc a u) : v ∈ Icc 0 D.tf :=
    ⟨ha₀.trans hv.1, hv.2.trans hu.2⟩
  have hd (v : ℝ) (hv : v ∈ Icc a u) :
      HasDerivWithinAt X ((D.γ v i).2 - (D.bar v i).2) (Icc a u) v := by
    have hp := (hr.physical.system.position i (Finset.mem_univ _) v (hvD v hv)).mono
      (Icc_subset_Icc ha₀ hu.2)
    have hb := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
      (lngB_bar_deriv D hr.physical hpad i (hvD v hv))
    exact hp.sub hb.hasDerivWithinAt
  have hb (v : ℝ) (hv : v ∈ Icc a u) :
      ‖(D.γ v i).2 - (D.bar v i).2‖ ≤ 2 * sc xD N :=
    (hreg v (hvD v hv) (hv.2.trans he)).1
  have hdiff := (convex_Icc a u).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show a ∈ Icc a u from ⟨le_rfl, hau⟩) (show u ∈ Icc a u from ⟨hau, le_rfl⟩)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hau)] at hdiff
  have htime : u - a ≤ sc (xT + x - xD) N := by change u ≤ a + _ at ht; linarith
  have hscale : sc xD N * sc (xT + x - xD) N = sc (xT + x) N := by
    unfold sc
    rw [← Real.rpow_add hn, show xD + (xT + x - xD) = xT + x by ring]
  calc
    _ ≤ ‖X u - X a‖ + ‖X a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (X u - X a) (X a)
    _ ≤ (2 * sc xD N) * (u - a) + C * sc (xT + x) N := add_le_add hdiff hpre
    _ ≤ (2 * sc xD N) * sc (xT + x - xD) N + C * sc (xT + x) N :=
      add_le_add (mul_le_mul_of_nonneg_left htime (mul_nonneg (by norm_num) (hs _))) le_rfl
    _ = _ := by rw [mul_assoc, hscale]; ring

end ChaosF.Proofs
