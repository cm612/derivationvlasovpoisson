module

public import ChaosF.Section9.Proofs.LngBMembers

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block Entries sc)
open S9 Set Classical

private theorem lngC_target_slow_triangle (a b c d : Pos) :
    ‖a - b‖ ≤ ‖c - a‖ + ‖c - d‖ + ‖d - b‖ := by
  rw [show a - b = ((a - c) + (c - d)) + (d - b) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [norm_sub_rev a c])) le_rfl)

/-- A slow physical encounter before entry gives the required reference encounter. -/
theorem lngC_target_slow {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N} {H : Entries N}
    (hP : 20 ≤ P.Lv N) (hl : 1 ≤ logScale N) {x u : ℝ} (hx : x ∈ Icc xe xD)
    (hu : u ∈ Icc 0 D.tf) {i l : Fin N} (hi : ¬ Sec D i) (hl' : l ∉ cur D H u)
    (he : u ≤ entry D H i)
    (hreg : ∀ j, u ≤ entry D H j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ S9.guard D j ∧
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (hr : D.r u i l ≤ sc xb N) (hw : D.w u i l ≤ sc (xVp x) N / logScale N) :
    ‖(D.bar u i).2 - (D.bar u l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
    ‖(D.bar u i).1 - (D.bar u l).1‖ ≤ P.Lv N *
      (if Sec D l then sc (xT + xf) N else sc (xT + xD) N) := by
  have hel : u ≤ entry D H l := le_of_not_ge fun h => hl' ((lngB_mem_cur D H l hu).2 h)
  obtain ⟨hvi, hxi⟩ := hreg i he
  obtain ⟨hvl, hxl⟩ := hreg l hel
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hsc (d : ℝ) : 0 ≤ sc d N := Real.rpow_nonneg hp.le _
  have hle {a b : ℝ} (hab : a ≤ b) : sc a N ≤ sc b N := Real.rpow_le_rpow_of_exponent_le hn hab
  let d := if Sec D l then xf else xD
  have hdf : d ≤ xf := by
    unfold d
    split
    · exact le_rfl
    · norm_num [xD, xf, eta]
  have hDd : xD ≤ d := by
    unfold d
    split
    · norm_num [xD, xf, eta]
    · exact le_rfl
  have hVpd : xf ≤ xVp x := by
    have hxe := hx.1
    have hxd := hx.2
    norm_num [xVp, lev, xf, xe, xD, eta] at hxe hxd ⊢
    linarith only [hxe, hxd]
  have hVp : sc d N ≤ sc (xVp x) N := hle (hdf.trans hVpd)
  have hgi : S9.guard D i ≤ 2 * sc d N := by
    unfold S9.guard
    rw [ite_eq_right hi]
    exact mul_le_mul_of_nonneg_left (hle hDd) (by norm_num)
  have hgl : S9.guard D l ≤ 2 * sc d N := by
    unfold S9.guard d
    split_ifs
    · linarith [hsc xf]
    · exact le_rfl
  constructor
  · have hphys : D.w u i l ≤ sc (xVp x) N := hw.trans (div_le_self (hsc _) hl)
    have hguard := add_le_add (hgi.trans (mul_le_mul_of_nonneg_left hVp (by norm_num)))
      (hgl.trans (mul_le_mul_of_nonneg_left hVp (by norm_num)))
    calc
      _ ≤ ‖(D.γ u i).2 - (D.bar u i).2‖ + D.w u i l + ‖(D.γ u l).2 - (D.bar u l).2‖ :=
        lngC_target_slow_triangle _ _ _ _
      _ ≤ 5 * sc (xVp x) N := by linarith only [hvi, hvl, hphys, hguard]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hsc _)
  · have hxd : xb ≤ xT + d := by
      have hbase : xb ≤ xT + xD := by norm_num [xb, xT, xD, eta]
      linarith
    have hphys : D.r u i l ≤ sc (xT + d) N := hr.trans (hle hxd)
    have hscale : sc xT N * sc d N = sc (xT + d) N := (Real.rpow_add hp _ _).symm
    have herror (j : Fin N) (hj : S9.guard D j ≤ 2 * sc d N) :
        3 * sc xT N * S9.guard D j ≤ 6 * sc (xT + d) N := by
      refine (mul_le_mul_of_nonneg_left hj (mul_nonneg (by norm_num) (hsc _))).trans_eq ?_
      calc
        _ = 6 * (sc xT N * sc d N) := by ring
        _ = _ := by rw [hscale]
    have hbound : ‖(D.bar u i).1 - (D.bar u l).1‖ ≤ P.Lv N * sc (xT + d) N := by
      calc
        _ ≤ ‖(D.γ u i).1 - (D.bar u i).1‖ + D.r u i l + ‖(D.γ u l).1 - (D.bar u l).1‖ :=
          lngC_target_slow_triangle _ _ _ _
        _ ≤ 13 * sc (xT + d) N := by linarith only [hxi.trans (herror i hgi), hxl.trans (herror l hgl), hphys]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hsc _)
    by_cases hs : Sec D l <;> simpa [d, hs] using hbound

end ChaosF.Proofs
