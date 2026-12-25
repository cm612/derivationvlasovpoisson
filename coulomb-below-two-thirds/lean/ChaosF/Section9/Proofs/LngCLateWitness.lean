module

public import ChaosF.Section9.Proofs.LngCLateSlow
public import ChaosF.Section9.Proofs.LngCPartNum

/-! Launch-witness counts at the speed of a late contact. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc live)
open S9 Set Classical

theorem lngC_late_margin {y x : ℝ} (hy : y ∈ Icc xe xD) (hx : x ∈ Icc 0 (-xVp y)) :
    x ≤ -xVd ∧ x ≤ -xr ∧ 1/20000 ≤ 261/1000+y-x-100*lngC_part_δ ∧
    2*(1+3*xT+2*xD)+4*xVd-xchi+(-x+2*lngC_part_δ)+2*lngC_part_δ ≤
      261/1000+y-x-100*lngC_part_δ := by
  obtain ⟨hy₁, hy₂⟩ := hy
  obtain ⟨hx₁, hx₂⟩ := hx
  norm_num [xVp, lev, xVd, xr, xT, xD, xe, xchi, xDd, xf, xs, lngC_part_δ, eta] at hy₁ hy₂ hx₂ ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem lngC_late_witness {N : ℕ} (hN : 2≤N) (habs : 2 ≤ sc lngC_part_δ N)
    {P : Pm} (hm : 2 ≤ P.m) (hk : P.κ ≤ lngC_part_δ) {D : S3.Block N}
    (hs : SourceTests P D) (hb : ∀ i, ‖D.γ 0 i‖ ≤ (N:ℝ)^2)
    (i : Fin N) {y x : ℝ} (hy : y ∈ Icc xe xD) (hx : x ∈ Icc 0 (-xVp y)) :
    let U := sc (-x+2*lngC_part_δ) N
    sc xVd N ≤ U ∧
      (((live D.O fun l => ¬ Sec D l).filter fun l =>
        Near D (D.γ 0 i) (P.Lv N*sc (xT+xD) N) (P.Lv N*U) l ∧ lngC_LateWitness P D l).card:ℝ) ≤
        sc (261/1000+y-x-100*lngC_part_δ) N := by
  intro U
  let E := 2*(1+3*xT+2*xD)+4*xVd-xchi
  let d := lngC_part_δ
  let q := -x+2*d
  let s := 261/1000+y-x-100*d
  obtain ⟨hv, _, hlo, hgap⟩ := lngC_late_margin hy hx
  have hN₁ : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  have hm' : (2:ℝ) ≤ P.m := by exact_mod_cast hm
  have hu : sc xVd N ≤ U := dps_sc_mono hN₁ (by
    change xVd ≤ q
    unfold q
    linarith [lngC_part_δ_pos])
  have hu' : U ≤ (N:ℝ)^P.m := by
    rw [← Real.rpow_natCast]
    apply dps_sc_mono hN₁
    change q ≤ P.m
    norm_num [q, d, lngC_part_δ, eta]
    linarith [hx.1]
  have hbox : ‖D.γ 0 i‖ ≤ (N:ℝ)^P.m := (hb i).trans (pow_le_pow_right₀ hNr hm)
  refine ⟨hu, ?_⟩
  have h := hs.witness (D.γ 0 i) hbox U ⟨hu, hu'⟩
  have hU : 0 ≤ U := (dps_sc_pos hN _).le
  have hE := (dps_sc_pos hN E).le
  have hmin : U * min 1 (U^3) ≤ U := mul_le_of_le_one_right hU (min_le_left _ _)
  refine le_trans (b := (N:ℝ)^P.κ * (1 + sc E N * (U * min 1 (U^3)))) ?_ ?_
  · refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans h
    intro j hj
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hj)
  ·
    calc
      _ ≤ sc P.κ N * (1 + sc E N * U) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin hE))
          (dps_sc_pos hN _).le
      _ ≤ sc d N * (1 + sc E N * U) :=
        mul_le_mul_of_nonneg_right (dps_sc_mono hN₁ hk) (by positivity)
      _ = sc d N + sc (E+q+d) N := by
        change sc d N * (1 + sc E N * sc q N) = _
        rw [mul_add, mul_one, lngC_part_mul hN E q, mul_comm (sc d N), lngC_part_mul hN]
      _ ≤ sc (s-d) N + sc (s-d) N := by
        refine add_le_add (dps_sc_mono hN₁ ?_) (dps_sc_mono hN₁ ?_)
        · have hd : 2*d ≤ 1/20000 := by norm_num [d, lngC_part_δ, eta]
          change d ≤ s-d
          apply le_sub_iff_add_le.mpr
          rw [← two_mul]
          exact hd.trans hlo
        · change E+q+d ≤ s-d
          linarith [show E + q + 2*d ≤ s from hgap]
      _ = 2 * sc (s-d) N := by ring
      _ ≤ _ := lngC_part_absorb hN (show 2 ≤ sc d N from habs) (show d+(s-d) ≤ s by linarith)

end ChaosF.Proofs
