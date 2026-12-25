module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.LngBExtCover
public import ChaosF.Section9.Proofs.LngBExtFar

/-! # Part F, Section 9: far exterior force on a long window (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb)
open S9 Set MeasureTheory

theorem lngB_ext_far_window (pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) {N : ℕ} (hN : 2 ≤ N)
    (E : Env) (hζ : Cutoff E.ζ) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ)
    (D : Block N) (hov : Over pad Cf cf r E R Z te g D)
    (hsmall : (N : ℝ) ^ (-10 : ℝ) ≤ blockLen E.T N) (i : Fin N) (s : ℝ) (hs : s ∈ Icc 0 D.tf) :
    (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < D.r u j i),
        D.F u j i) ≤ 2 * r.CR * (s + 2 * blockLen E.T N) := by
  let L := blockLen E.T N
  let a := startOf (longLen E.T N) g
  let b := endOf (longLen E.T N) te g
  let F := fun u => ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < ‖(Z u j).1 - (Z u i).1‖),
    charge N * ‖E.K N ((Z u j).1 - (Z u i).1)‖
  have htf : D.tf = b - a := congrArg Block.tf hov.eq
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < L := (Real.rpow_pos_of_pos hn (-10)).trans_le hsmall
  have hCR : 0 ≤ r.CR := zero_le_one.trans hr.1
  have ha : 0 ≤ a := by
    change 0 ≤ (g : ℝ) * ((longN E.T N : ℝ) * L)
    positivity
  have hb : a + s ≤ te := by
    have hb' : b ≤ te := min_le_right _ _
    rw [htf] at hs
    linarith [hs.2]
  have hF (u : ℝ) (_hu : u ∈ Icc 0 te) : 0 ≤ F u := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (norm_nonneg _)
    unfold charge
    positivity
  have hblk (l : ℕ) (hl : l < nSteps L te) : (∫ u in startOf L l..endOf L te l, F u) ≤
      (2 * r.CR) * L := by
    refine (lngB_ext_far pad Cf cf r hr hN E R Z te hov.good hov.valid l hl i).trans ?_
    change r.CR * (L + (N : ℝ) ^ (-10 : ℝ)) ≤ (2 * r.CR) * L
    calc
      _ ≤ r.CR * (L + L) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hCR
      _ = _ := by ring
  have h := lngB_ext_cover L te a (a + s) (2 * r.CR) hL (by positivity) ha
    (le_add_of_nonneg_right hs.1) hb F hF
    (lngB_ext_far_integrable hN E hζ Z hov.sol hov.te_mem i) hblk
  have hshift :
      (∫ u in (0 : ℝ)..s, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < D.r u j i),
        D.F u j i) = ∫ u in a..a+s, F u := by
    rw [hov.eq]
    change (∫ u in (0 : ℝ)..s, F (a + u)) = ∫ u in a..a+s, F u
    rw [intervalIntegral.integral_comp_add_left, add_zero]
  rw [hshift]
  exact h.trans_eq (by ring)

#print axioms lngB_ext_far_window

end ChaosF.Proofs
