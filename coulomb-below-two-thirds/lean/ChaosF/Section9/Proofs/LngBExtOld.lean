module

public import ChaosF.Section4.FrameDefs

/-! # Part F, Section 9: exterior impulse of an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eH)
open MeasureTheory Set Classical

theorem lngB_ext_old {N : ℕ} (hN : 2 ≤ N) (pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ)
    (hR : R.Valid E Z te pad Cf cf r) (l : ℕ) (hl : l < nSteps (blockLen E.T N) te) :
    (∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l,
      ∑ i ∈ R.U E Z te l, ∑ j ∈ Finset.univ.filter (fun j => j ∉ R.U E Z te l),
        charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) ≤
      2 * r.C * (r.CR * likelihoodScale N * scBigH N) := by
  let D := R.block E Z te l
  let H := R.H l
  let U := R.U E Z te l
  obtain ⟨hReady, hh, hcard, hY, hreg⟩ := hR l hl
  have hD : D.Physical E.T pad E.f := hReady.physical
  have ht : H.Current D H.len D.tf :=
    ⟨le_rfl, hD.range.1, le_rfl, fun j hj => (hh.range j hj).2, fun hj => (lt_irrefl _ hj).elim⟩
  have hbudget : H.extB D D.tf + H.extU D H.len D.tf ≤ r.C * (D.k * sc eH N + H.Y D D.tf) :=
    hreg.exterior H.len D.tf ht hcard
  have hB : 0 ≤ H.extB D D.tf := by
    unfold Entries.extB
    refine intervalIntegral.integral_nonneg_of_forall hD.range.1 fun u =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold Block.F Sparse.pairF charge
    positivity
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : 0 ≤ R.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hReady.k_low
  have hH : sc eH N = scBigH N := by norm_num [scBigH, powScale, sc, eH]
  have hH0 : 0 ≤ scBigH N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hpow : (N : ℝ) ^ (-r.c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hr.2.2.2.le)
  have hy : H.Y D D.tf ≤ R.k * scBigH N := by
    refine hY.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hk hpow) hH0
  let a := startOf (blockLen E.T N) l
  let b := endOf (blockLen E.T N) te l
  let F := fun u => ∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U),
    charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖
  have hshift : H.extU D H.len D.tf = ∫ u in a..b, F u := by
    change (∫ u in (0 : ℝ)..(b - a), F (a + u)) = ∫ u in a..b, F u
    rw [intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring]
  change (∫ u in a..b, F u) ≤ _
  rw [← hshift]
  calc
    _ ≤ H.extB D D.tf + H.extU D H.len D.tf := le_add_of_nonneg_left hB
    _ ≤ r.C * (D.k * sc eH N + H.Y D D.tf) := hbudget
    _ ≤ r.C * (R.k * scBigH N + R.k * scBigH N) := by
      rw [hH]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hy) hr.2.2.1.le
    _ = 2 * r.C * (R.k * scBigH N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hReady.k_up hH0) (by
      have hc := hr.2.2.1
      positivity)

#print axioms lngB_ext_old

end ChaosF.Proofs
