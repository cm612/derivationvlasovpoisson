module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.Proofs.RegBasicSum

/-! # The block budget for charged exterior impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3

/-- The mixed and displaced impulses at the end of a valid block are
controlled by the block allowance times its nominal length. -/
theorem out_group_total {N : ℕ} (hN : 2 ≤ N) (R : Run N) (E : Env)
    (Z : ℝ → Config N) (te : ℝ) {pad Cf cf : ℝ} {r : RunConst} (hr : r.Pos)
    (hv : R.Valid E Z te pad Cf cf r) (l : ℕ) (hl : l < nSteps (blockLen E.T N) te) :
    let D := R.block E Z te l
    let H := R.H l
    H.extU D H.len D.tf + H.displacedImpulse D D.tf ≤ 3 * r.C * (R.k * scBigH N) := by
  intro D H
  obtain ⟨hR, hHist, hcard, hY, hreg⟩ := hv l hl
  have ht : 0 ≤ D.tf := hR.physical.range.1
  have hcur : H.Current D H.len D.tf :=
    ⟨le_rfl, ht, le_rfl, fun i hi => (hHist.range i hi).2, fun hi => (lt_irrefl _ hi).elim⟩
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : 0 ≤ R.k := le_trans (by unfold likelihoodScale; positivity : 0 ≤ likelihoodScale N) hR.k_low
  have hdecay : (N : ℝ) ^ (-r.c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hr.2.2.2.le)
  have hmin : 0 ≤ min (scBigH N) (scds N) := by
    apply le_min <;> simp only [scBigH, scds, powScale] <;> positivity
  have hY' : H.Y D D.tf ≤ R.k * scBigH N := by
    calc
      _ ≤ (N : ℝ) ^ (-r.c) * R.k * min (scBigH N) (scds N) := hY
      _ ≤ 1 * R.k * scBigH N :=
        mul_le_mul (mul_le_mul_of_nonneg_right hdecay hk) (min_le_left _ _) hmin (by positivity)
      _ = _ := by rw [one_mul]
  have hscale : sc eH N = scBigH N := by unfold scBigH powScale sc eH; norm_num
  have hExtB : 0 ≤ H.extB D D.tf :=
    intervalIntegral.integral_nonneg ht fun u _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j
  have hExt : H.extU D H.len D.tf ≤ r.C * (R.k * scBigH N + H.Y D D.tf) := by
    have hraw := hreg.exterior H.len D.tf hcur hcard
    rw [hscale] at hraw
    exact (le_add_of_nonneg_left hExtB).trans hraw
  have hDisp := hreg.displaced D.tf ⟨ht, le_rfl⟩
  calc
    _ ≤ r.C * (R.k * scBigH N + H.Y D D.tf) + r.C * H.Y D D.tf := add_le_add hExt hDisp
    _ ≤ r.C * (R.k * scBigH N + R.k * scBigH N) + r.C * (R.k * scBigH N) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hY') hr.2.2.1.le)
        (mul_le_mul_of_nonneg_left hY' hr.2.2.1.le)
    _ = _ := by ring

end ChaosF.Proofs
