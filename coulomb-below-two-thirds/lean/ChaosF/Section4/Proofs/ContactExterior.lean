module
public import ChaosF.Section4.Proofs.ContactWorkData

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S3
set_option backward.isDefEq.respectTransparency false

/-- Retain the sharper O(k H) bound from groups:ext, not merely the
O(k W) bound needed to supply Work.Data. -/
theorem contact_run_exterior (E : Env) (pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (N : ℕ) (hN : 2≤N) (Z : ℝ→Config N) (te : ℝ) (R : Run N)
    (hR : R.Valid E Z te pad Cf cf r) (l : ℕ) (hl : l<nSteps (blockLen E.T N) te) :
    let D := R.block E Z te l
    ∫ u in (0:ℝ)..D.tf,∑ i∈R.U E Z te l,‖Work.acc E.ζ D.ε (R.U E Z te l) (D.γ u) i‖
      ≤ 2*r.C*R.k*scBigH N := by
  intro D
  obtain ⟨hReady,hHist,hcard,hY,hRB⟩ := hR l hl
  have hcur : (R.H l).Current D (R.H l).len D.tf :=
    ⟨le_rfl,hReady.physical.range.1,le_rfl,fun i hi => (hHist.range i hi).2,fun hi => (lt_irrefl _ hi).elim⟩
  have ht : 0≤D.tf := hReady.physical.range.1
  have hx : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hk : 0≤R.k := le_trans (by unfold likelihoodScale; positivity : 0≤likelihoodScale N) hReady.k_low
  have hp : (N:ℝ)^(-r.c)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [hr.2.2.2])
  have hmin : 0≤min (scBigH N) (scds N) := by apply le_min <;> simp only [scBigH,scds,powScale] <;> positivity
  have hY' : (R.H l).Y D D.tf≤R.k*scBigH N := by
    calc
      _ ≤ (N:ℝ)^(-r.c)*R.k*min (scBigH N) (scds N) := hY
      _ ≤ 1*R.k*scBigH N := mul_le_mul (mul_le_mul_of_nonneg_right hp hk) (min_le_left _ _) hmin (by positivity)
      _ = _ := by ring
  have hHs : scBigH N = sc eH N := by unfold scBigH powScale sc eH; norm_num
  have hbd := hRB.exterior (R.H l).len D.tf hcur hcard
  have hbdB := (mk_ext_bounds D (R.H l) hcur ht).1
  have hbdU : (R.H l).extU D (R.H l).len D.tf ≤ 2*r.C*R.k*scBigH N := by
    have h1 : r.C*(D.k*sc eH N+(R.H l).Y D D.tf) ≤ r.C*(2*(R.k*scBigH N)) := by
      rw [← hHs]
      change r.C*(R.k*scBigH N+(R.H l).Y D D.tf) ≤ _
      exact mul_le_mul_of_nonneg_left (by linarith) hr.2.2.1.le
    linarith [hbd,hbdB,h1]
  exact (mk_ext_int D hReady.physical hN (R.H l) (R.H l).len ht le_rfl).trans hbdU

end ChaosF.Proofs
