module

public import ChaosF.Section3.Proofs.EncTest3
public import ChaosF.Section3.Proofs.CpCapA
public import ChaosF.Section9.Proofs.LngCShellFlight

/-! A compact weight on transported boxes with a relative first derivative bound. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

noncomputable def lngC_slow_bump (L : ℝ) (z : Phase) : ℝ :=
  Real.exp (L * (ec_theta z - 1)) - Real.exp (-L)

noncomputable def lngC_slow_B (L w : ℝ) (c z : Phase) : ℝ :=
  lngC_slow_bump L (w⁻¹ • (z-c))

noncomputable def lngC_slow_G (L a w : ℝ) (c z : Phase) (s : ℝ) (v : Pos) : ℝ :=
  (lngC_slow_B L w c z + Real.exp (-L)) * L * ec_G a w c z s v

lemma lngC_slow_bump_range {L : ℝ} (hL : 0 ≤ L) (z : Phase) :
    0 ≤ lngC_slow_bump L z ∧ lngC_slow_bump L z + Real.exp (-L) ≤ 1 := by
  obtain ⟨h0,h1⟩ := ec_theta_range z
  unfold lngC_slow_bump
  rw [sub_add_cancel, sub_nonneg, Real.exp_le_exp, Real.exp_le_one_iff]
  constructor <;> nlinarith

lemma lngC_slow_bump_one {L : ℝ} (hL : 1 ≤ L) {z : Phase} (hz : ‖z‖ ≤ 5) :
    1 / 2 ≤ lngC_slow_bump L z := by
  rw [lngC_slow_bump, ec_theta_one hz, sub_self, mul_zero, Real.exp_zero, Real.exp_neg]
  have hp := Real.add_one_le_exp L
  have h2 : (Real.exp L)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma lngC_slow_B_zero {w : ℝ} (hw : 0 < w) {c z : Phase} (hz : 10*w < ‖z-c‖) (L : ℝ) :
    lngC_slow_B L w c z = 0 := by
  have h : 10 ≤ ‖w⁻¹ • (z-c)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,le_div_iff₀ hw]
    exact hz.le
  rw [lngC_slow_B, lngC_slow_bump, ec_theta_zero h]
  ring_nf

lemma lngC_slow_G_zero {w : ℝ} (hw : 0 < w) {c z : Phase} (hz : 10*w < ‖z-c‖)
    (L a s : ℝ) (v : Pos) : lngC_slow_G L a w c z s v = 0 := by
  rw [lngC_slow_G, ec_G_zero c z v hw hz, mul_zero]

lemma lngC_slow_bump_deriv {a w σ u : ℝ} {I : Set ℝ} {X V : ℝ → Pos} {v : Pos}
    (hX : HasDerivWithinAt X (V u) I u) (hV : HasDerivWithinAt V v I u)
    (L : ℝ) (c : Phase) :
    HasDerivWithinAt (fun y => lngC_slow_B L w c (Sparse.mark a σ y (X y, V y)))
      (lngC_slow_G L a w c (Sparse.mark a σ u (X u, V u)) (u-σ) v) I u := by
  have hs : HasDerivWithinAt (fun x => x-σ) 1 I u :=
    ((hasDerivAt_id u).sub_const σ).hasDerivWithinAt
  have hZ : HasDerivWithinAt (fun y => Sparse.mark a σ y (X y, V y))
      ((-((u-σ)/a) • v, v) : Phase) I u := by
    refine (((hX.sub (hs.smul hV)).const_smul a⁻¹).prodMk hV).congr_deriv ?_
    refine Prod.ext ?_ rfl
    simp only [one_smul]
    module
  have he := (ec_theta_contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivWithinAt u
    ((hZ.sub_const c).const_smul w⁻¹)
  have h := ((he.sub_const 1).const_mul L).exp.sub_const (Real.exp (-L))
  refine h.congr_deriv ?_
  simp only [lngC_slow_G,lngC_slow_B,lngC_slow_bump,sub_add_cancel,ec_G,mul_assoc]
  <;> rfl

lemma lngC_slow_G_bound {L C a w s : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C) (ha : 0 < a) (hw : 0 < w)
    (hs : s ∈ Icc 0 a) (c z : Phase) (v : Pos) :
    |lngC_slow_G L a w c z s v| ≤
      (lngC_slow_B L w c z + Real.exp (-L)) * L * (2 * C / w * ‖v‖) := by
  have hpos : 0 ≤ lngC_slow_B L w c z := (lngC_slow_bump_range hL _).1
  rw [lngC_slow_G,abs_mul,abs_of_nonneg (by positivity),← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ec_G_bound_one hC h c z v ha hw hs.1
    (by linarith [hs.2])) (by positivity)

end ChaosF.Proofs
