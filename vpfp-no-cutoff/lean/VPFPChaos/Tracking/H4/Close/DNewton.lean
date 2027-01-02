module

public import VPFPChaos.Tracking.H4.Close.Defs
public import VPFPChaos.Tracking.H2.Force
public import VPFPChaos.Tracking.A1.PotentialGradient
public import VPFPChaos.Tracking.Support.SupportBasic

/-!
# The regularised force agrees with the H2 force away from the cut-off

For `‖x‖ ≥ N^{-4}`, the cut-off `trkH4c_eta` equals `1` on a neighbourhood of `x`, so the
regularised potential `trkH4c_gR` coincides near `x` with the A1 Newton potential `trkA1_g`
(with `a = trkH2_a N`). The second Newton identity `A = -∇g` then gives
`trkH4c_AR = trkH2_A` there.

Main declarations: `trkH4d_A_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- `trkH4_a` and `trkH2_a` have the same body. -/
lemma trkH4d_a_eq (N : ℕ) : trkH4_a N = trkH2_a N := rfl

/-- Positivity of the cut-off radius. -/
lemma trkH4d_rho_pos {N : ℕ} (hN : 2 ≤ N) : 0 < trkH4c_rho N := by
  unfold trkH4c_rho
  have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

/-- Near a point of norm larger than the cut-off radius, the regularised potential is the A1 potential. -/
lemma trkH4d_gR_eventually (φ : Pos → ℝ) {N : ℕ} (hN : 2 ≤ N) {x : Pos}
    (hx : trkH4c_rho N < ‖x‖) :
    trkH4c_gR φ N =ᶠ[nhds x] trkA1_g φ (trkH2_a N) := by
  have hρ := trkH4d_rho_pos hN
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  have hy' : trkH4c_rho N < ‖y‖ := hy
  have hη : trkH4c_eta (trkH4c_rho N) y = 1 := by
    unfold trkH4c_eta
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [hy', hρ]
  unfold trkH4c_gR
  rw [hη, one_mul, VPFPChaos.Tracking.Support.trkSupport_trkH4_g_eq_trkA1, trkH4d_a_eq]

/-- **Gap 4.** The regularised force equals the H2 force at points of norm at least `N^{-4}`. -/
theorem trkH4d_A_eq (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) (N : ℕ) (hN : 2 ≤ N) (x : Pos)
    (hx : (N : ℝ) ^ (-4 : ℝ) ≤ ‖x‖) :
    trkH4c_AR φ N x = trkH2_A φ (trkH2_a N) x := by
  have hρ := trkH4d_rho_pos hN
  have hN4 : 0 < (N : ℝ) ^ (-4 : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hxρ : trkH4c_rho N < ‖x‖ := by
    unfold trkH4c_rho
    linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hxρ
    linarith
  have hL : 0 < trkH2_L N := by
    unfold trkH2_L
    apply Real.log_pos
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_pos 1]
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 < trkH2_a N :=
    Real.rpow_pos_of_pos (div_pos (pow_pos hL 2) hNr) _
  have hA1 : VPFPChaos.Tracking.Interface.trkA1_Mollifier φ :=
    VPFPChaos.Tracking.H2.trkH2_mollifier_toA1 hφ
  have hgr : gradient (trkH4c_gR φ N) x = gradient (trkA1_g φ (trkH2_a N)) x := by
    unfold gradient
    rw [(trkH4d_gR_eventually φ hN hxρ).fderiv_eq]
  unfold trkH4c_AR
  rw [hgr, VPFPChaos.Tracking.H2.trkH2_A_eq_trkA1,
    VPFPChaos.Tracking.A1.trkA1_A_eq_neg_gradient hA1 ha x hx0]

end VPFPChaos.Tracking.H4.Close
