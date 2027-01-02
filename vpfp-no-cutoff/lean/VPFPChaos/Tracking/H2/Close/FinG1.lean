module

public import VPFPChaos.Tracking.H2.Close.FinA
public import VPFPChaos.Tracking.H2.Close.AsmRate
public import VPFPChaos.Tracking.H2.Close.StopChi
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux

/-!
# H2 closing, FinG1: pointwise bounds on the live set

On `{r < ζ}` the regularised configuration is separated, has bounded velocities and bounded
killing rate components (no bad event). These give the bounds on the drift, used for the
integrability of the Dynkin integrand.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- Before the stop, the regularised configuration is not bad (velocity, separation, rates). -/
theorem trkH2f_live {φ : Pos → ℝ} {m b M0 T : ℝ} {N n : ℕ} (hN0 : 0 < N) (hn : 0 < n)
    {ν : ℝ} (hν : 0 < ν) (p : Config n × Noise n) {r : ℝ} (hr : 0 ≤ r) {E : ℝ → Pos → Pos}
    (hlt : ENNReal.ofReal r < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p) :
    ¬ trkH2_bad φ m N b (trkH2c_Eclamp T E) (fun _ => trkH2a_R N n hN0 hn ν hν p r.toNNReal) r := by
  have hinit := trkH2c_init_of_lt (t := r.toNNReal) hN0 hn hν p hlt
  have hnb := trkH2c_notBad_of_lt (ρ := (N : ℝ) ^ (-4 : ℝ)) hN0 hn hν p.1 p.2 hinit hr hlt
  have e : trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) p.1 p.2 r
      = trkH2a_R N n hN0 hn ν hν p r.toNNReal := by
    have h := trkH2a_R_eq_X N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) p.1 p.2 r.toNNReal
    rw [Real.coe_toNNReal r hr] at h
    exact h
  unfold trkH2c_badAt at hnb
  rw [e] at hnb
  exact hnb

/-- The clamped and unclamped fields agree on `[0,T]`. -/
lemma trkH2f_c_clamp {φ : Pos → ℝ} {N n : ℕ} {T s : ℝ} {E : ℝ → Pos → Pos} (hs : s ∈ Icc (0 : ℝ) T)
    (Z : ℝ → Config n) (i : Fin n) :
    trkH2_c φ (trkH2_a N) N E Z s i = trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E) Z s i := by
  unfold trkH2_c trkH2_D trkH2c_Eclamp
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- The regularised force of a separated configuration: the `A`-kernel is bounded by `N^8`. -/
lemma trkH2f_A_le {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) {x : Pos}
    (hx : (N : ℝ) ^ (-4 : ℝ) ≤ ‖x‖) :
    ‖trkH2_A φ (trkH2_a N) x‖ ≤ (N : ℝ) ^ 8 := by
  have hφ' : trkH3_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  exact VPFPChaos.Tracking.H3Close.trkH3Close_A_norm_le hφ' hN hx

end VPFPChaos.Tracking.H2.Close
