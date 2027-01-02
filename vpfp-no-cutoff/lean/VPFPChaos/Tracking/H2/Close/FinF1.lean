module

public import VPFPChaos.Tracking.H2.Close.FinF0
public import VPFPChaos.Tracking.H2.Close.FinB
public import VPFPChaos.Tracking.H2.Close.FinH
public import VPFPChaos.Tracking.H2.Close.AsmTime

/-!
# H2 closing, FinF1: the pointwise identity and the `genK` marginal term

On `[0,t]` the FinA integrand equals `trkH2f_Gen` of the sum of the three pieces (by FinB), and
the `genK` piece is the `hk`-marginal of the drift.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- The integrand of the Dynkin lemma in `trkH2f_dynkin` (FinA), as a function of `(q,p)`. -/
noncomputable def trkH2f_F (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (bz M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (Gfun : ℝ → Phase → Pos)
    (α t : ℝ) {k : ℕ} (hk : k ≤ n) (ψ : (Fin k → Phase) → ℝ) (u : ℝ → Phase → ℝ)
    (mfun : ℝ → ℝ) (q : ℝ) (p : Config n × Noise n) : ℝ :=
  if live (trkH2a_zeta φ m N bz M0 T E n hN0 hn ν hν p) q then
    Real.exp (-(trkH2a_A φ m N bz M0 T E n hN0 hn ν hν Gfun α t q p)) *
      (genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α q)
          (trkH2a_R N n hN0 hn ν hν p q.toNNReal)
          (fun i : Fin n => trkH2_forceN N (trkH2a_R N n hN0 hn ν hν p q.toNNReal) i)
        + trkH2a_dPsi hk ψ ν E u mfun t α q (trkH2a_R N n hN0 hn ν hν p q.toNNReal)
        - trkH2a_cQ φ m N bz M0 T E n hN0 hn ν hν Gfun α t q.toNNReal p
          * trkH2_weightedTest (n := n) hk ψ u mfun t α q
              (trkH2a_R N n hN0 hn ν hν p q.toNNReal))
  else 0

/-- The sum of the three pieces of the integrand on the configuration. -/
noncomputable def trkH2f_Htot (φ : Pos → ℝ) (N : ℕ) (ν : ℝ) (E : ℝ → Pos → Pos) {n k : ℕ}
    (hk : k ≤ n) (α : ℝ) (Gfun : ℝ → Phase → Pos) (ψ : (Fin k → Phase) → ℝ) :
    ℝ → (Fin n → Phase) → ℝ :=
  fun τ z => genK ν ψ (trkH2_sub hk z) (trkH2_drift φ (trkH2_a N) N E k τ (trkH2_sub hk z))
    + trkH2_fluxAt φ (trkH2_a N) N E hk τ ψ z
    + trkH2_psiPre hk ψ z * trkH2_sourceAt φ N ν E k hk α Gfun τ z

/-- The clamped rate at a live time in `[0,t]` is the regularised rate. -/
lemma trkH2f_cQ_rate {φ : Pos → ℝ} {m b M0 T : ℝ} {N n : ℕ} {E : ℝ → Pos → Pos}
    {ν t α q : ℝ} {Gfun : ℝ → Phase → Pos} (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (hq : q ∈ Icc (0 : ℝ) t) (p : Config n × Noise n)
    (hl : live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) q) :
    trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t q.toNNReal p
      = trkH2_rate φ N E Gfun α q (trkH2a_R N n hN0 hn ν hν p q.toNNReal) := by
  unfold trkH2a_cQ
  have hl' : (q.toNNReal : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p := hl
  rw [if_pos hl']
  have hmin : min q.toNNReal t.toNNReal = q.toNNReal :=
    min_eq_left (Real.toNNReal_le_toNNReal hq.2)
  rw [hmin, Real.coe_toNNReal q hq.1]

/-- On `[0,t]` the FinA integrand is the clamped functional of the three pieces. -/
lemma trkH2f_F_eq {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hk : k ≤ n)
    (hB : trkH2_Backward ν t E u Gfun) (ht : 0 < t)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hψc : HasCompactSupport ψ) (hT : t ≤ T) (mfun : ℝ → ℝ) (α : ℝ)
    {C₀ M : ℝ} (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) t) (p : Config n × Noise n) :
    trkH2f_F φ m N b M0 T E hN0 hn ν hν Gfun α t hk ψ u mfun q p
      = trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
          (trkH2f_Htot φ N ν E hk α Gfun ψ) q p := by
  have hqI : q ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hq
  rw [trkH2f_Gen_of_mem mfun hN0 hn hν _ hqI p]
  unfold trkH2f_F
  by_cases hl : ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p
  · have hl2 : live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) q := hl
    rw [if_pos hl2, if_pos hl]
    have hsep := trkH2c_isSep_zr (φ := φ) (m := m) (b := b) (M0 := M0) (T := T) (E := E) hN0 hn hν p
      (t := q.toNNReal) hl
    have hd := (trkH2a_time hk hψ hψc hE hB ht mfun α C₀ M hEb).1
    have hBr := trkH2f_bracket hφ hN hk hB hψ mfun α hq
      (trkH2a_R N n hN0 hn ν hν p q.toNNReal) (hd _ q hq)
    rw [trkH2f_cQ_rate hN0 hn hν hqI p hl2]
    congr 1
  · have hl2 : ¬ live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) q := hl
    rw [ite_eq_right_iff.mpr (fun h => absurd h hl2), ite_eq_right_iff.mpr (fun h => absurd h hl)]

end VPFPChaos.Tracking.H2.Close
