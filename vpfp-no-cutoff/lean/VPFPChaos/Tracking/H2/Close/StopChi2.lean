module

public import VPFPChaos.Tracking.H2.Close.StopChi
public import VPFPChaos.Infra.ODE.RegFlow
public import VPFPChaos.Infra.ODE.Measurability

/-!
# H2 closing, step B5: the indicator `1_{t<τ}` equals `1_{ofReal t < ζ}`

The stopping time of `trkH2_tau` (read on the true solution) coincides with the hitting time
`ζ` on `[0,T]`: the bad set is attained at `ζ`, and `Z = R` at `ζ` by continuity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The bad predicate of a path at a time, once the configuration there is fixed. -/
lemma trkH2c_bad_iff_badAt {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {Z : ℝ → Config n} {t : ℝ} {z : Config n} (ht : t ∈ Icc (0 : ℝ) T)
    (hZ : Z t = z) :
    trkH2_bad φ m N b E Z t ↔ trkH2c_badAt φ m N b T E t z := by
  rw [trkH2c_bad_congr φ m N b T E Z ht]
  have h1 : trkH2_bad φ m N b (trkH2c_Eclamp T E) Z t ↔
      trkH2_bad φ m N b (trkH2c_Eclamp T E) (fun _ => Z t) t := Iff.rfl
  rw [h1, hZ]
  rfl

/-- The space-time path is continuous in the time variable. -/
lemma trkH2c_Zc_cont {N : ℕ} {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {ρ : ℝ} (hρ : 0 < ρ) (z0 : Config n) (w : Noise n) :
    Continuous fun x : ℝ≥0 => trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ρ x (z0, w) := by
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := n) (trkH2c_I N n hN0 hn ν hν) hρ
  unfold trkH2c_Zc trkX2_regSolProc
  exact NNReal.continuous_coe.prodMk (continuous_pi fun i =>
    (continuous_apply i).comp ((regSol_continuous hL _ w z0).comp NNReal.continuous_coe))

/-- The attained hitting time: `ζ = ↑a` with `a ∈ [0,T]` and the space-time bad set at `(a, R a)`.
Requires `ζ ≤ ofReal T`. -/
lemma trkH2c_attained {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {m b M0 T : ℝ} (hT : 0 ≤ T) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (z0 : Config n) (w : Noise n)
    (hinit : trkH2_initOK N M0 (fun i : Fin n => (z0 i).1))
    (hle : trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ))
      (z0, w) ≤ ENNReal.ofReal T) :
    ∃ a : ℝ≥0, trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ))
        (z0, w) = (a : ℝ≥0∞) ∧ (a : ℝ) ≤ T ∧
      trkH2c_badAt φ m N b T E (a : ℝ) (trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) z0 w a) := by
  set ζ := trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ))
    (z0, w) with hζ
  set K : Set ℝ≥0 := {x : ℝ≥0 | trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) x
    (z0, w) ∈ trkH2c_Sset φ m N b M0 T E n z0} with hK
  have hKcl : IsClosed K :=
    (trkH2c_Sset_isClosed hφ hN m b M0 hE n z0).preimage (trkH2c_Zc_cont hN0 hn hν
      (Real.rpow_pos_of_pos (by exact_mod_cast hN0) _) z0 w)
  have hne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have htop : ζ = ⊤ := by
      rw [hζ]
      unfold trkH2c_zeta
      simp only [iInf_eq_top]
      intro x hx
      have hx' : x ∈ K := hx
      rw [hne] at hx'
      exact absurd hx' (Set.notMem_empty x)
    rw [htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  have ha0 : sInf K ∈ K := hKcl.csInf_mem hne (OrderBot.bddBelow K)
  have hζeq : ζ = ((sInf K : ℝ≥0) : ℝ≥0∞) := by
    apply le_antisymm
    · exact iInf₂_le (sInf K) ha0
    · exact le_iInf₂ fun x hx => ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow K) hx)
  refine ⟨sInf K, hζeq, ?_, ?_⟩
  · have h1 : ENNReal.ofReal ((sInf K : ℝ≥0) : ℝ) ≤ ENNReal.ofReal T := by
      rw [ENNReal.ofReal_coe_nnreal, ← hζeq]
      exact hle
    exact (ENNReal.ofReal_le_ofReal_iff hT).1 h1
  · have h1 : trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) (sInf K) (z0, w) =
        (((sInf K : ℝ≥0) : ℝ), trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) z0 w
          ((sInf K : ℝ≥0) : ℝ)) := by
      unfold trkH2c_Zc trkX2_regSolProc trkH2c_R
      rfl
    have h2 : trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) (sInf K) (z0, w) ∈
        trkH2c_Sset φ m N b M0 T E n z0 := ha0
    unfold trkH2c_Sset at h2
    rw [if_pos hinit, h1] at h2
    exact h2

end VPFPChaos.Tracking.H2.Close
