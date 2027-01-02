module

public import VPFPChaos.Tracking.H2.Close.StopChi3
public import VPFPChaos.Tracking.F1.ScaledBasic

/-!
# H2 closing, step B7: the stopped system of the H2 solution

The regularised process stopped at `ζ` is a `StoppedSys` (`stoppedSys_of_regProcess`), and on
`[0,T]` the indicator of the survival `1_{t<τ}` of `trkH2_chi` equals `1_{ofReal t < ζ}` a.e.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- Without the initial restriction the stopping time vanishes. -/
lemma trkH2c_zeta_eq_zero_of_not_init {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos}
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (p : Samp (Config n) n)
    (h : ¬ trkH2_initOK N M0 (fun i : Fin n => (p.1 i).1)) :
    trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p = 0 := by
  apply le_antisymm ?_ zero_le
  have hmem : trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) 0 p ∈
      trkH2c_Sset φ m N b M0 T E n p.1 := by
    unfold trkH2c_Sset
    rw [if_neg h]
    exact Set.mem_univ _
  unfold trkH2c_zeta
  exact (iInf₂_le (0 : ℝ≥0) hmem).trans_eq (by simp)

/-- Before the stop the initial restriction holds. -/
lemma trkH2c_init_of_lt {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos}
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (p : Samp (Config n) n)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p) :
    trkH2_initOK N M0 (fun i : Fin n => (p.1 i).1) := by
  by_contra h
  rw [trkH2c_zeta_eq_zero_of_not_init hN0 hn hν p h] at ht
  exact absurd ht (not_lt.2 zero_le)

/-- Before the stop the regularised path is outside the bad set. -/
lemma trkH2c_notBad_zr {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos}
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (p : Samp (Config n) n)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p) :
    ¬ trkH2c_badAt φ m N b T E (t : ℝ) (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p t) := by
  intro hb
  have hinit := trkH2c_init_of_lt hN0 hn hν p ht
  have hmem : trkH2c_Zc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) t p ∈
      trkH2c_Sset φ m N b M0 T E n p.1 := by
    unfold trkH2c_Sset
    rw [if_pos hinit]
    exact hb
  have hle : trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p ≤ (t : ℝ≥0∞) := iInf₂_le t hmem
  exact (not_lt.2 hle) ht

/-- The regularised path is separated by `N^{-4}` before the stop, in the form `IsSep`. -/
lemma trkH2c_isSep_zr {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos}
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (p : Samp (Config n) n)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p) :
    IsSep (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ))
      (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p t) := by
  intro i j hij y hy
  have hy0 : y = 0 := by
    have hy' : y ∈ Geometry.whole.periods := hy
    simpa [Geometry.periods] using hy'
  rw [hy0, sub_zero]
  exact trkH2c_sep_of_not_bad (trkH2c_notBad_zr hN0 hn hν p ht) i j hij

/-- The stopped system of the regularised path, with the fixed stop `ζ` (step B, first part). -/
theorem trkH2c_stoppedSys {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {m b M0 T : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {μ : Measure (Config n)} [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    ∃ C : ℝ, StoppedSys (le_refl n) ν μ W
      (trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)))
      (fun t p i => trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
        (stopT (trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) p) t) (Fin.castLE (le_refl n) i))
      (fun t p i => if (t : ℝ≥0∞) < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) p then
          forceKt (regKernel (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ))) n
            (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p t)
            (Fin.castLE (le_refl n) i)
        else 0)
      C (N : ℝ) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hZr : IsRegProcess (regKernel (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ))) id
      (trkH2c_I N n hN0 hn ν hν).σ μ W
      (fun t p => trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p t) :=
    trkX2_regSolProc_isRegProcess _ hρ μ W hW measurable_id
  obtain ⟨C, hC⟩ := stoppedSys_of_regProcess (trkH2c_I N n hN0 hn ν hν)
    (regKernel_isRegKernel _ hρ) hW hZr (le_refl n)
    (trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)))
    (trkH2c_zeta_isStopTime hφ hN m b M0 T hE (trkH2c_I N n hN0 hn ν hν) hρ μ W hW)
    (fun p t ht => trkH2c_isSep_zr hN0 hn hν p ht) (N : ℝ) (Nat.cast_nonneg N)
    (fun p t ht i => le_of_lt (trkH2c_vel_of_not_bad (trkH2c_notBad_zr hN0 hn hν p ht) i))
  exact ⟨C, hC⟩

/-- Before the stop the true solution is the regularised path (pointwise form). -/
lemma trkH2c_eq_of_lt {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hsol : trkH2_IsSolN N ν T z0 w Z) (hw0 : ∀ i, noiseAt (w i) 0 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hlt : ENNReal.ofReal t < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) (z0, w)) :
    Z t = trkH2c_R N n hN0 hn ν hν ((N : ℝ) ^ (-4 : ℝ)) z0 w t := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hinit : trkH2_initOK N M0 (fun i : Fin n => (z0 i).1) :=
    trkH2c_init_of_lt hN0 hn hν (z0, w) (t := t.toNNReal) hlt
  exact trkH2c_eq_regSol hN0 hn hν hρ z0 w hsol hw0 ht (fun r hr i j hij =>
    trkH2c_sep_of_not_bad (trkH2c_notBad_of_lt hN0 hn hν z0 w hinit hr.1
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.2) hlt)) i j hij)

/-- **Step B.** For the H2 solutions under `sampleLaw`: the stopped system with stop `ζ`, and
almost surely, for every `t ∈ [0,T]`, the survival indicator `trkH2_chi` equals
`1_{ofReal t < ζ}`, and before the stop the path is the regularised one. -/
theorem trkH2c_stopped_system {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ}
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    (∃ C : ℝ, StoppedSys (le_refl n) ν (Measure.pi fun _ : Fin n => initialMeasure fIn) W
      (trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)))
      (fun t p i => trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
        (stopT (trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) p) t) (Fin.castLE (le_refl n) i))
      (fun t p i => if (t : ℝ≥0∞) < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) p then
          forceKt (regKernel (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ))) n
            (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p t)
            (Fin.castLE (le_refl n) i)
        else 0)
      C (N : ℝ)) ∧
    ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ t ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) t = 1 ↔
        ENNReal.ofReal t < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) ω) ∧
      (ENNReal.ofReal t < trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) ω →
        Z ω t = trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) ω t.toNNReal) := by
  refine ⟨trkH2c_stoppedSys hφ hN hE hN0 hn hν W hW, ?_⟩
  filter_upwards [hsol, VPFPChaos.Tracking.F1.trkF1_ae_noise_zero fIn W hW n] with ω hω hw
  intro t ht
  have hchi := trkH2c_chi_iff (m := m) (b := b) (M0 := M0) hφ hN hE hN0 hn hν hT hω hw ht
  refine ⟨?_, ?_⟩
  · unfold trkH2_chi
    by_cases h : t < trkH2_tau φ m N b M0 T E (Z ω)
    · simp only [h, if_true, true_iff]
      exact hchi.1 h
    · simp only [h, if_false]
      exact ⟨fun h1 => absurd h1 zero_ne_one, fun h1 => absurd (hchi.2 h1) h⟩
  · intro hlt
    have hZt := trkH2c_eq_of_lt hφ hN hN0 hn hν hω hw ht hlt
    rw [hZt]
    unfold trkX2_regSolProc trkH2c_R
    simp only [Real.coe_toNNReal t ht.1]
    rfl

end VPFPChaos.Tracking.H2.Close
