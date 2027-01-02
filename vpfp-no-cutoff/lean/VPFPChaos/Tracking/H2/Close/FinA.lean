module

public import VPFPChaos.Tracking.H2.Close.FinA0
public import VPFPChaos.Tracking.H2.Close.FinB
public import VPFPChaos.Tracking.H2.Close.AsmRate2
public import VPFPChaos.Tracking.H2.Close.AsmTransfer
public import VPFPChaos.Tracking.H2.Close.DynTimeSurv

/-!
# H2 closing, FinA: the time-dependent Dynkin inequality for the weighted test

Application of `trkH2c_dynkin_surv_time` (with `k := n`) to the weighted test
`trkH2_weightedTest` on the regularised process; the bracket is written with `trkH2_forceN`
and the clamped rate `trkH2a_cQ`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- On `{q < ζ}` the Dynkin-stopped path is the regularised path. -/
lemma trkH2f_stop_eq {φ : Pos → ℝ} {m bz M0 T : ℝ} {N n : ℕ} {E : ℝ → Pos → Pos}
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    (p : Config n × Noise n) (q : ℝ≥0)
    (hq : (q : ℝ≥0∞) < trkH2c_zeta φ m N bz M0 T E (trkH2c_I N n hN0 hn ν hν) n
      ((N : ℝ) ^ (-4 : ℝ)) p) :
    (fun i : Fin n => trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
        (stopT (trkH2c_zeta φ m N bz M0 T E (trkH2c_I N n hN0 hn ν hν) n
          ((N : ℝ) ^ (-4 : ℝ)) p) q) (Fin.castLE (le_refl n) i))
      = trkH2a_R N n hN0 hn ν hν p q := by
  rw [stopT_of_lt hq]
  rfl

/-- The time-dependent Dynkin inequality for the weighted test, on the regularised process. -/
theorem trkH2f_dynkin {φ : Pos → ℝ} {m bz M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos} (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (htT : t ≤ T) (ht : 0 < t) {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} (hB : trkH2_Backward ν t E u Gfun) {α : ℝ} {k : ℕ} (hk : k ≤ n)
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) {C₀ : ℝ} (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    ∫ p, (if ENNReal.ofReal r < trkH2a_zeta φ m N bz M0 T E n hN0 hn ν hν p then
        Real.exp (-(trkH2a_A φ m N bz M0 T E n hN0 hn ν hν Gfun α t r p)) *
          trkH2_weightedTest (n := n) hk ψ u mfun t α r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)
        else 0) ∂(sampleLaw n fIn W)
      ≤ ∫ p, (if ENNReal.ofReal s < trkH2a_zeta φ m N bz M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N bz M0 T E n hN0 hn ν hν Gfun α t s p)) *
            trkH2_weightedTest (n := n) hk ψ u mfun t α s (trkH2a_R N n hN0 hn ν hν p s.toNNReal)
          else 0) ∂(sampleLaw n fIn W)
        + ∫ p, (∫ q in s..r, (if live (trkH2a_zeta φ m N bz M0 T E n hN0 hn ν hν p) q then
            Real.exp (-(trkH2a_A φ m N bz M0 T E n hN0 hn ν hν Gfun α t q p)) *
              (genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α q)
                  (trkH2a_R N n hN0 hn ν hν p q.toNNReal)
                  (fun i : Fin n => trkH2_forceN N (trkH2a_R N n hN0 hn ν hν p q.toNNReal) i)
                + trkH2a_dPsi hk ψ ν E u mfun t α q (trkH2a_R N n hN0 hn ν hν p q.toNNReal)
                - trkH2a_cQ φ m N bz M0 T E n hN0 hn ν hν Gfun α t q.toNNReal p
                  * trkH2_weightedTest (n := n) hk ψ u mfun t α q
                      (trkH2a_R N n hN0 hn ν hν p q.toNNReal))
            else 0)) ∂(sampleLaw n fIn W) := by
  obtain ⟨⟨C, hS⟩, _⟩ := trkH2c_stopped_system (m := m) (b := bz) (M0 := M0) (T := T) hφ hN hE
    hN0 hn hν hT fIn W hW Z hsol
  obtain ⟨Cc, hCc0, hcb, hcm, hAad⟩ := trkH2a_rate_facts (m := m) (b := bz) (M0 := M0) (T := T)
    hφ hN hE hN0 hn hν hB ht htT α (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW
  obtain ⟨hd, hdc, L, hL⟩ := trkH2a_time hk hψ hψc hE hB ht mfun α C₀ (N : ℝ) hEb
  have hcont := trkH2a_weightedTest_continuousOn hk hψ.continuous hB mfun α
  have hgenK := trkH2a_genK_cont hk hψ hE hB ht mfun α
  obtain ⟨K, hK⟩ := trkH2a_test_C3 hk hψ hψc hB mfun α
  have hr0 : 0 ≤ r := hs.trans hsr
  have hnn : ∀ q : ℝ≥0, q ≤ t.toNNReal → (q : ℝ) ≤ t := fun q hq =>
    (NNReal.coe_le_coe.2 hq).trans_eq (Real.coe_toNNReal t ht.le)
  have hDyn := trkH2c_dynkin_surv_time (k := n) (N := n) (hk := le_refl n) (σ := ν)
    (ν := Measure.pi fun _ : Fin n => initialMeasure fIn) hW hS hν.le hCc0 hcm hcb
    (A := fun q p => trkH2a_A φ m N bz M0 T E n hN0 hn ν hν Gfun α t (q : ℝ) p)
    (fun _ _ => rfl) hAad
    (Ψ := fun q z => trkH2_weightedTest (n := n) hk ψ u mfun t α (q : ℝ) z)
    (Ψ' := fun q z => trkH2a_dPsi hk ψ ν E u mfun t α (q : ℝ) z)
    (t := t.toNNReal)
    (fun q z _ => mul_nonneg (hψ0 _) (Real.exp_nonneg _))
    (fun q hq => hK (q : ℝ) ⟨NNReal.coe_nonneg q, hnn q hq⟩)
    (fun q hq z hz => hL (q : ℝ) ⟨NNReal.coe_nonneg q, hnn q hq⟩ z hz)
    (by
      have hf : Continuous fun p : ℝ≥0 × (Fin n → Phase) => ((p.1 : ℝ), p.2) := by fun_prop
      refine hdc.comp (f := fun p : ℝ≥0 × (Fin n → Phase) => ((p.1 : ℝ), p.2))
        (s := Iic t.toNNReal ×ˢ univ) hf.continuousOn ?_
      intro p hp
      exact ⟨⟨NNReal.coe_nonneg _, hnn _ hp.1⟩, mem_univ _⟩)
    (by
      have hf : Continuous fun p : ℝ≥0 × (Fin n → Phase) × (Fin n → Pos) =>
          ((p.1 : ℝ), p.2.1, p.2.2) := by fun_prop
      refine hgenK.comp (f := fun p : ℝ≥0 × (Fin n → Phase) × (Fin n → Pos) =>
        ((p.1 : ℝ), p.2.1, p.2.2)) (s := Iic t.toNNReal ×ˢ univ ×ˢ univ) hf.continuousOn ?_
      intro p hp
      exact ⟨⟨NNReal.coe_nonneg _, hnn _ hp.1⟩, mem_univ _, mem_univ _⟩)
    (by
      intro q₁ q₂ z h12 h2t
      refine Eq.trans (trkH2f_ftc (hk := hk) mfun α hd hcont hdc (NNReal.coe_nonneg q₁)
        (NNReal.coe_le_coe.2 h12) (hnn q₂ h2t) z) ?_
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le (NNReal.coe_le_coe.2 h12)] at hq
      show _ = trkH2a_dPsi hk ψ ν E u mfun t α (q.toNNReal : ℝ) z
      rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg q₁).trans hq.1)])
    (Real.toNNReal_le_toNNReal hsr) (Real.toNNReal_le_toNNReal hrt)
  refine (le_of_eq ?_).trans (hDyn.trans (le_of_eq ?_))
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [ENNReal.ofReal, Real.coe_toNNReal _ hr0, trkH2a_zeta]
    by_cases h : (r.toNNReal : ℝ≥0∞) < trkH2c_zeta φ m N bz M0 T E
        (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
    · simp only [h, ↓reduceIte, trkH2f_stop_eq hN0 hn hν p r.toNNReal h]
    · simp only [h, ↓reduceIte]
  · congr 1
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [ENNReal.ofReal, Real.coe_toNNReal _ hs, trkH2a_zeta]
      by_cases h : (s.toNNReal : ℝ≥0∞) < trkH2c_zeta φ m N bz M0 T E
          (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
      · simp only [h, ↓reduceIte, trkH2f_stop_eq hN0 hn hν p s.toNNReal h]
      · simp only [h, ↓reduceIte]
    · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Real.coe_toNNReal _ hs, Real.coe_toNNReal _ hr0, trkH2a_zeta]
      refine intervalIntegral.integral_congr (fun q hq => ?_)
      rw [uIcc_of_le hsr] at hq
      have hq0 : 0 ≤ q := hs.trans hq.1
      simp only [Real.coe_toNNReal _ hq0, live]
      by_cases h : (q.toNNReal : ℝ≥0∞) < trkH2c_zeta φ m N bz M0 T E
          (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
      · have hb : (fun i : Fin n => trkH2_forceN N (trkH2a_R N n hN0 hn ν hν p q.toNNReal) i)
            = fun i : Fin n => forceKt (regKernel (trkH2c_I N n hN0 hn ν hν) ((N : ℝ) ^ (-4 : ℝ))) n
              (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p q.toNNReal)
              (Fin.castLE (le_refl n) i) := by
          funext i
          exact (trkH2f_force_eq hN0 hn hν (trkH2c_isSep_zr hN0 hn hν p h) (Fin.castLE (le_refl n) i)).symm
        simp only [h, ↓reduceIte, trkH2f_stop_eq hN0 hn hν p q.toNNReal h, hb]
      · simp only [h, ↓reduceIte]

end VPFPChaos.Tracking.H2.Close
