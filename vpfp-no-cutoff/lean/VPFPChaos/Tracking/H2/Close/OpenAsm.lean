module

public import VPFPChaos.Tracking.H2.Close.AsmDefs

/-!
# Open skeleton: assembly of `trkH2All` from the support lemmas Asm1-Asm5

Everything here is `sorry` on purpose: it fixes the statements of the support lemmas
and checks that the final assembly (`trkH2_all`, in `All.lean`) type-checks against them.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2
open VPFPChaos.Tracking

/-- Asm1: the weighted test is `C³` with bounded derivatives, uniformly for `s ∈ [0,t]`. -/
theorem trkH2a_test_C3 {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun) (mfun : ℝ → ℝ) (α : ℝ) :
    ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) t, IsC3b (trkH2_weightedTest (n := n) hk ψ u mfun t α s) K := by
  sorry

/-- Asm2: the PDE time derivative `trkH2a_dPsi` is the derivative of the weighted test on
`Ioo 0 t`, is continuous on the closed slab, and is bounded on velocities `≤ M`. -/
theorem trkH2a_time {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    {ν t : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (mfun : ℝ → ℝ) (α C₀ M : ℝ) (hEb : ∀ s ∈ Icc (0 : ℝ) t, ∀ x, ‖E s x‖ ≤ C₀) :
    (∀ z : Fin n → Phase, ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivAt (fun r => trkH2_weightedTest (n := n) hk ψ u mfun t α r z)
          (trkH2a_dPsi hk ψ ν E u mfun t α s z) s) ∧
    ContinuousOn (fun p : ℝ × (Fin n → Phase) => trkH2a_dPsi hk ψ ν E u mfun t α p.1 p.2)
      (Icc (0 : ℝ) t ×ˢ univ) ∧
    ∃ L : ℝ, ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Fin n → Phase, (∀ i, ‖(z i).2‖ ≤ M) →
      |trkH2a_dPsi hk ψ ν E u mfun t α s z| ≤ L := by
  sorry

/-- Asm3: joint continuity of the generator of the weighted test in `(time, configuration,
drift)` on the closed slab. -/
theorem trkH2a_genK_cont {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ν t : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (mfun : ℝ → ℝ) (α : ℝ) :
    ContinuousOn (fun p : ℝ × (Fin n → Phase) × (Fin n → Pos) =>
        genK ν (trkH2_weightedTest (n := n) hk ψ u mfun t α p.1) p.2.1 p.2.2)
      (Icc (0 : ℝ) t ×ˢ univ ×ˢ univ) := by
  sorry

/-- Asm4: the clamped killing rate `cQ` is bounded, jointly measurable, and its killing integral
`A_q` is adapted to the filtration. -/
theorem trkH2a_rate_facts {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {t : ℝ}
    (hB : trkH2_Backward ν t E u Gfun) (α : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧
      (∀ (q : ℝ≥0) (p : Config n × Noise n),
        |trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t q p| ≤ Cc) ∧
      Measurable (fun x : ℝ≥0 × (Config n × Noise n) =>
        trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t x.1 x.2) ∧
      (∀ s : ℝ≥0, Measurable[filt (U := Config n) (N := n) s]
        (fun p : Config n × Noise n => trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (s : ℝ) p)) := by
  sorry

/-- Asm5a (translation): integrals of `weight · H(Z_q)` against `sampleLaw` are the
regularised expectations on `{q < ζ}` with the killing factor `exp(-A_q)`. -/
theorem trkH2a_transfer {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (htT : t ≤ T) {k : ℕ} (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t)
    (H : (Fin n → Phase) → ℝ) :
    ∫ ω, trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t q ω * H (Z ω q)
        ∂(sampleLaw n fIn W)
      = ∫ p, (if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
            (Real.exp (α * trkH2_extPhi k u mfun t q
                (trkH2a_R N n hN0 hn ν hν p q.toNNReal)) *
              H (trkH2a_R N n hN0 hn ν hν p q.toNNReal))
        else 0) ∂(sampleLaw n fIn W) := by
  sorry

/-- Asm5b (disintegration of the weighted marginal): the marginal `h_k(q)` tested against a
continuous `g` is the regularised expectation with the same factors. -/
theorem trkH2a_hk_integral {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (htT : t ≤ T) {k : ℕ} (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t)
    (g : (Fin k → Phase) → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q)
      = ∫ p, (if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
            (Real.exp (α * trkH2_extPhi k u mfun t q
                (trkH2a_R N n hN0 hn ν hν p q.toNNReal)) *
              g (trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p q.toNNReal)))
        else 0) ∂(sampleLaw n fIn W) := by
  sorry

end VPFPChaos.Tracking.H2.Close
