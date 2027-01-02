module

public import VPFPChaos.Tracking.H2.Close.FinF3
public import VPFPChaos.Tracking.H2.Close.FinA

/-!
# H2 closing, FinF4: the interval inequality for the `hk`-measures

For `0 ≤ s ≤ r ≤ t ≤ T` the Dynkin inequality (FinA) together with the per-time identities
(FinF1, FinF2) and Fubini (FinF3) gives the integrated form of `trkH2All`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

lemma trkH2f_Gen_le {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (mfun : ℝ → ℝ) (hN0 : 0 < N)
    (hn : 0 < n) (hν : 0 < ν) (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ} {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) t) (p : Config n × Noise n) :
    trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
        (trkH2f_H3 φ N ν E hk α Gfun ψ) q p
      ≤ trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun
        (trkH2f_H3a φ N ν E hk α Gfun ψ) q p := by
  rw [trkH2f_Gen_of_mem mfun hN0 hn hν _ hq p, trkH2f_Gen_of_mem mfun hN0 hn hν _ hq p]
  split_ifs
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le) (Real.exp_pos _).le
  · exact le_refl _

/-- The hk-integral of `ψ` in the Dynkin form. -/
lemma trkH2f_psi_hk {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {mfun : ℝ → ℝ} (htT : t ≤ T) (ht : 0 < t) (hB : trkH2_Backward ν t E u Gfun)
    (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) t) :
    ∫ z, ψ z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q)
      = ∫ p, (if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
            trkH2_weightedTest (n := n) hk ψ u mfun t α q (trkH2a_R N n hN0 hn ν hν p q.toNNReal)
        else 0) ∂(sampleLaw n fIn W) := by
  rw [trkH2a_hk_integral (m := m) (b := b) (M0 := M0) (mfun := mfun) (α := α) hφ hN hE hN0 hn hν
    hT fIn W hW Z hsol htT hB ht hk hq.1 hq.2 ψ hψ.continuous]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  unfold trkH2_weightedTest trkH2_psiPre
  split_ifs <;> ring

end VPFPChaos.Tracking.H2.Close
