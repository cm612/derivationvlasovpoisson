module

public import RieszChaos.ProofsB.VarSup.ProcessOuter
public import RieszChaos.ProofsB.IndGFinal
public import RieszChaos.ProofsB.ShlM2
public import RieszChaos.ProofsB.ShlM1Sup

/-! # Reducing the short microscopic argument to shell gradients (TeX 900–943) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem varSup_micro_short {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h1 : 1 < α) (ha : α < shortProofThreshold)
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (hg : ∀ d : ℝ, 0 < d → d ≤ 2-α → d < 1/2 →
      ∀ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ → IndM3 α T d χ f Φ) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  apply indg_micro_subcritical_short h1 ha hf χ hχ S hS
  intro d hd had hd2 Φ hΦ
  have h2 : α ≤ 2 := by linarith
  have hα : IsRieszExponent α := ⟨h1,by linarith⟩
  have hm1 : IndM1 α T d χ f Φ :=
    ⟨shl_M1_sup_thm h1 h2 hd.le had hd2 hχ hf hΦ,
      shl_M1_L2_thm h1 h2 hd.le had hd2 hχ hf hΦ⟩
  have hm2 : IndM2 α T d χ f Φ := shl_M2_weighted (χ := χ) h1 h2 hd.le had hd2 hf hΦ
  have hm3 := hg d hd had hd2 Φ hΦ
  exact ind_independent_thm hα h2 hd had hd2 hχ hf hΦ hm1 hm2 hm3
    (varSup_outer hf hα hχ hΦ hd hd2 (by linarith) hm1 hm3)

end RieszChaos.ProofsB
