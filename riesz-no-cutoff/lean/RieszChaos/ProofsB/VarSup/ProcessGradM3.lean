module

public import RieszChaos.ProofsB.VarSup.ProcessGradSlice
public import RieszChaos.ProofsB.VarSup.ProcessGradL1
public import RieszChaos.ProofsB.VarSup.ProcessGradL2
public import RieszChaos.ProofsB.VarSup.ProcessGradW
public import RieszChaos.ProofsB.VarSup.ProcessMicroShort

/-! # The three shell-gradient estimates (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem varSup_grad_m3 {α T d : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hd : 0 < d) (hd2 : d < 1/2) (had : d ≤ 2-α)
    (hg : VarSupGradEstimate α T χ f Φ) : IndM3 α T d χ f Φ := by
  obtain ⟨H,hH,A,hA,ha⟩ := varSup_grad_l1 hf hα hχ hΦ hd hd2 had hg
  obtain ⟨J,hJ,B,hB,hb⟩ := varSup_grad_l2 hf hα hχ hΦ hd hd2 had hg
  refine ⟨⟨min H J,lt_min hH hJ,max A B,le_max_of_le_left hA,?_⟩,
    varSup_grad_w hf hα hχ hΦ hd hd2 had hg⟩
  intro r h s hr hrh hh hs
  have hp := hr.trans_le hrh
  have hdif := indd_shlP_differentiable hα hf hΦ hχ hr hp hs
  refine ⟨?_,?_,?_⟩
  · intro x y
    exact varSup_grad_slice hdif x y
  · intro x
    exact (ha r h s hr hrh (le_min_iff.mp hh).1 hs x).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  · intro x
    exact (hb r h s hr hrh (le_min_iff.mp hh).2 hs x).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))

theorem varSup_micro_gradient {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h1 : 1 < α) (ha : α < shortProofThreshold)
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (hg : ∀ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ → VarSupGradEstimate α T χ f Φ) :
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  apply varSup_micro_short h1 ha hf hχ S hS
  intro d hd had hd2 Φ hΦ
  exact varSup_grad_m3 hf ⟨h1,by linarith⟩ hχ hΦ hd hd2 had (hg Φ hΦ)

end RieszChaos.ProofsB
