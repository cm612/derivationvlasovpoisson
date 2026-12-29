module

public import RieszChaos.ProofsB.VarSup.ProcessReduction
public import RieszChaos.ProofsB.VarSup.ProcessAdjointReal
public import RieszChaos.ProofsB.VarSup.ProcessEvolution
public import RieszChaos.ProofsB.VarSup.ProcessRegErrors

/-! # Subcritical process convergence from the microscopic input (TeX 580–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}
  {χ : ℝ → ℝ}

theorem varSup_process_final (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    {ψ : ∀ i, AdjointRepresentative P.D (φ i)}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    {Y : P.W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (hy : VarSupProcessValues P φ Y)
    (hy' : letI := P.W.mΩ; Measurable Y)
    (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha) (hχ : SmoothCutoff χ)
    (hmicro : ∃ C : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (P.S N) (C N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (P.S N) (C N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ P.S C N R) atTop)
        (𝓝[>] 0) (𝓝 0)) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
      isProbabilityMeasure_initialProductLaw_of_base hf n
    TendstoInDistribution X atTop Y (fun n => initialProductLaw (f 0) n) P.W.μ ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => initialProductLaw (f 0) n
        {z | ∃ t ∈ processTimeInterval T, ∃ i,
          ε < |processFieldAt P.D (P.S n) t ((φ i).toFun t) z -
            pulledBackEmpiricalField (backwardCharacteristic P.D.Φ) 0 ((ψ i).ψ t) z|})
        atTop (𝓝 0) := by
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  have h2 : α < 2 := hm.trans_lt (by rw [maxSubcriticalAlpha_eq]; norm_num)
  let R (r : ℕ) := 1 / ((r : ℝ) + 1)
  have hR (r : ℕ) : 0 < R r := by dsimp [R]; positivity
  have hr : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr' : Tendsto R atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hR⟩
  choose D hd using fun r => varSup_common_base hα hf P.D hχ (hR r)
  have hΦ (r : ℕ) : (D r).base.Φ = P.D.Φ := by rw [hd]; rfl
  have he := varSup_process_field P h1 hm ψ hx
  have hop := varSup_evolution_limit P hα h2 hχ hR hr D hd
  have herr := varSup_reg_errors hf hα h2 hχ P.D.frame hR hr D hΦ
  exact varSup_process_reduction P hx hy hy' he hα h2.le hχ hR hr' D hop herr hmicro

end RieszChaos.ProofsB
