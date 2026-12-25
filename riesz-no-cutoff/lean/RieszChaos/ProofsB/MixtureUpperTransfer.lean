module

public import RieszChaos.ProofsB.MixtureTransfer

/-!
# Upper-tail (`gaussLimDX`) form of the mixture CLT transfer

Complement of the CDF form `mixture_quadraticCDF_tendsto`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- **(M4, upper-tail form)** The mixture law satisfies the same
`gaussLimDX`-type tail limit as the Gaussian law at every threshold. -/
theorem mixture_quadraticUpper_tendsto {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    (m : ℕ → ℕ) {C3 C6 : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ)
    (hφ : ∀ N : ℕ, ∀ a : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N a))
    (horth : ∀ N : ℕ, Orthonormal ℝ
      (fun a : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N a) (hφ N a)))
    (hCb : ∀ N : ℕ, ∀ a : Fin (l N), IsCbBound 3 (φ N a) (C3 * (m N : ℝ) ^ 6))
    (hl : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6)
    (hτ : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T)
    (hm : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (m N : ℝ) ∧ (m N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ))
    (MB : ℝ) (hMB0 : 0 ≤ MB)
    (hMB : ∀ᶠ N : ℕ in atTop,
      ‖gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)‖ ≤ MB)
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ N : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)))
    (hG : ∀ y : ℝ, Tendsto (fun N : ℕ =>
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ y})
      atTop (𝓝 (standardNormalCDF y))) :
    ∀ x : ℝ, Tendsto (fun N : ℕ =>
      (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          x * Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) <
            gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
              (gaussPLVectorX D.Φ (tSeq N) (φ N) Z)})
      atTop (𝓝 (standardNormalCDF (-x))) := by
  classical
  intro x
  have hCDF := mixture_quadraticCDF_tendsto (x := x) hbase D hW m hC3 hC6 tSeq l
    φ hφ horth hCb hl hτ hm MB hMB0 hMB S0 hS0 hS0le hG
  have hcompl : ∀ᶠ N : ℕ in atTop,
      (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          x * Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) <
            gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
              (gaussPLVectorX D.Φ (tSeq N) (φ N) Z)} =
      1 - (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x} := by
    filter_upwards [hτ, hS0le, eventually_ge_atTop (1 : ℕ)] with N hτN hSN hN1
    have hτprof : tSeq N ∈ profileTimeInterval T := ⟨le_of_lt hτN.1, by linarith [hτN.2, hbase.hT]⟩
    haveI hQprob : IsProbabilityMeasure (referenceLaw f W N .mixture (tSeq N)) :=
      isProbabilityMeasure_referenceLaw_mixture_of_pathLossProfile hbase hτprof hW N
    have hSpos : 0 < gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)) := lt_of_lt_of_le hS0 hSN
    have hdpos : 0 < Real.sqrt (2 * gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) :=
      Real.sqrt_pos.mpr (by linarith)
    have hFmeas : Measurable (fun Z : Config N =>
        gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
          (gaussPLVectorX D.Φ (tSeq N) (φ N) Z)) :=
      measurable_gaussPLQuadraticForm _ (measurable_gaussPLVectorX_any D hτprof N (φ N) (hφ N))
    have hsetmeas : MeasurableSet {Z : Config N |
        gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
          (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
          Real.sqrt (2 * gaussPLMatrixEnergy
            (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x} :=
      measurableSet_le (hFmeas.div measurable_const) measurable_const
    have hseteq : {Z : Config N |
          x * Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) <
            gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
              (gaussPLVectorX D.Φ (tSeq N) (φ N) Z)} =
        ({Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x} : Set (Config N))ᶜ := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [lt_div_iff₀ hdpos]
    rw [hseteq, probReal_compl_eq_one_sub hsetmeas]
  have hlim : Tendsto (fun N : ℕ =>
      1 - (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x})
      atTop (𝓝 (1 - standardNormalCDF x)) :=
    tendsto_const_nhds.sub hCDF
  rw [standardNormalCDF_neg' x]
  exact hlim.congr' (hcompl.mono fun N h => h.symm)

end

end RieszChaos
