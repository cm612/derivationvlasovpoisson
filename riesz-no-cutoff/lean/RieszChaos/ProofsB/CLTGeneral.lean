module

public import RieszChaos.ProofsB.CLTPos
public import RieszChaos.ProofsB.AssemblyAux

/-!
# Fixed-threshold CLTs for arbitrary time sequences and test families

Wrappers around the shifted-index generalized cores, stated directly for
`N : ℕ` (using existing lemmas for `N = n + 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Fixed-threshold CLT for the `X` vector along an arbitrary sequence of
times and test families, with only a positive lower bound on the energy. -/
theorem gaussianQuadraticCLTX_general
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ)
    (hφ : ∀ N : ℕ, ∀ a : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N a))
    (horth : ∀ N : ℕ, Orthonormal ℝ
      (fun a : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N a) (hφ N a)))
    (hCb : ∀ N : ℕ, ∀ a : Fin (l N), IsCbBound 3 (φ N a) (C3 * (m N : ℝ) ^ 6))
    (hl : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6)
    (hτ : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T)
    (hτ0 : Tendsto tSeq atTop (𝓝 0))
    (hm : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (m N : ℝ) ∧ (m N : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 500 : ℝ)))
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ N : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)))
    (x : ℝ) :
    Tendsto (fun N : ℕ =>
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let T0 : ℝ := T / 2
  have hT0pos : 0 < T0 := by dsimp [T0]; linarith
  have hT0le : T0 ≤ T := by dsimp [T0]; linarith
  let τ : ℕ → ℝ := fun n =>
    if 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T then tSeq (n + 1) else T0
  have hτuniv : ∀ n : ℕ, 0 < τ n ∧ τ n ≤ T := by
    intro n
    by_cases hc : 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T
    · dsimp [τ]; rw [ite_eq_left hc]; exact hc
    · dsimp [τ]; rw [ite_eq_right hc]; exact ⟨hT0pos, hT0le⟩
  have hgood : ∀ᶠ n : ℕ in atTop, 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T :=
    (tendsto_add_atTop_nat 1).eventually hτ
  have hτ_eq : ∀ᶠ n : ℕ in atTop, τ n = tSeq (n + 1) := by
    filter_upwards [hgood] with n hn
    dsimp [τ]; rw [ite_eq_left hn]
  have hτ_ev : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T :=
    Filter.Eventually.of_forall hτuniv
  have hτ0' : Tendsto τ atTop (𝓝 0) := by
    have hsucc : Tendsto (fun n : ℕ => tSeq (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hτ0
    refine hsucc.congr' ?_
    filter_upwards [hτ_eq] with n hn
    exact hn.symm
  let l' : ℕ → ℕ := fun n => l (n + 1)
  let φ' : ∀ n : ℕ, Fin (l' n) → Phase → ℝ := fun n => φ (n + 1)
  let hφ' : ∀ n : ℕ, ∀ a : Fin (l' n), IsCentredTest (vlasovMeasure f 0) (φ' n a) :=
    fun n => hφ (n + 1)
  let horth' : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l' n) => centredTestClass (vlasovMeasure f 0) (φ' n a) (hφ' n a)) :=
    fun n => horth (n + 1)
  let m' : ℕ → ℕ := fun n => m (n + 1)
  have hm' : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m' n : ℝ) ∧ (m' n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) := by
    have h := (tendsto_add_atTop_nat 1).eventually hm
    filter_upwards [h] with n hn
    simpa [m'] using hn
  have hCb' : ∀ n : ℕ, ∀ a : Fin (l' n),
      IsCbBound 3 (φ' n a) (C3 * (m' n : ℝ) ^ 6) :=
    fun n => hCb (n + 1)
  have hl' : ∀ᶠ n : ℕ in atTop, (l' n : ℝ) ≤ C6 * (m' n : ℝ) ^ 6 :=
    (tendsto_add_atTop_nat 1).eventually hl
  have hS0le' : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (τ n) (φ' n) (hφ' n)) := by
    have h := (tendsto_add_atTop_nat 1).eventually hS0le
    filter_upwards [h, hτ_eq] with n hn hτe
    simpa [hτe, φ', hφ'] using hn
  have hcore := gaussianQuadraticCLTX_core_eventually D hT l' φ' hφ' horth'
    τ hτ_ev hτ0' m' C3 C6 hC3 hC6 hm' hCb' hl' S0 hS0 hS0le' x
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hcore.congr' ?_
  filter_upwards [hτ_eq] with n hn
  simp only [l', φ', m']
  rw [hn]

/-- Fixed-threshold CLT for the `Y` vector along an arbitrary sequence of
times and test families, with only a positive lower bound on the energy. -/
theorem gaussianQuadraticCLTY_general
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ)
    (hφ : ∀ N : ℕ, ∀ a : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N a))
    (horth : ∀ N : ℕ, Orthonormal ℝ
      (fun a : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N a) (hφ N a)))
    (hCb : ∀ N : ℕ, ∀ a : Fin (l N), IsCbBound 3 (φ N a) (C3 * (m N : ℝ) ^ 6))
    (hl : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6)
    (hτ : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T)
    (hτ0 : Tendsto tSeq atTop (𝓝 0))
    (hm : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (m N : ℝ) ∧ (m N : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 500 : ℝ)))
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ N : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)))
    (x : ℝ) :
    Tendsto (fun N : ℕ =>
      (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          (gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
              (gaussPLVectorY D (tSeq N) (φ N) (hφ N) Z0) -
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let T0 : ℝ := T / 2
  have hT0pos : 0 < T0 := by dsimp [T0]; linarith
  have hT0le : T0 ≤ T := by dsimp [T0]; linarith
  let τ : ℕ → ℝ := fun n =>
    if 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T then tSeq (n + 1) else T0
  have hτuniv : ∀ n : ℕ, 0 < τ n ∧ τ n ≤ T := by
    intro n
    by_cases hc : 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T
    · dsimp [τ]; rw [ite_eq_left hc]; exact hc
    · dsimp [τ]; rw [ite_eq_right hc]; exact ⟨hT0pos, hT0le⟩
  have hgood : ∀ᶠ n : ℕ in atTop, 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T :=
    (tendsto_add_atTop_nat 1).eventually hτ
  have hτ_eq : ∀ᶠ n : ℕ in atTop, τ n = tSeq (n + 1) := by
    filter_upwards [hgood] with n hn
    dsimp [τ]; rw [ite_eq_left hn]
  have hτ0' : Tendsto τ atTop (𝓝 0) := by
    have hsucc : Tendsto (fun n : ℕ => tSeq (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hτ0
    refine hsucc.congr' ?_
    filter_upwards [hτ_eq] with n hn
    exact hn.symm
  let l' : ℕ → ℕ := fun n => l (n + 1)
  let φ' : ∀ n : ℕ, Fin (l' n) → Phase → ℝ := fun n => φ (n + 1)
  let hφ' : ∀ n : ℕ, ∀ a : Fin (l' n), IsCentredTest (vlasovMeasure f 0) (φ' n a) :=
    fun n => hφ (n + 1)
  let horth' : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l' n) => centredTestClass (vlasovMeasure f 0) (φ' n a) (hφ' n a)) :=
    fun n => horth (n + 1)
  let m' : ℕ → ℕ := fun n => m (n + 1)
  have hm' : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m' n : ℝ) ∧ (m' n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) := by
    have h := (tendsto_add_atTop_nat 1).eventually hm
    filter_upwards [h] with n hn
    simpa [m'] using hn
  have hCb' : ∀ n : ℕ, ∀ a : Fin (l' n),
      IsCbBound 3 (φ' n a) (C3 * (m' n : ℝ) ^ 6) :=
    fun n => hCb (n + 1)
  have hl' : ∀ᶠ n : ℕ in atTop, (l' n : ℝ) ≤ C6 * (m' n : ℝ) ^ 6 :=
    (tendsto_add_atTop_nat 1).eventually hl
  have hS0le' : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (τ n) (φ' n) (hφ' n)) := by
    have h := (tendsto_add_atTop_nat 1).eventually hS0le
    filter_upwards [h, hτ_eq] with n hn hτe
    simpa [hτe, φ', hφ'] using hn
  have hcore := gaussianQuadraticCLTY_core_eventually D hT hback l' φ' hφ' horth'
    τ hτuniv hτ0' m' C3 C6 hC3 hC6 hm' hCb' hl' S0 hS0 hS0le' x
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hcore.congr' ?_
  filter_upwards [hτ_eq] with n hn
  simp only [l', φ', m']
  rw [hn]

end

end RieszChaos.PathLossMixture
