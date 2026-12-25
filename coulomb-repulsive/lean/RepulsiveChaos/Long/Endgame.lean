module
public import RepulsiveChaos.Long.Affine
public import RepulsiveChaos.Long.End.Prefix
public import RepulsiveChaos.Long.End.Block
public import RepulsiveChaos.Stress.Work

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- Occupation of labels outside the fixed final selected set. This is B4,
after scaling length by epsilon; holds on every prefix of the same full set. -/
def ExteriorOccupation {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (C : ℝ) : Prop :=
  ∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
    localCountM full.paths 1 t (full.embed i)-localCountM a 1 t i ≤ C*(logScale p.N)^4

/-- G13: actual occupation bound implies the negative tent budget uniformly
at every prefix. -/
theorem negative_from_occupation (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    N₀ ≤ p.N → StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ExteriorOccupation p a full C →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      negativeTentBudget p a full H s rho := by
  exact LongEnd.negative_from_pointwise_occupation C hC

/-- G13: complete prefix input. Fast and long estimates (F8,G12) apply on
every prefix of the *same* A. The strict gap sigma/2 < delta/4 absorbs
each fixed logarithmic exponent. -/
theorem prefix_input_from_occupation (D delta sigma B Cocc : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc) :
    ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) →
    ∀ full : FullStress p a, full.Valid p a → ExteriorOccupation p a full Cocc →
      prefixInput p a (delta/4) Cinput := by
  exact LongEnd.prefix_input_of_long D delta sigma B Cocc hD hdelta hdelta' hsigma hsigma' hB hC (long_passage_bound D delta sigma B hD hdelta hsigma (by linarith) hB)

/-- G5 and G3: the prefix input under the integrated occupation, with horizon `N^{1/2}`. -/
theorem prefix_input_from_tent (D delta sigma B Cocc : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc) :
    ∃ Cinput : ℝ, 0 < Cinput ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) →
    ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full Cocc κ →
      κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
      prefixInput p a (delta/4) Cinput := by
  obtain ⟨Ci, hCi, N₁, h₁⟩ := LongEnd.prefix_input_of_negative D delta sigma B hD hdelta hdelta'
    hsigma hsigma' hB (long_passage_bound D delta sigma B hD hdelta hsigma (by linarith) hB)
  obtain ⟨N₂, h₂⟩ := LongEnd.negative_from_tent_occupation Cocc hC
  refine ⟨Ci, hCi, max N₁ N₂, fun p a hp hN ha hT full hfull κ Δ hκ hΔ hocc hsmall => ?_⟩
  exact h₁ p a hp ((le_max_left _ _).trans hN) ha hT full hfull
    (h₂ p a ((le_max_right _ _).trans hN) ha full hfull κ Δ hκ hΔ hocc hsmall)

/-- G3, G4, G5: the block work estimates for arbitrary `D`, horizon `N^{1/2}`, any speed `W`
and force scale `s` with `λ = s²/W²`, under the integrated exterior occupation. -/
theorem block_work_general (D delta sigma B Cocc Cscore Cbump Cext : ℝ)
    (hD : 0 < D) (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2)
    (hB : 0 ≤ B) (hCocc : 0 ≤ Cocc) (hCscore : 0 ≤ Cscore)
    (hCbump : 0 ≤ Cbump) (hCext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) →
    ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full Cocc κ →
    κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
    ∀ W s : ℝ, 0 < W → 0 < s → p.lam = s^2/W^2 →
    ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      W^2*growingImpulse p a m ≤ C*(p.k:ℝ)^2*W*s ∧
      (∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        W^2*|signedGrowingWork p a m g| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) ∧
      ((p.k:ℝ) ≤ p.T → growingExterior p a m ≤ Cext*p.k →
        ∀ b : RemovableBumps, b.Valid p Cbump →
        W^2*|signedGrowingWork p a m (removableTest p b)| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
  obtain ⟨Ci, hCi, N₁, h₁⟩ := prefix_input_from_tent D delta sigma B Cocc hD hdelta hdelta'
    hsigma hsigma' hB hCocc
  let Ready {n : ℕ} (p : StressParams) (a : StressPaths n) : Prop :=
    p.T ≤ (p.N:ℝ)^(1/2:ℝ) ∧ ∃ full : FullStress p a, full.Valid p a ∧
      ∃ κ Δ : ℝ, 0 ≤ κ ∧ 0 ≤ Δ ∧ LongEnd.TentOccupation p a full Cocc κ ∧
        κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ)
  have hpref : ∃ Ci : ℝ, 0 < Ci ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D delta sigma B → N₀ ≤ p.N → StressData p a →
      Ready p a → prefixInput p a (delta/4) Ci :=
    ⟨Ci, hCi, N₁, fun p a hp hN ha ⟨hT, full, hf, κ, Δ, hκ, hΔ, ho, hsm⟩ =>
      h₁ p a hp hN ha hT full hf κ Δ hκ hΔ ho hsm⟩
  obtain ⟨C, hC, N₀, h⟩ := LongEnd.block_work_of_inputs_general D delta sigma B Cscore Cbump Cext
    (@Ready) hdelta hpref
    (fun Ci hCi => growing_work_bound D delta sigma B (delta/4) Ci Cscore
      hdelta hD hsigma (by linarith) hB (by positivity) (by linarith) hCi hCscore)
    (fun Ci hCi => removable_work_bound D delta sigma B (delta/4) Ci Cbump Cext
      hdelta hD hsigma (by linarith) hB (by positivity) (by linarith) hCi hCbump hCext)
  exact ⟨C, hC, N₀, fun p a hp hN ha hT full hf κ Δ hκ hΔ ho hsm W s hW hs hlam m hm =>
    h p a hp hN ha ⟨hT, full, hf, κ, Δ, hκ, hΔ, ho, hsm⟩ W s hW hs hlam m hm⟩

/-- D16: dimensionless estimates rescaled to physical velocity W and force
scale s. The actual full dynamics and occupation furnish the input (G13);
no prescribed signed or absolute work bound is assumed.
B1 still constructs the block/scaled data in the next gate. -/
theorem block_work_rescaled (delta sigma B Cocc Cscore Cbump Cext : ℝ)
    (hdelta : 0 < delta) (hdelta' : delta ≤ 1/100)
    (hsigma : 0 < sigma) (hsigma' : sigma < delta/2)
    (hB : 0 ≤ B) (hCocc : 0 ≤ Cocc) (hCscore : 0 ≤ Cscore)
    (hCbump : 0 ≤ Cbump) (hCext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p 5 delta sigma B → N₀ ≤ p.N → StressData p a →
    p.T ≤ (p.N:ℝ)^(5/12:ℝ) → p.lam=localLambda delta p.N →
    ∀ full : FullStress p a, full.Valid p a → ExteriorOccupation p a full Cocc →
    ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      let W := bumpW delta p.N
      let s := scatterS delta p.N
      W^2*growingImpulse p a m ≤ C*(p.k:ℝ)^2*W*s ∧
      (∀ g : ℝ × Phase → ℝ, StressScore p Cscore g →
        W^2*|signedGrowingWork p a m g| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) ∧
      ((p.k:ℝ) ≤ p.T → growingExterior p a m ≤ Cext*p.k →
        ∀ b : RemovableBumps, b.Valid p Cbump →
        W^2*|signedGrowingWork p a m (removableTest p b)| ≤
          C*(p.N:ℝ)^(delta/4)*((p.k:ℝ)^(3/2:ℝ)*W*s+(p.k:ℝ)^2*s^2)) := by
  exact LongEnd.block_work_rescaled_of delta sigma B Cocc Cscore Cbump Cext hdelta
    (prefix_input_from_occupation 5 delta sigma B Cocc (by norm_num) hdelta hdelta' hsigma hsigma' hB hCocc)
    (fun Ci hCi => growing_work_bound 5 delta sigma B (delta/4) Ci Cscore
      hdelta (by norm_num) hsigma (by linarith) hB (by positivity) (by linarith) hCi hCscore)
    (fun Ci hCi => removable_work_bound 5 delta sigma B (delta/4) Ci Cbump Cext
      hdelta (by norm_num) hsigma (by linarith) hB (by positivity) (by linarith) hCi hCbump hCext)

end RepulsiveChaos
