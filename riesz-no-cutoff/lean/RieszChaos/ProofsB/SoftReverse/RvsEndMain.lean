module

public import RieszChaos.ProofsB.SoftReverse.RvsEndCore
public import RieszChaos.ProofsB.SoftReverse.RvsSoftUnif
public import RieszChaos.ProofsB.SoftReverse.RvsSoftSeq

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- `RvsSeqStmt` from the input: shift an arbitrary strictly monotone `φ` to indices where the
size conditions of `rvsEnd_allj` hold, then transfer the limits back. -/
theorem rvsEnd_seqStmt {σ : ℝ} {β : ℝ → ℝ} {T : ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (hT1 : T ≤ 1) {c : ℝ} (hc : 0 < c)
    (hβc : ∀ t ∈ softTimeInterval T, c * t ≤ β t)
    (hin : RvsSoftInput (1 / 20000) σ β T fin fd S)
    (hP : ∀ N : ℕ, ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (particleLaw (S N) fin t))
    (hF : ∀ N : ℕ, ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (oneParticleMeasure (fd N t))) :
    RvsSeqStmt σ β T fin fd S := by
  obtain ⟨C, N₀, K, ρ, hN⟩ := rvsEnd_in_of hin
  intro φ hφm t k hk ht hk1 hkN
  -- eventually the size conditions hold along `φ`
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧ N₀ ≤ N ∧ 2 ≤ Real.log N ∧ 1 ≤ σ * Real.log N := by
    filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop N₀,
      hlogN.eventually_ge_atTop (max 2 (1 / σ))] with N h1 h2 h3
    refine ⟨h1, h2, le_trans (le_max_left _ _) h3, ?_⟩
    have h4 : 1 / σ ≤ Real.log N := le_trans (le_max_right _ _) h3
    have h5 := mul_le_mul_of_nonneg_left h4 hσ0.le
    rwa [mul_one_div_cancel hσ0.ne'] at h5
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 (hφm.tendsto_atTop.eventually hev)
  have hsh : ∀ j, j₀ ≤ j + j₀ := fun j => Nat.le_add_left _ _
  -- the shifted data
  have hφ' : StrictMono (fun j => φ (j + j₀)) := fun a b hab => hφm (by omega)
  have hψ : Tendsto (fun j => φ (j + j₀)) atTop atTop :=
    hφm.tendsto_atTop.comp (tendsto_add_atTop_nat j₀)
  have hP' := fun j => hj₀ (j + j₀) (hsh j)
  have key := rvsEnd_allj hσ0 hσ hT1 hc hβc hN (fun j => φ (j + j₀)) hψ
    (fun j => (hP' j).1) (fun j => (hP' j).2.1) (fun j => (hP' j).2.2.1)
    (fun j => (hP' j).2.2.2) (fun j => t (j + j₀)) (fun j => ht (j + j₀))
    (fun j => k (j + j₀)) (fun j => hk1 (j + j₀)) (fun j => hk (j + j₀))
    (fun j => hkN (j + j₀)) (fun j => hP _ _ (ht (j + j₀)))
    (fun j => hF _ _ (ht (j + j₀)))
  refine ⟨fun a ha hlim => ?_, fun hlim => ?_⟩
  · have := key.1 a ha ((tendsto_add_atTop_iff_nat j₀).2 hlim)
    exact (tendsto_add_atTop_iff_nat j₀).1 this
  · have := key.2 ((tendsto_add_atTop_iff_nat j₀).2 hlim)
    exact (tendsto_add_atTop_iff_nat j₀).1 this

/-- The uniform total-variation statement, assembled from the input. -/
theorem rvs_soft_tv {σ T : ℝ} {β : ℝ → ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (hσ0 : 0 < σ) (hσ : σ < 1 / 3) (hT : 0 < T) (hT1 : T ≤ 1)
    (hβbdd : ∃ B : ℝ, ∀ t ∈ softTimeInterval T, β t ≤ B)
    {c : ℝ} (hc : 0 < c) (hβc : ∀ t ∈ softTimeInterval T, c * t ≤ β t)
    (hP : ∀ N : ℕ, ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (particleLaw (S N) fin t))
    (hF : ∀ N : ℕ, ∀ t ∈ softTimeInterval T, IsProbabilityMeasure (oneParticleMeasure (fd N t)))
    (hin : RvsSoftInput (1 / 20000) σ β T fin fd S) :
    SoftUniformTVFormula σ β T fin fd S := by
  have hβ0 : ∀ t ∈ softTimeInterval T, 0 ≤ β t :=
    fun t ht => le_trans (mul_nonneg hc.le ht.1) (hβc t ht)
  exact rvs_soft_tv_of_seq hσ0.le hβ0 hβbdd hP hF
    (rvsEnd_seqStmt hσ0 hσ hT1 hc hβc hin hP hF)

end RieszChaos.ProofsB
