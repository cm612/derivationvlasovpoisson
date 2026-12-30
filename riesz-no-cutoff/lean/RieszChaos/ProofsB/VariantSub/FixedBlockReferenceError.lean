module

public import RieszChaos.ProofsB.VariantSub.FixedBlockFisherContinuity
public import RieszChaos.ProofsB.InfoGram.FixedMixtureMatrixError

/-! # The original-N optional mixture vanishes on every fixed block -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

theorem variant_fixed_block_reference_error {ell m : ℕ} {a C δ : ℝ}
    (ha : 0<a) (hC : 0≤C) (hδ : 0<δ) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ N in atTop,∀ (f g : ParameterSpace ell→Phase→ℝ),
      paramLogDerivativeBound f a m C → paramLogDerivativeBound g a m C →
      (∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f η)) →
      (∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (g η)) →
      fisherEntryIntegrable f a → fisherEntryIntegrable g a →
      (∀ η∈doubledParameterBox a ell,∀ z,|Real.log (f η z)-Real.log (g η z)| ≤ ε) →
      ∀ choice : FixedQChoice,
      let q (η : ParameterSpace ell) := fixedQ choice (fun _=>f η) N 0
      fisherEntryIntegrable q a →
      ∀ η∈doubledParameterBox a ell,∀ i j,|fisherMatrix q a η i j-fisherMatrix g a η i j| ≤ δ := by
  obtain ⟨ε,hε,Hε⟩ := variant_fixed_block_fisher_continuity (ell:=ell) (m:=m) ha hC
    (show 0<δ/2 by positivity)
  let c := 2*C^2*(m:ℝ)^18
  have hlim : Tendsto (fun N : ℕ=>c/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (eventually_lt_nhds (show 0<δ/2 by positivity))]
    with N hN hBudget
  intro f g hf hg hPf hPg hIf hIg hErr choice q hIq η hη i j
  have hfg := Hε f g hf hg hPf hPg hIf hIg hErr η hη i j
  cases choice with
  | pure => exact hfg.trans (by linarith)
  | mixture =>
    have hEq : q = fun η z=>(1-(N:ℝ)⁻¹)*f η z+(N:ℝ)⁻¹*fixedW z := by
      funext η z
      exact fixedQ_mixture _ _ _ _
    have hW : IsPositiveProbabilityDensity fixedW := ⟨fixedW_pos,fixedW_integrable,fixedW_integral_one⟩
    have hm := infoGram_fixed_mixture_matrix_error ha hN hC f fixedW hf hPf hW hIf
      (hEq ▸ hIq) η hη i j
    have hm' : |fisherMatrix q a η i j-fisherMatrix f a η i j| ≤ c/N := by
      rw [hEq]; exact hm
    exact (abs_sub_le _ (fisherMatrix f a η i j) _).trans
      ((add_le_add hm' hfg).trans (by linarith))

end RieszChaos.ProofsB
