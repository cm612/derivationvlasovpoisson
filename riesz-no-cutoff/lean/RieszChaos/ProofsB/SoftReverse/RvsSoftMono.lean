module

public import RieszChaos.ProofsB.SoftReverse.RvsTvMarg
public import RieszChaos.Infra.TV
public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Measure.Map

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Data processing for the paper's total variation: pushing two probability
measures forward along a measurable map does not increase `tvDistPaper`. -/
lemma rvs_tv_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : X → Y} (hr : Measurable r) :
    tvDistPaper (μ.map r) (ν.map r) ≤ tvDistPaper μ ν := by
  haveI : IsProbabilityMeasure (μ.map r) := by infer_instance
  haveI : IsProbabilityMeasure (ν.map r) := by infer_instance
  obtain ⟨s, hs, heq⟩ := exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper (μ.map r) (ν.map r)
  rw [← heq, map_measureReal_apply hr hs, map_measureReal_apply hr hs]
  exact abs_measureReal_sub_le_tvDistPaper μ ν (r ⁻¹' s) (hr hs)

/-- The `k`-marginal of the particle law is the `κ`-marginal pushed forward to the
first `k` coordinates, for `k ≤ κ ≤ N`. -/
lemma rvs_marg_comp {N k κ : ℕ} {S : ℝ → Config N → Config N} {fin : Phase → ℝ}
    {t : ℝ} (hk : k ≤ κ) (hκ : κ ≤ N) :
    marginalLaw S fin t k (le_trans hk hκ)
      = (marginalLaw S fin t κ hκ).map (rvsRestrict (X := Phase) hk) := by
  have h1 : marginalLaw S fin t k (le_trans hk hκ)
      = (particleLaw S fin t).map (rvsRestrict (X := Phase) (le_trans hk hκ)) := rfl
  have h2 : marginalLaw S fin t κ hκ
      = (particleLaw S fin t).map (rvsRestrict (X := Phase) hκ) := rfl
  rw [h1, h2, Measure.map_map (rvsRestrict_measurable hk) (rvsRestrict_measurable hκ)]
  rfl

/-- Monotonicity of the total-variation distance of the first `k`-marginals in `k`:
for `k ≤ κ ≤ N` (probability laws), the `k`-distance is at most the `κ`-distance. -/
lemma rvs_marg_mono {N k κ : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (fd : ℝ → Phase → ℝ) (t : ℝ) (hk : k ≤ κ) (hκ : κ ≤ N)
    [IsProbabilityMeasure (particleLaw S fin t)]
    [IsProbabilityMeasure (oneParticleMeasure (fd t))] :
    tvDistPaper (marginalLaw S fin t k (le_trans hk hκ)) (productLaw fd t k)
      ≤ tvDistPaper (marginalLaw S fin t κ hκ) (productLaw fd t κ) := by
  haveI : IsProbabilityMeasure (marginalLaw S fin t κ hκ) := by
    show IsProbabilityMeasure ((particleLaw S fin t).map (rvsRestrict (X := Phase) hκ))
    infer_instance
  haveI hQ : IsProbabilityMeasure (productLaw fd t κ) := by
    unfold productLaw productMeasure; infer_instance
  have hprod : productLaw fd t k = (productLaw fd t κ).map (rvsRestrict (X := Phase) hk) := by
    unfold productLaw productMeasure
    rw [rvs_pi_marginal _ hk]
  rw [rvs_marg_comp hk hκ, hprod]
  exact rvs_tv_map_le _ _ (rvsRestrict_measurable hk)

end RieszChaos.ProofsB
