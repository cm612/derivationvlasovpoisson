module

public import CoulombCutoff.Long.S4Pair.ShortAverageEventAssembly
public import CoulombCutoff.Long.S4Pair.ShortAveragePathInputs

/-! Obtain the actual a.e. regularity and polynomial remainder bound
under the same data and change of variables as the rev3 stopped event. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- For a sufficiently small admissible change of variables, the stopped
remainder has a uniform polynomial bound along almost every particle path.
The regularity set uses the same cap as the polynomial bound. -/
theorem shortAvg_setup_ae_regular {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg Cb : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (hCb : 0 < Cb) :
    ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ*c₁ →
    ∃ k : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ σ : ℝ,
    ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N,
      let e : PairEnv := ⟨ω, β, κ, χ, q.f, referenceDensity ϕ Cg W fin q.φ N, q.φ, q.Kε, q.ob⟩
      ∀ᵐ Z₀ ∂initialLaw fin N, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (t, q.Φ t Z₀) ∈ e.regSet Cb cc N T ((N : ℝ)^k) q.tl q.Φ ∧
        shortAvgCost q Z₀ t ≤ (N : ℝ)^k := by
  obtain ⟨cA, θA, hcA, hθA, HA⟩ :=
    P_locally_lipschitz ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  obtain ⟨cX, θX, hcX, hθX, HX⟩ :=
    extraDiff_ae_along_flow ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  refine ⟨min cA cX, min θA θX, lt_min hcA hcX, lt_min hθA hθX, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle
  obtain ⟨k, NA, HA⟩ := HA c₁ hc₁ (hc₁le.trans (min_le_left _ _)) cc hcc
    (hccle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₁.le))
  obtain ⟨NX, HX⟩ := HX c₁ hc₁ (hc₁le.trans (min_le_right _ _)) cc hcc
    (hccle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hc₁.le))
  refine ⟨k, max NA NX, ?_⟩
  intro N hN σ q e
  obtain ⟨htl, _, hdiff, hbd⟩ := HA q.f q.φ N q.Kε q.ob q.sol
    ((le_max_left _ _).trans hN) q.tl q.shift
  have hX := HX q.f q.φ N q.Kε q.ob q.sol ((le_max_right _ _).trans hN) e rfl q.tl q.shift q.Φ q.flow
  have hε : 0 < cutoffScale β N := capAux_cutoffScale_pos β
    ((by decide : 1 ≤ 2).trans q.sol.two_le)
  obtain ⟨hg, hc, hmp, hF⟩ := q.flow.long_facts hε q.sol.kernel
  have hμ := initialLaw_absolutelyContinuous_long hP.datum N
  have hreg := shortAvg_ae_path_inputs e hCb.le q.flow hc hmp hF hg htl hdiff
    (hbd q.Φ q.flow) hX hμ
  filter_upwards [hreg] with Z₀ hZ₀
  filter_upwards [hZ₀] with t ht
  exact ⟨ht.1, ht.2 (q.good t (q.tl t (q.Φ t Z₀)))⟩

end CoulombCutoff
