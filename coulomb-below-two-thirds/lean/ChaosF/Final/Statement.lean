module

public import ChaosF.Final.Proofs.TrjWire
public import ChaosF.Section4.Frame
public import ChaosF.Final.Proofs.FinMain
public import ChaosF.Setting.Law
public import ChaosF.Final.Proofs.ChaosOf

/-! # Part F: the headline statements (all `sorry`: the proofs are the Part F programme)

* `main_result`: Theorem `I:result` (L124-139), all three claims, `N >= 2`, constants `c, C` chosen after
  `beta, zeta, T, pad, C_0, c_0` and before `f, N, m` (the quantifier order of the paper: "depend only on");
* `main_chaos`: the chaos corollary (L141-152): `m = o(N^0.899685)` implies `TV(F_N^{(m)}(t), f_t^{⊗m}) -> 0` uniformly on `[0,T]`
  (`0.899685 = 1 - 100315 eta`);
* `main_trajectories`: the display of L174-191, proved in L11335-11352 (`paths:results`);
* `main_thermal`: Corollary `I:thermal` (L11717), which contains Remark `rem:tail`: the conclusions of `main_result` and
  `main_trajectories` under the bounded `A^b = -grad_v log f - gamma v`.

Not stated (objects outside the setting): the flux `J_N` and `int ||J_N|| <= C N^{-1/3}` (L183-191), `corework:bound`, the weak
and CLT corollaries (`weak:result`, `weak:clt`), the smooth-core remark (L208-231), the obstruction theorem (Section 13).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology

/-- `p = N^0.100315` and `1 - 0.100315 = 0.899685` (consistency of the two displayed numerals of the paper). -/
theorem exponent_899685 : (1 : ℝ) - 100315 * eta = 899685 / 1000000 := by
  unfold eta; norm_num

/-- **Theorem `I:result`.**  For all `β ∈ [7/10, 739/1000]`, every admissible `ζ`, `T, pad, C₀, c₀ > 0` there are
`C, c > 0` such that for every solution `f` with `eq:data` on `(-pad, T+pad)` and every `N ≥ 2` the three claims hold. -/
theorem main_result (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N :=
  ChaosF.fin_main_result_of stop_removed ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc

/-- The chaos corollary: for a fixed `f` and any `m(N) = o(N^{0.899685})`, `1 ≤ m(N) ≤ N`, the total variation of the
`m(N)`-marginal to `f_t^{⊗m}` tends to `0` uniformly on `[0,T]`. -/
theorem main_chaos (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (m : ℕ → ℕ)
    (hm₁ : ∀ N, 2 ≤ N → 1 ≤ m N) (hm : ∀ N, 2 ≤ N → m N ≤ N)
    (hlim : Tendsto (fun N : ℕ => (m N : ℝ) / (N : ℝ) ^ ((899685 : ℝ) / 1000000)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : 2 ≤ N, N₀ ≤ N → ∀ t ∈ Icc 0 T,
      tvDist (marginal (particleLaw (N := N) ζ β f t) (m N) (hm N hN)) (productLaw f t (m N)) / 2 ≤ ε := by
  obtain ⟨C, c, hC', _, h⟩ := main_result ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc
  exact ChaosF.Proofs.main_chaos_of ζ β T C c hC' f (h f hf) m hm₁ hm hlim

/-- Trajectories and close encounters (`paths:results`, L174-191): same quantifiers as `main_result`. -/
theorem main_trajectories (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → TrajectoryConclusion ζ β T pad C c f N :=
  by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  exact ChaosF.Proofs.trw_main stop_removed (fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha)
    (fun χ hχ T pad Cf cf a ha r hr => S4.inner_lists χ hχ T pad Cf cf a ha r hr) χ hχ ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc

/-- Corollary `I:thermal` (with Remark `rem:tail`): the same conclusions with the thermal score condition; the constants depend
also on `γ`. -/
theorem main_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N := by
  sorry

end ChaosF
