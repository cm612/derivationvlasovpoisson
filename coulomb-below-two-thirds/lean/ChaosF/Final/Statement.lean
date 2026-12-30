module

public import ChaosF.Final.Proofs.TrjWire
public import ChaosF.Section4.Frame
public import ChaosF.Final.Proofs.FinMain
public import ChaosF.Setting.Law
public import ChaosF.Final.Proofs.ChaosOf
public import ChaosF.Final.Proofs.ThhA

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

open ChaosF.Proofs in
/-- All conclusions under the thermal condition: `thg_all_inputs` with the nodes of Section 4. -/
theorem thermal_all (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀) :
    ThcWork ζ γ T pad C₀ c₀ ∧
    (∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → ∀ (N : ℕ) (hN2 : 2 ≤ N),
      FluxConclusion ζ β T C f N hN2 ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
        thg_SignedFluxConclusion ζ β T C f φ N hN2) ∧
    (∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → adj_ExtraRegularity T pad f →
      clt_Conclusion ζ β T pad f) := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  have hrun : ChaosF.Proofs.FrameRunExistsStatement := fun ζ hζ T pad Cf cf a ha => run_exists ζ hζ T pad Cf cf a ha
  have hsmall : ∀ Cf cf a : ℝ, 0 < a → ChaosF.Proofs.TrjSmallStmt ζ T pad Cf cf a := fun Cf cf a ha =>
    ChaosF.Proofs.trj_small χ hχ ζ hζ T pad Cf cf a ha hrun
      (fun χ hχ T pad Cf cf a ha r hr => S4.inner_lists χ hχ T pad Cf cf a ha r hr)
  have hnear : ∀ Cf cf a : ℝ, 0 < a → ChaosF.Proofs.TrjNearStmtZ ζ T pad Cf cf a := fun Cf cf a ha =>
    ChaosF.Proofs.trj_near ζ hζ T pad Cf cf a ha (fun a' ha' => hsmall Cf cf a' ha') hrun
  exact ChaosF.Proofs.thg_all_inputs ζ χ hζ hχ β hβ γ T pad C₀ c₀ K₀ hγ hT hpad hC hc hK₀
    (fun p _ _ Cs _ => by
      obtain ⟨C₁, _, hcl⟩ := ChaosF.Proofs.thh_cls γ T p C₀ c₀
      exact gwk_near_of_frame hζ hcl fun Cf cf a ha => near_work ζ hζ χ hχ T p Cf cf a ha)
    (fun p _ _ Cs _ => by
      obtain ⟨C₁, _, hcl⟩ := ChaosF.Proofs.thh_cls γ T p C₀ c₀
      exact gwk_outer_of_frame hζ hcl fun Cf cf => outer_work χ hχ T p Cf cf)
    (ChaosF.Proofs.thh_near ζ hζ β hβ γ T pad C₀ c₀ hnear)
    (ChaosF.Proofs.thh_small ζ hζ β hβ γ T pad C₀ c₀ hsmall)

/-- Corollary `I:thermal` (with Remark `rem:tail`): the same conclusions with the thermal score condition; the constants depend
also on `γ`. -/
theorem main_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N :=
  (thermal_all ζ hζ β hβ γ T pad C₀ c₀ 1 hγ hT hpad hC hc one_pos).2.2.1

end ChaosF
