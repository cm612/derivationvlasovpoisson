module

public import CoulombCutoff.Long.S7Fluct.Identity
public import CoulombCutoff.Long.S7Fluct.RepeatAux
public import CoulombCutoff.Long.S7Fluct.RepeatInputs
public import CoulombCutoff.Long.S7Fluct.CorrectionInputs
public import CoulombCutoff.Long.S4Pair.Assembly
public import CoulombCutoff.Long.S5Paths.ProofPaths

/-!
# Repeating the proof of Proposition 5 for the linearised fluctuation (rev3 §7)

Realises the third paragraph of the proof of Theorem 4 (rev3 L2228-2248; node B.7.3, R3.7.3): repeat
the proof of `prop:log` with `-√N d/ds ⟨𝒵_N(s), b_s⟩` in place of `𝓡` (the change of variables and
its Jacobian estimate still use `g_s`; `ℓ = b_s` in `eq:taylor`, `𝔇_0 b_s = -𝓛_s b_s` depends only
on position, `𝔇_0 ψ = -∇_x b_s`; on a shell of radius `a` the additional projection and its gradient
cost `O(a)`; the remaining estimates use only these bounds, centring and `‖ψ‖_{C_b^1} ≲ 1`), and use
`eq:transfer` with a fixed `A > B + 1`. Conclusion: for fixed `t ∈ [0,T]` and `‖φ‖_{C_b²} ≤ 1`,
`|⟨𝒵_N(t) - 𝒴_N(t), φ⟩| ≲_D p/√N` outside a set of probability `O_D(N^{-D})`.

Lean form: `𝒵_N(t)`-pairing is `fluctPairing f φ t (Φ t Z₀)`, the pairing `⟨𝒴_N(t), φ⟩` is
`linFluctPairing f b t φ Z₀` (B.1.13), `p = pLong β κ N`; `‖φ‖_{C_b²} ≤ 1` is `IsC2Bounded 1 φ`.

Reading: `C` depends on `D, ω, T, β, c, κ, C₀`, the datum and `ϕ, C_g`, and is chosen before the
solution, the family `b`, `N`, `K_ε`, `Φ`, `t`, `φ` ("`≲_D`"); the probability is an outer measure
(D3), all `N ≥ 2` (D6). This node is the intermediate claim of Theorem 4's proof (the quantity
`⟨𝒵_N - 𝒴_N, φ⟩` for a single test function).

Proof (plan `harness/notes/repeat_plan/PLAN.md`): `zn_sub_yn_of_correction` (`RepeatAux`) deduces the
bound from `FluctCorrectionStatement` (Proposition 5 with `𝓡 := fluctRcalU`, proved as
`fluct_correction` from the S4Pair layer, which treats a general observable, plan Part D) and from
Propositions 5 and 6 (`log_correction_of_pieces`, `paths_of_section5`, through Theorem 1 relative
to `g`). The fluctuation-specific inputs of the generic layer are in `RepeatInputs`.

Main declarations: `fluct_correction`, `Zn_sub_Yn_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Large `N`** (rev3 L2228-2242; B.7.3): `obs_correction_eventually` for the observable
`ob = .adj b` with `max C₀ Λ` in place of `C₀`. Its `𝓡` is `-fluctDerivLong` (`PairEnv.Rcal_adj`),
which differs from `fluctRcalU` by `O(1) ≤ C' A p` (`fluctDerivLong_add_RcalU_le`). -/
theorem fluct_correction_eventually : FluctCorrectionEventually := by
  intro ω T β c κ W n fin ϕ Cg hLD C₀ Λ
  obtain ⟨χ, hχ⟩ := exists_cutoffProfile
  obtain ⟨C, c₁, k, N₀, cR, CR, N₁, hc₁, hcR, hCR, H⟩ :=
    obs_correction_eventually ω T β c (max C₀ Λ) κ χ W n fin ϕ Cg ⟨hLD.sign, hLD.time_pos,
      hLD.beta_mem, hLD.c_pos, hLD.kappa_mem, hχ, hLD.datum, hLD.mollifier,
      hLD.mollifierConstant⟩
  obtain ⟨Cf, Hf⟩ := fluctDerivLong_add_RcalU_le ω T β c κ W n fin ϕ Cg hLD C₀ Λ
  refine ⟨C + |Cf|, c₁, k, N₀, cR, CR, N₁, hc₁, hcR, hCR, ?_⟩
  intro f φ hsol b hb hbC N hN2 hN₁ Kε hK
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω (cutoffScale β N) (max C₀ Λ) Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hbC' : AdjointC2b T (max C₀ Λ) b :=
    ⟨hbC.contDiff, fun s hs k hk z => (hbC.bound s hs k hk z).trans (le_max_right _ _)⟩
  obtain ⟨P, Q, R, hR, hbd, hflow, hfix, hint⟩ := H f φ N Kε (.adj b)
    ⟨⟨hsol.solution, hsol.initial, hsol.dispersion, hsol.characteristic, hN2, hK'⟩, hb, hbC'⟩ hN₁
  refine ⟨P, Q, R, hR, hbd, hflow, fun A hA C₁ C₂ hC₁ hN₀ => ?_, hint⟩
  obtain ⟨G, hG, h⟩ := hfix A hA C₁ C₂ hC₁ hN₀
  refine ⟨G, hG, fun t ht => ⟨fun Z hZ => (h t ht).1 ?_, (h t ht).2⟩⟩
  obtain ⟨hocc, hP | hQ⟩ := hZ
  · exact ⟨hocc, Or.inl hP⟩
  · refine ⟨hocc, Or.inr ?_⟩
    have h1 := Hf f φ hsol b hb hbC N hN2 Kε hK t ht Z
    rw [PairEnv.Rcal_adj hsol.solution _ rfl rfl rfl]
    have hp : 1 ≤ pLong β κ N := by
      refine Real.one_le_rpow (lScale_one_le (by omega)) ?_
      have := (aZero_bounds hLD.beta_mem).1
      unfold aExp; linarith [hLD.kappa_mem.1]
    have h2 : |Cf| ≤ |Cf| * A * pLong β κ N := by
      have : 1 ≤ A * pLong β κ N := one_le_mul_of_one_le_of_one_le hA hp
      nlinarith [abs_nonneg Cf]
    have h3 : |fluctRcalU (referenceDensity ϕ Cg W fin φ N) b Kε t Z - Q t Z| ≤
        |fluctDerivLong ω f b Kε t Z +
          fluctRcalU (referenceDensity ϕ Cg W fin φ N) b Kε t Z| +
        |-fluctDerivLong ω f b Kε t Z - Q t Z| := by
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
    have h4 := le_abs_self Cf
    have h5 : (C + |Cf|) * A * pLong β κ N = C * A * pLong β κ N + |Cf| * A * pLong β κ N := by
      ring
    show C * A * pLong β κ N + R t Z < |-fluctDerivLong ω f b Kε t Z - Q t Z|
    linarith

/-- **Proposition 5 repeated for `-√N d/ds⟨𝒵_N(s), b_s⟩`** (rev3 L2228-2242; B.7.3):
`FluctCorrectionStatement`. The §3-§4 chain of Proposition 5 is proved for a general observable
(`PairObs`), here `ψ = ∇_v b_s` in place of the score, the change of variables still using `g_s`;
inputs: `ℓ = b_s` in `eq:taylor` (`PairEnv.obsCalc_of`: `𝔇_0 ψ = -∇_x b_s`,
`vGrad_hasDerivAt_along`; joint differentiability of `ψ`, `vGrad_differentiableAt_window`),
`eq:replace` (`fluctDerivLong_add_RcalU_le`), `‖ψ‖_{C_b^1} ≤ Λ`. -/
theorem fluct_correction : FluctCorrectionStatement :=
  fluct_correction_of_eventually fluct_correction_eventually

/-- **`|⟨𝒵_N(t) - 𝒴_N(t), φ⟩| ≲_D p/√N`** (rev3 L2245-2248, R3.7.3; B.7.3). -/
theorem Zn_sub_Yn_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, IsC2Bounded 1 ζ →
      initialLaw fin N {Z₀ |
        C * (pLong β κ N / Real.sqrt N) <
          |fluctPairing f ζ t (Φ t Z₀) - linFluctPairing f b t ζ Z₀|} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) :=
  zn_sub_yn_of_correction fluct_correction log_correction_of_pieces paths_of_section5

end CoulombCutoff
