module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Long.S2Law.TransferAux

/-!
# Remark: transfer to the product law of the reference density (rev3 `eq:transfer`)

Realises `eq:transfer` of rev3 (L683-689, R3.2.7; node B.2.13, "Remark 8 transfer" of PLAN): for
`λ(s) = log(F_N(s, Z(s))/G_s(Z(s)))`, `G_s = g_s^{⊗N}`, any `B` and any set `𝒜`,
`P(Z(s) ∈ 𝒜, λ(s) ≤ B p) ≤ e^{B p} μ_s^{⊗N}(𝒜)` with `μ_s = g_s dz`, `p = pLong β κ N`. It is the
rev4 `transfer_bound` (A.S2.7) with `g` in place of `f` and `p = pLong`.

Differs from the paper (D10, D3): the statement holds for every `B ∈ ℝ` (the paper's use is with
a fixed `B`), for arbitrary (possibly non-measurable) `𝒜` (outer measure), for every
deterministic time `s ∈ [0, T]` and `N ≥ 2`, any cutoff kernel `K_ε` of the class `eq:core` and
any flow `Φ` of it; `g = referenceDensity ϕ Cg W fin φ N`.

Main declarations: `transfer_g`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:transfer`** (rev3 L683-689, R3.2.7; B.2.13). -/
theorem transfer_g :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ B : ℝ, ∀ S : Set (Config N),
      initialLaw fin N {Z₀ | Φ s Z₀ ∈ S ∧
          logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin s Z₀ ≤ B * pLong β κ N} ≤
        ENNReal.ofReal (Real.exp (B * pLong β κ N)) *
          Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) s) S := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ f φ hS N hN Kε hK Φ hΦ s hs B S
  obtain ⟨C, Cσ, Csα, hb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨h1, -, h3⟩ := hb f hS.solution hS.initial φ hS.characteristic N hN
  have hs' : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hc2, hpos, -⟩ := h3 s hs'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω (cutoffScale β N) (max C₀ 0) Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hfinm := hD.datum.measurable_fin
  have hlaw := law_eq_withDensity_jointDensity hε hC0 hK' hΦ hfinm hD.datum.nonneg s
  exact transfer_core hfinm (measurable_particleFlow_of_cutoff hε hC0 hK' hΦ s)
    (measurable_particleFlow_of_cutoff hε hC0 hK' hΦ (-s)) hc2.continuous.measurable hpos hlaw S _

end CoulombCutoff
