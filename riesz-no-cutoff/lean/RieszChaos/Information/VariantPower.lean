module

public import RieszChaos.Information.VariantPowerDefs
public import RieszChaos.ProofsB.VariantSub.VariantTVClosure
public import RieszChaos.ProofsB.InfoData.VariantFiniteFinish
public import RieszChaos.ProofsB.VarSup.Supercritical

/-! # Headline statements of `Information/VariantPower`

The definitions and elementary lemmas are in `RieszChaos.Information.VariantPowerDefs`. -/

set_option linter.style.haveILetI false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory CoulombCutoff
open scoped Topology BigOperators ENNReal

namespace RieszChaos

/-- **Analytic statement — part (i) of `prop:variant` (TeX
2899–2902).**

Let `χ_*` be a tail cutoff, `1 < α_N ≤ 2` for all `N ≥ 2` with
`α_N → 2`, and `ρ_N ≥ 0` with `ρ_N → 0`.  Then there exist a time
`T > 0`, one fixed smooth datum `x` as in Theorem 14 (`theo:fixed`) for
the `K_N` systems — its initial density is independent of `N`; its
`N`-indexed profile and flow solve the Vlasov and Newton equations with
`K_N` — and a strictly increasing subsequence of indices `≥ 2` along
which `‖F_T - Q_T‖_TV → 1`, simultaneously for both choices of the
reference law `Q_t` of TeX 2485–2489.  (TeX: "some fixed smooth datum as
in Theorem 14 gives `‖F_T − Q_T‖_TV → 1` along a subsequence for some
`T > 0`.")  The condition `subseq j ≥ 2` is a harmless normalization
(discarding finitely many terms does not change the limit). -/
theorem theorem_variant_tv
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (hα_lim : Tendsto α atTop (𝓝 2))
    (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    ∃ (T : ℝ) (x : VariantDatumRaw) (subseq : ℕ → ℕ),
      0 < T ∧ IsSmoothVariantDatum T α ρ χ x ∧ StrictMono subseq ∧
      (∀ j : ℕ, 2 ≤ subseq j) ∧
      ∀ choice : FixedQChoice,
        Tendsto (fun j : ℕ => variantDatumTV x (subseq j) choice T)
          atTop (𝓝 1) := by
  exact ProofsB.variant_tv_proof χ hχ α ρ hα_range hρ_nonneg hα_lim hρ_lim

/-- **Analytic statement — part (ii) of `prop:variant` (TeX
2902–2904).**

Under `1 < α_N ≤ 2`, `ρ_N ≥ 0`, `ρ_N ≤ N^{-b}` and
`2 - α_N ≤ B / log N` for all `N ≥ 2`, with `b > 0` and `B > 0`, the
finite-regularity assertion `eq:fixed` of Theorem 14 holds for the
`K_N` systems: for every integer `M ≥ 6` and real `P ≥ 1` there exist
`C > 0`, `T > 0`, one fixed finite-regularity datum `x` (initial
density independent of `N`, `C^M` and rapidly decaying uniformly for
`N ≥ 2`) and a threshold `N₀ ≥ 2` such that for all `N ≥ N₀` and both
choices of `Q_t`,
`sup_{T/2≤t≤T} F_t{Λ_t ≤ P log N} ≤ C N^{-P}`.

The quantitative assumptions imply `α_N → 2` and `ρ_N → 0`; they need
not be repeated as separate hypotheses.  The exponent minimum used in
the proof is `variantMinExponent`, with the terms `log(1/ρ_N)` and
`1/(2 - α_N)` omitted when `ρ_N = 0` or `α_N = 2` respectively. -/
theorem theorem_variant_finite
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hρ_bound : ∀ N : ℕ, 2 ≤ N → ρ N ≤ (N : ℝ) ^ (-b))
    (hα_bound : ∀ N : ℕ, 2 ≤ N → 2 - α N ≤ B / Real.log (N : ℝ))
    (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteVariantDatum M T α ρ χ x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := by
  exact ProofsB.w1_theorem_variant_finite χ hχ α ρ hα_range hρ_nonneg b B hb hB hρ_bound hα_bound M hM P hP

/-- **Analytic statement — part (iii) of `prop:variant` (TeX
2904–2911).**

For fixed `2 < α < 3` and no cutoff (`ρ_N = 0`, so `K_N = K_α` is the
original Riesz kernel), there exist a fixed smooth datum `x`, constants
`c, C, T > 0` and a threshold `N₀ ≥ 2` such that, for all `N ≥ N₀` and
both choices of `Q_t`,
`sup_{T/2≤t≤T} F_t{Λ_t ≤ exp(c L_N)} ≤ C exp(-exp(c L_N))`,
with `L_N = log N / log(2 + log N)`.  The threshold `N₀ ≥ 2` makes both
`L_N` and the particle system well-defined. -/
theorem theorem_variant_supercritical
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ (T c C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      IsSmoothVariantDatum T (fun _ : ℕ => α) (fun _ : ℕ => 0) χ x ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice
            (Real.exp (c * fixedLN N)) ≤
          C * Real.exp (-Real.exp (c * fixedLN N)) := by
  exact ProofsB.varSup_supercritical_elim hα fixedW ⟨fixedW_pos, fixedW_integrable, fixedW_integral_one⟩ fixedW_measurable (fun κ c C f S N₀ h hc hC hn hp hq => ⟨κ+1,c,C,(f 0,fun _ => f,S),N₀,h.hT,hc,hC,hn,⟨⟨h.hT,fun _ _ => rfl,fun _ _ => h.positive,fun _ _ => isVariantClassicalVlasovOn_zero_iff.mpr ⟨h.classical.contDiffOn,h.classical.integrable,h.classical.spatialDensity_integrable,h.classical.field_integrable,h.classical.equation⟩,fun _ _ => h.mass,fun _ _ => by simpa only [variantDatumProfile, variantRieszField_zero_cutoff] using (show FixedBoundedLipschitzOn (κ+1) _ from ⟨h.field.bounded,h.field.lipschitz⟩),fun _ _ => ⟨h.score.bounded,h.score.lipschitz⟩,fun N hN => isVariantRieszParticleFlow_zero_iff.mpr (h.flow N hN)⟩,h.smooth 0 ⟨le_rfl,h.hT.le⟩,fun _ _ => h.smooth,fun j k => by obtain ⟨D,hD,hd⟩ := h.rapid j k; exact ⟨D,hD,fun _ _ => hd⟩⟩,fun N hN => fun | .pure => hp N hN | .mixture => hq N hN⟩)

end RieszChaos
