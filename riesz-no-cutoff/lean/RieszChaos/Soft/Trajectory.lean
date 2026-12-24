module

public import RieszChaos.Soft.Coefficient
public import RieszChaos.ProofsB.SoftPositivity
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Likelihood fluctuations along regularised trajectories (B19)

This module defines the two continuous-path-valued processes of Theorem 19
(TeX 3020–3039):

* the centred and rescaled likelihood
  `(Λ_{N,t} - ℓ_N β(t)) / √ℓ_N` on `0 ≤ t ≤ T`;
* the initial-layer likelihood `Λ_{N,u/ℓ_N}` on `0 ≤ u ≤ M`;

where `Λ_{N,t} = pathLogRatio (S_N) (f^{d_N}) (f_0) t` is the regularised
log-likelihood of `eq:log` (TeX 97–100), with `S_N` a regularised particle
flow and `f^{d_N}` the regularised Vlasov profile.

Every path is defined as a genuine element of `C([0,T],ℝ)` (respectively
`C([0,M],ℝ)`) by a total `if` on continuity with the zero continuous map as
fallback.  Under the smooth regularised setup, the explicit formula is
continuous on `[0,T]` (respectively on `[0,M]` once `M/ℓ_N ≤ T0`) for all
initial configurations `Z`; the lemmas `softFirstPath_eq` and
`softSecondPath_eq` record this.  No measurability of the fallback branch
is hidden in the definitions; the weak-convergence statement of
`theorem_soft` carries the standard `TendstoInDistribution` measurability
obligations in its open proof.

All definitions are total at `N = 0, 1` (where `ℓ_N = 0`): in that case
`u / ℓ_N` is `0` in Lean and the scaled quotient `/√ℓ_N` is `0` by Lean's
division convention.  The theorem is stated along `N → ∞`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-! ## Pointwise processes -/

/-- The centred and rescaled likelihood at time `t` (TeX 3023–3024):
`(Λ_{N,t} - ℓ_N β(t)) / √ℓ_N`.  Total in all arguments, including
`N = 0, 1` where `ℓ_N = 0`. -/
noncomputable def softScaledLikelihoodAt (σ : ℝ) (β : ℝ → ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  (pathLogRatio S fd fin t Z - softLogScale σ N * β t) /
    Real.sqrt (softLogScale σ N)

/-- The initial-layer likelihood at time `u` (TeX 3025–3026):
`Λ_{N,u/ℓ_N}` evaluated at the initial configuration. -/
noncomputable def softInitialLayerLikelihoodAt (σ : ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (u : ℝ) (Z : Config N) : ℝ :=
  pathLogRatio S fd fin (u / softLogScale σ N) Z

/-! ## Continuity of `log f` and of the path likelihood -/

/-- Positivity upgrades joint `C¹` regularity of a profile to joint `C¹`
regularity of `log f` on the same time interval. -/
lemma contDiffOn_log_of_contDiffOn {T : ℝ} {g : ℝ → Phase → ℝ}
    (hcont : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    (hpos : ∀ t ∈ softTimeInterval T, ∀ z : Phase, 0 < g t z) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (g p.1 p.2))
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
  apply ContDiffOn.log hcont
  intro p hp
  exact ne_of_gt (hpos p.1 hp.1 p.2)

/-- Joint `C¹` regularity of `log (fd N)` on `[0,T]` for `T ≤ T0`. -/
lemma contDiffOn_log_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T : ℝ} (hT : T ≤ T0) (N : ℕ) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (fd N p.1 p.2))
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
  have hmono : (softTimeInterval T ×ˢ (Set.univ : Set Phase)) ⊆
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩
  exact contDiffOn_log_of_contDiffOn
    ((h.regularised.regularity.joint_contDiff N).mono hmono)
    (fun t ht z => RieszChaos.ProofsB.SoftRegularisedFamilyBounded.positive_at
      h.cutoff h.regularised N ⟨ht.1, ht.2.trans hT⟩ z)

/-- Joint `C¹` regularity of `log f` on `[0,T]` for `T ≤ T0`. -/
lemma contDiffOn_log_limiting {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T : ℝ} (hT : T ≤ T0) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
  have hmono : (softTimeInterval T ×ˢ (Set.univ : Set Phase)) ⊆
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩
  exact contDiffOn_log_of_contDiffOn
    (h.limiting.regularity.joint_contDiff.mono hmono)
    (fun t ht z => RieszChaos.ProofsB.SoftProfileCoulombBounded.positive_at
      h.limiting ⟨ht.1, ht.2.trans hT⟩ z)

/-- Continuity of `t ↦ pathLogRatio S g fin t Z` on `[0,T]` from joint
`C¹` regularity of `log g` and continuity of the trajectory. -/
theorem continuousOn_pathLogRatio {T : ℝ} {g : ℝ → Phase → ℝ}
    {fin : Phase → ℝ} {N : ℕ} {S : ℝ → Config N → Config N} {Z : Config N}
    (hlog : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (g p.1 p.2))
      ((softTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    (hS : ContinuousOn (fun t : ℝ => S t Z) (softTimeInterval T)) :
    ContinuousOn (fun t : ℝ => pathLogRatio S g fin t Z) (softTimeInterval T) := by
  have hterm : ∀ i : Fin N, ContinuousOn (fun t : ℝ => Real.log (g t ((S t Z) i)))
      (softTimeInterval T) := by
    intro i
    have hmap : ContinuousOn (fun t : ℝ => (t, (S t Z) i)) (softTimeInterval T) :=
      continuousOn_id.prodMk ((continuous_apply i).comp_continuousOn hS)
    have hcomp := hlog.continuousOn.comp hmap (fun t ht => ⟨ht, Set.mem_univ _⟩)
    have hfun : (fun t : ℝ => Real.log (g t ((S t Z) i))) =
        (fun p : ℝ × Phase => Real.log (g p.1 p.2)) ∘
          (fun t : ℝ => (t, (S t Z) i)) := by
      funext t
      rfl
    rw [hfun]
    exact hcomp
  unfold pathLogRatio
  have hfun : (fun t : ℝ => ∑ i : Fin N,
      (Real.log (fin (Z i)) - Real.log (g t ((S t Z) i)))) =
      ∑ i : Fin N, (fun t : ℝ => Real.log (fin (Z i)) - Real.log (g t ((S t Z) i))) := by
    funext t
    simp only [Finset.sum_apply]
  rw [hfun]
  exact Finset.sum_induction
    (fun i : Fin N => fun t : ℝ => Real.log (fin (Z i)) - Real.log (g t ((S t Z) i)))
    (fun h : ℝ → ℝ => ContinuousOn h (softTimeInterval T))
    (fun f g hf hg => hf.add hg) continuousOn_const (fun i _hi =>
      continuousOn_const.sub (hterm i))

/-- The path likelihood of a regularised flow is continuous on `[0,T]`
for every initial configuration `Z` and every `T ≤ T0`. -/
theorem continuousOn_pathLogRatio_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T : ℝ} (hT : T ≤ T0)
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) :
    ContinuousOn (fun t : ℝ => pathLogRatio S (fd N) (f 0) t Z) (softTimeInterval T) := by
  refine continuousOn_pathLogRatio (contDiffOn_log_regularised h hT N) ?_
  intro t _ht
  exact (hS.deriv t Z).continuousAt.continuousWithinAt

/-! ## Continuity of the scaled and initial-layer likelihoods -/

/-- Continuity of the scaled likelihood process on `[0,T]` under the
`SoftSetup` hypotheses, assuming continuity of `β` (the open analytic node
`continuousOn_softBeta`). -/
theorem continuousOn_softScaledLikelihoodAt_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T : ℝ} (hT : T ≤ T0)
    {β : ℝ → ℝ} (hβ : ContinuousOn β (softTimeInterval T0))
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) :
    ContinuousOn (fun t : ℝ =>
      softScaledLikelihoodAt σ β S (fd N) (f 0) t Z) (softTimeInterval T) := by
  have hpath := continuousOn_pathLogRatio_regularised h hT hS Z
  have hβ' : ContinuousOn β (softTimeInterval T) :=
    hβ.mono (by
      intro t ht
      exact ⟨ht.1, ht.2.trans hT⟩)
  unfold softScaledLikelihoodAt
  exact (hpath.sub (continuousOn_const.mul hβ')).div_const _

/-- Continuity of `u ↦ Λ_{N,u/ℓ_N}` on `[0,M]` once `ℓ_N > 0` and
`M/ℓ_N ≤ T0`. -/
theorem continuousOn_softInitialLayerLikelihoodAt_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {M : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) (hℓpos : 0 < softLogScale σ N)
    (hMle : M / softLogScale σ N ≤ T0) :
    ContinuousOn (fun u : ℝ =>
      softInitialLayerLikelihoodAt σ S (fd N) (f 0) u Z) (softTimeInterval M) := by
  have hpath := continuousOn_pathLogRatio_regularised h le_rfl hS Z
  unfold softInitialLayerLikelihoodAt
  have hcomp : ContinuousOn (fun u : ℝ => u / softLogScale σ N)
      (softTimeInterval M) := by fun_prop
  refine hpath.comp hcomp ?_
  intro u hu
  refine ⟨div_nonneg hu.1 hℓpos.le, ?_⟩
  calc u / softLogScale σ N ≤ M / softLogScale σ N :=
        div_le_div_of_nonneg_right hu.2 hℓpos.le
    _ ≤ T0 := hMle

/-! ## Degenerate and asymptotic behaviour of `ℓ_N` -/

lemma tendsto_softLogScale_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ => σ * Real.log (N : ℝ)) atTop atTop :=
    hlog.const_mul_atTop hσ
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (softLogScale_eq_mul_log (by omega)).symm

/-- For every fixed `M` and `T0 > 0`, eventually `0 < ℓ_N` and
`M / ℓ_N ≤ T0`; hence the second process lies in the common interval of
regularity `[0,T0]` for all large `N`. -/
lemma eventually_softInitialLayer_in_interval {σ M T0 : ℝ} (hσ : 0 < σ)
    (hM : 0 < M) (hT0 : 0 < T0) :
    ∀ᶠ N : ℕ in atTop, 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0 := by
  have hℓ := tendsto_softLogScale_atTop hσ
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < softLogScale σ N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact softLogScale_pos hσ (by omega)
  have hev : ∀ᶠ N : ℕ in atTop, M / T0 ≤ softLogScale σ N :=
    hℓ.eventually (eventually_ge_atTop (M / T0))
  filter_upwards [hpos, hev] with N hNpos hNge
  refine ⟨hNpos, ?_⟩
  rw [div_le_iff₀ hNpos]
  calc M = (M / T0) * T0 := by field_simp
    _ ≤ softLogScale σ N * T0 := mul_le_mul_of_nonneg_right hNge hT0.le
    _ = T0 * softLogScale σ N := mul_comm _ _

/-! ## Path-valued processes in `C([0,T],ℝ)` and `C([0,M],ℝ)` -/

/-- The first path-valued random variable of Theorem 19:
`Z ↦ (t ↦ (Λ_{N,t}(Z) - ℓ_N β(t))/√ℓ_N) ∈ C([0,T],ℝ)`, with the zero
continuous map as total fallback when the explicit formula is not
continuous.  On `SoftSetup` and `T ≤ T0` it agrees with the explicit
continuous map for every collision-free `Z` (indeed for every `Z`). -/
noncomputable def softFirstPath (σ : ℝ) (β : ℝ → ℝ) {T : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (Z : Config N) : C(softTimeInterval T, ℝ) := by
  classical
  exact if h : Continuous (fun t : softTimeInterval T =>
      softScaledLikelihoodAt σ β S fd fin t.1 Z) then
    ⟨fun t => softScaledLikelihoodAt σ β S fd fin t.1 Z, h⟩
  else 0

/-- The second path-valued random variable of Theorem 19:
`Z ↦ (u ↦ Λ_{N,u/ℓ_N}(Z)) ∈ C([0,M],ℝ)`, with the zero continuous map
as total fallback. -/
noncomputable def softSecondPath (σ : ℝ) {M : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (Z : Config N) : C(softTimeInterval M, ℝ) := by
  classical
  exact if h : Continuous (fun u : softTimeInterval M =>
      softInitialLayerLikelihoodAt σ S fd fin u.1 Z) then
    ⟨fun u => softInitialLayerLikelihoodAt σ S fd fin u.1 Z, h⟩
  else 0

/-- The joint pair of paths in `C([0,T],ℝ) × C([0,M],ℝ)` (TeX 3023–3027:
"jointly in the product of the spaces of continuous functions"). -/
noncomputable def softJointPath (σ : ℝ) (β : ℝ → ℝ) {T M : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (fd : ℝ → Phase → ℝ)
    (fin : Phase → ℝ) (Z : Config N) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (softFirstPath σ β S fd fin Z, softSecondPath σ S fd fin Z)

/-- The second path-valued random variable of Theorem 19 specialized to a
`SoftSetup` and a regularised flow family.  It splits on the `N`-dependent
condition `0 < ℓ_N` and `M/ℓ_N ≤ T0` (not on `Z`): when the condition holds
it is the explicit continuous map by the proved continuity lemma, and
otherwise it is the zero continuous map.  Eventually in `N` the condition
holds for every fixed `M`, so only finitely many `N` use the fallback. -/
noncomputable def softSecondPathWithin {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {M : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N)
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) : C(softTimeInterval M, ℝ) := by
  classical
  exact if hgood : 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0 then
    ⟨fun u : softTimeInterval M =>
        softInitialLayerLikelihoodAt σ S (fd N) (f 0) u.1 Z,
      continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_softInitialLayerLikelihoodAt_regularised h hS Z hgood.1 hgood.2)⟩
  else 0

/-- The joint pair of paths of Theorem 19 using the `N`-split second path:
an element of `C([0,T],ℝ) × C([0,M],ℝ)`. -/
noncomputable def softJointPathWithin {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T M : ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N)
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (softFirstPath σ (softBeta f) S (fd N) (f 0) Z,
    softSecondPathWithin h S hS Z)

/-- On `N` satisfying `0 < ℓ_N` and `M/ℓ_N ≤ T0`, `softSecondPathWithin`
is the explicit continuous initial-layer map. -/
lemma softSecondPathWithin_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {M : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) (hgood : 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0) :
    softSecondPathWithin h S hS Z =
      ⟨fun u : softTimeInterval M =>
        softInitialLayerLikelihoodAt σ S (fd N) (f 0) u.1 Z,
       continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_softInitialLayerLikelihoodAt_regularised h hS Z hgood.1 hgood.2)⟩ := by
  classical
  unfold softSecondPathWithin
  rw [dite_eq_left hgood]

/-- On any `Z` where the explicit scaled likelihood is continuous in `t`,
`softFirstPath` is the explicit continuous map. -/
lemma softFirstPath_eq_of_continuous {σ : ℝ} {β : ℝ → ℝ} {T : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} {fd : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {Z : Config N}
    (hcont : Continuous (fun t : softTimeInterval T =>
      softScaledLikelihoodAt σ β S fd fin t.1 Z)) :
    softFirstPath σ β S fd fin Z =
      ⟨fun t => softScaledLikelihoodAt σ β S fd fin t.1 Z, hcont⟩ := by
  classical
  unfold softFirstPath
  rw [dite_eq_left hcont]

/-- On any `Z` where the explicit initial-layer likelihood is continuous
in `u`, `softSecondPath` is the explicit continuous map. -/
lemma softSecondPath_eq_of_continuous {σ : ℝ} {M : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} {fd : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {Z : Config N}
    (hcont : Continuous (fun u : softTimeInterval M =>
      softInitialLayerLikelihoodAt σ S fd fin u.1 Z)) :
    softSecondPath σ S fd fin Z =
      ⟨fun u => softInitialLayerLikelihoodAt σ S fd fin u.1 Z, hcont⟩ := by
  classical
  unfold softSecondPath
  rw [dite_eq_left hcont]

/-- Under `SoftSetup` with continuous `β` and `T ≤ T0`, the first path is
the explicit continuous scaled-likelihood process for every `Z`. -/
lemma softFirstPath_eq_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T : ℝ} (hT : T ≤ T0)
    {β : ℝ → ℝ} (hβ : ContinuousOn β (softTimeInterval T0))
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) :
    softFirstPath σ β S (fd N) (f 0) Z =
      ⟨fun t : softTimeInterval T =>
        softScaledLikelihoodAt σ β S (fd N) (f 0) t.1 Z, by
          have hc := continuousOn_softScaledLikelihoodAt_regularised h hT hβ hS Z
          exact continuousOn_iff_continuous_domRestrict.mp hc⟩ := by
  apply softFirstPath_eq_of_continuous

/-- Under `SoftSetup`, for `N` large enough that `ℓ_N > 0` and
`M/ℓ_N ≤ T0`, the second path is the explicit continuous initial-layer
process for every `Z`. -/
lemma softSecondPath_eq_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {M : ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S)
    (Z : Config N) (hℓpos : 0 < softLogScale σ N)
    (hMle : M / softLogScale σ N ≤ T0) :
    softSecondPath σ S (fd N) (f 0) Z =
      ⟨fun u : softTimeInterval M =>
        softInitialLayerLikelihoodAt σ S (fd N) (f 0) u.1 Z, by
          have hc := continuousOn_softInitialLayerLikelihoodAt_regularised h hS Z hℓpos hMle
          exact continuousOn_iff_continuous_domRestrict.mp hc⟩ := by
  apply softSecondPath_eq_of_continuous


/-! ## Value at time zero (edge case `t = 0`, `u = 0`) -/

/-- If the flow fixes `Z` at time `0`, the profile has the same initial
datum `fin`, and `β(0) = 0`, then the scaled likelihood vanishes at `t = 0`.
This covers the endpoint `t = 0` of the first limit in Theorem 19; division
by `√ℓ_N` is total even when `ℓ_N = 0`. -/
lemma softScaledLikelihoodAt_zero (σ : ℝ) {β : ℝ → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} {fd : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {Z : Config N} (hS0 : S 0 Z = Z)
    (hfin : ∀ z : Phase, fd 0 z = fin z) (hβ0 : β 0 = 0) :
    softScaledLikelihoodAt σ β S fd fin 0 Z = 0 := by
  unfold softScaledLikelihoodAt
  have hpath : pathLogRatio S fd fin 0 Z = 0 := by
    unfold pathLogRatio
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hS0, hfin (Z i)]
    ring
  rw [hpath, hβ0, mul_zero, sub_zero, zero_div]

/-- Under `SoftSetup` and any regularised flow, the scaled likelihood at
time `0` vanishes for every initial configuration `Z`. -/
lemma softScaledLikelihoodAt_zero_of_regularised {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ (softCutoffScale σ N) S) (Z : Config N) :
    softScaledLikelihoodAt σ (softBeta f) S (fd N) (f 0) 0 Z = 0 := by
  refine softScaledLikelihoodAt_zero σ (hS.zero Z) (fun z => ?_) (softBeta_zero f)
  exact congrFun (h.same_initial N) z

/-- At `u = 0`, the initial-layer likelihood equals the time-`0` path
likelihood, which vanishes when `S 0 = id` and the initial data agree. -/
lemma softInitialLayerLikelihoodAt_zero (σ : ℝ) {N : ℕ}
    {S : ℝ → Config N → Config N} {fd : ℝ → Phase → ℝ} {fin : Phase → ℝ}
    {Z : Config N} (hS0 : S 0 Z = Z)
    (hfin : ∀ z : Phase, fd 0 z = fin z) :
    softInitialLayerLikelihoodAt σ S fd fin 0 Z = 0 := by
  unfold softInitialLayerLikelihoodAt
  have hzero : (0 : ℝ) / softLogScale σ N = 0 := by simp
  rw [hzero]
  unfold pathLogRatio
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hS0, hfin (Z i)]
  ring

end RieszChaos
