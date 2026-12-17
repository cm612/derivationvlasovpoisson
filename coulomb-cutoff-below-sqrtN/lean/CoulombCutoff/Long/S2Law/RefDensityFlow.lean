module

public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Infra.Flow.JointC1
public import CoulombCutoff.Infra.Flow.JointC2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import CoulombCutoff.Long.S2Law.VPBoundsLong

/-!
# Regularity of the backward characteristic flow for rev3 data (rev3 L519-540; node B.2.8)

The facts on the backward flow `(t, z) ↦ φ_{0,t}(z)` that the reference density
`g_t = g_0 ∘ φ_{0,t}` of rev3 `eq:g` uses (node B.2.8, sub-lemmas of `referenceDensity_bounds`):
* `characteristic_contDiff_one_joint`: `(t, z) ↦ φ_{0,t}(z)` is jointly `C¹` on `ℝ × ℝ⁶` for any
  classical solution (the field is continuous, `C¹` in `x` with jointly continuous `∇ₓE`);
* `characteristic_fderiv_differentiableAt_long`: `(t, z) ↦ ∇φ_{0,t}(z)` is differentiable at every
  point of `(-1, T+1) × ℝ⁶` (second derivatives of the flow, rev3 L530-533);
* `characteristic_bounds_long`: `φ_{0,t} ∈ C²` with `‖∇φ_{0,t}‖, ‖∇²φ_{0,t}‖ ≤ C` on `[-1, T+1]`,
  uniformly over classical solutions with `f 0 = f_in` (rev3 L526-540).

Differs from the paper: the paper "recalls briefly" these facts (L526-540). The third is the
clause `flow_bounds` (at `s = 0`) of `vp_bounds_long` (B.2.9, `Long/S2Law/VPBoundsLong.lean`, which
is upstream of the reference density); the first two (joint regularity in
`(t, z)`, G51) are implicit in the paper.

Main declarations: `characteristic_contDiff_one_joint`,
`characteristic_fderiv_differentiableAt_long`, `characteristic_bounds_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Joint `C¹` regularity of the backward flow** (B.2.8, G51; risk H). For a classical solution
and its characteristics, `(t, z) ↦ φ_{0,t}(z)` is `C¹` on `ℝ × ℝ⁶`.
Informal proof: the Vlasov field `F(s, z) = (v, E(s, x))` is continuous, `C¹` in `z` with
`∇_z F` jointly continuous and bounded on `[a, b] × B_R` (`IsClassicalVPSolution`); clamp it in
time and space (`clampedSelfField`, as in `IsClassicalVPSolution.exists_clampedFlow`) to get a
globally Lipschitz field. The variation equation (`flow_hasFDerivAt_variation_of_continuous`,
`flow_fderiv_continuous_bound`) gives `∇_z φ_{s,t}` jointly continuous in `(s, t, z)`;
differentiating `φ_{0,t'}(φ_{t',t} z) = φ_{0,t} z` in `t'` at `t' = t` gives
`∂_t φ_{0,t}(z) = -∇_z φ_{0,t}(z) F(t, z)`, also jointly continuous. Continuous partial derivatives
give `C¹` (`contDiff_one_iff_fderiv` with `fderiv` of `ℝ × Phase` assembled from the partials). -/
theorem characteristic_contDiff_one_joint {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) :
    ContDiff ℝ 1 (fun q : ℝ × Phase => φ 0 q.1 q.2) :=
  hφ.contDiff_one_initial hω hf 0

/-- **Joint differentiability of `∇φ_{0,t}(z)`** (B.2.8, G51; risk H). For a datum of `eq:data`, a
classical solution with `f 0 = f_in` and its characteristics, `(t, z) ↦ ∇φ_{0,t}(z)` is
differentiable at every point of `(-1, T+1) × ℝ⁶`.
Informal proof: write `∇φ_{0,t}(z) = (J(t, y))⁻¹`, `y = φ_{0,t}(z)`, `J(t, y) = ∇φ_{t,0}(y)`.
`J` has the partial `∂_t J = ∇F(t, φ_{t,0} y) J`, jointly continuous, everywhere, and for
`t ∈ (-1, T+1)` the partial `∂_y J` at `(t, y)` exists since `φ_{t,0} ∈ C²` (`flow_bounds` of
`vp_bounds_long`, B.2.9); one continuous partial and the other at the point give
differentiability; inversion and composition with the `C¹` map `(t, z) ↦ (t, φ_{0,t} z)`
conclude (`IsVlasovCharacteristic.differentiableAt_fderiv_initial`, `Infra/Flow/JointC2.lean`,
localised to a cut-off field). No joint continuity of `∇²ₓE` is needed. -/
theorem characteristic_fderiv_differentiableAt_long {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) :
    ∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      DifferentiableAt ℝ (fun q : ℝ × Phase => fderiv ℝ (φ 0 q.1) q.2) (t, z) := by
  intro t ht z
  obtain ⟨C, α, h⟩ := vp_bounds_long ω (by rcases hω with rfl | rfl <;> simp) T hT W n fin hfin
  have hC2 : ContDiff ℝ 2 (φ t 0) := ((h f hf hf0 φ hφ).flow_bounds t (Set.Ioo_subset_Icc_self ht)
    0 ⟨by norm_num, by linarith⟩).1
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ t 0)) := hC2.fderiv_right (by norm_num)
  exact hφ.differentiableAt_fderiv_initial hω hf 0 t z (hD.differentiable one_ne_zero _)

/-- **`C²` bounds on the backward flow** (rev3 L526-540; B.2.8, B.2.9; risk H): there is `C` such
that for every classical solution with `f 0 = f_in`, its characteristics and `t ∈ [-1, T+1]`,
`φ_{0,t} ∈ C²` with `‖∇φ_{0,t}‖, ‖∇²φ_{0,t}‖ ≤ C`.
Informal proof: the clause `flow_bounds` of `vp_bounds_long` (B.2.9) at `s = 0` (the regularity
bootstrap of rev3 L526-540, as `vp_regularity_chain` for rev4 data: field bound, log-Lipschitz
field, Hölder flow, Hölder density, `∇E ∈ C^α`, `∇ρ` bounded, `∇²E` bounded, `flow_contDiff_two`). -/
theorem characteristic_bounds_long {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) :
    ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (φ 0 t) ∧
        ∀ z, ‖fderiv ℝ (φ 0 t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ 0 t) z‖ ≤ C := by
  obtain ⟨C, α, h⟩ := vp_bounds_long ω (by rcases hω with rfl | rfl <;> simp) T hT W n fin hfin
  exact ⟨C, fun f hf hf0 φ hφ t ht =>
    (h f hf hf0 φ hφ).flow_bounds 0 ⟨by norm_num, by linarith⟩ t ht⟩

end CoulombCutoff
