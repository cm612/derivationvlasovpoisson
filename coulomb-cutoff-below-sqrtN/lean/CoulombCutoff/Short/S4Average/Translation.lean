module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Gamma
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Translation of the integrals: `eq:translation`

Realises `eq:translation` (rev4 (4.2), L507-512; node A.S4.2; R4.4.2, Q10):
`𝔇_N P^l_{ij} = -U_{ij}/N + B^l_{ij} + g^l_{ij}·ΔF_i + g^l_{ji}·ΔF_j`, `g^l = ∇_v P^l`.
Lean form: along the particle flow `Φ` of `K_ε` (`IsParticleFlow`), for `i ≠ j`, the derivative of
`s ↦ P^l_{ij}(t+s, Φ_s Z)` at `s = 0` (`HasDNDerivAt`, time derivative included) exists and equals
the right-hand side, for Lebesgue-almost every `Z ∈ (ℝ⁶)^N` (the kernel `K^τ` is only
Lipschitz, so `g^l` exists a.e.; the paper's "derivatives are understood almost everywhere").
`ΔF_i` is `forceDefect`; `g_{ji}` is `gP (z_j) (z_i)`, i.e. the paper's `P` is used symmetric.
Differs from the paper: the a.e. quantifier is explicit; the statement is at a fixed time `t` in
`(-1/2, T + 1/2)` with `l ≤ 1/2` (so that `P^l` at `t` only uses data up to `t + l < T + 1`,
REVIEW_FINDINGS F22), for `N` with `τ ≤ 1/2` and `τ log² N ≤ 1/2`; it is an internal lemma of the
assembly (the identity along trajectories is derived from it in `Assembly.lean`); the cancellation of the `∂_x` terms
(Q10) is part of the proof.

Main declaration: `DN_primitive_eq`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Asymptotics Filter Topology

/-- The pulled-back primitive `R(s, ζ, ζ') = N⁻¹ ∫_s^{s+l} (1 - (u-s)/l) U_{t+u}(φ_{t+u,t} ζ,
φ_{t+u,t} ζ') du` (plan step (a)): `P^l(t+s, Φ_s Z_i, Φ_s Z_j) = R(s, ζ_i(s), ζ_j(s))` with
`ζ_i(s) = φ_{t,t+s}(Φ_s Z_i)`. -/
noncomputable def AvgCtx.Rtr (c : AvgCtx) (N : ℕ) (l t s : ℝ) (ζ ζ' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * ∫ u in s..s + l, (1 - (u - s) / l) *
    c.Ukernel (c.Ktau N) (t + u) (c.φ (t + u) t ζ) (c.φ (t + u) t ζ')

/-- Plan step (a): pull back by the group law of `φ` and substitute `u ↦ u + s`. -/
theorem AvgCtx.primP_eq_Rtr (c : AvgCtx) (hsol : IsClassicalVPSolution c.ω c.f)
    (hchar : IsVlasovCharacteristic c.ω c.f c.φ) (N : ℕ) (l t s : ℝ) (a b : Phase) :
    c.primP N l (t + s) a b = c.Rtr N l t s (c.φ t (t + s) a) (c.φ t (t + s) b) := by
  have hcomp : ∀ r (z : Phase), c.φ (t + s + r) (t + s) z = c.φ (t + s + r) t (c.φ t (t + s) z) :=
    fun r z => (hchar.comp_aux hsol _ _ _ z).symm
  unfold AvgCtx.primP AvgCtx.primPQ AvgCtx.Rtr AvgCtx.pathAt
  congr 1
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := l)
    (fun u => (1 - (u - s) / l) * c.Ukernel (c.Ktau N) (t + u) (c.φ (t + u) t (c.φ t (t + s) a))
      (c.φ (t + u) t (c.φ t (t + s) b))) s
  rw [zero_add, add_comm l s] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  simp only [add_sub_cancel_right]
  rw [hcomp, hcomp, add_assoc t s u]
  rw [add_comm s u]

/-- The doubly centred form of a pair function `H` against a measure `μ`. -/
noncomputable def UQhat (μ : Measure Phase) (H : Phase → Phase → ℝ) (a b : Phase) : ℝ :=
  H a b - ∫ w, H w b ∂μ - ∫ w, H a w ∂μ + ∫ w, ∫ w', H w w' ∂μ ∂μ

/-- Pushforward of the doubly centred kernel. -/
theorem UQ_map_eq (μ μ' : Measure Phase) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {Φ : Phase → Phase} (hΦ : Continuous Φ) (hmap : μ' = μ.map Φ) {ψ : Phase → Pos}
    {Q : Pos → Pos} (hψ : Continuous ψ) (hQc : Continuous Q) (a b : Phase) :
    UQ μ' ψ Q (Φ a) (Φ b) = UQhat μ (fun a b => hQ ψ Q (Φ a) (Φ b)) a b := by
  have hh : Continuous (fun p : Phase × Phase => hQ ψ Q p.1 p.2) := by
    unfold hQ
    exact ((hψ.comp continuous_fst).sub (hψ.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.fst).sub (continuous_snd.fst)))
  have hm : Measurable (fun p : Phase × Phase => hQ ψ Q p.1 p.2) := hh.measurable
  have hΦm : AEMeasurable Φ μ := hΦ.measurable.aemeasurable
  subst hmap
  unfold UQ UQhat projFirst projSecond
  have e1 : ∫ w, hQ ψ Q w (Φ b) ∂(μ.map Φ) = ∫ w, hQ ψ Q (Φ w) (Φ b) ∂μ :=
    integral_map hΦm (hh.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have e2 : ∫ w, hQ ψ Q (Φ a) w ∂(μ.map Φ) = ∫ w, hQ ψ Q (Φ a) (Φ w) ∂μ :=
    integral_map hΦm (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have e3 : ∫ w, ∫ w', hQ ψ Q w w' ∂(μ.map Φ) ∂(μ.map Φ) =
      ∫ w, ∫ w', hQ ψ Q (Φ w) (Φ w') ∂μ ∂μ := by
    have hs : AEStronglyMeasurable (fun w => ∫ w', hQ ψ Q w w' ∂(μ.map Φ)) (μ.map Φ) :=
      (MeasureTheory.StronglyMeasurable.integral_prod_right' hm.stronglyMeasurable).aestronglyMeasurable
    rw [integral_map hΦm hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    exact integral_map hΦm (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  rw [e1, e2, e3]

/-- Continuity of a parametric integral against a probability measure. -/
theorem continuous_integral_param {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (μ : Measure Phase) [IsProbabilityMeasure μ] (F : Y → Phase → ℝ)
    (hF : Continuous (fun p : Y × Phase => F p.1 p.2)) {M : ℝ} (hM : ∀ y w, |F y w| ≤ M) :
    Continuous (fun y => ∫ w, F y w ∂μ) := by
  refine continuous_of_dominated (bound := fun _ => M) (fun y => ?_)
    (fun y => Filter.Eventually.of_forall fun w => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun w => ?_)
  · exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using hM y w
  · exact hF.comp (continuous_id.prodMk continuous_const)

/-- Continuity of the doubly centred kernel in a parameter. -/
theorem continuous_UQhat {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (μ : Measure Phase) [IsProbabilityMeasure μ] (H : X → Phase → Phase → ℝ)
    (hH : Continuous (fun p : X × Phase × Phase => H p.1 p.2.1 p.2.2)) {M : ℝ}
    (hM : ∀ x a b, |H x a b| ≤ M) :
    Continuous (fun p : X × Phase × Phase => UQhat μ (H p.1) p.2.1 p.2.2) := by
  have h1 : Continuous (fun q : X × Phase => ∫ w, H q.1 w q.2 ∂μ) :=
    continuous_integral_param μ (fun (q : X × Phase) w => H q.1 w q.2)
      (hH.comp ((continuous_fst.fst).prodMk (continuous_snd.prodMk (continuous_fst.snd)))) (M := M)
      (fun q w => hM _ _ _)
  have h2 : Continuous (fun q : X × Phase => ∫ w, H q.1 q.2 w ∂μ) :=
    continuous_integral_param μ (fun (q : X × Phase) w => H q.1 q.2 w)
      (hH.comp ((continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk continuous_snd))) (M := M)
      (fun q w => hM _ _ _)
  have h3i : Continuous (fun q : X × Phase => ∫ w', H q.1 q.2 w' ∂μ) := h2
  have h3 : Continuous (fun x : X => ∫ w, ∫ w', H x w w' ∂μ ∂μ) := by
    refine continuous_integral_param μ (fun x w => ∫ w', H x w w' ∂μ) ?_ (M := M) ?_
    · exact h2
    · intro x w
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := M) (Filter.Eventually.of_forall fun w' => ?_)).trans (by simp)
      simpa [Real.norm_eq_abs] using hM x w w'
  unfold UQhat
  exact ((hH.sub (h1.comp (by fun_prop : Continuous fun p : X × Phase × Phase => (p.1, p.2.2)))).sub
    (h2.comp (by fun_prop : Continuous fun p : X × Phase × Phase => (p.1, p.2.1)))).add
    (h3.comp continuous_fst)

/-- The time `τ` clamped to `[-1, T+1]`. -/
noncomputable def clampTr (T τ : ℝ) : ℝ := max (-1) (min (T + 1) τ)

theorem continuous_clampTr (T : ℝ) : Continuous (clampTr T) := by unfold clampTr; fun_prop

theorem clampTr_mem {T : ℝ} (hT : -1 ≤ T + 1) (τ : ℝ) : clampTr T τ ∈ Set.Icc (-1 : ℝ) (T + 1) :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

theorem clampTr_of_mem {T τ : ℝ} (h : τ ∈ Set.Icc (-1 : ℝ) (T + 1)) : clampTr T τ = τ := by
  unfold clampTr; rw [min_eq_right h.2, max_eq_right h.1]

/-- The time-parametrised pulled-back pair function (time clamped to `[-1, T+1]`). -/
noncomputable def AvgCtx.Hhat (c : AvgCtx) (Q : Pos → Pos) (T t u : ℝ) (a b : Phase) : ℝ :=
  hQ (c.ψ (clampTr T (t + u))) Q (c.φ (t + u) t a) (c.φ (t + u) t b)

/-- The pulled-back kernel `W(u, a, b) = U_{t+u}(φ_{t+u,t} a, φ_{t+u,t} b)`, written against the
fixed measure `μ_t` (and clamped in time). -/
noncomputable def AvgCtx.Wtil (c : AvgCtx) (Q : Pos → Pos) (T t u : ℝ) (a b : Phase) : ℝ :=
  UQhat (vlasovMeasure c.f t) (c.Hhat Q T t u) a b

theorem AvgCtx.continuous_Wtil {c : AvgCtx} {T c' C Ψ ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) {Q : Pos → Pos} (hQc : Continuous Q) {B : ℝ}
    (hQb : ∀ x, ‖Q x‖ ≤ B) :
    Continuous (fun p : ℝ × Phase × Phase => c.Wtil Q T t p.1 p.2.1 p.2.2) := by
  have hT : -1 ≤ T + 1 := ht.1.trans ht.2
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have := vlasovMeasure_isProbability (adm.bounds t ht)
  have hψc : Continuous (fun p : ℝ × Phase => c.ψ (clampTr T (t + p.1)) p.2) := by
    have h1 : Continuous (fun p : ℝ × Phase => (clampTr T (t + p.1), p.2)) :=
      ((continuous_clampTr T).comp (continuous_const.add continuous_fst)).prodMk continuous_snd
    exact adm.psi.continuousOn.comp_continuous h1 (fun p => ⟨clampTr_mem hT _, trivial⟩)
  have hΘ := IsVlasovCharacteristic.continuous hω' adm.sol adm.char
  have hφc : Continuous (fun p : ℝ × Phase => c.φ (t + p.1) t p.2) :=
    hΘ.comp ((continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hH : Continuous (fun p : ℝ × Phase × Phase => c.Hhat Q T t p.1 p.2.1 p.2.2) := by
    unfold AvgCtx.Hhat hQ
    have hA : Continuous (fun p : ℝ × Phase × Phase => c.φ (t + p.1) t p.2.1) :=
      hφc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hB' : Continuous (fun p : ℝ × Phase × Phase => c.φ (t + p.1) t p.2.2) :=
      hφc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have h1 : Continuous (fun p : ℝ × Phase × Phase => c.ψ (clampTr T (t + p.1)) (c.φ (t + p.1) t p.2.1)) :=
      hψc.comp (continuous_fst.prodMk hA)
    have h2 : Continuous (fun p : ℝ × Phase × Phase => c.ψ (clampTr T (t + p.1)) (c.φ (t + p.1) t p.2.2)) :=
      hψc.comp (continuous_fst.prodMk hB')
    exact (h1.sub h2).inner (hQc.comp ((hA.fst).sub (hB'.fst)))
  refine continuous_UQhat (vlasovMeasure c.f t) (fun u => c.Hhat Q T t u) hH (M := (Ψ + Ψ) * B)
    (fun u a b => ?_)
  exact abs_hQ_le _ _ (fun z => adm.psi.bound _ (clampTr_mem hT _) z) hQb _ _

/-- The pulled-back kernel equals `U_{t+u}(φ_{t+u,t} a, φ_{t+u,t} b)` for `t + u ∈ [-1, T+1]`. -/
theorem AvgCtx.Ukernel_path_eq_Wtil {c : AvgCtx} {T c' C Ψ ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) {Q : Pos → Pos} (hQc : Continuous Q) {u : ℝ}
    (hu : t + u ∈ Set.Icc (-1 : ℝ) (T + 1)) (a b : Phase) :
    c.Ukernel Q (t + u) (c.φ (t + u) t a) (c.φ (t + u) t b) = c.Wtil Q T t u a b := by
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have h1 := vlasovMeasure_isProbability (adm.bounds t ht)
  have h2 := vlasovMeasure_isProbability (adm.bounds _ hu)
  have hLip : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal C) (selfField c.ω c.f τ) := by
    intro τ hτ
    have hb := adm.bounds τ hτ
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((hb.fieldContDiff.differentiable (by norm_num))) (fun x => ?_)
    have := hb.fderiv_field_le x
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ ((norm_nonneg _).trans this)]
    exact this
  have hmap := map_characteristic_eq_of_lipschitzOn hω' adm.sol hLip adm.char hu ht
  have hΘ := IsVlasovCharacteristic.continuous hω' adm.sol adm.char
  have hφc : Continuous (c.φ (t + u) t) :=
    hΘ.comp (by fun_prop : Continuous fun z : Phase => (t + u, t, z))
  have := UQ_map_eq (vlasovMeasure c.f t) (vlasovMeasure c.f (t + u)) hφc
    (by simpa [vlasovMeasure] using hmap.symm) (ψ := c.ψ (t + u)) (Q := Q)
    (adm.psi.contDiff _ hu).continuous hQc a b
  unfold AvgCtx.Ukernel AvgCtx.Wtil AvgCtx.Hhat
  rw [this, clampTr_of_mem hu]

/-- Leibniz rule for the sliding weighted window integral. -/
theorem hasDerivAt_weighted_window {F : ℝ → ℝ} (hF : Continuous F) {l : ℝ} (hl : l ≠ 0) (σ : ℝ) :
    HasDerivAt (fun s => ∫ u in s..s + l, (1 - (u - s) / l) * F u)
      (-F σ + l⁻¹ * ∫ u in σ..σ + l, F u) σ := by
  set J : ℝ → ℝ := fun x => ∫ u in (0:ℝ)..x, F u with hJ
  set J1 : ℝ → ℝ := fun x => ∫ u in (0:ℝ)..x, u * F u with hJ1
  have hFc : Continuous (fun u : ℝ => u * F u) := continuous_id.mul hF
  have hJd : ∀ x, HasDerivAt J (F x) x := fun x => (hF.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hJ1d : ∀ x, HasDerivAt J1 (x * F x) x := fun x => (hFc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have e : (fun s => ∫ u in s..s + l, (1 - (u - s) / l) * F u) =
      fun s => (1 + s / l) * (J (s + l) - J s) - l⁻¹ * (J1 (s + l) - J1 s) := by
    funext s
    have i1 : IntervalIntegrable F volume s (s + l) := hF.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u => u * F u) volume s (s + l) := hFc.intervalIntegrable _ _
    have : ∀ u, (1 - (u - s) / l) * F u = (1 + s / l) * F u - l⁻¹ * (u * F u) := by
      intro u; field_simp; ring
    simp_rw [this]
    rw [intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [hJ, hJ1]
    rw [intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
      intervalIntegral.integral_interval_sub_left (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)]
  rw [e]
  have h1 : HasDerivAt (fun s => J (s + l) - J s) (F (σ + l) - F σ) σ :=
    HasDerivAt.sub (HasDerivAt.comp_add_const σ l (hJd (σ + l))) (hJd σ)
  have h2 : HasDerivAt (fun s => J1 (s + l) - J1 s) ((σ + l) * F (σ + l) - σ * F σ) σ :=
    HasDerivAt.sub (HasDerivAt.comp_add_const σ l (hJ1d (σ + l))) (hJ1d σ)
  have h3 : HasDerivAt (fun s : ℝ => 1 + s / l) (l⁻¹) σ := by
    simpa using HasDerivAt.const_add 1 (HasDerivAt.div_const (hasDerivAt_id σ) l)
  have := HasDerivAt.sub (HasDerivAt.mul h3 h1) (HasDerivAt.const_mul l⁻¹ h2)
  convert this using 1
  have hint : ∫ u in σ..σ + l, F u = J (σ + l) - J σ := by
    simp only [hJ]
    rw [intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  rw [hint]
  field_simp
  ring

/-- Step (b): `∂_s R(s, ζ, ζ')` is jointly continuous in `(s, ζ, ζ')` (joint
continuity of `(u, z, z') ↦ U_{t+u}(φ_{t+u,t} z, φ_{t+u,t} z')`, as in `Gamma.lean`
`continuous_weighted_Ukernel` but with the time `u` varying, and `characteristic.continuous`), and
`∂_s R(0, ζ, ζ') = -U_t(ζ, ζ')/N + B^l(ζ, ζ')` (Leibniz rule; the upper-limit term vanishes
since the weight is `0` at `u = s + l`, the weight derivative is `1/l`).  Proof: the pulled-back
kernel is rewritten against the fixed measure `μ_t` by transport (`Wtil`, time clamped to
`[-1, T+1]`), which makes it jointly continuous; then the Leibniz rule and the mean value
inequality.  Consequence used:
`R(s, ζ s, ζ' s) - R(0, ζ s, ζ' s) = s (-U/N + B)(z₀, z₀') + o(s)` when `ζ → z₀, ζ' → z₀'`. -/
theorem AvgCtx.Rtr_sub_isLittleO {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 2 ≤ N)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (T + 1 / 2))
    (ζ ζ' : ℝ → Phase) (z₀ z₀' : Phase)
    (hζ : Filter.Tendsto ζ (nhds 0) (nhds z₀)) (hζ' : Filter.Tendsto ζ' (nhds 0) (nhds z₀')) :
    (fun s : ℝ => c.Rtr N l t s (ζ s) (ζ' s) - c.Rtr N l t 0 (ζ s) (ζ' s) -
        s * (-(c.Ukernel (c.Ktau N) t z₀ z₀') / N + c.primB N l t z₀ z₀')) =o[nhds 0]
      fun s => s := by
  have adm := hc.2.2
  have hcω : c.ω = ω := hc.2.1
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc (by omega : 1 ≤ N)
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hWc := AvgCtx.continuous_Wtil hω hcω adm ht' hKc hKb
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Phase → Phase → ℝ, W = fun u a b => c.Wtil (c.Ktau N) T t u a b :=
    ⟨_, rfl⟩
  have hWc' : Continuous (fun p : ℝ × Phase × Phase => W p.1 p.2.1 p.2.2) := by rw [hW]; exact hWc
  have hWu : ∀ a b, Continuous (fun u => W u a b) := fun a b =>
    hWc'.comp (by fun_prop : Continuous fun u : ℝ => (u, (a, b)))
  obtain ⟨δ1, hδ1⟩ : ∃ δ1 : ℝ, δ1 = min (1 / 2) (T + 1 - t - l) := ⟨_, rfl⟩
  have hδ1pos : 0 < δ1 := by rw [hδ1]; exact lt_min (by norm_num) (by linarith [ht.2])
  have hmem : ∀ s : ℝ, |s| < δ1 → ∀ u ∈ Set.uIcc s (s + l), t + u ∈ Set.Icc (-1 : ℝ) (T + 1) := by
    intro s hs u hu
    have h1 : δ1 ≤ 1 / 2 := by rw [hδ1]; exact min_le_left _ _
    have h2 : δ1 ≤ T + 1 - t - l := by rw [hδ1]; exact min_le_right _ _
    rw [Set.uIcc_of_le (by linarith [abs_nonneg s, neg_abs_le s, le_abs_self s])] at hu
    have := abs_lt.1 hs
    constructor <;> nlinarith [ht.1, ht.2, hu.1, hu.2]
  obtain ⟨R, hR⟩ : ∃ R : ℝ → Phase → Phase → ℝ, R = fun s a b =>
      (N : ℝ)⁻¹ * ∫ u in s..s + l, (1 - (u - s) / l) * W u a b := ⟨_, rfl⟩
  have hRtr : ∀ s : ℝ, |s| < δ1 → ∀ a b, c.Rtr N l t s a b = R s a b := by
    intro s hs a b
    unfold AvgCtx.Rtr
    simp only [hR]
    congr 1
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    simp only [hW]
    rw [AvgCtx.Ukernel_path_eq_Wtil hω hcω adm ht' hKc (hmem s hs u hu)]
  obtain ⟨D, hD⟩ : ∃ D : ℝ → Phase → Phase → ℝ, D = fun σ a b =>
      (N : ℝ)⁻¹ * (-W σ a b + l⁻¹ * ∫ u in σ..σ + l, W u a b) := ⟨_, rfl⟩
  have hder : ∀ a b σ, HasDerivAt (fun s => R s a b) (D σ a b) σ := by
    intro a b σ
    have := (hasDerivAt_weighted_window (hWu a b) hl.ne' σ).const_mul ((N : ℝ)⁻¹)
    simpa [hR, hD] using this
  have hWq : Continuous (Function.uncurry (fun (p : ℝ × Phase × Phase) (u : ℝ) => W u p.2.1 p.2.2)) :=
    hWc'.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hDc : Continuous (fun p : ℝ × Phase × Phase => D p.1 p.2.1 p.2.2) := by
    have h1 : Continuous (fun p : ℝ × Phase × Phase => ∫ u in (0 : ℝ)..p.1 + l, W u p.2.1 p.2.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℝ × Phase × Phase) (u : ℝ) => W u p.2.1 p.2.2) (a₀ := 0) (μ := volume)
        hWq (continuous_fst.add continuous_const)
    have h2 : Continuous (fun p : ℝ × Phase × Phase => ∫ u in (0 : ℝ)..p.1, W u p.2.1 p.2.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℝ × Phase × Phase) (u : ℝ) => W u p.2.1 p.2.2) (a₀ := 0) (μ := volume)
        hWq continuous_fst
    have h3 : Continuous (fun p : ℝ × Phase × Phase => ∫ u in p.1..p.1 + l, W u p.2.1 p.2.2) := by
      convert h1.sub h2 using 2 with p
      rw [Pi.sub_apply, intervalIntegral.integral_interval_sub_left ((hWu p.2.1 p.2.2).intervalIntegrable _ _)
        ((hWu p.2.1 p.2.2).intervalIntegrable _ _)]
    rw [hD]
    exact continuous_const.mul ((hWc'.neg).add (continuous_const.mul h3))
  have hA : D 0 z₀ z₀' = -(c.Ukernel (c.Ktau N) t z₀ z₀') / N + c.primB N l t z₀ z₀' := by
    have h0 : c.Ukernel (c.Ktau N) t z₀ z₀' = W 0 z₀ z₀' := by
      have := AvgCtx.Ukernel_path_eq_Wtil hω hcω adm ht' hKc (u := 0) (by simpa using ht') z₀ z₀'
      rw [hW]; simpa [adm.char.self] using this
    have hB : c.primB N l t z₀ z₀' = ((N : ℝ) * l)⁻¹ * ∫ u in (0 : ℝ)..l, W u z₀ z₀' := by
      unfold AvgCtx.primB AvgCtx.primBQ
      congr 1
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      have hu' : t + u ∈ Set.Icc (-1 : ℝ) (T + 1) := by
        rw [Set.uIcc_of_le hl.le] at hu
        constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
      rw [hW]; simpa [AvgCtx.pathAt] using AvgCtx.Ukernel_path_eq_Wtil hω hcω adm ht' hKc hu' z₀ z₀'
    rw [h0, hB]
    simp only [hD, zero_add]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hDδ⟩ := Metric.continuousAt_iff.1 (hDc.continuousAt (x := (0, z₀, z₀'))) ε hε
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min δ δ1 ∧ dist (ζ s) z₀ < δ ∧ dist (ζ' s) z₀' < δ := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min δ δ1 := by
      have : IsOpen {s : ℝ | |s| < min δ δ1} := isOpen_lt continuous_abs continuous_const
      exact this.mem_nhds (by simp only [Set.mem_ofPred_eq, abs_zero]; exact lt_min hδ hδ1pos)
    exact h1.and (((Metric.tendsto_nhds.1 hζ) δ hδ).and ((Metric.tendsto_nhds.1 hζ') δ hδ))
  filter_upwards [hev] with s hs
  obtain ⟨hs1, hs2, hs3⟩ := hs
  have hsδ : |s| < δ := hs1.trans_le (min_le_left _ _)
  have hsδ1 : |s| < δ1 := hs1.trans_le (min_le_right _ _)
  set A := -(c.Ukernel (c.Ktau N) t z₀ z₀') / N + c.primB N l t z₀ z₀' with hAdef
  rw [← hA] at hAdef
  have hg : ∀ σ, HasDerivAt (fun σ => R σ (ζ s) (ζ' s) - σ * A) (D σ (ζ s) (ζ' s) - A) σ := by
    intro σ
    exact ((hder (ζ s) (ζ' s) σ).sub ((hasDerivAt_id σ).mul_const A)).congr_deriv (by simp)
  have hbd : ∀ σ ∈ Set.uIcc 0 s, ‖D σ (ζ s) (ζ' s) - A‖ ≤ ε := by
    intro σ hσ
    have hσ' : |σ| ≤ |s| := by
      have := Set.abs_sub_left_of_mem_uIcc hσ
      simpa using this
    have hd : dist ((σ, ζ s, ζ' s) : ℝ × Phase × Phase) (0, z₀, z₀') < δ := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt hs2 hs3)
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hσ' hsδ
    have := hDδ hd
    rw [Real.dist_eq, hAdef] at this
    simp only at this
    rw [Real.norm_eq_abs]
    exact this.le
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => R σ (ζ s) (ζ' s) - σ * A) (f' := fun σ => D σ (ζ s) (ζ' s) - A)
    (s := Set.uIcc 0 s) (C := ε) (x := 0) (y := s) (fun σ _ => (hg σ).hasDerivWithinAt) hbd
    (convex_uIcc _ _) (by simp) (by simp)
  rw [hRtr s hsδ1, hRtr 0 (by simpa using hδ1pos)]
  have e : R s (ζ s) (ζ' s) - R 0 (ζ s) (ζ' s) - s * A =
      (R s (ζ s) (ζ' s) - s * A) - (R 0 (ζ s) (ζ' s) - 0 * A) := by ring
  rw [e]
  simpa using key

/-- Backward Taylor expansion of the characteristic flow in the starting time. -/
theorem characteristic_backward_isLittleO {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (t : ℝ) (z₀ : Phase) (w : ℝ → Phase)
    (hw : Tendsto w (𝓝 0) (𝓝 z₀)) :
    (fun s : ℝ => φ t (t + s) (w s) - w s +
        s • (z₀.2, selfField ω f t z₀.1)) =o[𝓝 0] fun s => s := by
  set V : ℝ → Phase → Phase := fun r y => (y.2, selfField ω f r y.1) with hV
  have hVc : Continuous (fun p : ℝ × Phase => V p.1 p.2) :=
    (continuous_snd.comp continuous_snd).prodMk
      (hf.field_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hΘ := h.continuous_aux hf
  rw [isLittleO_iff]
  intro η hη
  obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.1 (hVc.continuousAt (x := (t, z₀))) η hη
  have hΘc : ContinuousAt (fun p : ℝ × ℝ × Phase => φ p.1 (t + p.2.1) p.2.2) (t, 0, z₀) := by
    have : Continuous (fun p : ℝ × ℝ × Phase => φ p.1 (t + p.2.1) p.2.2) :=
      hΘ.comp (continuous_fst.prodMk ((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
    exact this.continuousAt
  obtain ⟨δ', hδ', hΘδ⟩ := Metric.continuousAt_iff.1 hΘc δ hδ
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min δ δ' / 2 ∧ dist (w s) z₀ < min δ δ' / 2 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < min δ δ' / 2 := by
      have : IsOpen {s : ℝ | |s| < min δ δ' / 2} := isOpen_lt continuous_abs continuous_const
      exact this.mem_nhds (by simp only [Set.mem_ofPred_eq, abs_zero]; positivity)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), dist (w s) z₀ < min δ δ' / 2 :=
      (Metric.tendsto_nhds.1 hw) _ (by positivity)
    exact h1.and h2
  filter_upwards [hev] with s hs
  obtain ⟨hs1, hs2⟩ := hs
  set V0 := V t z₀ with hV0
  set γ : ℝ → Phase := fun r => φ r (t + s) (w s) with hγ
  have hmem : ∀ r ∈ Set.uIcc t (t + s), ‖V r (γ r) - V0‖ ≤ η := by
    intro r hr
    have hr' : |r - t| ≤ |s| := by
      have := Set.abs_sub_left_of_mem_uIcc hr
      simpa using this
    have hmn : min δ δ' ≤ δ := min_le_left _ _
    have hmn' : min δ δ' ≤ δ' := min_le_right _ _
    have hd : dist ((r, s, w s) : ℝ × ℝ × Phase) (t, 0, z₀) < δ' := by
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ ?_)
      · rw [Real.dist_eq]; linarith
      · rw [Real.dist_eq]; simp only [sub_zero]; linarith
      · linarith
    have h1 := hΘδ hd
    simp only [hγ] at *
    have e0 : φ t (t + 0) z₀ = z₀ := by simp [h.self]
    rw [e0] at h1
    have hd2 : dist ((r, φ r (t + s) (w s)) : ℝ × Phase) (t, z₀) < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ h1
      rw [Real.dist_eq]; linarith
    have := hVδ hd2
    simpa [dist_eq_norm] using this.le
  have hder : ∀ r, HasDerivAt (fun r => γ r - r • V0) (V r (γ r) - V0) r := by
    intro r
    have := (h.deriv (t + s) (w s) r).sub ((hasDerivAt_id r).smul_const V0)
    convert this using 1
    · rfl
    · simp [hV, hγ]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => γ r - r • V0)
    (f' := fun r => V r (γ r) - V0) (s := Set.uIcc t (t + s)) (C := η) (x := t + s) (y := t)
    (fun r _ => (hder r).hasDerivWithinAt) hmem (convex_uIcc _ _)
    (by simp) (by simp)
  have e1 : γ (t + s) = w s := by simp [hγ, h.self]
  have e2 : (γ t - t • V0) - (γ (t + s) - (t + s) • V0) = φ t (t + s) (w s) - w s + s • V0 := by
    rw [e1]
    simp only [hγ, add_smul]
    abel
  have e3 : ‖γ t - t • V0 - (γ (t + s) - (t + s) • V0)‖ ≤ η * ‖s‖ := by
    have := key
    rwa [show t - (t + s) = -s by ring, norm_neg] at this
  rw [e2] at e3
  exact e3

/-- Step (c): `ζ_i(s) = φ_{t,t+s}(Φ_s Z_i)` has derivative
`(0, ΔF_i)` at `0` (particle field minus Vlasov field).  Proof: `Φ_s Z_i` has derivative
`(v_i, F_i)`, and `φ_{t,t+s}(w_s) = w_s - s (v, E_t(x)) + o(s)` for `w_s → z₀`
(`characteristic_backward_isLittleO`, from continuity of `φ` and of the field; no
differentiability of `φ` in `z` is needed). -/
theorem AvgCtx.zeta_hasDerivAt {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (Φ : ℝ → Config N → Config N)
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (t : ℝ) (Z : Config N) (i : Fin N) :
    HasDerivAt (fun s : ℝ => c.φ t (t + s) (Φ s Z i)) ((0 : Pos), forceDefect c.ω c.f t Z i) 0 := by
  have hsol := hc.2.2.sol
  have hchar := hc.2.2.char
  have hω : c.ω = ω := hc.2.1
  have hw : HasDerivAt (fun s => Φ s Z i) ((Z i).2, particleForce (maxCutoffKernel ω (shortCutoff N)) Z i) 0 := by
    have := (hasDerivAt_pi.1 (hΦ.deriv Z 0)) i
    simpa [particleField, hΦ.zero] using this
  have hlo := characteristic_backward_isLittleO hsol hchar t (Φ 0 Z i) (fun s => Φ s Z i)
    hw.continuousAt.tendsto
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hw ⊢
  have e0 : c.φ t (t + 0) (Φ 0 Z i) = Z i := by simp [hchar.self, hΦ.zero]
  have hlo' := hlo.add hw
  refine hlo'.congr_left (fun s => ?_)
  rw [zero_add, e0]
  simp only [hΦ.zero, forceDefect, hω]
  ext <;> simp <;> ring


/-- Lipschitz estimate for the pair function `h^Q`. -/
theorem hQ_dist_le {ψ : Phase → Pos} {Q : Pos → Pos} {Λ Lψ B LQ : ℝ} (hLψ : 0 ≤ Lψ) (hLQ : 0 ≤ LQ)
    (hψb : ∀ z, ‖ψ z‖ ≤ Λ) (hψL : ∀ a b, ‖ψ a - ψ b‖ ≤ Lψ * ‖a - b‖)
    (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : ∀ x y, ‖Q x - Q y‖ ≤ LQ * ‖x - y‖) (a b a' b' : Phase) :
    |hQ ψ Q a b - hQ ψ Q a' b'| ≤ (Lψ * B + 2 * Λ * LQ) * (‖a - a'‖ + ‖b - b'‖) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψb 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQb 0)
  have e : hQ ψ Q a b - hQ ψ Q a' b' =
      inner ℝ ((ψ a - ψ a') - (ψ b - ψ b')) (Q (a.1 - b.1)) +
        inner ℝ (ψ a' - ψ b') (Q (a.1 - b.1) - Q (a'.1 - b'.1)) := by
    unfold hQ
    simp only [inner_sub_left, inner_sub_right]
    ring
  have h1 : ‖(ψ a - ψ a') - (ψ b - ψ b')‖ ≤ Lψ * (‖a - a'‖ + ‖b - b'‖) :=
    (norm_sub_le _ _).trans (by nlinarith [hψL a a', hψL b b'])
  have h2 : ‖ψ a' - ψ b'‖ ≤ 2 * Λ := (norm_sub_le _ _).trans (by linarith [hψb a', hψb b'])
  have h3 : ‖Q (a.1 - b.1) - Q (a'.1 - b'.1)‖ ≤ LQ * (‖a - a'‖ + ‖b - b'‖) := by
    refine (hQL _ _).trans (mul_le_mul_of_nonneg_left ?_ hLQ)
    have : (a.1 - b.1) - (a'.1 - b'.1) = (a - a').1 - (b - b').1 := by simp; abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (norm_fst_le _) (norm_fst_le _))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have i1 : |inner ℝ ((ψ a - ψ a') - (ψ b - ψ b')) (Q (a.1 - b.1))| ≤
      Lψ * (‖a - a'‖ + ‖b - b'‖) * B :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 (hQb _) (norm_nonneg _)
      (by positivity))
  have i2 : |inner ℝ (ψ a' - ψ b') (Q (a.1 - b.1) - Q (a'.1 - b'.1))| ≤
      2 * Λ * (LQ * (‖a - a'‖ + ‖b - b'‖)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
  nlinarith [i1, i2]

/-- Lipschitz estimate for the doubly centred kernel `U^Q`. -/
theorem UQ_dist_le (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos} {Q : Pos → Pos}
    {Λ Lψ B LQ : ℝ} (hLψ : 0 ≤ Lψ) (hLQ : 0 ≤ LQ) (hψc : Continuous ψ) (hQc : Continuous Q)
    (hψb : ∀ z, ‖ψ z‖ ≤ Λ) (hψL : ∀ a b, ‖ψ a - ψ b‖ ≤ Lψ * ‖a - b‖)
    (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : ∀ x y, ‖Q x - Q y‖ ≤ LQ * ‖x - y‖) (a b a' b' : Phase) :
    |UQ μ ψ Q a b - UQ μ ψ Q a' b'| ≤ 2 * (Lψ * B + 2 * Λ * LQ) * (‖a - a'‖ + ‖b - b'‖) := by
  set M := Lψ * B + 2 * Λ * LQ with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Λ := (norm_nonneg _).trans (hψb 0)
    have : 0 ≤ B := (norm_nonneg _).trans (hQb 0)
    positivity
  have hd := hQ_dist_le hLψ hLQ hψb hψL hQb hQL
  have hh : Continuous (fun p : Phase × Phase => hQ ψ Q p.1 p.2) := by
    unfold hQ
    exact ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.fst).sub (continuous_snd.fst)))
  have hbd : ∀ a b, |hQ ψ Q a b| ≤ (Λ + Λ) * B := fun a b => abs_hQ_le ψ Q hψb hQb a b
  have hint1 : ∀ b, Integrable (fun w => hQ ψ Q w b) μ := fun b =>
    Integrable.of_bound (C := (Λ + Λ) * B)
      (hh.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbd w b)
  have hint2 : ∀ a, Integrable (fun w => hQ ψ Q a w) μ := fun a =>
    Integrable.of_bound (C := (Λ + Λ) * B)
      (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbd a w)
  have p1 : ∀ b b', |projFirst μ (hQ ψ Q) b - projFirst μ (hQ ψ Q) b'| ≤ M * ‖b - b'‖ := by
    intro b b'
    unfold projFirst
    rw [← integral_sub (hint1 b) (hint1 b'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M * ‖b - b'‖)
      (Filter.Eventually.of_forall fun w => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    simpa using hd w b w b'
  have p2 : ∀ a a', |projSecond μ (hQ ψ Q) a - projSecond μ (hQ ψ Q) a'| ≤ M * ‖a - a'‖ := by
    intro a a'
    unfold projSecond
    rw [← integral_sub (hint2 a) (hint2 a'), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M * ‖a - a'‖)
      (Filter.Eventually.of_forall fun w => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]
    simpa using hd a w a' w
  have e : UQ μ ψ Q a b - UQ μ ψ Q a' b' = (hQ ψ Q a b - hQ ψ Q a' b') -
      (projFirst μ (hQ ψ Q) b - projFirst μ (hQ ψ Q) b') -
      (projSecond μ (hQ ψ Q) a - projSecond μ (hQ ψ Q) a') := by
    unfold UQ; ring
  rw [e]
  have := hd a b a' b'
  have := p1 b b'
  have := p2 a a'
  have h1 := abs_sub (hQ ψ Q a b - hQ ψ Q a' b' - (projFirst μ (hQ ψ Q) b - projFirst μ (hQ ψ Q) b'))
    (projSecond μ (hQ ψ Q) a - projSecond μ (hQ ψ Q) a')
  have h2 := abs_sub (hQ ψ Q a b - hQ ψ Q a' b') (projFirst μ (hQ ψ Q) b - projFirst μ (hQ ψ Q) b')
  nlinarith [norm_nonneg (a - a'), norm_nonneg (b - b')]

/-- On `[-1, T+1]` the self field is `C`-Lipschitz. -/
theorem AvgCtx.Admissible.selfField_lipschitz {c : AvgCtx} {T c' C Ψ : ℝ}
    (adm : c.Admissible T c' C Ψ) :
    ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal C) (selfField c.ω c.f τ) := by
  intro τ hτ
  have hb := adm.bounds τ hτ
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((hb.fieldContDiff.differentiable (by norm_num))) (fun x => ?_)
  have := hb.fderiv_field_le x
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ ((norm_nonneg _).trans this)]
  exact this

/-- Uniform Lipschitz dependence of the characteristics on the initial point, for times in
`[-1, T+1]`. -/
theorem AvgCtx.Admissible.char_lipschitz {c : AvgCtx} {T c' C Ψ : ℝ}
    (adm : c.Admissible T c' C Ψ)
    {τ s : ℝ} (hτ : τ ∈ Set.Icc (-1 : ℝ) (T + 1)) (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (y z : Phase) :
    ‖c.φ τ s y - c.φ τ s z‖ ≤
      Real.exp ((max 1 (Real.toNNReal C) : NNReal) * (T + 2)) * ‖y - z‖ := by
  have hF : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), LipschitzOnWith (max 1 (Real.toNNReal C))
      (vlasovField (selfField c.ω c.f) r) Set.univ := fun r hr =>
    by
      have hG : ∀ τ', LipschitzWith (Real.toNNReal C)
          ((fun (τ' : ℝ) (x : Pos) => selfField c.ω c.f (clampTr T τ') x) τ') := fun τ' =>
        adm.selfField_lipschitz _ (clampTr_mem (hr.1.trans hr.2) τ')
      have := (lipschitzWith_vlasovField hG r).lipschitzOnWith (s := Set.univ)
      have e : vlasovField (fun (τ' : ℝ) (x : Pos) => selfField c.ω c.f (clampTr T τ') x) r =
          vlasovField (selfField c.ω c.f) r := by
        funext z; simp [vlasovField, clampTr_of_mem hr]
      rw [e] at this
      exact this
  have := dist_le_of_solutions_Icc (F := vlasovField (selfField c.ω c.f)) (S := Set.univ)
    (K := max 1 (Real.toNNReal C)) (c := -1) (d := T + 1) hF
    (f := fun r => c.φ r s y) (g := fun r => c.φ r s z)
    (fun r _ => adm.char.deriv s y r) (fun _ _ => trivial)
    (fun r _ => adm.char.deriv s z r) (fun _ _ => trivial) hs hτ
  rw [adm.char.self, adm.char.self] at this
  rw [← dist_eq_norm, ← dist_eq_norm]
  have habs : |τ - s| ≤ T + 2 := by
    rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hs.1, hs.2]
  have hexp : Real.exp ((max 1 (Real.toNNReal C) : NNReal) * |τ - s|) ≤
      Real.exp ((max 1 (Real.toNNReal C) : NNReal) * (T + 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs (by positivity))
  calc dist (c.φ τ s y) (c.φ τ s z) ≤ dist y z * Real.exp ((max 1 (Real.toNNReal C) : NNReal) * |τ - s|) :=
        this
    _ ≤ dist y z * Real.exp ((max 1 (Real.toNNReal C) : NNReal) * (T + 2)) :=
        mul_le_mul_of_nonneg_left hexp dist_nonneg
    _ = _ := mul_comm _ _

/-- `U^Q` is symmetric for an odd kernel `Q`. -/
theorem UQ_symm_odd (μ : Measure Phase) (ψ : Phase → Pos) (Q : Pos → Pos)
    (hQo : ∀ x, Q (-x) = -Q x) (a b : Phase) : UQ μ ψ Q a b = UQ μ ψ Q b a := by
  have hs : ∀ a b, hQ ψ Q a b = hQ ψ Q b a := by
    intro a b
    unfold hQ
    have : b.1 - a.1 = -(a.1 - b.1) := by abel
    rw [this, hQo, inner_neg_right, ← inner_neg_left, neg_sub]
  have e : ∀ b, projFirst μ (hQ ψ Q) b = projSecond μ (hQ ψ Q) b := by
    intro b
    unfold projFirst projSecond
    simp_rw [hs _ b]
  unfold UQ
  rw [hs a b, e b, e a]
  ring

/-- `K^τ` is odd. -/
theorem AvgCtx.Ktau_neg (c : AvgCtx) (N : ℕ) (x : Pos) : c.Ktau N (-x) = -c.Ktau N x := by
  unfold AvgCtx.Ktau maxCutoffKernel
  simp [norm_neg, smul_neg]

/-- `P^l` is symmetric. -/
theorem AvgCtx.primP_symm (c : AvgCtx) (N : ℕ) (l t : ℝ) (a b : Phase) :
    c.primP N l t a b = c.primP N l t b a := by
  unfold AvgCtx.primP AvgCtx.primPQ
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [AvgCtx.Ukernel]
  rw [UQ_symm_odd _ _ _ (c.Ktau_neg N)]

/-- Reading off the `v`-gradients of `P^l` from its Fréchet derivative. -/
theorem AvgCtx.gP_of_hasFDerivAt (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase)
    {L : Phase × Phase →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2) L (z, z')) (a b : Pos) :
    L (((0 : Pos), a), ((0 : Pos), b)) =
      inner ℝ (c.gP N l t z z') a + inner ℝ (c.gP N l t z' z) b := by
  have e1 : HasFDerivAt (fun v : Pos => c.primP N l t (z.1, v) z')
      (L.comp ((ContinuousLinearMap.inr ℝ Pos Pos).prod (0 : Pos →L[ℝ] Phase))) z.2 := by
    have hc : HasFDerivAt (fun v : Pos => (((z.1, v) : Phase), z'))
        ((ContinuousLinearMap.inr ℝ Pos Pos).prod (0 : Pos →L[ℝ] Phase)) z.2 :=
      (hasFDerivAt_prodMk_right z.1 z.2).prodMk (hasFDerivAt_const z' z.2)
    have := hL.comp z.2 (by simpa using hc)
    exact this
  have e2 : HasFDerivAt (fun v : Pos => c.primP N l t (z'.1, v) z)
      (L.comp ((0 : Pos →L[ℝ] Phase).prod (ContinuousLinearMap.inr ℝ Pos Pos))) z'.2 := by
    have hc : HasFDerivAt (fun v : Pos => (z, ((z'.1, v) : Phase)))
        ((0 : Pos →L[ℝ] Phase).prod (ContinuousLinearMap.inr ℝ Pos Pos)) z'.2 :=
      (hasFDerivAt_const z z'.2).prodMk (hasFDerivAt_prodMk_right z'.1 z'.2)
    have := hL.comp z'.2 (by simpa using hc)
    have hsym : (fun v : Pos => c.primP N l t (z'.1, v) z) =
        (fun q : Phase × Phase => c.primP N l t q.1 q.2) ∘ (fun v : Pos => (z, ((z'.1, v) : Phase))) := by
      funext v; exact c.primP_symm N l t _ _
    rw [hsym]
    exact this
  have g1 : inner ℝ (c.gP N l t z z') a = L (((0 : Pos), a), ((0 : Pos), (0 : Pos))) := by
    unfold AvgCtx.gP gradV
    rw [e1.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply]
    simp
    rfl
  have g2 : inner ℝ (c.gP N l t z' z) b = L (((0 : Pos), (0 : Pos)), ((0 : Pos), b)) := by
    unfold AvgCtx.gP gradV
    rw [e2.hasGradientAt.gradient, InnerProductSpace.toDual_symm_apply]
    simp
    rfl
  rw [g1, g2, ← map_add]
  congr 1
  ext <;> simp

/-- Lebesgue measure on `Phase` is an additive Haar measure. -/
theorem phase_isAddHaar : (volume : Measure Phase).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _

/-- Lebesgue measure on `Phase × Phase` is an additive Haar measure. -/
theorem phase2_isAddHaar : (volume : Measure (Phase × Phase)).IsAddHaarMeasure := by
  have := phase_isAddHaar
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _

/-- Step (d): for a.e. `(z, z')`, `(z, z') ↦ P^l_t(z, z')` is (jointly)
differentiable with `v`-partial gradients `g_{zz'}` and `g_{z'z}` (the second by the symmetry
`P(z, z') = P(z', z)`, `K^τ` odd).  Proof (differs from the kink-set hint): for each `u` the
integrand is Lipschitz in `(z, z')` uniformly in `u` (`K^τ`, `ψ_{t+u}` Lipschitz, `φ_{t+u,t}`
Lipschitz by Gronwall), hence differentiable a.e. by Rademacher; the bad set is measurable, so by
Fubini for a.e. `(z, z')` the integrand is differentiable for a.e. `u`, and
`hasFDerivAt_integral_of_dominated_loc_of_lip` applies.  No differentiability of `φ` is needed.
The `x`-gradient is not needed (it multiplies `0`: Q10). -/
theorem AvgCtx.primP_ae_hasFDerivAt {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 2 ≤ N)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (T + 1 / 2)) :
    ∀ᵐ p ∂(volume : Measure (Phase × Phase)), ∃ L : Phase × Phase →L[ℝ] ℝ,
      HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2) L p ∧
      ∀ a b : Pos, L (((0 : Pos), a), ((0 : Pos), b)) =
        inner ℝ (c.gP N l t p.1 p.2) a + inner ℝ (c.gP N l t p.2 p.1) b := by
  have adm := hc.2.2
  have hcω : c.ω = ω := hc.2.1
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc (by omega : 1 ≤ N)
  obtain ⟨LK, hLK0, hLK⟩ := Ktau_bound_lipschitz hχ
  obtain ⟨-, hKl⟩ := hLK c hc.1 ω hω hcω N (by omega)
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemI : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (adm.psi.bound t ht' 0)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / shortCutoff N ^ 2 := ⟨_, rfl⟩
  obtain ⟨LQ, hLQ⟩ : ∃ LQ : ℝ, LQ = LK / shortCutoff N ^ 3 := ⟨_, rfl⟩
  have hLQ0 : 0 ≤ LQ := by
    rw [hLQ]
    exact div_nonneg hLK0 (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) 3)
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = Real.exp ((max 1 (Real.toNNReal C) : NNReal) * (T + 2)) :=
    ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = 4 * (Ψ * B + 2 * Ψ * LQ) * K' := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc, hK']; positivity
  have hWc := AvgCtx.continuous_Wtil hω hcω adm ht' hKc hKb
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Phase → Phase → ℝ, W = fun u a b => c.Wtil (c.Ktau N) T t u a b :=
    ⟨_, rfl⟩
  have hWc' : Continuous (fun p : ℝ × Phase × Phase => W p.1 p.2.1 p.2.2) := by rw [hW]; exact hWc
  have hWU : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ a b, W s a b =
      c.Ukernel (c.Ktau N) (t + s) (c.φ (t + s) t a) (c.φ (t + s) t b) := by
    intro s hs a b
    rw [hW]
    exact (AvgCtx.Ukernel_path_eq_Wtil hω hcω adm ht' hKc (hmemI s hs) a b).symm
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Phase × Phase → ℝ, F = fun s p => (1 - s / l) * W s p.1 p.2 :=
    ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    rw [hF]
    have : Continuous (fun q : ℝ × (Phase × Phase) => W q.1 q.2.1 q.2.2) := hWc'
    exact (by fun_prop : Continuous fun q : ℝ × (Phase × Phase) => 1 - q.1 / l).mul this
  have hPeq : ∀ p : Phase × Phase, c.primP N l t p.1 p.2 = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, F s p := by
    intro p
    unfold AvgCtx.primP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le hl.le] at hs
    simp only [hF, hWU s hs, AvgCtx.pathAt]
  have hWlip : ∀ s ∈ Set.Icc (0 : ℝ) l, ∀ p p' : Phase × Phase,
      |W s p.1 p.2 - W s p'.1 p'.2| ≤ Lc * ‖p - p'‖ := by
    intro s hs p p'
    have hm := hmemI s hs
    rw [hWU s hs, hWU s hs]
    have hprob := vlasovMeasure_isProbability (adm.bounds _ hm)
    have hψL : ∀ a b : Phase, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Ψ * ‖a - b‖ := by
      intro a b
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := c.ψ (t + s)) (s := Set.univ)
        (C := Ψ) (x := b) (y := a)
        (fun x _ => ((adm.psi.contDiff _ hm).differentiable (by norm_num)) x)
        (fun x _ => adm.psi.bound_fderiv _ hm x) convex_univ trivial trivial
      exact h1
    have hU := UQ_dist_le (Λ := Ψ) (Lψ := Ψ) (B := B) (LQ := LQ) (vlasovMeasure c.f (t + s)) hΨ0 hLQ0 (adm.psi.contDiff _ hm).continuous hKc
      (fun z => adm.psi.bound _ hm z) hψL (fun x => by rw [hB]; exact hKb x)
      (fun x y => by rw [hLQ]; exact hKl x y) (c.φ (t + s) t p.1) (c.φ (t + s) t p.2)
      (c.φ (t + s) t p'.1) (c.φ (t + s) t p'.2)
    have hd1 := adm.char_lipschitz hm ht' p.1 p'.1
    have hd2 := adm.char_lipschitz hm ht' p.2 p'.2
    have hn1 : ‖p.1 - p'.1‖ ≤ ‖p - p'‖ := norm_fst_le (p - p')
    have hn2 : ‖p.2 - p'.2‖ ≤ ‖p - p'‖ := norm_snd_le (p - p')
    have hK'0 : 0 ≤ K' := by rw [hK']; positivity
    have hM0 : 0 ≤ Ψ * B + 2 * Ψ * LQ := by positivity
    simp only [AvgCtx.Ukernel] at *
    rw [← hK'] at hd1 hd2
    refine hU.trans ?_
    have hs2 : ‖c.φ (t + s) t p.1 - c.φ (t + s) t p'.1‖ + ‖c.φ (t + s) t p.2 - c.φ (t + s) t p'.2‖ ≤
        2 * K' * ‖p - p'‖ := by
      have := mul_le_mul_of_nonneg_left hn1 hK'0
      have := mul_le_mul_of_nonneg_left hn2 hK'0
      linarith
    calc 2 * (Ψ * B + 2 * Ψ * LQ) * (‖c.φ (t + s) t p.1 - c.φ (t + s) t p'.1‖ +
          ‖c.φ (t + s) t p.2 - c.φ (t + s) t p'.2‖)
        ≤ 2 * (Ψ * B + 2 * Ψ * LQ) * (2 * K' * ‖p - p'‖) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = Lc * ‖p - p'‖ := by rw [hLc]; ring
  have := phase2_isAddHaar
  have hFlip : ∀ s ∈ Set.Icc (0 : ℝ) l, LipschitzWith (Real.toNNReal Lc) (F s) := by
    intro s hs
    refine LipschitzWith.of_dist_le_mul (fun p p' => ?_)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLc0, hF]
    simp only
    have hs0 : 0 ≤ s / l := div_nonneg hs.1 hl.le
    have hs1 : s / l ≤ 1 := (div_le_one hl).2 hs.2
    have hw : |1 - s / l| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul]
    calc |1 - s / l| * |W s p.1 p.2 - W s p'.1 p'.2| ≤ 1 * (Lc * ‖p - p'‖) :=
          mul_le_mul hw (hWlip s hs p p') (abs_nonneg _) zero_le_one
      _ = Lc * ‖p - p'‖ := one_mul _
  have hgood : MeasurableSet {q : ℝ × (Phase × Phase) | DifferentiableAt ℝ (F q.1) q.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hFc
  have hae : ∀ᵐ p ∂(volume : Measure (Phase × Phase)),
      ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) l)), DifferentiableAt ℝ (F s) p := by
    have h1 : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) l)),
        ∀ᵐ p ∂(volume : Measure (Phase × Phase)), DifferentiableAt ℝ (F s) p := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall (fun s hs =>
        LipschitzWith.ae_differentiableAt (μ := (volume : Measure (Phase × Phase))) (hFlip s ⟨hs.1.le, hs.2⟩))
    exact (Measure.ae_ae_comm (p := fun s p => DifferentiableAt ℝ (F s) p) hgood).1 h1
  filter_upwards [hae] with p hp
  have hcont : ∀ q : Phase × Phase, Continuous (fun s => F s q) := fun q =>
    hFc.comp (continuous_id.prodMk continuous_const)
  have hmeas : Measurable (fun s : ℝ => fderiv ℝ (F s) p) :=
    (measurable_fderiv_with_param ℝ hFc).comp (measurable_id.prodMk measurable_const)
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict (Set.Ioc (0 : ℝ) l)) (F := fun q s => F s q)
    (F' := fun s => fderiv ℝ (F s) p) (x₀ := p) (s := Set.univ) (bound := fun _ => Lc)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun q => (hcont q).aestronglyMeasurable)
    ((hcont p).integrableOn_Ioc) hmeas.aestronglyMeasurable
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun s hs => ?_)
      have := (hFlip s ⟨hs.1.le, hs.2⟩).lipschitzOnWith (s := Set.univ)
      rwa [← Real.nnabs_of_nonneg hLc0] at this)
    (integrable_const _)
    (hp.mono fun s hs => hs.hasFDerivAt)
  have hfd : HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2)
      ((N : ℝ)⁻¹ • ∫ s, fderiv ℝ (F s) p ∂(volume.restrict (Set.Ioc (0 : ℝ) l))) p := by
    have h2 := key.2.const_mul ((N : ℝ)⁻¹)
    have e : (fun q : Phase × Phase => c.primP N l t q.1 q.2) =
        fun q => (N : ℝ)⁻¹ * ∫ s, F s q ∂(volume.restrict (Set.Ioc (0 : ℝ) l)) := by
      funext q
      rw [hPeq q, intervalIntegral.integral_of_le hl.le]
    rw [e]
    exact h2
  exact ⟨_, hfd, fun a b => c.gP_of_hasFDerivAt N l t p.1 p.2 hfd a b⟩

/-- A.e. statement on pairs transfers through `Z ↦ (Z i, Z j)`, `i ≠ j` (two applications of
`volume_preserving_piFinSuccAbove` and a quasi-measure-preserving projection). -/
theorem ae_config_of_ae_pair_aux {α : Type} [MeasureSpace α] [SigmaFinite (volume : Measure α)] {N : ℕ} {i j : Fin N} (hij : i ≠ j) {P : α × α → Prop}
    (h : ∀ᵐ p ∂(volume : Measure (α × α)), P p) :
    ∀ᵐ Z ∂(volume : Measure (Fin N → α)), P (Z i, Z j) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.pos; omega⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j'.pos; omega⟩
  have e1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1 + 1) => α) i
  have e2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => α) j'
  have e3 : MeasurePreserving (Prod.map (id : α → α) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) j'))
      ((volume : Measure α).prod (volume : Measure (Fin (m+1) → α))) ((volume : Measure α).prod (volume : Measure (α × (Fin m → α)))) :=
    (MeasurePreserving.id _).prod e2
  have e4 : QuasiMeasurePreserving (Prod.map (id : α → α) (Prod.fst : α × (Fin m → α) → α))
      ((volume : Measure α).prod (volume : Measure (α × (Fin m → α)))) ((volume : Measure α).prod (volume : Measure α)) :=
    (MeasurePreserving.id _).quasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
  have := (e4.comp (e3.quasiMeasurePreserving.comp e1.quasiMeasurePreserving)).ae h
  filter_upwards [this] with Z hZ
  convert hZ using 2 <;> simp [MeasurableEquiv.piFinSuccAbove, Prod.map, Function.comp, Fin.insertNthEquiv, Fin.removeNth]

/-- A.e. statement on pairs transfers to `Config N` through `Z ↦ (Z i, Z j)`, `i ≠ j`. -/
theorem ae_config_of_ae_pair {N : ℕ} {i j : Fin N} (hij : i ≠ j) {P : Phase × Phase → Prop}
    (h : ∀ᵐ p ∂(volume : Measure (Phase × Phase)), P p) :
    ∀ᵐ Z ∂(volume : Measure (Config N)), P (Z i, Z j) :=
  ae_config_of_ae_pair_aux hij h

/-- **`eq:translation`** (A.S4.2; R4.4.2, Q10). -/
theorem DN_primitive_eq :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → tauScale N ≤ 1 / 2 → tauScale N * Real.log N ^ 2 ≤ 1 / 2 →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ l : ℝ, 0 < l → l ≤ 1 / 2 → ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (T + 1 / 2), ∀ i j : Fin N, i ≠ j →
      ∀ᵐ Z ∂(volume : Measure (Config N)),
        HasDNDerivAt Φ (fun s Z => c.primP N l s (Z i) (Z j)) t Z
          (-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N + c.primB N l t (Z i) (Z j)
            + inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
            + inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ N hN _ _ c hc Φ hΦ l hl hl1 t ht i j hij
  have hsol := hc.2.2.sol
  have hchar := hc.2.2.char
  filter_upwards [ae_config_of_ae_pair hij (AvgCtx.primP_ae_hasFDerivAt hχ hω hc hN hl hl1 ht)] with Z hZ
  obtain ⟨L, hL, hLv⟩ := hZ
  set ζi := fun s : ℝ => c.φ t (t + s) (Φ s Z i) with hζi
  set ζj := fun s : ℝ => c.φ t (t + s) (Φ s Z j) with hζj
  have h00 : ζi 0 = Z i ∧ ζj 0 = Z j := by
    simp [hζi, hζj, hchar.self, hΦ.zero]
  have hdi := c.zeta_hasDerivAt hc Φ hΦ t Z i
  have hdj := c.zeta_hasDerivAt hc Φ hΦ t Z j
  have hpair : HasDerivAt (fun s => (ζi s, ζj s)) (((0 : Pos), forceDefect c.ω c.f t Z i),
      ((0 : Pos), forceDefect c.ω c.f t Z j)) 0 := hdi.prodMk hdj
  have hchain : HasDerivAt (fun s => c.primP N l t (ζi s) (ζj s))
      (inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
        + inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)) 0 := by
    have hL' : HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2) L
        (ζi 0, ζj 0) := by
      rw [h00.1, h00.2]; exact hL
    have := hL'.comp_hasDerivAt (0 : ℝ) hpair
    rw [hLv] at this
    exact this
  have hsub := c.Rtr_sub_isLittleO hχ hω hc hN hl hl1 ht ζi ζj (Z i) (Z j)
    (by have := hdi.continuousAt.tendsto; rwa [show c.φ t (t + 0) (Φ 0 Z i) = Z i from h00.1] at this)
    (by have := hdj.continuousAt.tendsto; rwa [show c.φ t (t + 0) (Φ 0 Z j) = Z j from h00.2] at this)
  have hD : HasDerivAt (fun s : ℝ => s * (-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N
      + c.primB N l t (Z i) (Z j))) (-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N
      + c.primB N l t (Z i) (Z j)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
  have hfun : ∀ s, c.primP N l (t + s) (Φ s Z i) (Φ s Z j) =
      (c.Rtr N l t s (ζi s) (ζj s) - c.Rtr N l t 0 (ζi s) (ζj s)) + c.primP N l t (ζi s) (ζj s) := by
    intro s
    have h1 := c.primP_eq_Rtr hsol hchar N l t s (Φ s Z i) (Φ s Z j)
    have h2 := c.primP_eq_Rtr hsol hchar N l t 0 (ζi s) (ζj s)
    simp only [add_zero, hchar.self] at h2
    rw [h1, h2]; ring
  have hA : HasDerivAt (fun s : ℝ => c.Rtr N l t s (ζi s) (ζj s) - c.Rtr N l t 0 (ζi s) (ζj s))
      (-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N + c.primB N l t (Z i) (Z j)) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine hsub.congr_left (fun s => ?_)
    simp [hζi, hζj, smul_eq_mul]
  have htot := hA.add hchain
  have hfun' : (fun s : ℝ => c.primP N l (t + s) (Φ s Z i) (Φ s Z j)) = _ := funext hfun
  rw [HasDNDerivAt, hfun']
  convert htot using 1
  ring

end CoulombCutoff
