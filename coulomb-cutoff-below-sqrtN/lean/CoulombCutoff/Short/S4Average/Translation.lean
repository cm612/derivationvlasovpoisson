module

public import CoulombCutoff.Short.S4Average.Defs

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

open MeasureTheory Asymptotics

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

/-- Step (b), BLACK BOX (sorry): `∂_s R(s, ζ, ζ')` is jointly continuous in `(s, ζ, ζ')` (joint
continuity of `(u, z, z') ↦ U_{t+u}(φ_{t+u,t} z, φ_{t+u,t} z')`, as in `Gamma.lean`
`continuous_weighted_Ukernel` but with the time `u` varying, and `characteristic.continuous`), and
`∂_s R(0, ζ, ζ') = -U_t(ζ, ζ')/N + B^l(ζ, ζ')` (Leibniz rule; the upper-limit term vanishes
since the weight is `0` at `u = s + l`, the weight derivative is `1/l`).  Consequence used:
`R(s, ζ s, ζ' s) - R(0, ζ s, ζ' s) = s (-U/N + B)(z₀, z₀') + o(s)` when `ζ → z₀, ζ' → z₀'`. -/
theorem AvgCtx.Rtr_sub_isLittleO {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 2 ≤ N)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (T + 1 / 2))
    (ζ ζ' : ℝ → Phase) (z₀ z₀' : Phase)
    (hζ : Filter.Tendsto ζ (nhds 0) (nhds z₀)) (hζ' : Filter.Tendsto ζ' (nhds 0) (nhds z₀')) :
    (fun s : ℝ => c.Rtr N l t s (ζ s) (ζ' s) - c.Rtr N l t 0 (ζ s) (ζ' s) -
        s * (-(c.Ukernel (c.Ktau N) t z₀ z₀') / N + c.primB N l t z₀ z₀')) =o[nhds 0]
      fun s => s := by
  sorry

/-- Step (c), BLACK BOX (sorry): `ζ_i(s) = φ_{t,t+s}(Φ_s Z_i)` has derivative
`(0, ΔF_i)` at `0` (particle field minus Vlasov field).  Hint: `φ_{t,r}(z)` is `C¹` in `z`
(variation equation, `Infra/Flow/Variation.lean`: `flow_differentiableAt`,
`flow_fderiv_hasDerivAt`; `characteristic_hasFDerivAt` needs an `IsShortDatum` which
`AvgCtx.Admissible` does not carry, so it cannot be applied as stated) and
`∂_r φ_{t,r}(z)|_{r=t} = -(v, E_t(x))`, `Φ_s Z_i` has derivative `(v_i, F_i)` at `0`. -/
theorem AvgCtx.zeta_hasDerivAt {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (Φ : ℝ → Config N → Config N)
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (t : ℝ) (Z : Config N) (i : Fin N) :
    HasDerivAt (fun s : ℝ => c.φ t (t + s) (Φ s Z i)) ((0 : Pos), forceDefect c.ω c.f t Z i) 0 := by
  sorry

/-- Step (d), BLACK BOX (sorry): for a.e. `(z, z')`, `(z, z') ↦ P^l_t(z, z')` is (jointly)
differentiable with `v`-partial gradients `g_{zz'}` and `g_{z'z}` (the second by the symmetry
`P(z, z') = P(z', z)`, `K^τ` odd).  Hint: `K^τ` is Lipschitz with a kink only on `|x| = ε`; for
a.e. `(z, z')` the set of `u` with `|R_u(z, z')| = ε` is null (Fubini); apply
`hasFDerivAt_integral_of_dominated_loc_of_lip` to the `u`-integral, with `φ_{t+u,t}` `C¹`
(`characteristic_hasFDerivAt`).  The `x`-gradient is not needed (it multiplies `0`: Q10). -/
theorem AvgCtx.primP_ae_hasFDerivAt {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 2 ≤ N)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1 / 2) {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (T + 1 / 2)) :
    ∀ᵐ p ∂(volume : Measure (Phase × Phase)), ∃ L : Phase × Phase →L[ℝ] ℝ,
      HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2) L p ∧
      ∀ a b : Pos, L (((0 : Pos), a), ((0 : Pos), b)) =
        inner ℝ (c.gP N l t p.1 p.2) a + inner ℝ (c.gP N l t p.2 p.1) b := by
  sorry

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
