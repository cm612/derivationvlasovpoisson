module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Long.S4Pair.MeasPre
public import CoulombCutoff.Long.S4Pair.MeasGlobal

/-!
# rev3 §4.3: auxiliary lemmas for `rowGood_measurableSet` (node B.4.10)

Auxiliary to `rowGood_measurableSet` (`R.lean`; rev3 L1268-1272, "this choice is measurable"); no
numbered statement is realised here.  The set of `(t, Z̃)` at which a fixed `S ⊆ [N]` is row-good
is a finite Boolean combination of sublevel sets of the finite sums of `V_{ik}`, `Z^*_{ik}` and
`H_{g^τ}(z_i, z_k)`, so it is measurable as soon as these three functions of `(t, Z̃)` are
(`rowg_measurableSet_of_measurable`, proved).  The measurability of the three functions is
`rowg_measurable_Vvis`, `rowg_measurable_Zstar`, `rowg_measurable_HDg` (`HDg` proved from
`PairEnv.gP_tau_measurable_global`, itself reduced in `MeasGlobal` to the negative-time leaf
`PairEnv.gP_tau_measurable_neg`, risk H; the other two are proved).

Main declarations: `rowg_measurableSet_of_measurable`, `rowg_measurable_Vvis`,
`rowg_measurable_Zstar`, `rowg_measurable_HDg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **Assembly**: row-goodness of a fixed `S` is a measurable condition on `(t, Z̃)` once
`V_{ik}`, `Z^*_{ik}`, `H_{g^τ}(z_i, z_k)` are measurable functions of `(t, Z̃)`. -/
theorem rowg_measurableSet_of_measurable (e : PairEnv) (N : ℕ) (σ : ℝ) (S : Finset (Fin N))
    (hV : ∀ i k : Fin N, Measurable fun q : ℝ × Config N => e.Vvis N q.1 (q.2 i) (q.2 k))
    (hZ : ∀ i k : Fin N, Measurable fun q : ℝ × Config N => e.Zstar N q.1 (q.2 i) (q.2 k))
    (hH : ∀ i k : Fin N, Measurable fun q : ℝ × Config N => e.HDg N q.1 (q.2 i) (q.2 k)) :
    MeasurableSet {q : ℝ × Config N | IsRowGoodLong e N q.1 q.2 σ S} := by
  classical
  have h1 : MeasurableSet {q : ℝ × Config N | ∀ i ∈ S,
      ∑ k ∈ Finset.univ.erase i, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} := by
    have : {q : ℝ × Config N | ∀ i ∈ S,
        ∑ k ∈ Finset.univ.erase i, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} =
        ⋂ i, ⋂ (_ : i ∈ S), {q : ℝ × Config N |
          ∑ k ∈ Finset.univ.erase i, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} := by
      ext q; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (Finset.measurable_sum _ fun k _ => hV i k) measurable_const
  have h2 : MeasurableSet {q : ℝ × Config N | ∀ k,
      ∑ i ∈ S.erase k, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} := by
    have : {q : ℝ × Config N | ∀ k,
        ∑ i ∈ S.erase k, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} =
        ⋂ k, {q : ℝ × Config N |
          ∑ i ∈ S.erase k, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} := by
      ext q; simp
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    exact measurableSet_le (Finset.measurable_sum _ fun i _ => hV i k) measurable_const
  have h3 : MeasurableSet {q : ℝ × Config N | ∀ i j, i ≠ j → 1 ≤ e.Zstar N q.1 (q.2 i) (q.2 j) →
      i ∉ S ∧ j ∉ S} := by
    have : {q : ℝ × Config N | ∀ i j, i ≠ j → 1 ≤ e.Zstar N q.1 (q.2 i) (q.2 j) →
        i ∉ S ∧ j ∉ S} = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), ({q : ℝ × Config N |
          1 ≤ e.Zstar N q.1 (q.2 i) (q.2 j)}ᶜ ∪ {_q | i ∉ S ∧ j ∉ S}) := by
      ext q; simp [imp_iff_not_or]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_le measurable_const (hZ i j)).compl.union (MeasurableSet.const _)
  have h4 : MeasurableSet {q : ℝ × Config N | ∀ i ∈ S, ∑ i' ∈ S.erase i, e.HDg N q.1 (q.2 i) (q.2 i') ≤
      ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N))} := by
    have : {q : ℝ × Config N | ∀ i ∈ S, ∑ i' ∈ S.erase i, e.HDg N q.1 (q.2 i) (q.2 i') ≤
        ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N))} =
        ⋂ i, ⋂ (_ : i ∈ S), {q : ℝ × Config N | ∑ i' ∈ S.erase i, e.HDg N q.1 (q.2 i) (q.2 i') ≤
          ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 *
            MLong e.β N))} := by
      ext q; simp
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (Finset.measurable_sum _ fun i' _ => hH i i') measurable_const
  have : {q : ℝ × Config N | IsRowGoodLong e N q.1 q.2 σ S} =
      {q : ℝ × Config N | ∀ i ∈ S,
        ∑ k ∈ Finset.univ.erase i, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} ∩
      ({q : ℝ × Config N | ∀ k,
        ∑ i ∈ S.erase k, e.Vvis N q.1 (q.2 i) (q.2 k) ≤ D0Long e.κ N} ∩
      ({q : ℝ × Config N | ∀ i j, i ≠ j → 1 ≤ e.Zstar N q.1 (q.2 i) (q.2 j) →
        i ∉ S ∧ j ∉ S} ∩
      {q : ℝ × Config N | ∀ i ∈ S, ∑ i' ∈ S.erase i, e.HDg N q.1 (q.2 i) (q.2 i') ≤
        ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 *
          MLong e.β N))})) := by
    ext q; simp only [IsRowGoodLong, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [this]
  exact h1.inter (h2.inter (h3.inter h4))

/-- A parametric interval integral of a jointly measurable integrand is measurable. -/
theorem rowg_measurable_param_integral {α : Type*} [MeasurableSpace α] (G : α → ℝ → ℝ)
    (hG : Measurable (Function.uncurry G)) (a b : ℝ) :
    Measurable fun x => ∫ s in a..b, G x s := by
  simp only [intervalIntegral]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))
      (f := Function.uncurry G) hG.stronglyMeasurable).measurable.sub
    (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))
      (f := Function.uncurry G) hG.stronglyMeasurable).measurable

/-- The norm of the relative path is jointly measurable in `((t, Z̃), s)`. -/
theorem rowg_measurable_relPos (e : PairEnv) (N : ℕ) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (i k : Fin N) :
    Measurable fun p : (ℝ × Config N) × ℝ => ‖e.ctx.relPos p.1.1 p.2 (p.1.2 i) (p.1.2 k)‖ := by
  have hc : Continuous fun p : ℝ × ℝ × Phase => e.φ p.1 p.2.1 p.2.2 :=
    IsVlasovCharacteristic.continuous_aux hsol hchar
  have h1 : ∀ j : Fin N, Continuous fun p : (ℝ × Config N) × ℝ =>
      e.φ (p.1.1 + p.2) p.1.1 (p.1.2 j) := fun j =>
    hc.comp ((continuous_fst.comp continuous_fst).add continuous_snd |>.prodMk
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_fst))))
  have : Continuous fun p : (ℝ × Config N) × ℝ => ‖e.ctx.relPos p.1.1 p.2 (p.1.2 i) (p.1.2 k)‖ :=
    ((continuous_fst.comp (h1 i)).sub (continuous_fst.comp (h1 k))).norm
  exact this.measurable

/-- **`Z^*_{ik}` is measurable in `(t, Z̃)`** (node B.4.10).  Risk M; same proof as
`rowg_measurable_Vvis`. -/
theorem rowg_measurable_Zstar (e : PairEnv) (N : ℕ) (hN : 2 ≤ N)
    (hsol : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (i k : Fin N) :
    Measurable fun q : ℝ × Config N => e.Zstar N q.1 (q.2 i) (q.2 k) := by
  have hR := rowg_measurable_relPos e N hsol hchar i k
  unfold PairEnv.Zstar
  refine Measurable.const_mul (rowg_measurable_param_integral
    (fun (q : ℝ × Config N) (s : ℝ) => Real.exp (-|s| / mLong e.β e.κ N) *
      (cutoffScale e.β N ^ 2 + ‖e.ctx.relPos q.1 s (q.2 i) (q.2 k)‖ ^ 2)⁻¹) ?_ _ _) _
  have : Measurable fun p : (ℝ × Config N) × ℝ => ‖e.ctx.relPos p.1.1 p.2 (p.1.2 i) (p.1.2 k)‖ := hR
  exact (Real.measurable_exp.comp ((measurable_snd.abs.neg).div_const _)).mul
    ((measurable_const.add (this.pow_const 2)).inv)

/-- **`V_{ik}` is measurable in `(t, Z̃)`** (node B.4.10).  Risk M.  Informal proof: by
`IsVlasovCharacteristic.continuous_aux` the map `(t, s, z, z') ↦ relPos t s z z'` is jointly
continuous, so the integrands of `Iint` and `Zstar` are jointly measurable in `(t, z, z', s)`
(`ε > 0`, `r_0 > 0`; `Real.rpow` and inverse are measurable), parametric interval integrals of
jointly measurable integrands are measurable (`StronglyMeasurable.integral_prod_right'`, split
`∫_a^b = ∫_{Ioc a b} - ∫_{Ioc b a}`), and `H = I/(1 + I)`, `min 1 ·` are measurable. -/
theorem rowg_measurable_Vvis (e : PairEnv) (N : ℕ) (hN : 2 ≤ N)
    (hsol : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (i k : Fin N) :
    Measurable fun q : ℝ × Config N => e.Vvis N q.1 (q.2 i) (q.2 k) := by
  have hR := rowg_measurable_relPos e N hsol hchar i k
  have hI : Measurable fun q : ℝ × Config N => e.Iint N q.1 (q.2 i) (q.2 k) := by
    unfold PairEnv.Iint
    refine rowg_measurable_param_integral
      (fun (q : ℝ × Config N) (s : ℝ) => Real.exp (-|s| / tauLong e.β e.κ N) *
        r0Long e.β e.κ N ^ 2 /
          (r0Long e.β e.κ N ^ 2 + ‖e.ctx.relPos q.1 s (q.2 i) (q.2 k)‖ ^ 2) ^ (3 / 2 : ℝ)) ?_ _ _
    have : Measurable fun p : (ℝ × Config N) × ℝ => ‖e.ctx.relPos p.1.1 p.2 (p.1.2 i) (p.1.2 k)‖ :=
      hR
    exact ((Real.measurable_exp.comp ((measurable_snd.abs.neg).div_const _)).mul_const _).div
      ((measurable_const.add (this.pow_const 2)).pow_const _)
  have hZ := rowg_measurable_Zstar e N hN hsol hchar i k
  unfold PairEnv.Vvis PairEnv.Hvis
  exact (hI.div (measurable_const.add hI)).add (measurable_const.min hZ)

/-- **`g^τ = ∇_v P^τ` is jointly measurable in `(t, y, z)` with clamped time** (node B.4.8/B.4.10).
By `PairEnv.measAux_continuous_primPB_clamp`, `P^τ` is jointly continuous in `(t, z, z')` with
clamped time (`τ < 1`), and `PairEnv.measAux_measurable_gP_hP` (`measurable_fderiv_with_param`)
gives the measurability of `g^τ = ∇_v P^τ`. -/
theorem PairEnv.gP_tau_measurable_clamp {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) :
    Measurable fun p : ℝ × Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).gP N
        (tauLong β κ N) (clampT T p.1) p.2.1 p.2.2 := by
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 < κ := hD.κ_mem.1
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by have := hS.two_le; omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
  have hτ1 : tauLong β κ N < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ hκ])
  have hτ0 : 0 ≤ tauLong β κ N :=
    (Real.rpow_pos_of_pos (by linarith) _).le
  exact (PairEnv.measAux_measurable_gP_hP _
    (PairEnv.measAux_continuous_primPB_clamp hD hS _ rfl hτ0 hτ1).1).1

/-- **Global joint measurability of `g^τ` in `(t, y, z)`, all `t ∈ ℝ`** (node B.4.10).  Split at
`t = -1/2` (`Measurable.piecewise`): for `t ≥ -1/2` by `PairEnv.gP_tau_measurable_upper`
(`MeasGlobal`: the continuity of `P^τ` with time clamped to `[-1/2, n + 1]` for every `n`,
`referenceDensity_bounds` holding for every horizon), for `t ≤ -1/2` by the leaf
`PairEnv.gP_tau_measurable_neg` (risk H: no bound on the score at negative times). -/
theorem PairEnv.gP_tau_measurable_global {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) :
    Measurable fun p : ℝ × Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).gP N
        (tauLong β κ N) p.1 p.2.1 p.2.2 := by
  classical
  have hs : MeasurableSet {p : ℝ × Phase × Phase | -1 / 2 ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  convert Measurable.piecewise hs (PairEnv.gP_tau_measurable_upper hD hS)
    (PairEnv.gP_tau_measurable_neg hD hS) using 1
  funext p
  by_cases hp : -1 / 2 ≤ p.1
  · rw [Set.piecewise_eq_of_mem _ _ _ hp, max_eq_right hp]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hp, min_eq_left (not_le.1 hp).le]

/-- **`H_{g^τ}(z_i, z_k)` is measurable in `(t, Z̃)`** (node B.4.10).  Risk H.  Informal proof:
`H_D(y, y') = N ∫⁻ |g^τ(y, z)| |g^τ(y', z)| g_t(z) dz` (`mu t = volume.withDensity (g_t)`), so by
Tonelli (`Measurable.lintegral_prod_right'`) it suffices that `(t, y, z) ↦ ‖g^τ_t(y, z)‖ₑ` is
measurable and `(t, z) ↦ g_t(z)` is measurable.  `g^τ = ∇_v P^τ` is the gradient in `v` of
`P^τ(t, (x, v), z)`, which is jointly measurable (it is an integral over `[0, τ]` of
`U_{t+s}(φ_{t+s,t} ·, φ_{t+s,t} ·)`, jointly continuous or at least measurable in all variables, by
the dominated-convergence continuity of `U`), and the gradient of a jointly measurable function
that is differentiable in the variable is measurable (`measurable_fderiv_with_param`-type
statement, with the junk value `0` where not differentiable); `g_t` is jointly measurable by
the construction of `referenceDensity`.  Stated for the environment of the datum (`PairDatum`,
`PairSol`, `g = referenceDensity`; orchestrator restatement, DEVLOG 2026-12-17: for an arbitrary
`PairEnv` nothing constrains `e.g`); the solution is global (`IsClassicalVPSolution`), so the
joint measurability is over all `t ∈ ℝ`. -/
theorem rowg_measurable_HDg {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (i k : Fin N) :
    Measurable fun q : ℝ × Config N =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ : PairEnv).HDg N q.1
        (q.2 i) (q.2 k) := by
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  have hG : Measurable fun p : ℝ × Phase × Phase => e.gP N (tauLong β κ N) p.1 p.2.1 p.2.2 :=
    PairEnv.gP_tau_measurable_global hD hS
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  have hgm : Measurable (fun q : ℝ × Phase => referenceDensity ϕ Cg W fin φ N q.1 q.2) :=
    (hRD f hS.sol hS.init φ hS.char N hS.two_le).1.continuous.measurable
  have hρ : Measurable fun q : ℝ × Phase =>
      ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N q.1 q.2) :=
    ENNReal.measurable_ofReal.comp hgm
  have hmain : Measurable fun a : ℝ × Phase × Phase => e.HDg N a.1 a.2.1 a.2.2 := by
    have hrw : (fun a : ℝ × Phase × Phase => e.HDg N a.1 a.2.1 a.2.2) = fun a =>
        (N : ENNReal) * ∫⁻ z, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N a.1 z) *
          (‖e.gP N (tauLong β κ N) a.1 a.2.1 z‖ₑ * ‖e.gP N (tauLong β κ N) a.1 a.2.2 z‖ₑ) := by
      funext a
      have g1 : Measurable fun z : Phase => e.gP N (tauLong β κ N) a.1 a.2.1 z :=
        hG.comp (f := fun z : Phase => (a.1, a.2.1, z))
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have g2 : Measurable fun z : Phase => e.gP N (tauLong β κ N) a.1 a.2.2 z :=
        hG.comp (f := fun z : Phase => (a.1, a.2.2, z))
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have key := lintegral_withDensity_eq_lintegral_mul (volume : Measure Phase)
        (hρ.comp (measurable_prodMk_left (x := a.1))) (g1.eNorm.mul g2.eNorm)
      unfold PairEnv.HDg PairEnv.mu vlasovMeasure
      exact congrArg (fun x => (N : ENNReal) * x) key
    rw [hrw]
    refine Measurable.const_mul ?_ _
    refine Measurable.lintegral_prod_right' (f := fun b : (ℝ × Phase × Phase) × Phase =>
      ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N b.1.1 b.2) *
        (‖e.gP N (tauLong β κ N) b.1.1 b.1.2.1 b.2‖ₑ *
          ‖e.gP N (tauLong β κ N) b.1.1 b.1.2.2 b.2‖ₑ)) ?_
    have h1 : Measurable fun b : (ℝ × Phase × Phase) × Phase =>
        e.gP N (tauLong β κ N) b.1.1 b.1.2.1 b.2 :=
      hG.comp (f := fun b : (ℝ × Phase × Phase) × Phase => (b.1.1, b.1.2.1, b.2)) (by fun_prop)
    have h2 : Measurable fun b : (ℝ × Phase × Phase) × Phase =>
        e.gP N (tauLong β κ N) b.1.1 b.1.2.2 b.2 :=
      hG.comp (f := fun b : (ℝ × Phase × Phase) × Phase => (b.1.1, b.1.2.2, b.2)) (by fun_prop)
    have h3 : Measurable fun b : (ℝ × Phase × Phase) × Phase =>
        ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N b.1.1 b.2) :=
      hρ.comp (f := fun b : (ℝ × Phase × Phase) × Phase => (b.1.1, b.2)) (by fun_prop)
    exact h3.mul (h1.eNorm.mul h2.eNorm)
  have hc : Measurable fun q : ℝ × Config N => ((q.1, q.2 i, q.2 k) : ℝ × Phase × Phase) :=
    measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply k).comp measurable_snd))
  have h := hmain.comp hc
  simpa only [Function.comp_def] using h

end CoulombCutoff
