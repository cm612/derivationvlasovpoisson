module

public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S3Product.OmitGreedy
public import CoulombCutoff.Infra.Probability.Norms
public import CoulombCutoff.Short.S5Consequences.Adjoint

/-!
# rev3 Section 4: shared definitions (`sec:pair`, L1073-1517)

Shared definitions for the statements of nodes B.4.1-B.4.15 (this module is an addition to the
plan's module list; it realises no numbered statement).  Objects of rev3 §4:
`K^r = χ(|·|/r) K_ε`, the primitives `P^l, B^l` (`eq:prim`, L1119-1123) and their gradients
`g^l, h^l` (velocity and position gradient in the first variable), the weights
`I, H, Z^*, V, w_i, P_0` of L1180-1215, the shifted-variable objects `Y, C, e_i, R^*` of
`eq:res` (L1083-1101), the Taylor term `T_1` and `P = P_0 - T_1` (`eq:taylor`, L1274-1283), the
function `R` of `eq:R` (L1256-1266), and the row conditions defining the omitted set `𝒢`.

Lean form (shared by all nodes):
* `PairEnv` bundles `ω, β, κ, χ`, the solution `f`, the reference density `g = g_t`
  (`referenceDensity`), the characteristics `φ`, the cutoff kernel `K_ε` and the observable
  (`PairObs`).  The primitives are the existing `AvgCtx.primPQ`/`primBQ` (Stage A, rev4 A.S4.1)
  applied to the context with `f := g`, `ψ := e.ψ`, kernel `Q = K^τ`; nothing is re-defined.
* The observable is `score` (`ℓ = log g_t`, `ψ = ∇_v log g_t`: Proposition 5) or `adj b`
  (`ℓ = b`, `ψ = ∇_v b` for a solution `b` of the adjoint equation).  The second one is the
  repetition of the proof of Proposition 5 in rev3 §7 (L2228-2242: "repeat the proof of
  Proposition 5 with `∇_v b_s` in place of `ψ_s`"); §4 is proved once for both.
* "Estimate valid with parameter `A` on `eq:occ`" (L615-617, L652-654) is `ParamExcLong`
  (exceptional set of `μ_t^{⊗N}`-outer measure `≤ e^{-A p}`, D3) applied to the set of
  configurations satisfying `OccupationCondition` where the estimate fails; the combinators
  `PairFixedTime`, `PairFixedTimeShift` fix the quantifier order: datum, then `c > 0` (the `≪`
  exponent), then `σ > 0` (the `≼` loss `L^σ`), then `C` (independent of `A`), then `A ≥ 1` and
  the occupation constants, then `C_A, N₀`, then `f, φ, N, K_ε`, then `t ∈ [0, T]`.
  `A ≼ B` is `A ≤ C_{A,σ} L^σ B`, `A ≪ B` is `A ≤ L^{-c} B` (`N ≥ N₀` absorbs constants).
* The objects of §3 are used directly (G11, G16, G17): `PairEnv.sctx = shiftCtx` (B.3.1) and
  `d_{ik} = dPair`, `A_{ik} = aPair`, `B_{ik} = bPair`, `J_{ik} = jPair` (B.3.3, `m = mLong`,
  `ε = cutoffScale`), `d_i = velocityShift` (`dRow`), `B_i = bRow`, `J_i = jRow`.  The constant `C`
  of `B, J` (`Cb`) is universally quantified (`Cb > 0`) before the constants of an estimate, which
  may depend on it (`shift_domination` fixes a value for which `B, J` dominate `d, A, ∇d`; the
  domination and the transport identity `dPair_transport` are §3 claims cited by the proofs).
* Fixed-time estimates (L1086-1087: "proved for independent variables, then applied to `Z̃` by
  Section 3 on `eq:occ`; we suppress the tilde"): the configuration `Zn` of a fixed-time
  estimate is the new variables, `d_i = velocityShift(Zn)` (the auxiliary cutoff of `eq:inverse`
  is one on the image of the good set, `velocityChange_exists`), the original variables are
  `orig = shiftInverse(Zn)` (`S(Z̃) = Z̃ - (0, d(Z̃))`, L1026).  The quantifier shell
  `PairFixedTimeShift` (exceptional set in the new variables, `t ∈ [0, T]`, `N ≥ N₀`: the windows
  where §3 provides its bounds) adds `∀ Cb > 0` to `PairFixedTime`.
* Functions of the original variables (Proposition 5: `P` locally Lipschitz in `(t, Z)`): the
  map `Z ↦ Z̃` is any `tl` with `IsShiftMap` (on `[0, T]`, `tl t Z` lies in the ball
  `|ṽ - v| ≤ c₁ ε/m` and solves `eq:inverse` *with* the cutoff `χ(m max_j B_j^+(Z)/(c ε))` evaluated
  at the original `Z`, L1001-1006; it exists and is unique by `velocityChange_exists`), and
  `d_i = ṽ_i - v_i` also where the cutoff acts (L1279-1280); `P = Pfull`.
* `e_i`: along a path `Z̃(t)`, `e_i = \dot{ṽ}_i - E_t(x_i)` (`eVelPath`); at a fixed configuration
  `e` is any vector solving `eq:res` (`ResidualEq`), as `eq:res` is implicit in `e`.
* `𝔇_N` along the shifted dynamics (`ẋ_i = ṽ_i - d_i`, `\dot{ṽ}_i = E_t(x_i) + e_i`, L1096) at a
  fixed configuration is `DNew`, an explicit Fréchet derivative as in rev4 `DNop` (D7).
* `H_D` (L1405-1407) is a lower Lebesgue integral in `ℝ≥0∞` (`HDg`), so that the row condition
  on it is never satisfied by a junk value (G24).
Differs from the paper: the sums over `k ≠ i` exclude self-interactions (L977);
`E_t(x_i)/(N-1)` needs `N ≥ 2`.

Main declarations: `PairObs`, `PairEnv`, `PairDatum`, `PairSol`, `PairSolObs`, `PairFixedTime`, `PairFixedTimeShift`,
`PairEnv.sctx`, `PairEnv.vctx`, `PairEnv.dRow`, `PairEnv.Bi`, `PairEnv.ResidualEq`, `PairEnv.weight`, `PairEnv.P0`,
`PairEnv.T1of`, `PairEnv.T1`, `PairEnv.taylorRHS`, `PairEnv.IsShiftMap`, `PairEnv.Pfull`,
`PairEnv.Rlong`, `IsRowGoodLong`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Scales and kernels -/

/-- rev3 L1177: `D_0 = L^{κ/4}`. -/
noncomputable def D0Long (κ : ℝ) (N : ℕ) : ℝ := lScale N ^ (κ / 4)

/-- rev3 L1177: `r_0 = (N τ)^{-1/2}`. -/
noncomputable def r0Long (β κ : ℝ) (N : ℕ) : ℝ := ((N : ℝ) * tauLong β κ N) ^ (-(1 / 2 : ℝ))

/-- `K^r = χ(|·|/r) K_ε` (rev3 L1021). -/
noncomputable def kernelCut (χ : ℝ → ℝ) (Kε : Pos → Pos) (r : ℝ) (x : Pos) : Pos :=
  χ (‖x‖ / r) • Kε x

/-- Gradient in the position of the first variable: `(∇_x F)(z, z')` (rev3 L1124: `h^l`). -/
noncomputable def gradX (F : Phase → Phase → ℝ) (z z' : Phase) : Pos :=
  gradient (fun x : Pos => F (x, z.2) z') z.1

/-- Row norm `‖F‖_{row,q}`: the `L^q(μ)` norm in one variable, uniformly in the other, in both
orientations (rev3 L804-805). -/
noncomputable def rowNormQ (q : ℝ≥0∞) (μ : Measure Phase) (F : Phase → Phase → ℝ) : ℝ≥0∞ :=
  max (⨆ z, eLpNorm (fun z' => F z z') q μ) (⨆ z', eLpNorm (fun z => F z z') q μ)

/-! ### The context -/

/-- The observable of §4: the score of the reference density (Proposition 5) or a solution `b` of
the adjoint equation (rev3 §7, L2228-2242). -/
inductive PairObs where
  /-- `ℓ = log g_t`, `ψ = ∇_v log g_t`. -/
  | score
  /-- `ℓ = b_t`, `ψ = ∇_v b_t`. -/
  | adj (b : ℝ → Phase → ℝ)

/-- Admissibility of the observable: nothing for the score; for `b` the adjoint equation on
`(-1, T + 1)` and the `C²_b` bound `Λ` (the constant `C₀` of `PairSolObs` is used for both the
kernel class and this bound). -/
def PairObs.Adm (ω T Λ : ℝ) (f : ℝ → Phase → ℝ) : PairObs → Prop
  | .score => True
  | .adj b => IsAdjointEquation ω f T b ∧ AdjointC2b T Λ b

/-- The data of §4: sign `ω`, exponents `β, κ`, profile `χ`, the solution `f`, the reference
density `g` (`eq:g`), the characteristics `φ` of `f`, the cutoff kernel `K_ε`, the observable. -/
structure PairEnv where
  /-- Sign of the interaction. -/
  ω : ℝ
  /-- The cutoff exponent `ε = N^{-β}`. -/
  β : ℝ
  /-- The parameter `κ` of §2.2. -/
  κ : ℝ
  /-- The cutoff profile `χ`. -/
  χ : ℝ → ℝ
  /-- The Vlasov solution. -/
  f : ℝ → Phase → ℝ
  /-- The reference density `g_t`. -/
  g : ℝ → Phase → ℝ
  /-- The characteristics `φ_{t,s}` of `f`. -/
  φ : ℝ → ℝ → Phase → Phase
  /-- The cutoff kernel `K_ε`. -/
  Kε : Pos → Pos
  /-- The observable. -/
  obs : PairObs

namespace PairEnv

variable (e : PairEnv)

/-- `ℓ_t`: `log g_t` for the score, `b_t` for an adjoint solution (`eq:taylor`, L1279). -/
noncomputable def ℓ : ℝ → Phase → ℝ :=
  match e.obs with
  | .score => fun t z => Real.log (e.g t z)
  | .adj b => b

/-- `ψ_t = ∇_v ℓ_t`: `score g_t` or `∇_v b_t`. -/
noncomputable def ψ : ℝ → Phase → Pos :=
  match e.obs with
  | .score => score e.g
  | .adj b => vGrad b

/-- The source: `𝔇_0 ℓ_t = -src_t(x)` up to a function of time, normalised by `∫ src_t f_t = 0`.
It vanishes for the score; for `b` it is `A_t(x) - ∫ A_t f_t`, `A = adjointSource` (L2186-2207). -/
noncomputable def src : ℝ → Pos → ℝ :=
  match e.obs with
  | .score => fun _ _ => 0
  | .adj b => fun t x => adjointSource e.ω e.f b t x - ∫ z, adjointSource e.ω e.f b t z.1 * e.f t z

/-- The rev4 context with `f := g`, `ψ := ψ_t`: its `primPQ`, `primBQ`, `Ukernel`
are the objects of `eq:prim`, `eq:U` for `μ_t = g_t dz`. -/
noncomputable def ctx : AvgCtx := { ω := e.ω, χ := e.χ, ψ := e.ψ, f := e.g, φ := e.φ }

/-- `𝓡(t, Z) = -∑_i ψ_t(z_i)·(F_i - E_t(x_i)) + ∑_i src_t(x_i)`: `longRcal` for the score
(`PairEnv.Rcal_score`); for `b` it is `-√N d/ds ⟨𝒵_N, b_s⟩` along the flow (L2208-2226). -/
noncomputable def Rcal (t : ℝ) {N : ℕ} (Z : Config N) : ℝ :=
  -∑ i, inner ℝ (e.ψ t (Z i)) (particleForce e.Kε Z i - selfField e.ω e.f t (Z i).1) +
    ∑ i, e.src t (Z i).1

/-- For the score `𝓡 = longRcal`. -/
theorem Rcal_score (h : e.obs = .score) (t : ℝ) {N : ℕ} (Z : Config N) :
    e.Rcal t Z = longRcal e.ω e.f e.g e.Kε t Z := by
  simp [Rcal, longRcal, ψ, src, h]

/-- `K^r` for the kernel `K_ε` of the environment. -/
noncomputable def Kcut (r : ℝ) : Pos → Pos := kernelCut e.χ e.Kε r

/-- `K^τ`. -/
noncomputable def Ktau (N : ℕ) : Pos → Pos := e.Kcut (tauLong e.β e.κ N)

/-- `K^m`. -/
noncomputable def Kmid (N : ℕ) : Pos → Pos := e.Kcut (mLong e.β e.κ N)

/-- `μ_t = g_t dz`. -/
noncomputable def mu (t : ℝ) : Measure Phase := vlasovMeasure e.g t

/-- `P^l` of `eq:prim` (L1119): `N⁻¹ ∫_0^l (1 - s/l) U_{t+s}(z_s, z'_s) ds`, `U = U^{K^τ}`. -/
noncomputable def primP (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  e.ctx.primPQ (e.Ktau N) N l t z z'

/-- `B^l` of `eq:prim` (L1121): `(N l)⁻¹ ∫_0^l U_{t+s}(z_s, z'_s) ds`. -/
noncomputable def primB (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  e.ctx.primBQ (e.Ktau N) N l t z z'

/-- `g^l`: velocity gradient of `P^l` in its first variable (L1124). -/
noncomputable def gP (N : ℕ) (l t : ℝ) : Phase → Phase → Pos := gradV (e.primP N l t)

/-- `h^l`: position gradient of `P^l` in its first variable (L1124). -/
noncomputable def hP (N : ℕ) (l t : ℝ) : Phase → Phase → Pos := gradX (e.primP N l t)

/-- `U^{K_ε}_t` (`eq:U`, `μ_t = g_t dz`). -/
noncomputable def UEps (t : ℝ) : Phase → Phase → ℝ := e.ctx.Ukernel e.Kε t

/-- `U^{K_ε - K^τ}_t` (L1157). -/
noncomputable def UDiff (N : ℕ) (t : ℝ) : Phase → Phase → ℝ :=
  e.ctx.Ukernel (fun x => e.Kε x - e.Ktau N x) t

/-! ### Weights (L1169-1215) -/

/-- `I(z, z') = 𝓘_τ(r_0² (r_0² + |R_s|²)^{-3/2})`, `𝓘_l(b) = ∫_{-l log²N}^{l log²N} e^{-|s|/l} b(s) ds`
(L1177-1182). -/
noncomputable def Iint (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (-(tauLong e.β e.κ N * Real.log N ^ 2))..(tauLong e.β e.κ N * Real.log N ^ 2),
    Real.exp (-|s| / tauLong e.β e.κ N) * r0Long e.β e.κ N ^ 2 /
      (r0Long e.β e.κ N ^ 2 + ‖e.ctx.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ)

/-- `H = I/(1 + I)` (L1183). -/
noncomputable def Hvis (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  e.Iint N t z z' / (1 + e.Iint N t z z')

/-- `Z^* = (N m A_*)⁻¹ 𝓘_m((ε² + |R_s|²)⁻¹)` (L1183-1184). -/
noncomputable def Zstar (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ((N : ℝ) * mLong e.β e.κ N * AStarLong e.β e.κ N)⁻¹ *
    ∫ s in (-(mLong e.β e.κ N * Real.log N ^ 2))..(mLong e.β e.κ N * Real.log N ^ 2),
      Real.exp (-|s| / mLong e.β e.κ N) *
        (cutoffScale e.β N ^ 2 + ‖e.ctx.relPos t s z z'‖ ^ 2)⁻¹

/-- `V = H + min(1, Z^*)` (L1184). -/
noncomputable def Vvis (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  e.Hvis N t z z' + min 1 (e.Zstar N t z z')

/-- `∑_{k≠i} (H + Z^*)_{ik}`, the argument of `χ` in `w_i` (L1203). -/
noncomputable def rowS (N : ℕ) (t : ℝ) {N' : ℕ} (Z : Config N') (i : Fin N') : ℝ :=
  ∑ k ∈ Finset.univ.erase i, (e.Hvis N t (Z i) (Z k) + e.Zstar N t (Z i) (Z k))

/-- `w_i = χ(D_0⁻¹ ∑_{k≠i}(H + Z^*)_{ik})` (L1203). -/
noncomputable def weight (N : ℕ) (t : ℝ) (Z : Config N) (i : Fin N) : ℝ :=
  e.χ ((D0Long e.κ N)⁻¹ * e.rowS N t Z i)

/-- `P_0 = ∑_{i<j} (w_i w_j P^τ_{ij} + (1 - w_i w_j) P^m_{ij})` (L1203-1205). -/
noncomputable def P0 (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (e.weight N t Z i * e.weight N t Z j * e.primP N (tauLong e.β e.κ N) t (Z i) (Z j) +
      (1 - e.weight N t Z i * e.weight N t Z j) *
        e.primP N (mLong e.β e.κ N) t (Z i) (Z j))

/-! ### The objects of §3 at the new variables (`eq:d`, B.3.3) -/

/-- The §3 context (`shiftCtx`, B.3.1) of the environment: its `dPair`, `aPair`, `bPair`, `jPair`,
`velocityShift`, `shiftInverse` are the objects `d, A, B, J` of `eq:d` and `S` (L1026).  It has the
same characteristics, profile and score as `ctx`, so the same relative paths. -/
noncomputable def sctx : AvgCtx := shiftCtx e.ω e.χ e.g e.f e.φ

/-- The context of the solution `f` (characteristics, field) with the observable `ψ` of the
environment: `sctx` for the score.  Its relative paths and primitives are those of `ctx`. -/
noncomputable def vctx : AvgCtx := { ω := e.ω, χ := e.χ, ψ := e.ψ, f := e.f, φ := e.φ }

/-- `d_{ik}` of `eq:d` (L947; B.3.3) at the points `z_i, z_k`, `m = mLong`. -/
noncomputable def dik (N : ℕ) (t : ℝ) (z z' : Phase) : Pos :=
  e.sctx.dPair e.Kε N (mLong e.β e.κ N) t z z'

/-- `A_{ik}` of `eq:d` (L947; B.3.3). -/
noncomputable def Aik (N : ℕ) (t : ℝ) (z z' : Phase) : Pos :=
  e.sctx.aPair e.Kε N (mLong e.β e.κ N) t z z'

/-- `B_{ik}` of `eq:d` (L948-949; B.3.3) with constant `Cb`, `ε = cutoffScale`. -/
noncomputable def Bik (Cb : ℝ) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  e.sctx.bPair Cb (cutoffScale e.β N) N (mLong e.β e.κ N) t z z'

/-- `J_{ik}` of `eq:d` (L948-949; B.3.3) with constant `Cb`, `ε = cutoffScale`. -/
noncomputable def Jik (Cb : ℝ) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  e.sctx.jPair Cb (cutoffScale e.β N) N (mLong e.β e.κ N) t z z'

/-- `d_i = ∑_{k≠i} d_{ik}` at the new variables (`velocityShift`, B.3.3): `ṽ_i - v_i` on the image
of the good set, where the auxiliary cutoff of `eq:inverse` is one. -/
noncomputable def dRow (N : ℕ) (t : ℝ) (Zn : Config N) (i : Fin N) : Pos :=
  velocityShift e.sctx e.Kε (mLong e.β e.κ N) t Zn i

/-- `B_i = ∑_{k≠i} B_{ik}` (`bRow`, B.3.3; a single index denotes summation in the second index,
L955). -/
noncomputable def Bi (Cb : ℝ) (N : ℕ) (t : ℝ) (Zn : Config N) (i : Fin N) : ℝ :=
  e.sctx.bRow Cb (cutoffScale e.β N) (mLong e.β e.κ N) t Zn i

/-- `J_i = ∑_{k≠i} J_{ik}` (`jRow`, B.3.3). -/
noncomputable def Ji (Cb : ℝ) (N : ℕ) (t : ℝ) (Zn : Config N) (i : Fin N) : ℝ :=
  e.sctx.jRow Cb (cutoffScale e.β N) (mLong e.β e.κ N) t Zn i

/-- `q_i = 1 + B_i/m` (L1107). -/
noncomputable def qLab (Cb : ℝ) (N : ℕ) (t : ℝ) (Zn : Config N) (i : Fin N) : ℝ :=
  1 + e.Bi Cb N t Zn i / mLong e.β e.κ N

/-- The original variables `z_i = (x_i, ṽ_i - d_i)` of the new variables `Zn` on the image of the
good set: `S(Z̃) = Z̃ - (0, d(Z̃))` (`shiftInverse`, L1026). -/
noncomputable def orig (N : ℕ) (t : ℝ) (Zn : Config N) : Config N :=
  shiftInverse e.sctx e.Kε (mLong e.β e.κ N) t Zn

end PairEnv

/-! ### Hypotheses and the quantifier shell -/

/-- The datum-side hypotheses of Proposition 5 / §4: `ω = ±1`, `T > 0`, `β ∈ [1/2, 14/25]`,
`c > 0`, `κ ∈ (0, 10^{-5})`, the datum `eq:data`, the mollifier and `C_g` of `eq:g`, and the
cutoff profile `χ` (`IsCutoffProfile`, L1019-1021). -/
structure PairDatum (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin : Phase → ℝ)
    (ϕ : Phase → ℝ) (Cg : ℝ) : Prop where
  /-- `ω = ±1`. -/
  ω_mem : ω ∈ ({1, -1} : Set ℝ)
  /-- `T > 0`. -/
  T_pos : 0 < T
  /-- `β ∈ [1/2, 14/25]`. -/
  β_mem : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)
  /-- `c > 0` (constant of `eq:disp`). -/
  c_pos : 0 < c
  /-- `κ ∈ (0, 10^{-5})` (L610). -/
  κ_mem : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)
  /-- The profile `χ`. -/
  profile : IsCutoffProfile χ
  /-- The datum `eq:data`. -/
  datum : IsLongDatum W n fin
  /-- The mollifier of `eq:g`. -/
  mollifier : IsMollifier ϕ
  /-- The constant `C_g` of `eq:g`. -/
  moll_const : MollifierConstant ϕ Cg W fin

/-- The solution-side hypotheses: `f` a classical solution with `f 0 = f_in`, `eq:disp` in the
extended range, `φ` its characteristics, `N ≥ 2`, `K_ε` in the class `eq:core`. -/
structure PairSol (ω T β c C₀ : ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) : Prop where
  /-- Classical solution. -/
  sol : IsClassicalVPSolution ω f
  /-- Initial datum. -/
  init : f 0 = fin
  /-- `β ≤ 67/120` or `eq:disp`. -/
  disp : β ≤ 67 / 120 ∨ DispersionHyp ω f T c
  /-- Characteristics. -/
  char : IsVlasovCharacteristic ω f φ
  /-- `N ≥ 2`. -/
  two_le : 2 ≤ N
  /-- Cutoff kernel. -/
  kernel : IsCutoffKernel ω (cutoffScale β N) C₀ Kε

/-- `PairSol` with an admissible observable. -/
structure PairSolObs (ω T β c C₀ : ℝ) (fin : Phase → ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs) : Prop
    extends PairSol ω T β c C₀ fin f φ N Kε where
  /-- The observable is admissible. -/
  adm : ob.Adm ω T C₀ f

/-- For the score `PairSolObs` is `PairSol`. -/
theorem PairSol.toObs {ω T β c C₀ : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} (h : PairSol ω T β c C₀ fin f φ N Kε) :
    PairSolObs ω T β c C₀ fin f φ N Kε .score := ⟨h, trivial⟩

/-- "Exceptional with parameter `A`" (rev3 L615-617): the set `S` has `μ_t^{⊗N}`-(outer) measure
at most `e^{-A p}`, `p = pLong β κ N`, `μ_t = g_t dz` (D3). -/
def ParamExcLong (β κ : ℝ) (g : ℝ → Phase → ℝ) (A : ℝ) (N : ℕ) (t : ℝ) (S : Set (Config N)) :
    Prop :=
  Measure.pi (fun _ : Fin N => vlasovMeasure g t) S ≤ ENNReal.ofReal (Real.exp (-(A * pLong β κ N)))

/-- The quantifier shell of a fixed-time estimate of §4 valid with parameter `A` on `eq:occ`
(see the module docstring).  `est N σ c C A CA e t Z` is the estimate on the configuration `Z`. -/
def PairFixedTime
    (est : (N : ℕ) → ℝ → ℝ → ℝ → ℝ → ℝ → PairEnv → ℝ → Config N → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ →
  ∃ CA : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ est N σ c₁ C A CA
            ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z}

/-- The quantifier shell of a deterministic kernel estimate of §4 (no exceptional set):
datum, `σ > 0`, constant `C`, then `N₀`, then `f, φ, N, K_ε`, then `t ∈ [0, T]`; `est N σ C e t`.
`A ≼ B` is `A ≤ C L^σ B`. -/
def PairDet (est : (N : ℕ) → ℝ → ℝ → PairEnv → ℝ → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      est N σ C ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t

/-- Like `PairFixedTime`, for the estimates of §4 that involve the change of variables of §3:
after the `≪` exponent `c₁`, every constant `Cb > 0` of `B, J` (the constants `C, C_A` and `N₀` may
depend on it); the configuration is the new variables `Z̃` and the exceptional set is in them
(L1086-1087); `t ∈ [0, T]`, `N ≥ N₀` (the windows where §3 provides its bounds).
`est N σ c₁ Cb C A CA e t Z̃`. -/
def PairFixedTimeShift
    (est : (N : ℕ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → PairEnv → ℝ → Config N → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ Cb : ℝ, 0 < Cb → ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A →
  ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ CA : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
    ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ est N σ c₁ Cb C A CA
            ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z}

/-! ### The shifted variables: `Y, C, e_i, R^*` (`eq:res`) -/

namespace PairEnv

variable (e : PairEnv)

/-- `Y_{ik} = (K_ε - K^m)(x_i - x_k)/N - E_t(x_i)/(N - 1)` (L1083-1084). -/
noncomputable def Yik (N : ℕ) (t : ℝ) (Zn : Config N) (i k : Fin N) : Pos :=
  (N : ℝ)⁻¹ • (e.Kε ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)) -
    ((N : ℝ) - 1)⁻¹ • selfField e.ω e.f t (Zn i).1

/-- `C_{ik} = Y_{ik} + A_{ik}` (L1085). -/
noncomputable def Cik (N : ℕ) (t : ℝ) (Zn : Config N) (i k : Fin N) : Pos :=
  e.Yik N t Zn i k + e.Aik N t (Zn i) (Zn k)

/-- `R^*_i = (D_v d e - D_x d d)_i` (`eq:res`, L1097-1101) for a vector `ev = (e_i)`, with
`d_{ik} = dPair`, `d_i = velocityShift`:
`∑_{k≠i} (∂_{v_i} d_{ik} e_i + ∂_{v_k} d_{ik} e_k - ∂_{x_i} d_{ik} d_i - ∂_{x_k} d_{ik} d_k)`. -/
noncomputable def Rstar (N : ℕ) (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i,
    (fderiv ℝ (fun v : Pos => e.dik N t ((Zn i).1, v) (Zn k)) (Zn i).2 (ev i) +
      fderiv ℝ (fun v : Pos => e.dik N t (Zn i) ((Zn k).1, v)) (Zn k).2 (ev k) -
      fderiv ℝ (fun x : Pos => e.dik N t (x, (Zn i).2) (Zn k)) (Zn i).1 (e.dRow N t Zn i) -
      fderiv ℝ (fun x : Pos => e.dik N t (Zn i) (x, (Zn k).2)) (Zn k).1 (e.dRow N t Zn k))

/-- `eq:res` at a fixed configuration of the new variables: `e_i = ∑_{k≠i} C_{ik} + R^*_i` for all
`i`. -/
def ResidualEq (N : ℕ) (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) : Prop :=
  ∀ i, ev i = ∑ k ∈ Finset.univ.erase i, e.Cik N t Zn i k + e.Rstar N t Zn ev i

/-- `e_i = \dot{ṽ}_i - E_t(x_i)` along a path `Z̃(·)` (L1086). -/
noncomputable def eVelPath {N : ℕ} (Zn : ℝ → Config N) (t : ℝ) (i : Fin N) : Pos :=
  deriv (fun s => (Zn s i).2) t - selfField e.ω e.f t (Zn t i).1

/-- The velocity field of the shifted dynamics at the new variables: `ẋ_i = ṽ_i - d_i`,
`\dot{ṽ}_i = E_t(x_i) + e_i` (L1096), `d_i = velocityShift`. -/
noncomputable def shiftedVel (N : ℕ) (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) : Config N :=
  fun i => ((Zn i).2 - e.dRow N t Zn i, selfField e.ω e.f t (Zn i).1 + ev i)

/-- `𝔇_N F (t, Z̃)` along the shifted dynamics, as an explicit Fréchet derivative (as rev4
`DNop`, D7). -/
noncomputable def DNew (N : ℕ) (F : ℝ → Config N → ℝ) (t : ℝ) (Zn : Config N)
    (ev : Fin N → Pos) : ℝ :=
  fderiv ℝ (fun q : ℝ × Config N => F q.1 q.2) (t, Zn) (1, e.shiftedVel N t Zn ev)

/-- `T_1 = ∑_i (ℓ(z_i) - ℓ(z̃_i) + ψ_t(z̃_i)·d_i)`, `ℓ = ℓ_t` (`log g_t` for the score), `d_i = ṽ_i - v_i`, for original
variables `Z` and new variables `Z̃` (`eq:taylor`, L1279-1283: "write `d_i = ṽ_i - v_i` also where
the auxiliary cutoff acts"). -/
noncomputable def T1of (t : ℝ) {N : ℕ} (Z Zt : Config N) : ℝ :=
  ∑ i, (e.ℓ t (Z i) - e.ℓ t (Zt i) +
    inner ℝ (e.ψ t (Zt i)) ((Zt i).2 - (Z i).2))

/-- `T_1` at a fixed configuration `Zn` of the new variables, with the original variables
`orig = S(Z̃)` (so `d_i = velocityShift`), as in the fixed-time estimates (L1285). -/
noncomputable def T1 (N : ℕ) (t : ℝ) (Zn : Config N) : ℝ :=
  e.T1of t (e.orig N t Zn) Zn

/-- The right-hand side of the identity for `𝓡 + 𝔇_N T_1` (L1287-1292), at the new variables `Zt`
with vectors `dv = (d_i)`, `ev = (e_i)`:
`𝓡(t, Z̃) + ∑_i ((D_vψ_t)(z̃_i) e_i - (D_xψ_t)(z̃_i) d_i)·d_i`
(the force and the source depend only on the positions, which the change of variables keeps). -/
noncomputable def taylorRHS (t : ℝ) {N : ℕ} (Zt : Config N) (dv ev : Fin N → Pos) : ℝ :=
  e.Rcal t Zt +
  ∑ i, inner ℝ
    (fderiv ℝ (fun v : Pos => e.ψ t ((Zt i).1, v)) (Zt i).2 (ev i) -
      fderiv ℝ (fun x : Pos => e.ψ t (x, (Zt i).2)) (Zt i).1 (dv i))
    (dv i)

/-- `tl` is the change of variables `Z ↦ Z̃` of `eq:inverse` (L1001-1006; B.3.7) on `[0, T]`:
`tl t Z` lies in the ball `max_i |ṽ_i - v_i| ≤ c₁ ε/m` and solves
`ṽ_i = v_i + χ(m max_j B_j^+(Z)/(c ε)) d_i(Z̃)`, the cutoff evaluated at the original `Z`, with
cutoff constants `c = cc`, `c₁`. By `velocityChange_exists` such a map exists and is unique for
admissible `cc, c₁` and `N ≥ N₀`. -/
def IsShiftMap (Cb cc c₁ T : ℝ) (N : ℕ) (tl : ℝ → Config N → Config N) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
    (∀ i, ‖(tl t Z i).2 - (Z i).2‖ ≤ c₁ * cutoffScale e.β N / mLong e.β e.κ N) ∧
    IsVelocityChange e.sctx e.Kε Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) t Z (tl t Z)

/-- `P = P_0 - T_1` as a function of the original variables `(t, Z)`, `Z̃ = tl t Z`
(`eq:taylor`, L1281-1283), with `d_i = ṽ_i - v_i` (L1279-1280). -/
noncomputable def Pfull (N : ℕ) (tl : ℝ → Config N → Config N) (t : ℝ) (Z : Config N) : ℝ :=
  e.P0 N t (tl t Z) - e.T1of t Z (tl t Z)

/-- `R` of `eq:R` (L1256-1266) for the omitted set `𝒢`, a vector `ev = (e_i)` and the constant `Cb`
of `B`: `∑_{(i,j) ∈ 𝓑} (|B^m_{ij}| + |h^m_{ij}| B_i + |g^m_{ij}| |e_i|)`, `𝓑` the ordered pairs of
distinct labels with at least one end outside `𝒢`. -/
noncomputable def Rlong (Cb : ℝ) (N : ℕ) (t : ℝ) (Zn : Config N) (ev : Fin N → Pos)
    (𝒢 : Finset (Fin N)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    if i ∈ 𝒢 ∧ j ∈ 𝒢 then 0 else
      |e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j)| +
        ‖e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)‖ * e.Bi Cb N t Zn i +
        ‖e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖ev i‖

/-- `H_D(y, y') = N ∫ |D(y, z)| |D(y', z)| dμ(z)` for `D = g^τ` (L1405-1407, `D = g^τ` case), as a
lower Lebesgue integral in `ℝ≥0∞` (no junk value for non-integrable integrands, G24). -/
noncomputable def HDg (N : ℕ) (t : ℝ) (y y' : Phase) : ℝ≥0∞ :=
  (N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N (tauLong e.β e.κ N) t y z‖ₑ * ‖e.gP N (tauLong e.β e.κ N) t y' z‖ₑ
    ∂(e.mu t)

end PairEnv

/-- The row conditions defining the omitted set `𝒢` (L1209-1215, L1263-1266, L1420-1424), with
loss `L^σ` in the `H_D` condition: (1) `∑_{k≠i} V_{ik} ≤ D_0` for `i ∈ 𝒢`; (2) `∑_{i∈𝒢, i≠k}
V_{ik} ≤ D_0` at every centre `k`; (3) both ends of a pair with `Z^* ≥ 1` are outside `𝒢`;
(4) `∑_{i'∈𝒢, i'≠i} H_{g^τ}(z_i, z_{i'}) ≤ D_0 L^σ τ³ M` for `i ∈ 𝒢` (`H_{g^τ}` in `ℝ≥0∞`; the
diagonal is bounded separately by the supremum, L1420-1424). -/
def IsRowGoodLong (e : PairEnv) (N : ℕ) (t : ℝ) (Zn : Config N) (σ : ℝ)
    (𝒢 : Finset (Fin N)) : Prop :=
  (∀ i ∈ 𝒢, ∑ k ∈ Finset.univ.erase i, e.Vvis N t (Zn i) (Zn k) ≤ D0Long e.κ N) ∧
  (∀ k, ∑ i ∈ 𝒢.erase k, e.Vvis N t (Zn i) (Zn k) ≤ D0Long e.κ N) ∧
  (∀ i j, i ≠ j → 1 ≤ e.Zstar N t (Zn i) (Zn j) → i ∉ 𝒢 ∧ j ∉ 𝒢) ∧
  (∀ i ∈ 𝒢, ∑ i' ∈ 𝒢.erase i, e.HDg N t (Zn i) (Zn i') ≤
    ENNReal.ofReal (D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N)))

/-- `𝒢` is of maximal cardinality among the row-good sets (L1268-1269). -/
def IsMaximalRowGood (e : PairEnv) (N : ℕ) (t : ℝ) (Zn : Config N) (σ : ℝ)
    (𝒢 : Finset (Fin N)) : Prop :=
  IsRowGoodLong e N t Zn σ 𝒢 ∧ ∀ 𝒢' : Finset (Fin N), IsRowGoodLong e N t Zn σ 𝒢' →
    𝒢'.card ≤ 𝒢.card

/-- The sum over three pairwise distinct labels of `𝒢` (L1330-1360). -/
noncomputable def tripleSum {N : ℕ} (𝒢 : Finset (Fin N)) (a : Fin N → Fin N → Fin N → ℝ) : ℝ :=
  ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ (𝒢.erase i).erase j, a i j k

end CoulombCutoff
