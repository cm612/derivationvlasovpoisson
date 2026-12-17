module

public import CoulombCutoff.Long.S3Shift.Two
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The change of variables: `d`, `A`, `B`, `J` (rev3 §3.2, `eq:d`)

Realises the definitions `eq:d` of rev3 (L945-958, R3.3.3; node B.3.3): `K^r = χ(|·|/r) K_ε`; for
the pair `i, k` (relative path `R_{-s} = x_{-s}(z_i) - x_{-s}(z_k)`, `z_s = φ_{t+s,t}(z)`):
`d_{ik} = -(1/N) ∫₀^m (1 - s/m) K^m(R_{-s}) ds`, `A_{ik} = (1/(N m)) ∫₀^m K^m(R_{-s}) ds`,
`B_{ik} = (C/N) ∫₀^m 1_{|R_{-s}| ≤ 4m} k_2(-s) ds`, `J_{ik} = (C m/N) ∫₀^m 1_{|R_{-s}| ≤ 4m}
k_3(-s) ds`, `k_j(s) = (ε + |R_s|)^{-j}`; a single index denotes summation in the second index and
self-interactions are set to zero; `B_{ik}` bounds `|d_{ik}| + m |A_{ik}|` and `J_{ik}` bounds
`|∇_v d_{ik}| + m |∇_x d_{ik}|` in either variable.

Lean form (the pair functions are functions of two phase points; the context is `AvgCtx`, with
`shiftCtx`; the cutoff kernel `K_ε` is an explicit argument; `m, ε, C` are explicit arguments,
instantiated later with `m = mLong`, `ε = cutoffScale`):
`AvgCtx.shiftK` (`K^r`), `AvgCtx.dPair`, `AvgCtx.aPair`, `AvgCtx.bPair`, `AvgCtx.jPair`,
`AvgCtx.bPlusPair`, and the row sums `velocityShift` (= `d_i`), `AvgCtx.aRow`, `AvgCtx.bRow`,
`AvgCtx.jRow`, `AvgCtx.bPlusRow`; `shiftInverse` is `S(Z) = Z - (0, d(Z))` (L1026).
`shift_domination` is the printed domination claim. `AvgCtx.bPairEnl`, `AvgCtx.jPairEnl` are
`B_{ik}, J_{ik}` with the support doubled (`|R_{-s}| ≤ 8m`): "we use the same estimates with any
fixed enlargement of the support" (L959); they are the enlarged majorants of L1045-1046 (B.3.9).
`dPair_transport` is the transport identity `D_0 d_{ik} = -K^m(x_i - x_k)/N + A_{ik}` that §4
states while deriving `eq:res` ("translating the integral in `eq:d`", L1094-1095); it is a claim
about the objects of `eq:d` and is placed here so that §4 can cite it.

Differs from the paper (Q16): the paper's "smooth majorant `B^+` of `B` with enlarged support,
obtained with a smooth cutoff and `(ε² + |R|²)⁻¹`" (L1006-1008) is read as
`B^+_{ik} = (C/N) ∫₀^m χ(|R_{-s}|/(4m)) (ε² + |R_{-s}|²)⁻¹ ds` (`bPlusPair`): it is `≥ B_{ik}`
(`(ε + r)⁻² ≤ (ε² + r²)⁻¹`, `χ(·/4m) = 1` on `|R| ≤ 4m`) with support `|R| ≤ 8m`. The domination
constant `C` of `B, J` is a free parameter; `shift_domination` shows that a suitable `C` exists.
The path integrals use `intervalIntegral` (`0 ≤ m`); for `i = k` the pair functions are used only
through the row sums, which omit the diagonal (`Finset.univ.erase i`).

Main declarations: `AvgCtx.shiftK`, `AvgCtx.dPair`, `AvgCtx.aPair`, `AvgCtx.bPair`,
`AvgCtx.jPair`, `AvgCtx.bPlusPair`, `AvgCtx.bPairEnl`, `AvgCtx.jPairEnl`, `velocityShift`,
`shiftInverse`, `shift_domination`, `dPair_transport`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `K^r(x) = χ(|x|/r) K_ε(x)` (rev3 L943-944; B.3.3). -/
noncomputable def AvgCtx.shiftK (c : AvgCtx) (Kε : Pos → Pos) (r : ℝ) (x : Pos) : Pos :=
  c.χ (‖x‖ / r) • Kε x

/-- `d_{ik} = -(1/N) ∫₀^m (1 - s/m) K^m(R_{-s}) ds` as a function of the two phase points
(rev3 `eq:d`, L947; B.3.3). -/
noncomputable def AvgCtx.dPair (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    Pos :=
  -(N : ℝ)⁻¹ • ∫ s in (0 : ℝ)..m, (1 - s / m) • c.shiftK Kε m (c.relPos t (-s) z z')

/-- `A_{ik} = (1/(N m)) ∫₀^m K^m(R_{-s}) ds` (rev3 `eq:d`, L947; B.3.3). -/
noncomputable def AvgCtx.aPair (c : AvgCtx) (Kε : Pos → Pos) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    Pos :=
  ((N : ℝ) * m)⁻¹ • ∫ s in (0 : ℝ)..m, c.shiftK Kε m (c.relPos t (-s) z z')

/-- `B_{ik} = (C/N) ∫₀^m 1_{|R_{-s}| ≤ 4m} k_2(-s) ds`, `k_2(s) = (ε + |R_s|)^{-2}`
(rev3 `eq:d`, L948-949; B.3.3). -/
noncomputable def AvgCtx.bPair (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0

/-- `J_{ik} = (C m/N) ∫₀^m 1_{|R_{-s}| ≤ 4m} k_3(-s) ds` (rev3 `eq:d`, L948-949; B.3.3). -/
noncomputable def AvgCtx.jPair (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb * m / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 4 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0

/-- The smooth majorant `B^+_{ik} = (C/N) ∫₀^m χ(|R_{-s}|/(4m)) (ε² + |R_{-s}|²)⁻¹ ds` of `B_{ik}`
with enlarged support (rev3 L1006-1008, Q16; B.3.3, reading in the module docstring). -/
noncomputable def AvgCtx.bPlusPair (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    c.χ (‖c.relPos t (-s) z z'‖ / (4 * m)) * (ε ^ 2 + ‖c.relPos t (-s) z z'‖ ^ 2)⁻¹

/-- `B_{ik}` with the support enlarged to `|R_{-s}| ≤ 8m`:
`(C/N) ∫₀^m 1_{|R_{-s}| ≤ 8m} k_2(-s) ds` (rev3 L959, "any fixed enlargement of the support";
the enlarged majorants of L1045-1046; B.3.3, B.3.9). -/
noncomputable def AvgCtx.bPairEnl (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ)) else 0

/-- `J_{ik}` with the support enlarged to `|R_{-s}| ≤ 8m`:
`(C m/N) ∫₀^m 1_{|R_{-s}| ≤ 8m} k_3(-s) ds` (rev3 L959, L1045-1046; B.3.3, B.3.9). -/
noncomputable def AvgCtx.jPairEnl (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) : ℝ :=
  Cb * m / N * ∫ s in (0 : ℝ)..m,
    if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0

/-- `d_i(Z) = ∑_{k ≠ i} d_{ik}` (rev3 `eq:d`, "a single index denotes summation in the second
index", self-interactions excluded; B.3.3). -/
noncomputable def velocityShift (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i, c.dPair Kε N m t (Z i) (Z k)

/-- `A_i = ∑_{k ≠ i} A_{ik}` (B.3.3). -/
noncomputable def AvgCtx.aRow (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : Pos :=
  ∑ k ∈ Finset.univ.erase i, c.aPair Kε N m t (Z i) (Z k)

/-- `B_i = ∑_{k ≠ i} B_{ik}` (B.3.3). -/
noncomputable def AvgCtx.bRow (c : AvgCtx) (Cb ε : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.bPair Cb ε N m t (Z i) (Z k)

/-- `J_i = ∑_{k ≠ i} J_{ik}` (B.3.3). -/
noncomputable def AvgCtx.jRow (c : AvgCtx) (Cb ε : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.jPair Cb ε N m t (Z i) (Z k)

/-- `B^+_i = ∑_{k ≠ i} B^+_{ik}` (B.3.3). -/
noncomputable def AvgCtx.bPlusRow (c : AvgCtx) (Cb ε : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N)
    (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, c.bPlusPair Cb ε N m t (Z i) (Z k)

/-- `S(Z) = Z - (0, d(Z))`, the inverse of the change of velocities on the image of the good
set where the cutoff factor is one (rev3 L1026; B.3.3). -/
noncomputable def shiftInverse (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ) (Z : Config N) :
    Config N :=
  fun i => ((Z i).1, (Z i).2 - velocityShift c Kε m t Z i)

/-- **Domination** (rev3 L956-958, R3.3.3; B.3.3): for a datum, `C₀` and `χ` there are a
constant `C` (the `C` of `B_{ik}, J_{ik}`) and `N₀` such that for `N ≥ N₀`, `t ∈ [0, T]`, every
solution, `K_ε` of the class `eq:core` and pair of phase points, with `m = mLong`,
`ε = cutoffScale`: `|d_{ik}| + m |A_{ik}| ≤ B_{ik}`, and the derivatives of `d_{ik}` in the
velocity and position of either point satisfy `|∇_v d| + m |∇_x d| ≤ J_{ik}` (operator norms). -/
theorem shift_domination :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∃ Cb : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      (let c := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ
       ‖c.dPair Kε N (mLong β κ N) t z z'‖ + mLong β κ N * ‖c.aPair Kε N (mLong β κ N) t z z'‖ ≤
          c.bPair Cb (cutoffScale β N) N (mLong β κ N) t z z' ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t (z.1, v) z') z.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t (x, z.2) z') z.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z') ∧
        (‖fderiv ℝ (fun v : Pos => c.dPair Kε N (mLong β κ N) t z (z'.1, v)) z'.2‖ +
            mLong β κ N *
              ‖fderiv ℝ (fun x : Pos => c.dPair Kε N (mLong β κ N) t z (x, z'.2)) z'.1‖ ≤
          c.jPair Cb (cutoffScale β N) N (mLong β κ N) t z z')) := by
  sorry

/-- **Transport identity** `D_0 d_{ik} = -K^m(x_i - x_k)/N + A_{ik}` (rev3 L1094-1095: "Let `D_0`
denote differentiation along the Vlasov characteristics, including the time derivative.
Translating the integral in `eq:d` gives ..."; B.3.3, used by B.4.1): for a classical solution `f`
with characteristics `φ`, a profile `χ`, a kernel `K_ε` of the class `eq:core`, `m > 0` and every
`t, z, z'`, the map `h ↦ d_{ik}(t + h, φ_{t+h,t} z, φ_{t+h,t} z')` has derivative
`-N⁻¹ K^m(x - x') + A_{ik}(t, z, z')` at `h = 0`. Route: the group property of `φ` turns
`d(t + h, ·)` into `-(1/N) ∫_{h-m}^{h} (1 - (h - u)/m) K^m(R_u) du`; the fundamental theorem of
calculus (`u ↦ K^m(R_u)` is continuous since `K_ε` is Lipschitz and `χ` is `C²`). -/
theorem dPair_transport {ω : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (g : ℝ → Phase → ℝ)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hf : IsClassicalVPSolution ω f)
    (hφ : IsVlasovCharacteristic ω f φ) {ε C₀ : ℝ} {Kε : Pos → Pos}
    (hK : IsCutoffKernel ω ε C₀ Kε) (N : ℕ) {m : ℝ} (hm : 0 < m) (t : ℝ) (z z' : Phase) :
    HasDerivAt
      (fun h => (shiftCtx ω χ g f φ).dPair Kε N m (t + h) (φ (t + h) t z) (φ (t + h) t z'))
      (-((N : ℝ)⁻¹ • (shiftCtx ω χ g f φ).shiftK Kε m (z.1 - z'.1)) +
        (shiftCtx ω χ g f φ).aPair Kε N m t z z') 0 := by
  sorry

end CoulombCutoff
