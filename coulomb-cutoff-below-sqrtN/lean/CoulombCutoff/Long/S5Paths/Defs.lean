module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Long.S2Law.PropPaths
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# rev3 Section 5: shared definitions (`sec:paths`, L1519-2018)

Shared definitions for the statements of nodes B.5.1-B.5.12 (an addition to the plan's module
list; it realises no numbered statement).  The exponents of §5.2 and §5.7 (L1580-1584,
L1672-1750, L1942-1965):
`Q = -log_L η`, `𝒫 = L^{5.008}`, `R = L^{-4.26}`, `b = L^{-12.5}`, `δ = 0.001` and, for a scale
`(H, U)`, `h = -log_L H`, `z_* = -log_L(H min(U,1)) - 4.26`, `θ = 1.43 + h/2 - 3 z_*/2`,
`ξ = η L^{-θ}`, `ℳ = 𝒫 L^{-z_*} max(U,1)`, `S = η L^{θ+δ}`, `V = H⁻¹ L^{-(14.19+θ)/3}`,
`K = L^{-γ_1}`, `γ_1 = (14.19 + θ - h - 3 max(w,0))/2` (`W = L^{-w}`), `F = 1 + Kη/(Hξ)`,
`D_* = L^{0.005}(F + N K W (l + Hξ)² min(U³,1))`, `n = ⌈L^{5.003 - z_*}⌉`.

Lean form: the two parameter sets (`β ≤ 67/120`, L1580-1584, and `67/120 < β ≤ 14/25` under
`eq:disp`, L1942-1965) are one structure `PathRange` with the printed constants
(`stdRange`, `extRange`); `rangeOf β` picks it.  Trajectories are `Φ t Z₀` (particle flow), the
reference position at elapsed time `s` from the start `a` and mark `z` is
`refPos φ a s z = pr_x φ_{a+s,a}(z)` (L1640); `e_j(s)` is the actual minus the reference position
from the actual mark at the start (`errPos`, L1693-1696), `\dot e_j(s)` the same for velocities
(`errVel`); the *individual stop* of `j` (first time `|\dot e_j| = ξ`, inclusive, L1808-1809) is
`BeforeIndivStop`, and `MeetsBeforeStop` is an encounter of `j` with `k` before it (L1833-1836,
L1886-1889).  "Up to the stops" is
`BeforeStop Φ g fin φ β κ B Cs ts Z₀`: `λ ≤ Bp` and `max_i d(Z_i, Z̄_i) ≤ C_s η` on `[0, ts]`
(as in `LogCorrectionStatement`).  The scales `(U, H, a, J)` of L1672-1686 are
`IsPathScale`: *global* (`J = [0, T]`, `H = 1`, dyadic `U ∈ [L^{-4.73}, R]`) or *local*
(`R ≤ U ≤ N²` dyadic, `H = R/min(U,1)`, `J ⊂ [qΔ, (q+1)Δ]` a successive interval of length
`≤ H` starting at `qΔ + pH`).
`PathData`, `PathProb`: the quantifier shell of the probabilistic statements of §5
(`initialLaw`-measure of the bad set, outer measure, D3, `≤ C N^{-D}`, `N ≥ 2`, D6), constants chosen
after datum, `B, C_s, Δ, C_c, D`, before `f, N, K_ε, Φ`; `PathProbC` is the same shell when the bad
event itself involves the constant `C` (a printed "`≤ C X`" that is not a label budget).
Differs from the paper: the loss "`o(·)`" is explicit where printed; `N^{-D}` after polynomial unions
"by increasing `D`" is the quantifier `∀ D`.

Main declarations: `PathRange`, `stdRange`, `extRange`, `rangeOf`, `PathData`, `BeforeStop`,
`errPos`, `errVel`, `BeforeIndivStop`, `MeetsBeforeStop`, `IsPathScale`, `PathProbC`, `PathProb`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The printed constants of §5 (`ext = false`: L1580-1584, L1686-1750; `ext = true`: §5.7,
L1942-1965): exponents of `𝒫, R, b`, the lower speed threshold `L^{-eSlow}`, the constant `eV`
in `V, γ_1`, the constant `eTheta` in `θ`, the offset `zOff` in `z_*`, the exponent `eN` in `n`,
and the exponent `eFar` of the far field bound. -/
structure PathRange where
  /-- `𝒫 = L^{eP}`. -/
  eP : ℝ
  /-- `R = L^{eR}`. -/
  eR : ℝ
  /-- `b = L^{eb}`. -/
  eb : ℝ
  /-- lower speed threshold `L^{-eSlow}`. -/
  eSlow : ℝ
  /-- constant in `V`, `γ_1`. -/
  eV : ℝ
  /-- constant in `θ`. -/
  eTheta : ℝ
  /-- offset in `z_*`. -/
  zOff : ℝ
  /-- exponent in `n`. -/
  eN : ℝ
  /-- far field error `L^{-eFar}`. -/
  eFar : ℝ

/-- The range `β ≤ 67/120` (rev3 L1580-1584, L1686-1750). -/
noncomputable def stdRange : PathRange where
  eP := 5.008
  eR := -4.26
  eb := -12.5
  eSlow := 4.73
  eV := 14.19
  eTheta := 1.43
  zOff := 4.26
  eN := 5.003
  eFar := 11.98

/-- The extended range `67/120 < β ≤ 14/25` under `eq:disp` (rev3 L1942-1965). -/
noncomputable def extRange : PathRange where
  eP := 5.211
  eR := -4.02
  eb := -12.5
  eSlow := 4.77
  eV := 14.31
  eTheta := 1.13
  zOff := 4.02
  eN := 5.206
  eFar := 11.7

/-- The parameter set used for `β`. -/
noncomputable def rangeOf (β : ℝ) : PathRange := if β ≤ 67 / 120 then stdRange else extRange

/-- `δ = 0.001` (rev3 L1583). -/
noncomputable def deltaPath : ℝ := 1 / 1000

/-- `Q = -log_L η = 21 (1 - β)` (rev3 L1580). -/
noncomputable def QExp (β : ℝ) : ℝ := 21 * (1 - β)

/-- `h = -log_L H` (rev3 L1696). -/
noncomputable def hExpo (N : ℕ) (H : ℝ) : ℝ := -Real.logb (lScale N) H

namespace PathRange

variable (r : PathRange)

/-- `𝒫 = L^{eP}`. -/
noncomputable def Pcal (N : ℕ) : ℝ := lScale N ^ r.eP
/-- `R = L^{eR}`. -/
noncomputable def Rsc (N : ℕ) : ℝ := lScale N ^ r.eR
/-- `b = L^{eb}`. -/
noncomputable def bsc (N : ℕ) : ℝ := lScale N ^ r.eb
/-- `z_* = -log_L(H min(U,1)) - zOff`. -/
noncomputable def zStar (N : ℕ) (H U : ℝ) : ℝ := -Real.logb (lScale N) (H * min U 1) - r.zOff
/-- `θ = eTheta + h/2 - 3 z_*/2`. -/
noncomputable def theta (N : ℕ) (H U : ℝ) : ℝ :=
  r.eTheta + hExpo N H / 2 - 3 * r.zStar N H U / 2
/-- `ξ = η L^{-θ}`. -/
noncomputable def xi (β : ℝ) (N : ℕ) (H U : ℝ) : ℝ := etaScale β N * lScale N ^ (-r.theta N H U)
/-- `ℳ = 𝒫 L^{-z_*} max(U,1)`. -/
noncomputable def Mcal (N : ℕ) (H U : ℝ) : ℝ := r.Pcal N * lScale N ^ (-r.zStar N H U) * max U 1
/-- `S = η L^{θ+δ}`. -/
noncomputable def Sslow (β : ℝ) (N : ℕ) (H U : ℝ) : ℝ :=
  etaScale β N * lScale N ^ (r.theta N H U + deltaPath)
/-- `V = H⁻¹ L^{-(eV+θ)/3}`. -/
noncomputable def Vcut (N : ℕ) (H U : ℝ) : ℝ :=
  H⁻¹ * lScale N ^ (-(r.eV + r.theta N H U) / 3)
/-- `γ_1 = (eV + θ - h - 3 max(w,0))/2`, `W = L^{-w}`. -/
noncomputable def gamma1 (N : ℕ) (H U w : ℝ) : ℝ :=
  (r.eV + r.theta N H U - hExpo N H - 3 * max w 0) / 2
/-- `K = L^{-γ_1}`. -/
noncomputable def Ksc (N : ℕ) (H U w : ℝ) : ℝ := lScale N ^ (-r.gamma1 N H U w)
/-- `F = 1 + Kη/(Hξ)`. -/
noncomputable def Fnet (β : ℝ) (N : ℕ) (H U w : ℝ) : ℝ :=
  1 + r.Ksc N H U w * etaScale β N / (H * r.xi β N H U)
/-- `D_* = L^{0.005}(F + N K W (l + Hξ)² min(U³,1))`, `W = L^{-w}` (`eq:multiplicity`). -/
noncomputable def Dstar (β : ℝ) (N : ℕ) (H U w l : ℝ) : ℝ :=
  lScale N ^ (0.005 : ℝ) * (r.Fnet β N H U w +
    N * r.Ksc N H U w * lScale N ^ (-w) * (l + H * r.xi β N H U) ^ 2 * min (U ^ 3) 1)
/-- `n = ⌈L^{eN - z_*}⌉`. -/
noncomputable def nSet (N : ℕ) (H U : ℝ) : ℕ := ⌈lScale N ^ (r.eN - r.zStar N H U)⌉₊

end PathRange

/-- The path data of a probabilistic statement of §5. -/
structure PathData (N : ℕ) where
  /-- `β`. -/
  β : ℝ
  /-- `κ`. -/
  κ : ℝ
  /-- `T`. -/
  T : ℝ
  /-- The initial datum. -/
  fin : Phase → ℝ
  /-- The solution. -/
  f : ℝ → Phase → ℝ
  /-- The reference density. -/
  g : ℝ → Phase → ℝ
  /-- The characteristics. -/
  φ : ℝ → ℝ → Phase → Phase
  /-- The cutoff kernel. -/
  Kε : Pos → Pos
  /-- The cutoff profile `χ`. -/
  χ : ℝ → ℝ
  /-- The particle flow. -/
  Φ : ℝ → Config N → Config N

/-- "Up to the stops" (rev3 L1580-1590, L1693-1696): on `[0, ts]` the logarithmic ratio is `≤ B p`
and every particle is within `C_s η` of its reference path. -/
def PathData.BeforeStop {N : ℕ} (pd : PathData N) (B Cs ts : ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ts,
    logRatio pd.Φ pd.g pd.fin t Z₀ ≤ B * pLong pd.β pd.κ N ∧
    ∀ i, phaseDist (pd.Φ t Z₀ i) (pd.φ t 0 (Z₀ i)) ≤ Cs * etaScale pd.β N

/-- Reference position at elapsed time `s` from the start `a` and mark `z`:
`x_s(z) = pr_x φ_{a+s,a}(z)` (rev3 L1640). -/
noncomputable def refPos (φ : ℝ → ℝ → Phase → Phase) (a s : ℝ) (z : Phase) : Pos :=
  (φ (a + s) a z).1

/-- `e_j(s)`: actual position at time `a + s` minus the reference position from the actual
mark at the start `a` (rev3 L1693-1696). -/
noncomputable def PathData.errPos {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a s : ℝ) (j : Fin N) :
    Pos :=
  (pd.Φ (a + s) Z₀ j).1 - refPos pd.φ a s (pd.Φ a Z₀ j)

/-- Reference velocity at elapsed time `s` from the start `a` and mark `z`:
`v_s(z) = pr_v φ_{a+s,a}(z)` (rev3 L1640, L1702). -/
noncomputable def refVel (φ : ℝ → ℝ → Phase → Phase) (a s : ℝ) (z : Phase) : Pos :=
  (φ (a + s) a z).2

/-- `\dot e_j(s)`: actual velocity at time `a + s` minus the reference velocity from the actual
mark at the start `a` (the derivative of `errPos` along the flows, rev3 L1702-1703, L1808). -/
noncomputable def PathData.errVel {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a s : ℝ) (j : Fin N) :
    Pos :=
  (pd.Φ (a + s) Z₀ j).2 - refVel pd.φ a s (pd.Φ a Z₀ j)

/-- The elapsed time `s` is reached at or before the *individual stop* of `j` (rev3 L1808-1809:
"the part of `J` up to the first time `|\dot e_j|` reaches `ξ`, inclusive"): `|\dot e_j(s')| < ξ`
for every `s' ∈ [0, s)`. -/
def PathData.BeforeIndivStop {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a ξ : ℝ) (j : Fin N)
    (s : ℝ) : Prop :=
  ∀ s' ∈ Set.Ico (0 : ℝ) s, ‖pd.errVel Z₀ a s' j‖ < ξ

/-- `j` meets `k` within `l` at relative speed in `[W, 2W]` at some elapsed time `s ∈ [lo, hi]`
from the start `a` that is reached before the individual stop of `j` (threshold `ξ`)
(the encounters of rev3 L1833-1836, L1854-1868, L1886-1889). -/
def PathData.MeetsBeforeStop {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a ξ : ℝ) (j k : Fin N)
    (lo hi l W : ℝ) : Prop :=
  ∃ s ∈ Set.Icc lo hi, pd.BeforeIndivStop Z₀ a ξ j s ∧
    ‖(pd.Φ (a + s) Z₀ j).1 - (pd.Φ (a + s) Z₀ k).1‖ ≤ l ∧
    ‖(pd.Φ (a + s) Z₀ j).2 - (pd.Φ (a + s) Z₀ k).2‖ ∈ Set.Icc W (2 * W)

/-- The scales `(U, H, a, L_J)` of L1672-1686: `J = [a, a + L_J]`.  Global: `a = 0`, `L_J = T`,
`H = 1`, `U = L^{-eSlow} 2^k ≤ R`.  Local: `U = R 2^k ≤ N²`, `H = R/min(U,1)`, `a = qΔ + pH` with
`pH < Δ`, `0 ≤ L_J ≤ H`, `a + L_J ≤ (q+1)Δ` and `≤ T`. -/
def IsPathScale (r : PathRange) (N : ℕ) (T Δ U H a LJ : ℝ) : Prop :=
  (H = 1 ∧ a = 0 ∧ LJ = T ∧ (∃ k : ℕ, U = lScale N ^ (-r.eSlow) * 2 ^ k) ∧ U ≤ r.Rsc N) ∨
  ((∃ k : ℕ, U = r.Rsc N * 2 ^ k) ∧ U ≤ (N : ℝ) ^ 2 ∧ H = r.Rsc N / min U 1 ∧
    (∃ q p : ℕ, a = q * Δ + p * H ∧ (p : ℝ) * H < Δ ∧ a + LJ ≤ (q + 1) * Δ) ∧
    0 ≤ LJ ∧ LJ ≤ H ∧ a + LJ ≤ T)

/-- The quantifier shell of a probabilistic statement of §5 whose bad event involves the
constant `C` itself (an implicit constant "`≤ C X`" of the printed statement): after the datum and
`B, C_s, Δ, C_c, D > 0` there is `C` (before `f, N, K_ε, Φ`) such that the `initialLaw`-measure of
`{Z₀ | ∃ ts ∈ [0,T], BeforeStop ts ∧ bad ts Z₀}` is `≤ C N^{-D}`; `bad N pd B Cs Δ Cc C ts Z₀`. -/
def PathProbC
    (bad : (N : ℕ) → PathData N → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Config N → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc D : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
            B Cs ts Z₀ ∧
          bad N ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ B Cs Δ Cc C ts Z₀} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- The quantifier shell of a probabilistic statement of §5 (the bad event does not involve `C`):
`PathProbC` with `bad N pd B Cs Δ Cc ts Z₀`.  The printed "`O(ℳ)`" label budgets are written
`C_c ℳ`: any `O(P_*)` of Lemma `delete` / `forest` becomes `≤ P_*'` by applying the lemma with a
smaller `P_*' = P_*/C'` (still a power of `N`), so the comparison constant `C_c ≥ 1` serves. -/
def PathProb
    (bad : (N : ℕ) → PathData N → ℝ → ℝ → ℝ → ℝ → ℝ → Config N → Prop) : Prop :=
  PathProbC fun N pd B Cs Δ Cc _ ts Z₀ => bad N pd B Cs Δ Cc ts Z₀

open Classical in
/-- Number of `j ≠ i` coming within `l` of `i` at relative speed in `[U, 2U]` at some time of
`[lo, hi]` (rev3 L1688-1690, `eq:pathcount`; distinct partners, D14). -/
noncomputable def encounterCountLong {N : ℕ} (Φ : ℝ → Config N → Config N) (Z₀ : Config N)
    (i : Fin N) (lo hi l U : ℝ) : ℕ :=
  ((Finset.univ.erase i).filter (fun j => ∃ s ∈ Set.Icc lo hi,
    ‖(Φ s Z₀ i).1 - (Φ s Z₀ j).1‖ ≤ l ∧ ‖(Φ s Z₀ i).2 - (Φ s Z₀ j).2‖ ∈ Set.Icc U (2 * U))).card

/-- `j` is a possible partner of `i` at the start `a` for the interval `[a, a + L_J]`
(`eq:possible`, rev3 L1708-1712): `U/C_c ≤ d(z_i, z_j) ≤ C_c U` and
`min_{s ∈ J} |x_s(z_i) - x_s(z_j)| ≤ C_c H η`, `z_i = Z_i(a)` the actual marks. -/
def PathData.IsPossiblePartner {N : ℕ} (pd : PathData N) (Z₀ : Config N) (Cc U H a LJ : ℝ)
    (i j : Fin N) : Prop :=
  j ≠ i ∧
  U / Cc ≤ phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ j) ∧
  phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ j) ≤ Cc * U ∧
  ∃ s ∈ Set.Icc (0 : ℝ) LJ,
    ‖refPos pd.φ a s (pd.Φ a Z₀ i) - refPos pd.φ a s (pd.Φ a Z₀ j)‖ ≤
      Cc * H * etaScale pd.β N

/-- The quantifier shell of a deterministic statement of §5 at a path scale: after the datum and
`Δ > 0`, `C_c ≥ 1` there is `C` (before `f, N, K_ε`) such that for every scale `(U, H, a, L_J)`
(`IsPathScale`) `est N T Δ Cc C e U H a LJ` holds, `e` the environment of the reference density. -/
def PathDet
    (est : (N : ℕ) → ℝ → ℝ → ℝ → ℝ → PairEnv → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc : ℝ, 0 < Δ → 1 ≤ Cc → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ U H a LJ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ →
        est N T Δ Cc C ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, .score⟩ U H a LJ

open Classical in
/-- The set of possible partners of `i` (`eq:possible`). -/
noncomputable def PathData.partners {N : ℕ} (pd : PathData N) (Z₀ : Config N) (Cc U H a LJ : ℝ)
    (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => pd.IsPossiblePartner Z₀ Cc U H a LJ i j)

end CoulombCutoff
