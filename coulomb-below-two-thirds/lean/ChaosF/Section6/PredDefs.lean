module

public import ChaosF.Section4.StepDefs
public import ChaosF.Level1.Defs

/-! # Part F, Sections 6 to 8: the predictor for the fine kernel (L5333-9907), definitions

* `Prof`: the fixed cutoffs; `Pred`: the data of an averaging interval `[α, θ]` (the paper's `[a_0', T]`).
* For a launch time `s` and the array `Z` at `s`: the Vlasov paths `path`, the correction `corr` (`y - x`, `\dot y - v`), the guards `beta`, `gam`, the predictor `pred` (the paper's `z_i^s`, with its
  velocity), the row `Lrow` and the multiplier `mult` (`c_{ij}^s`), the marker `mark` (`d_{ij}^s(E)`), the pair integral `work` and the sum `Pi` (`Π_s^E[J]`).
* The canonical list `canon`: labels whose component in the coarse graph (Vlasov paths within `A R` at a time of `[α, θ]`) has at most `m₀` members, all of speed at most `L²`.
* The offsets: `hatLaw`, `offLaw`, and `OffGood` (first the coarse marks, then independent offsets).
Here `R = scRf N`, `Y = scYf N`, `b = N^{-0.09}`, `q = charge N`, `τ = scTau N`, `ρ = scRho N`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S6

/-- `b = N^{-90/1000}`, `Y_v`, `U_v`, `N^{jζ}` with `ζ = η/50`. -/
noncomputable def scBf : ℕ → ℝ := powScale (-90000)
noncomputable def scYv : ℕ → ℝ := powScale (-281000)
noncomputable def scUv : ℕ → ℝ := powScale (-10000)
noncomputable def gz (j : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (j * (eta / 50))
/-- `J_* = q ρ/R²`, `f = N τ R²`, `g = q τ/R²`, `s_*² = q/ε`, `M = q/ε²`. -/
noncomputable def jStar (N : ℕ) : ℝ := charge N * scRho N / scRf N ^ 2
noncomputable def ff (N : ℕ) : ℝ := N * scTau N * scRf N ^ 2
noncomputable def gg (N : ℕ) : ℝ := charge N * scTau N / scRf N ^ 2
noncomputable def sStar2 (E : Env) (N : ℕ) : ℝ := charge N / E.ε N

/-- The truncation `K_R`: smooth, radial, equal to the Coulomb force outside `R`, `|∇^j K_R| ≤ B_j (R+|x|)^{-2-j}`. -/
structure IsTrunc (B : ℕ → ℝ) (R : ℝ) (KR : Pos → Pos) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) KR
  radial : ∃ g : ℝ → ℝ, ∀ x, KR x = g ‖x‖ • x
  outside : ∀ x, R ≤ ‖x‖ → KR x = CoulombCutoff.coulombKernel 1 x
  bounds : ∀ (j : ℕ) x, ‖iteratedFDeriv ℝ j KR x‖ ≤ B j * (R + ‖x‖) ^ (-(2 + (j : ℝ)))

/-- The fixed cutoffs: `φ` (in `Ψ`), `χ` (multiplier), `ω` (speeds), `ω_m`, `ψ_m`, `φ_m` (markers), `ψ` (offsets). -/
structure Prof where
  φ : ℝ → ℝ
  χ : ℝ → ℝ
  ω : ℝ → ℝ
  ωm : ℝ → ℝ
  ψm : Pos → ℝ
  φm : ℝ → ℝ
  ψ : Pos → ℝ

/-- A smooth radial probability density supported in the ball of radius `r`. -/
structure IsBump (r : ℝ) (ψ : Pos → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) ψ
  radial : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y
  nonneg : ∀ x, 0 ≤ ψ x
  support : ∀ x, r < ‖x‖ → ψ x = 0
  one : ∫ x, ψ x = 1

structure Prof.Ok (P : Prof) : Prop where
  φ : RadialCutoff P.φ
  χ : RadialCutoff P.χ
  χ_pos : ∀ r < 2, 0 < P.χ r
  ω : ContDiff ℝ (⊤ : ℕ∞) P.ω ∧ (∀ r, 0 ≤ P.ω r ∧ P.ω r ≤ 1) ∧ (∀ r ≤ 1, P.ω r = 0) ∧ ∀ r ≥ 2, P.ω r = 1
  ωm : ContDiff ℝ (⊤ : ℕ∞) P.ωm ∧ (∀ r, 0 ≤ P.ωm r ∧ P.ωm r ≤ 1) ∧ (∀ r ≤ 3.2, P.ωm r = 1) ∧ ∀ r ≥ 3.8, P.ωm r = 0
  ψm : IsBump (1 / 10) P.ψm
  φm : (∃ K, LipschitzWith K P.φm) ∧ (∀ r, 0 ≤ P.φm r ∧ P.φm r ≤ 1) ∧ (∀ r, |r| ≤ 1 → P.φm r = 1) ∧ ∀ r, 2 ≤ |r| → P.φm r = 0
  ψ : IsBump 1 P.ψ

/-- The data of an averaging interval `[α, θ]`. -/
structure Pred where
  E : Env
  Kt : Pos → Pos
  KR : Pos → Pos
  P : Prof
  α : ℝ
  θ : ℝ

namespace Pred

structure Ok (F : Pred) (N : ℕ) (Bs : ℕ → ℝ) : Prop where
  smoothed : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt
  trunc : IsTrunc Bs (scRf N) F.KR
  start : 0 ≤ F.α
  order : F.α ≤ F.θ
  stop : F.θ ≤ F.E.T
  length : F.θ - F.α ≤ scTau N

variable (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N)

/-- The Vlasov path of the label `i` from the array `Z` at the time `s`. -/
def path (i : Fin N) (u : ℝ) : Phase := F.E.φ u s (Z i)
/-- `x_{ik}^s(u)`, `v_{ik}^s(u)`. -/
def rel (i k : Fin N) (u : ℝ) : Phase := F.path s Z i u - F.path s Z k u

/-- `q ∑_{k ≠ i,j} K_R(x_i - x_k) - E(x_i)`. -/
noncomputable def acc (i j : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ k ∈ (Finset.univ.erase i).erase j, F.KR (F.rel s Z i k u).1 - ChaosF.E F.E.f u (F.path s Z i u).1
/-- `(y_i^s - x_i^s, \dot y_i^s - v_i^s)(t)`, the partner `j` being excluded. -/
noncomputable def corr (i j : Fin N) (t : ℝ) : Phase := (∫ u in s..t, (t - u) • F.acc s Z i j u, ∫ u in s..t, F.acc s Z i j u)
/-- `β_i^s`, `γ_i^s` and the denominator `max(1, N^ζ(β_i^s + γ_i^s))`. -/
noncomputable def beta (i j : Fin N) : ℝ :=
  ∑ k ∈ (Finset.univ.erase i).erase j, charge N * scTau N * ∫ u in s..F.θ, ((scRf N + ‖(F.rel s Z i k u).1‖) ^ 3)⁻¹
noncomputable def gam (i j : Fin N) : ℝ := (scRf N)⁻¹ * sSup ((fun t => ‖(F.corr s Z i j t).1‖ + scTau N * ‖(F.corr s Z i j t).2‖) '' Icc s F.θ)
noncomputable def den (i j : Fin N) : ℝ := max 1 (gz 1 N * (F.beta s Z i j + F.gam s Z i j))
/-- The truncated predictor `(z_i^s, \dot z_i^s)`. -/
noncomputable def pred (i j : Fin N) (t : ℝ) : Phase := F.path s Z i t + (F.den s Z i j)⁻¹ • F.corr s Z i j t
/-- `z_i^s(t) - z_j^s(t)` with its velocity. -/
noncomputable def dz (i j : Fin N) (t : ℝ) : Phase := F.pred s Z i j t - F.pred s Z j i t
/-- `ω(|v_{ij}^s(α)|/b) (A_i^s(t) - A_j^s(t))`. -/
noncomputable def coef (i j : Fin N) (t : ℝ) : Pos :=
  F.P.ω (‖(F.rel s Z i j F.α).2‖ / scBf N) • (score F.E.f t (F.path s Z i t) - score F.E.f t (F.path s Z j t))
/-- The integral over `J` of the pair `ij`, for a relative position `x(t)`. -/
noncomputable def workAt (x : ℝ → Pos) (J : Set ℝ) (i j : Fin N) : ℝ := charge N * ∫ t in J, inner ℝ (fineK F.E F.Kt N (x t)) (F.coef s Z i j t)
noncomputable def work (J : Set ℝ) (i j : Fin N) : ℝ := F.workAt s Z (fun t => (F.dz s Z i j t).1) J i j

/-- `Ψ(x,v)`, `Ξ(x,v)`. -/
noncomputable def Psi (F : Pred) (N : ℕ) (x v : Pos) : ℝ :=
  F.P.φ (‖x‖ / scYf N) + (1 - F.P.φ (‖x‖ / scYf N)) * F.P.φ (‖x‖ / scYv N) * F.P.φ (‖v‖ / scUv N)
noncomputable def Xi (N : ℕ) (x v : Pos) : ℝ := (if ‖x‖ ≤ 4 * scYf N then 1 else 0) + if ‖x‖ ≤ 4 * scYv N ∧ ‖v‖ ≤ 4 * scUv N then 1 else 0
/-- `L_{ik}^s` over the fixed interval `[α, θ]`, `⟨x⟩_R² = R² + |x|²`. -/
noncomputable def Lrow (i k : Fin N) : ℝ :=
  charge N * scTau N * ∫ t in F.α..F.θ, (((scRf N ^ 2 + ‖(F.rel s Z i k t).1‖ ^ 2) ^ (3 / 2 : ℝ))⁻¹ +
    F.Psi N (F.rel s Z i k t).1 (F.rel s Z i k F.α).2 / (scRf N * (scRf N ^ 2 + ‖(F.rel s Z i k t).1‖ ^ 2)))
/-- The multiplier `c_{ij}^s`. -/
noncomputable def mult (i j : Fin N) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, F.P.χ (gz 2 N * F.Lrow s Z i k) * F.P.χ (gz 2 N * F.Lrow s Z j k)
/-- `w_{ik}^s(E)` and the marker `d_{ij}^s(E)` for a time profile `E`. -/
noncomputable def mw (Em : ℝ → ℝ) (i k : Fin N) : ℝ := PartF.Level1.markerW Em (fun t => (F.rel s Z i k t).1) (scRf N) F.P.ωm F.P.ψm F.α F.θ
noncomputable def mark (Em : ℝ → ℝ) (i j : Fin N) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j, (1 - F.mw s Z Em i k) * (1 - F.mw s Z Em j k)
/-- `Π_s^E[J]` on the list `S`. -/
noncomputable def Pi (Em : ℝ → ℝ) (J : Set ℝ) (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), F.mult s Z i j * F.mark s Z Em i j * F.work s Z J i j

/-! ## Coarse graph and canonical lists -/

/-- The coarse graph: Vlasov paths within `A R` at a time of `[α, θ]`. -/
def cgraph (A : ℝ) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun i k => ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i k t).1‖ ≤ A * scRf N
noncomputable def ccomp (A : ℝ) (i : Fin N) : Finset (Fin N) := Finset.univ.filter fun k => (F.cgraph s Z A).Reachable i k
noncomputable def canon (A : ℝ) (m₀ : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => (F.ccomp s Z A i).card ≤ m₀ ∧ ∀ k ∈ F.ccomp s Z A i, ‖(Z k).2‖ ≤ logScale N ^ 2

/-! ## The geometric weights, on coarse marks -/

/-- `B_{ik}`, `C_{ik}` on the time interval `J` (`B'`, `H` in the later sections). -/
noncomputable def Bw (J : Set ℝ) (i k : Fin N) : ℝ := charge N * scTau N * ∫ u in J, ((scRf N + ‖(F.rel s Z i k u).1‖) ^ 3)⁻¹
noncomputable def Cw (J : Set ℝ) (i k : Fin N) : ℝ :=
  charge N * scTau N * ∫ u in J, Xi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2 / (scRf N + ‖(F.rel s Z i k u).1‖) ^ 2
/-- `J_{ij} = q ρ R^{-3} ∫_J min(1,|v_i-v_j|) 1(|x_{ij}| ≤ A R)`. -/
noncomputable def Jw (A : ℝ) (J : Set ℝ) (i j : Fin N) : ℝ :=
  charge N * scRho N / scRf N ^ 3 * ∫ t in J, if ‖(F.rel s Z i j t).1‖ ≤ A * scRf N then min 1 ‖(F.rel s Z i j F.α).2‖ else 0
/-- The full horizon `[α, α + τ]`: the weights `J_{ij}` are computed on it also when the integrals are stopped earlier (L5700-5712). -/
noncomputable def hor (N : ℕ) : Set ℝ := Icc F.α (F.α + scTau N)
/-- An enlarged visit in `J` to the coarse radius, for a fast pair (`b/2` since the coarse marks change the speeds by `O(τ R)`). -/
def Cand (A : ℝ) (J : Set ℝ) (i j : Fin N) : Prop := i ≠ j ∧ scBf N / 2 ≤ ‖(F.rel s Z i j F.α).2‖ ∧ ∃ t ∈ J, ‖(F.rel s Z i j t).1‖ ≤ A * scRf N

/-- `b^+_{ik}`, `c_{ik}`, `d_{ik}` (the capped entries with powers of `N^ζ`). -/
noncomputable def bplus (i k : Fin N) : ℝ := min 1 (gz 4 N * F.Bw s Z (Icc F.α F.θ) i k)
noncomputable def crow (i k : Fin N) : ℝ := min 1 (gz 16 N * (F.Bw s Z (Icc F.α F.θ) i k ^ 4 + F.Cw s Z (Icc F.α F.θ) i k ^ 4 / scRf N ^ 4))
noncomputable def drow (i k : Fin N) : ℝ := min 1 (gz 3 N * F.Cw s Z (Icc F.α F.θ) i k / scRf N)

/-- The tests on coarse marks `Z` at the time `s`, with a list `S`: components of the coarse graph, rows and columns, the displacement by the far force, and the sums `new:sumJ`, `new:sumB`, `new:sumC`. -/
structure Coarse (A Λ : ℝ) (S : Finset (Fin N)) : Prop where
  missing : (Sᶜ.card : ℝ) ≤ Λ * likelihoodScale N
  closed : ∀ i ∈ S, ∀ k, (F.cgraph s Z A).Adj i k → k ∈ S
  comp : ∀ i ∈ S, ((F.ccomp s Z A i).card : ℝ) ≤ Λ
  speed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2
  rows : ∀ i ∈ S, ∑ k ∈ Finset.univ.erase i, (F.bplus s Z i k + F.crow s Z i k + F.drow s Z i k) ≤ Λ
  cols : ∀ k, ∑ i ∈ S.erase k, (F.bplus s Z i k + F.crow s Z i k + F.drow s Z i k) ≤ Λ
  disp : ∀ i ∈ S, ∀ j, ∀ u₁ ∈ Icc F.α F.θ, ∀ u₂ ∈ Icc F.α F.θ, u₁ ≤ u₂ →
    scTau N * ‖∫ u in u₁..u₂, (charge N • ∑ k ∈ (Finset.univ.erase i).erase j, (1 - F.Psi N (F.rel s Z i k u).1 (F.rel s Z i k F.α).2) • F.KR (F.rel s Z i k u).1 -
      ChaosF.E F.E.f u (F.path s Z i u).1)‖ ≤ scRf N * gz (-3) N
  sumJ : ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A + 1) (F.hor N) i j ≤ Λ * (N * scTau N * scRho N + likelihoodScale N * jStar N)
  sumB : ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A + 1) (F.hor N) i j * ∑ k ∈ (Finset.univ.erase i).erase j, F.crow s Z i k ≤
    Λ * (N * scTau N * scRho N * (gz 16 N * scTau N ^ 2 * gg N ^ 3) + likelihoodScale N * jStar N)
  sumC : ∑ i ∈ S, ∑ j ∈ S.erase i, F.Jw s Z (A + 1) (F.hor N) i j * ∑ k ∈ (S.erase i).erase j, ∑ l ∈ ((S.erase i).erase j).erase k,
      (if (F.cgraph s Z A).Adj k l then min 1 (F.Bw s Z (Icc F.α F.θ) i k) else 0) ≤
    Λ * (N * scTau N * scRho N * (scTau N ^ 2 * ff N) + likelihoodScale N * jStar N)

/-- A pair is selected if no `c_{ik}`, `c_{jk}` with a third label `k` reaches the cap. -/
def Selected (i j : Fin N) : Prop := ∀ k, k ≠ i → k ≠ j → F.crow s Z i k < 1 ∧ F.crow s Z j k < 1

end Pred

/-! ## Offsets -/

/-- The array with the offsets `ξ`: `x_i = \hat x_i - R ξ_i`. -/
noncomputable def shift {N : ℕ} (Zh : Config N) (ξ : Fin N → Pos) : Config N := fun i => ((Zh i).1 - scRf N • ξ i, (Zh i).2)

namespace Pred
variable (F : Pred) (N : ℕ) (s : ℝ)

/-- The density of `(x + R ξ, v)`, its law, and the conditional density and law of `ξ` given a coarse mark. -/
noncomputable def hatDens (z : Phase) : ℝ := ∫ ξ, F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2)
noncomputable def hatLaw : Measure Phase := volume.withDensity fun z => ENNReal.ofReal (F.hatDens N s z)
noncomputable def offDens (z : Phase) (ξ : Pos) : ℝ := F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2) / F.hatDens N s z
noncomputable def offLaw (z : Phase) : Measure Pos := volume.withDensity fun ξ => ENNReal.ofReal (F.offDens N s z ξ)

/-- `Q \hat Z ξ` holds outside probability `e^{-ap}` for the coarse marks, and then outside probability `e^{-ap}` for the independent offsets. -/
def OffGood (a : ℝ) (Q : Config N → (Fin N → Pos) → Prop) : Prop :=
  ∃ G : Set (Config N × (Fin N → Pos)), MeasurableSet G ∧ (∀ x ∈ G, Q x.1 x.2) ∧
    ∃ Gh : Set (Config N), MeasurableSet Gh ∧ (Measure.pi fun _ : Fin N => F.hatLaw N s) Ghᶜ ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) ∧
      ∀ Zh ∈ Gh, (Measure.pi fun i => F.offLaw N s (Zh i)) {ξ | (Zh, ξ) ∉ G} ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N))

end Pred

/-- `n` disjoint pairs. -/
def IsMatching {N n : ℕ} (M : Fin n → Fin N × Fin N) : Prop := Function.Injective (Sum.elim (fun e => (M e).1) fun e => (M e).2)

/-- The offsets with all vertices of the pairs of `C` other than `e` put at their coarse centres. -/
def freeze {N n : ℕ} (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n) (ξ : Fin N → Pos) : Fin N → Pos :=
  fun l => if ∃ d ∈ C.erase e, l = (M d).1 ∨ l = (M d).2 then 0 else ξ l

/-- The projection of an offset to the unit ball (the laws of the offsets are supported there). -/
noncomputable def clip (x : Pos) : Pos := if ‖x‖ ≤ 1 then x else 0

/-- The offsets of the matched vertices are given by `ω`, the others by `ξ`; all are in the unit ball. -/
noncomputable def glue {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) : Fin N → Pos := fun l =>
  if h : ∃ e, l = (M e).1 then clip (ω h.choose).1 else if h : ∃ e, l = (M e).2 then clip (ω h.choose).2 else clip (ξ l)

namespace Pred
variable (F : Pred) {N : ℕ} (s : ℝ)

/-- `Z_e^C`: the integral of the pair `e` over `J`, with the multiplier, when only the other pairs of the class `C` are frozen. -/
noncomputable def Xval {n : ℕ} (Zh : Config N) (J : Set ℝ) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) : ℝ :=
  let Z := shift Zh (freeze M C e (glue M ξ ω))
  F.mult s Z (M e).1 (M e).2 * F.work s Z J (M e).1 (M e).2

/-- The law of the two offsets of the pair `e`, given the coarse marks. -/
noncomputable def pairLaw {n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N) (e : Fin n) : Measure (Pos × Pos) :=
  (F.offLaw N s (Zh (M e).1)).prod (F.offLaw N s (Zh (M e).2))

/-- The price `w_{ed} = J_e (R/ρ) ∑_{l ∈ d} (B_{il} + B_{jl})`, `e = ij`. -/
noncomputable def price {n : ℕ} (A : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N) (e d : Fin n) : ℝ :=
  let J := Icc F.α F.θ
  F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2 * (scRf N / scRho N) *
    (F.Bw s Zh J (M e).1 (M d).1 + F.Bw s Zh J (M e).1 (M d).2 + F.Bw s Zh J (M e).2 (M d).1 + F.Bw s Zh J (M e).2 (M d).2)

/-- A matching of selected candidates in the list `S`. -/
structure MatchOk (A : ℝ) (Zh : Config N) (S : Finset (Fin N)) {n : ℕ} (M : Fin n → Fin N × Fin N) : Prop where
  matching : IsMatching M
  mem : ∀ e, (M e).1 ∈ S ∧ (M e).2 ∈ S
  cand : ∀ e, F.Cand s Zh A (Icc F.α F.θ) (M e).1 (M e).2
  selected : ∀ e, F.Selected s Zh (M e).1 (M e).2

/-- The standing hypotheses: the environment, the fixed cutoffs, the averaging interval and a launch time in it. -/
structure Setup (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (N : ℕ) : Prop where
  env : F.E.Good pad Cf cf
  time : F.E.T = T
  prof : F.P = P
  ok : F.Ok N Bs
  mem : s ∈ Icc F.α F.θ
  two : 2 ≤ N

end Pred

/-! ## The levels -/

/-- The outer marker `E_s(t) = φ_m((t-s)/h')`, `h' = N^{15295 η} h₁`, and the inner marker. -/
noncomputable def hMark (N : ℕ) : ℝ := powScale 15295 N * sch1 N
noncomputable def outMark (P : Prof) (N : ℕ) (s : ℝ) : ℝ → ℝ := fun t => P.φm ((t - s) / hMark N)
noncomputable def inMark (a b : ℝ) : ℝ → ℝ := fun t => if t ∈ Icc a b then 1 else 0

end S6

namespace Run
variable {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)

/-- `P_I = p h₁/h + ∑_{J ⊂ I} P_J` for the outer step number `j`. -/
noncomputable def outerP (j : ℕ) : ℝ :=
  likelihoodScale N * (sch1 N / scH N) + ∑ i ∈ (Finset.range (nSteps (innerLen E.T N) te)).filter (fun i => i / nInner E.T N = j), (R.inner E Z te i).P

end Run

end ChaosF
