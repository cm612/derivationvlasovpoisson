module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section6.PredDefs

/-! # Part F, Sections 7-8: the comparison of two predictors at a restart (L6480-9650), definitions

`Restart` contains the data of one restart: the step `I = [a, b₁]`, the end `T'` of the suffix, the length `ℓ` of the suffix, the reach `h'` of the marker and its time profile.
`Visits`, `Tubes`, `PropSums`, `StrongEdges`, `MarkSums`, `MultSums` are the bounds given by positive tests on **one** product array, at one end of the step; each is inherited by smaller lists `S`.
`S₀` is the frozen list of the step (`StepList`), `S ⊆ S₀` is the list of the targets and of the regular sources of the comparison of the forecasts.  Sums over pairs are over ordered pairs, so that conditions are written at `i` only.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

open S6

/-! ## Scales -/

/-- `R_∂ = R N^{-78393 η}`, `G = N^{2ζ} g`, `D_ℓ = N^{60 η}`, `u_m = u₀ N^{27000 η}`. -/
noncomputable def scRdir (N : ℕ) : ℝ := scRf N * powScale (-78393) N
noncomputable def GG (N : ℕ) : ℝ := gz 2 N * gg N
noncomputable def scDl : ℕ → ℝ := powScale 60
noncomputable def scum (N : ℕ) : ℝ := scu0 N * powScale 27000 N

/-- The shells `z = max(ε, ρ 2^{-m})` between `ε` and `ρ`. -/
noncomputable def shells (E : Env) (N : ℕ) : Finset ℝ := (Finset.range (⌈Real.logb 2 (scRho N / E.ε N)⌉₊ + 1)).image fun m => max (E.ε N) (scRho N / 2 ^ m)

/-- The data of one restart. -/
structure Restart (N : ℕ) where
  I : Step N
  T' : ℝ
  ℓ : ℝ
  h' : ℝ
  Em : ℝ → ℝ

/-- The outer and the inner level. -/
def Restart.Outer {N : ℕ} (L : Restart N) : Prop := L.I.h = sch1 N ∧ L.I.d = scd1 N ∧ L.ℓ = scTau N ∧ L.h' = hMark N
def Restart.InnerL {N : ℕ} (L : Restart N) : Prop := L.I.h = scH N ∧ L.I.d = scd N ∧ L.ℓ = sch1 N ∧ L.h' = scH N

/-- The number of labels, to name it in statements where it is an implicit argument. -/
@[reducible] def Restart.nn {N : ℕ} (_ : Restart N) : ℕ := N

/-- `L_time = ℓ h₁/τ`, `f' = N h' R²`, `√(q h) = q/d_+`, `f_h = N h R²`. -/
noncomputable def Restart.Ltime {N : ℕ} (L : Restart N) : ℝ := L.ℓ * sch1 N / scTau N
noncomputable def Restart.f' {N : ℕ} (L : Restart N) : ℝ := N * L.h' * scRf N ^ 2
noncomputable def Restart.sq {N : ℕ} (L : Restart N) : ℝ := Real.sqrt (charge N * L.I.h)

/-- The restart lies in the averaging interval of `F`; the marker is one on the step and vanishes at distance `> 3h'`. -/
structure Restart.Ok {N : ℕ} (L : Restart N) (F : Pred) (Λ : ℝ) : Prop where
  level : L.Outer ∨ L.InnerL
  start : F.α ≤ L.I.a
  order : L.I.a ≤ L.I.b
  len : L.I.b - L.I.a ≤ L.I.h
  suffix : L.I.b ≤ L.T'
  stop : L.T' ≤ F.θ
  suffix_len : L.T' - L.I.a ≤ L.ℓ
  allow : likelihoodScale N ≤ L.I.P ∧ L.I.P ≤ Λ * pPlus L.I.h N
  em_mem : ∀ t, L.Em t ∈ Icc (0 : ℝ) 1
  em_one : ∀ t ∈ Icc L.I.a L.I.b, L.Em t = 1
  em_zero : ∀ t, t < L.I.a - 3 * L.h' ∨ L.I.b + 3 * L.h' < t → L.Em t = 0
  em_meas : Measurable L.Em

/-! ## Weights on one array -/

section Array
variable (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (back : Bool) (Z : Config N)

/-- The predictor differences `z_i - z_j`, from the array at the end `back` of the step. -/
noncomputable def ypos (i j : Fin N) (t : ℝ) : Pos := (F.dz (L.I.from' back) Z i j t).1

/-- The initial relative speed. -/
noncomputable def spd (i j : Fin N) : ℝ := ‖(F.rel (L.I.from' back) Z i j F.α).2‖

/-- A fine visit: a fast pair with `|y_{ij}(t)| ≤ κ z` at a time of `J`; here `y` are the predictor differences or their translates. -/
def Fine (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (J : Set ℝ) (i j : Fin N) : Prop := i ≠ j ∧ scBf N / 2 ≤ spd F L back Z i j ∧ ∃ t ∈ J, ‖y i j t‖ ≤ κ * z

/-- `W_{ij}^z`, `U_{ij}^z`. -/
noncomputable def Ww (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (J : Set ℝ) (i j : Fin N) : ℝ := if Fine F L back Z y κ z J i j then charge N / z ^ 2 else 0
noncomputable def Uw (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (J : Set ℝ) (i j : Fin N) : ℝ := if Fine F L back Z y κ z J i j then charge N / z else 0

/-- `T_{ik} = min(1, q τ ∫ (R+|x_{ik}|)^{-3})`, over `[α, θ]` or over a part `J` of it. -/
noncomputable def Tw (J : Set ℝ) (i k : Fin N) : ℝ := min 1 (F.Bw (L.I.from' back) Z J i k)

/-- `𝒜_i`: the largest partial impulse over the step of the centred reference force cut at `d_+/4`. -/
noncomputable def extA (i : Fin N) : ℝ := sSup ((fun t => ‖farImp F.E L.I χ (dPlus L.I.h N) back Z t i‖) '' Icc L.I.a L.I.b)

/-- The pair `i l` of the frozen list is near on the step; `b_{il}` if it is, zero otherwise. -/
def Ne (S₀ : Finset (Fin N)) (i l : Fin N) : Prop := i ∈ S₀ ∧ l ∈ S₀ ∧ i ≠ l ∧ L.I.near F.E back (Z i) (Z l)
noncomputable def bn (S₀ : Finset (Fin N)) (i l : Fin N) : ℝ := if Ne F L back Z S₀ i l then L.I.pb F.E back (Z i) (Z l) else 0

/-- The visit of the label `i` to the reference path of a point `w`, at the scales `y, u`, during `[t₁, t₂]`. -/
def Hits (w : Phase) (y u t₁ t₂ : ℝ) (i : Fin N) : Prop :=
  ∃ t ∈ Icc t₁ t₂, ‖(F.path (L.I.from' back) Z i t).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤ y ∧ ‖(F.path (L.I.from' back) Z i t).2 - (F.E.φ t (L.I.from' back) w).2‖ ≤ u

/-- An encounter of `i` and `k` within `5R` near the step, as is necessary for a marker factor `≠ 1`. -/
def Marked' (i k : Fin N) : Prop := ∃ t ∈ Icc F.α F.θ, L.I.a - 3 * L.h' ≤ t ∧ t ≤ L.I.b + 3 * L.h' ∧ ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ 5 * scRf N

/-- A slow encounter of `r` with a label of `S₀` on a shell `d ≤ y ≤ 2D` (L8138-8142). -/
def SlowAt (S₀ : Finset (Fin N)) (r : Fin N) : Prop :=
  ∃ l ∈ S₀, l ≠ r ∧ ∃ y ∈ Icc L.I.d (2 * scD N), L.I.pr F.E back (Z r) (Z l) ≤ y ∧ max (y / L.I.h) ‖(Z r).2 - (Z l).2‖ ≤ 2 * scum N * L.I.d / y

/-- The scales on which a factor of the multiplier can change (L8364-8372). -/
def Chg (Λ : ℝ) (i k : Fin N) : Prop := ∃ t ∈ Icc F.α F.θ, let y := max (scRf N) ‖(F.rel (L.I.from' back) Z i k t).1‖
  let u := max (y / scTau N) (spd F L back Z i k)
  y * u ≤ Λ * scRf N * GG N ∧ u ≤ Λ * GG N

/-- The size of the step errors allowed by the square estimate and `new:di`, for the matrix terms. -/
structure DevBound (Λ : ℝ) (S₀ : Finset (Fin N)) (sl : Fin N → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ sl i
  square : ∑ i ∈ S₀, sl i ^ 2 ≤ Λ * L.I.h
  edges : ∀ i ∈ S₀, sl i ≤ Λ * (L.I.h * (L.I.h + a0 L.I.d N) + ∑ l ∈ S₀.erase i, bn F L back Z S₀ i l)

/-- `h² (s_r + ∑_{l ∈ S₀} \bar B_{rl} (s_r + s_l))`, with the kernel cut at `r₀`. -/
noncomputable def matT (r₀ : ℝ) (S₀ : Finset (Fin N)) (sl : Fin N → ℝ) (r : Fin N) : ℝ :=
  L.I.h ^ 2 * (sl r + ∑ l ∈ S₀.erase r, L.I.Bker F.E back r₀ (Z r) (Z l) * (sl r + sl l))

/-! ## The sums on one array -/

variable (y : Fin N → Fin N → ℝ → Pos) (κ Λ Λ₁ c : ℝ) (S₀ S : Finset (Fin N))

/-- The total cost allowed: `N^{-c} p h`. -/
noncomputable def tiny : ℝ := (N : ℝ) ^ (-c) * (likelihoodScale N * L.I.h)

/-- **Visits** (L6550-6655, 6862-6915, 7540-7550). -/
structure Visits : Prop where
  speed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2
  degree : ∀ i ∈ S, (((S.erase i).filter fun k => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ 20 * scRf N).card : ℝ) ≤ Λ₁
  sum : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L back Z i j) ≤ Λ₁ * (N * scTau N * z)
  square : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, (Uw F L back Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L back Z i j)) ^ 2 ≤ Λ₁ * scTau N
  /-- participants of visits to `κ z` in balls of radius `L³ h`: at most `Λ F_z`, `F_z = 1 + N h³ f_z`, `f_z = N τ z²` -/
  ball : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ x : Pos, ((S.filter fun i => ‖(Z i).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧ ∃ j ∈ S, Fine F L back Z y κ z (Icc L.I.b L.T') i j).card : ℝ) ≤
    Λ₁ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2))

/-- **Tubes around arbitrary Vlasov paths** (`new:arbitrary`, `new:arbitraryW`, L7442-7480), and the capped rows and columns. -/
structure Tubes : Prop where
  coarse : ∀ (w : Phase) (y₁ u t₁ t₂ : ℝ), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N → scRf N ≤ y₁ → y₁ ≤ scTau N → y₁ / scTau N ≤ u →
    ((S.filter fun i => Hits F L back Z w y₁ u t₁ t₂ i ∧ ∃ j ∈ S, j ≠ i ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i j t).1‖ ≤ 20 * scRf N).card : ℝ) ≤ Λ₁ * (1 + N * scTau N * y₁ ^ 2 * ff N * min 1 (u ^ 4))
  weighted : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (w : Phase) (y₁ u t₁ t₂ : ℝ), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N → scRf N ≤ y₁ → y₁ / scTau N ≤ u →
    ∑ i ∈ S.filter (Hits F L back Z w y₁ u t₁ t₂), ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j ≤
      Λ₁ * (charge N / z ^ 2 + if y₁ ≤ scTau N then N * scTau N ^ 2 * y₁ ^ 2 * min 1 (u ^ 4) else N * scTau N * y₁ ^ 3)
  row : ∀ i ∈ S, ∑ k ∈ Finset.univ.erase i, Tw F L back Z (Icc F.α F.θ) i k ≤ Λ₁
  col : ∀ k, ∑ i ∈ S.erase k, Tw F L back Z (Icc F.α F.θ) i k ≤ Λ₁
  /-- Fine pairs `i j` with a third label `k` in a prescribed ball of radius `L³ h`, met by `i` on a sparse shell `Λ_y = N τ y² min(1, u⁴) ≤ N^{0.02}` (L7970-7992): at most `Λ₁ F_z'`, `F_z' = 1 + N h³ f_z Λ_y`. -/
  sparse : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (x : Pos) (y₁ u : ℝ), scRf N ≤ y₁ → y₁ ≤ scTau N → y₁ / scTau N ≤ u → N * scTau N * y₁ ^ 2 * min 1 (u ^ 4) ≤ powScale 20000 N →
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧ Fine F L back Z y κ z (Icc L.I.b L.T') e.1 e.2 ∧ ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧
      ‖(Z k).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z e.1 k t).1‖ ≤ y₁ ∧ ‖(F.rel (L.I.from' back) Z e.1 k t).2‖ ≤ u).card : ℝ) ≤
        Λ₁ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * (N * scTau N * y₁ ^ 2 * min 1 (u ^ 4)))

/-- **The propagation sums** (L6657-6860, 7600-7955): `∑ W_{ij} ∑_k T_{ik} (…)` for the exterior impulses, the near edges and the matrix terms.  `Jt` is the interval of the kernel `T`. -/
structure PropSums (Jt : Set ℝ) : Prop where
  ext : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z Jt i k * (extA F L χ back Z i + extA F L χ back Z k) ≤
    Λ₁ * (N * scTau N ^ 3 * L.sq)
  near : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z Jt i k *
    ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L back Z S₀ i l + bn F L back Z S₀ k l) ≤ Λ₁ * (N * scTau N ^ 3 * L.sq)
  partner : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)), Ww F L back Z y κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j *
    ∑ k ∈ (S.erase i).erase j, Tw F L back Z Jt i k ≤ Λ₁ * scTau N ^ 2
  repeated : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z Jt i k * (bn F L back Z S₀ i k + bn F L back Z S₀ j k) ≤
    Λ₁ * (N * scTau N * (charge N * scTau N + charge N * scTau N * L.I.h / scRf N))
  mat : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ sl : Fin N → ℝ, DevBound F L back Z Λ S₀ sl →
    ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z Jt i k * (matT F L back Z L.I.d S₀ sl i + matT F L back Z L.I.d S₀ sl k) ≤
      Λ₁ * (N * scTau N ^ 3 * (L.I.h ^ 3 * (charge N / L.I.d ^ 3) * (L.I.h + a0 L.I.d N))) + tiny L c / scTau N

/-- **Strong edges and direct visits** (L7225-7300, 7342-7440, 8330-8352): the pairs with a large displacement, or with a source of large displacement, and the direct force of the partner. -/
structure StrongEdges : Prop where
  third : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ∃ l, l ≠ j ∧ Ne F L back Z S₀ i l ∧ scRf N ≤ L.I.pr F.E back (Z i) (Z l) ∧
    L.I.pr F.E back (Z i) (Z l) * L.I.pu F.E back (Z i) (Z l) ≤ Λ * (charge N * scTau N / scRf N)), Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c
  partner : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => L.I.pr F.E back (Z i) (Z j) ≤ Λ * scRdir N ∨
    L.I.pr F.E back (Z i) (Z j) * L.I.pu F.E back (Z i) (Z j) ≤ Λ * (charge N * scTau N / scRf N)), Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c
  source : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ ∃ l, l ≠ i ∧ l ≠ j ∧ Ne F L back Z S₀ k l ∧
    let y₁ := Λ * scTau N * L.I.pb F.E back (Z k) (Z l)
    scRf N ≤ y₁ ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ y₁), Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c
  direct : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)), Ww F L back Z y κ z (Icc L.I.b L.T') i j *
    (let r := L.I.pr F.E back (Z i) (Z j); let u := spd F L back Z i j; charge N / r ^ 2 * min L.I.h (r / u) * (L.I.h + min (scTau N) (r / u))) ≤ Λ₁ * L.I.h

/-- **The sums for the change of the marker** (L8060-8260).  Everywhere `k` is the third label of the changing factor, attached to `i`. -/
structure MarkSums : Prop where
  count : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j * (((S.erase i).erase j).filter (Marked' F L back Z i)).card ≤ Λ₁ * (N * scTau N * scRho N * L.f')
  slow : L.Outer → ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
    (((S.erase i).erase j).filter fun k => Marked' F L back Z i k ∧ (SlowAt F L back Z S₀ i ∨ SlowAt F L back Z S₀ k)).card ≤ Λ₁ * (N * scTau N * scRho N * L.f' * (scum N ^ 3 + N * L.I.h * L.I.d ^ 2 * scum N ^ 4))
  edge : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L back Z i),
    charge N / (scRf N * max (scRf N / L.h') ‖(Z i).2 - (Z k).2‖ ^ 2) ≤ Λ₁ * (N * scTau N * scRho N * L.f' * (charge N / scRf N))
  fourth : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ ((S.erase i).erase j).filter (Marked' F L back Z i),
    ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L back Z S₀ i l + bn F L back Z S₀ k l) ≤ Λ₁ * (N * scTau N * scRho N * L.f' * L.sq)
  third : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L back Z i k ∧ scRf N ≤ L.I.pr F.E back (Z j) (Z k)),
    bn F L back Z S₀ j k ≤ Λ₁ * (N * scTau N * scRho N * L.f' * (charge N / scRf N * (L.h' / scTau N)))
  partner : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)), Uw F L back Z y κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j ≤
    Λ₁ * (N * scRho N * charge N)

/-- **The sums for the excess of the multiplier** (L8353-8412), with `D_ℓ = N^{60 η}`: a changing factor, and a changing factor together with a strong edge at one of its labels. -/
structure MultSums : Prop where
  count : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j * (((S.erase i).erase j).filter (Chg F L back Z Λ i)).card ≤ Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4))
  strong : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ Chg F L back Z Λ i k ∧ ∃ r l, (r = i ∨ r = k) ∧ Ne F L back Z S₀ r l ∧
      L.I.pr F.E back (Z r) (Z l) * L.I.pu F.E back (Z r) (Z l) ≤ Λ * (scDl N * scRf N * gg N) ∧
      (r = i → l = j → scRdir N ≤ L.I.pr F.E back (Z i) (Z j)) ∧ (r = i → l ≠ j → scRf N ≤ L.I.pr F.E back (Z i) (Z l)) ∧ (r = k → l = j → scRf N ≤ L.I.pr F.E back (Z k) (Z j))),
    Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c

/-- All tests on one array for the visits of `y`. -/
structure ArrTests : Prop where
  sub : S ⊆ S₀
  visits : Visits F L back Z y κ Λ₁ S
  tubes : Tubes F L back Z y κ Λ₁ S
  prop : PropSums F L χ back Z y κ Λ Λ₁ c S₀ S (Icc F.α F.θ)
  strong : StrongEdges F L back Z y κ Λ Λ₁ c S₀ S
  mark : MarkSums F L back Z y κ Λ₁ S₀ S
  mult : MultSums F L back Z y κ Λ Λ₁ c S₀ S
  coarse : ∃ S' : Finset (Fin N), S ⊆ S' ∧ F.Coarse (L.I.from' back) Z 20 Λ₁ S'

end Array

/-! ## The impulses at the radius `r = d_+/λ` (outer steps, L8414-8640) -/

section Impulse
variable (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)

/-- `A₀ = √(q h)` is `L.sq`; `T₀ = Γ A₀`. -/
noncomputable def T0 : ℝ := scGam N * L.sq
/-- `r = d_+(h)/λ`. -/
noncomputable def rr : ℝ := dPlus L.I.h N / scLam N

/-- `J_i^s` from the array `Zs` at `s`. -/
noncomputable def jimp (s : ℝ) (Zs : Config N) (i : Fin N) : Phase :=
  let D := fun u => charge N • ∑ l ∈ Finset.univ.erase i, outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel s Zs i l u).1 - ChaosF.E F.E.f u (F.path s Zs i u).1
  (∫ u in L.I.a..L.I.b, ((L.I.b - u) / L.I.h) • D u, ∫ u in L.I.a..L.I.b, D u)

/-- The radial projection to the ball of radius `t`. -/
noncomputable def rproj (t : ℝ) (w : Phase) : Phase := min 1 (t / ‖w‖) • w

/-- `\hat J_i`, from the coarse marks `Zh` at `a`. -/
noncomputable def Jhat (Zh : Config N) (i : Fin N) : Phase := rproj (T0 L) (jimp F L χ L.I.a Zh i)

/-- `𝒫_i(u)(w)`: the change of the position at `u` when the mark at `b₁` of the path issued from `z` at `a` is changed by `(h w_x, w_v)`. -/
noncomputable def pinc (z : Phase) (u : ℝ) (w : Phase) : Pos :=
  let zb := F.E.φ L.I.b L.I.a z
  (F.E.φ u L.I.b (zb + (L.I.h • w.1, w.2))).1 - (F.E.φ u L.I.b zb).1

/-- `U_i(u)`, for the array `Za` at `a` with the coarse marks `Zh`. -/
noncomputable def Uhat (Zh Za : Config N) (i : Fin N) (u : ℝ) : Pos := pinc F L (Za i) u (Jhat F L χ Zh i)

/-- `𝒟_i^s = R q ∑_l ∫_I (r + |x_{il}|)^{-3}`. -/
noncomputable def Drow (back : Bool) (Z : Config N) (i : Fin N) : ℝ :=
  scRf N * charge N * ∑ l ∈ Finset.univ.erase i, ∫ u in L.I.a..L.I.b, ((rr L + ‖(F.rel (L.I.from' back) Z i l u).1‖) ^ 3)⁻¹

/-- The frozen list has no weak visit above `r`, and capped rows at `r` (`LongLists.gap`, `capped_r`). -/
structure RList (back : Bool) (Z : Config N) (Λ : ℝ) (S₀ : Finset (Fin N)) : Prop where
  gap : ∀ i ∈ S₀, ∀ l ∈ S₀, i ≠ l → ∀ y, rr L ≤ y → L.I.pr F.E back (Z i) (Z l) ≤ y → scZ0 N ≤ y * max (y / L.I.h) ‖(Z i).2 - (Z l).2‖
  capped : ∀ i ∈ S₀, ∑ l ∈ S₀.erase i, (min 1 (L.I.Bker F.E back (rr L) (Z i) (Z l)) + min 1 (L.I.Bker F.E back (rr L) (Z l) (Z i))) ≤ Λ

/-- The weighted sums over the suffix with the outside factor `τ` (L8480-8640, 8700-8890): the tail of the impulse, the positive row, the near edges below `Λ r`, the step matrix cut at `r`, and `h² δ`.  All are `≪ p h`. -/
structure OutTests (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ Λ c : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  tail : ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N * ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc L.I.b L.T') i k *
    (max 0 (‖jimp F L χ (L.I.from' back) Z i‖ - T0 L) + max 0 (‖jimp F L χ (L.I.from' back) Z k‖ - T0 L) + Drow F L back Z i + Drow F L back Z k) ≤ tiny L c
  /-- the constant error `h R`: `N τ⁴ h R ≪ p h` -/
  const : ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N * ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc L.I.b L.T') i k * (L.I.h * scRf N) ≤ tiny L c
  near : ∀ z ∈ Icc (F.E.ε N) (scRho N), scTau N * ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)), Ww F L back Z y κ z (Icc L.I.b L.T') i j *
    ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc L.I.b L.T') i k *
      (∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E back (Z i) (Z l) ≤ Λ * rr L), bn F L back Z S₀ i l + ∑ l ∈ (S₀.erase k).filter (fun l => L.I.pr F.E back (Z k) (Z l) ≤ Λ * rr L), bn F L back Z S₀ k l) ≤ tiny L c
  mat : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ sl : Fin N → ℝ, DevBound F L back Z Λ S₀ sl → scTau N * ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)),
    Ww F L back Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc L.I.b L.T') i k * (matT F L back Z (rr L) S₀ sl i + matT F L back Z (rr L) S₀ sl k) ≤ tiny L c

end Impulse

/-! ## Along a physical path -/

section Path
variable (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)

/-- `Q_i(t)` (L8903-8912), for position variations `U_i(u)` of the Vlasov paths from `a`: the change of the predictor of `i` (partner `j`) on the suffix when its force is computed along the varied paths. -/
noncomputable def shiftQ (Za : Config N) (i j : Fin N) (t : ℝ) : Pos :=
  charge N • ∑ k ∈ (Finset.univ.erase i).erase j, ∫ u in L.I.b..t, (t - u) • (F.KR ((F.rel L.I.a Za i k u).1 + U i u - U k u) - F.KR (F.rel L.I.a Za i k u).1)
/-- `Q = Q_i - Q_j`. -/
noncomputable def dzQ (Za : Config N) (i j : Fin N) (t : ℝ) : Pos := shiftQ F L U Za i j t - shiftQ F L U Za j i t

/-- The visits which are tested: those of the predictor differences from `b₁`, and those of the translated predictor differences `z^a + Q` from `a`, the latter only for pairs with a positive
multiplier (L9561); for the other pairs the untranslated differences are used.  On the inner level `U = 0` and `Q = 0`. -/
noncomputable def yv (back : Bool) (i j : Fin N) (t : ℝ) : Pos :=
  ypos F L back (Z (L.I.from' back)) i j t + if back = true ∨ F.mult L.I.a (Z L.I.a) i j = 0 then 0 else dzQ F L U (Z L.I.a) i j t

/-- The integral over the suffix of the fine force along `yv`, against the coefficient of the same array. -/
noncomputable def pairWork (back : Bool) (i j : Fin N) : ℝ := F.workAt (L.I.from' back) (Z (L.I.from' back)) (yv F L Z U back i j) (Icc L.I.b L.T') i j
noncomputable def mu (back : Bool) (i j : Fin N) : ℝ := F.mult (L.I.from' back) (Z (L.I.from' back)) i j
noncomputable def mk (back : Bool) (i j : Fin N) : ℝ := F.mark (L.I.from' back) (Z (L.I.from' back)) L.Em i j

/-- The pairs with the property `Q` can be left out, on either array: they cost `≤ Λ P_I s_*² + N^{-c} p h`. -/
def Cheap (Λ c : ℝ) (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop) : Prop :=
  ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Q i), mu F L Z back i j * mk F L Z back i j * |pairWork F L Z U back i j| ≤ Λ * (L.I.P * sStar2 F.E N) + tiny L c

/-- Multipliers and markers of the pair are positive on both arrays. -/
def Active (i j : Fin N) : Prop := ∀ back, 0 < mu F L Z back i j ∧ 0 < mk F L Z back i j

/-- `δ_r`: the largest scaled deviation of the label on the step, for both references. -/
noncomputable def dvv (r : Fin N) : ℝ := sSup ((fun p : Bool × ℝ => ‖L.I.dev F.E Z p.1 p.2 r‖) '' {p | p.2 ∈ Icc L.I.a L.I.b})
/-- The error of the positions on the suffix after the variation `U`, in units of `ℓ`. -/
noncomputable def err (r : Fin N) : ℝ := L.ℓ⁻¹ * sSup ((fun u => ‖(F.path L.I.b (Z L.I.b) r u).1 - ((F.path L.I.a (Z L.I.a) r u).1 + U r u)‖) '' Icc L.I.b L.T')

/-- A regular pair (L7207-7300, 7342-7440): small displacements, no direct visit to `K R_∂`, and all regular sources have displacements small compared to `R` plus their distance. -/
structure RegPair (K c₀ : ℝ) (S : Finset (Fin N)) (i j : Fin N) : Prop where
  small : scTau N * dvv F L Z i ≤ c₀ * scRf N ∧ scTau N * dvv F L Z j ≤ c₀ * scRf N
  direct : ∀ back, K * scRdir N ≤ L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) j)
  third : ∀ r ∈ ({i, j} : Finset (Fin N)), ∀ k ∈ S, k ≠ i → k ≠ j → ∀ back, ∀ t ∈ Icc F.α F.θ,
    scTau N * dvv F L Z k ≤ c₀ * (scRf N + ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) r k t).1‖)

/-! The four parts of the difference of two predictors, from the sources in `S'` (L8263-8300). -/

/-- `R_{i|j}^{s,step}`: on the step, the physical force against the truncated force along the reference from `s`. -/
noncomputable def stepRem (back : Bool) (S' : Finset (Fin N)) (i j : Fin N) : ℝ :=
  charge N * ∑ k ∈ (S'.erase i).erase j, ∫ u in L.I.a..L.I.b, ‖F.E.K N ((Z u i).1 - (Z u k).1) - F.KR (F.rel (L.I.from' back) (Z (L.I.from' back)) i k u).1‖
/-- On the step, the truncated forces along the two references. -/
noncomputable def pastDiff (S' : Finset (Fin N)) (i j : Fin N) : ℝ :=
  charge N * ∑ k ∈ (S'.erase i).erase j, ∫ u in L.I.a..L.I.b, ‖F.KR (F.rel L.I.a (Z L.I.a) i k u).1 - F.KR (F.rel L.I.b (Z L.I.b) i k u).1‖
/-- On the suffix, the truncated forces along the varied paths from `a` and along the paths from `b₁`. -/
noncomputable def sufDiff (S' : Finset (Fin N)) (i j : Fin N) : ℝ :=
  charge N * ∑ k ∈ (S'.erase i).erase j, ∫ u in L.I.b..L.T', ‖F.KR ((F.rel L.I.a (Z L.I.a) i k u).1 + U i u - U k u) - F.KR (F.rel L.I.b (Z L.I.b) i k u).1‖
/-- The physical force of the partner during the step, with the time weight at `t`. -/
noncomputable def dirImp (i j : Fin N) (t : ℝ) : ℝ := charge N * ∫ u in L.I.a..L.I.b, (t - u) * ‖F.E.K N ((Z u i).1 - (Z u j).1)‖

/-- All data for the comparison along the path `Z`: the step list (constants `Λ₀`), the thresholds `Λ` and the results `Λ₁` of the tests on both arrays on one list `S`, missing `≤ Λ₁ P_I` labels, no reference visit of a target to a label
outside `S₀` within `d_+`, and small position variations `U`. -/
structure PathData (χ : ℝ → ℝ) (κ c₀ c Λ₀ Λ Λ₁ : ℝ) (m₁ : ℕ) (S₀ S : Finset (Fin N)) : Prop where
  sol : F.E.Solution Z
  ok : L.Ok F Λ₀
  list : StepList L.I F.E χ Z c₀ Λ₀ m₁ S₀
  tests : ∀ back, ArrTests F L χ back (Z (L.I.from' back)) (yv F L Z U back) κ Λ Λ₁ c S₀ S
  missing : (Sᶜ.card : ℝ) ≤ Λ₁ * L.I.P
  annulus : ∀ back, ∀ i ∈ S, ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b, dPlus L.I.h N ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u k).1‖
  /-- the speeds of the omitted sources (tail tests) -/
  omitted : ∀ back, ∑ k ∈ Sᶜ, (1 + ‖(Z (L.I.from' back) k).2‖ + L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖) ≤ Λ₁ * L.I.P
  /-- on outer steps: the far force above `D` for isolated targets, and the tests at the radius `r` -/
  far : L.Outer → ∀ back, ∀ i ∈ S₀, ∀ t ∈ Icc L.I.a L.I.b, (∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b, L.I.h ≤ ‖(Z u i).1 - (Z u k).1‖ ∧ ∀ back, L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u k).1‖) →
    ‖farImp F.E L.I χ (scD N) back (Z (L.I.from' back)) t i‖ ≤ Λ₀ * (L.I.h * scD N)
  rlist : L.Outer → ∀ back, RList F L back (Z (L.I.from' back)) Λ₀ S₀
  out : L.Outer → ∀ back, OutTests F L χ back (Z (L.I.from' back)) (yv F L Z U back) κ Λ c S₀ S
  vary_cont : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T')
  vary : ∀ i, ∀ u ∈ Icc L.I.b L.T', ‖U i u‖ ≤ (N : ℝ) ^ (-c) * scRho N

end Path

/-! ## Forms of the statements -/

/-- A test on one array: for the product law at the end `back` of the step, off a small probability, for every frozen list `S₀` with the prices, `Q` holds on all `S ⊆ S₀ ∖ O` for some `O` with `≤ Λ₁ p` labels.
Constants: `Λ₀ = Cl L^ml` for the prices, thresholds `Λ = Ct L^mt` in `Q`, results `Λ₁ = C L^m`.  (`L.I.J` and `L.I.P` do not occur in the conclusions: the good set can be taken for `J = ∅`, `P = p`.) -/
def OnArray (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (Q : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop) : Prop :=
  ∀ (Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ), ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) →
    ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧ ∀ Z ∈ G, ∀ S₀ : Finset (Fin N), L.I.Prices F.E back (Cl * logScale N ^ ml) S₀ Z →
      (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E back L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O, Q F L back Z (Ct * logScale N ^ mt) (C * logScale N ^ m) c S₀ S

/-- A deterministic statement along a path with `PathData`.  Order of the constants: the list, the constants `K, c'` of `RegPair`, then the radius `κ` and the thresholds of the tests, then the results of the tests. -/
def AlongPath (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (Q : ∀ {N : ℕ}, Pred → Restart N → (ℝ → Config N) → (Fin N → ℝ → Pos) → (κ K c' Λ₂ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop) : Prop :=
  ∀ (c₀ Cl : ℝ) (ml m₁ : ℕ), 0 < c₀ → ∃ K₀ c₂ : ℝ, 0 < c₂ ∧ ∀ K ≥ K₀, ∀ c' ∈ Ioc 0 c₂, ∃ κ₀ Ct₀ : ℝ, ∃ mt₀ : ℕ, ∀ κ ≥ κ₀, ∀ Ct ≥ Ct₀, ∀ mt ≥ mt₀, ∀ (c₁ C₁ : ℝ) (m₂ : ℕ), 0 < c₁ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)), N₀ ≤ N → (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) →
      PathData F L Z U χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S → Q F L Z U κ K c' (C * logScale N ^ m) c S₀ S

/-- The same with constants which depend on the step list only, not on the tests: these constants are used as thresholds in the tests. -/
def AlongList (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (Q : ∀ {N : ℕ}, Pred → Restart N → (ℝ → Config N) → (Fin N → ℝ → Pos) → (Λ₂ : ℝ) → (S₀ S : Finset (Fin N)) → Prop) : Prop :=
  ∀ (c₀ Cl : ℝ) (ml m₁ : ℕ), 0 < c₀ → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ c Λ Λ₁ : ℝ), 0 < c → N₀ ≤ N →
    (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) → PathData F L Z U χ κ c₀ c (Cl * logScale N ^ ml) Λ Λ₁ m₁ S₀ S → Q F L Z U (C * logScale N ^ m) S₀ S

/-- The pairs which are compared: not in `Q`, with positive weights, regular. -/
def Kept (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (K c' : ℝ) (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop) (i j : Fin N) : Prop := ¬ Q i j ∧ Active F L Z i j ∧ RegPair F L Z K c' S i j

/-- `∑ W_{ij}^z X_{ij} ≤ N^{-c} p h` over the kept pairs, for the weights of either array and all `z`. -/
def SmallSum (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (κ c : ℝ) (S : Finset (Fin N)) (Kp : Fin N → Fin N → Prop) (X : Bool → ℝ → Fin N → Fin N → ℝ) : Prop :=
  ∀ back, ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Kp i), Ww F L back (Z (L.I.from' back)) (yv F L Z U back) κ z (Icc L.I.b L.T') i j * X back z i j ≤ tiny L c

/-- Up to a symmetric family of pairs with the allowed absolute cost, `X` has a small sum. -/
def SmallUpTo (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (κ K c' Λ₂ c : ℝ) (S : Finset (Fin N)) (X : Bool → ℝ → Fin N → Fin N → ℝ) : Prop :=
  ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ SmallSum F L Z U κ c S (Kept F L Z K c' S Q) X

end S7

end ChaosF
