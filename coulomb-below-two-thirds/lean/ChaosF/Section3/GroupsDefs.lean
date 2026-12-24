module

public import ChaosF.Section2.LikelihoodDefs
public import ChaosF.Section3.Scales
public import ChaosF.Section3.SparseDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Part F, Section 3: groups, their three classes, and the reference tests (L1218-1492; nodes F-G6 to F-G9)

A block starts at the time `t₀`; `Z` is the configuration of the marks at `t₀`, `ref φ t₀ u z` the Vlasov characteristic from `z`, continued to `u ∈ [0,3H]`.
The class of a label depends on the set `O` of omitted labels, through the additional medium criterion only.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

/-- `N^e`. -/
noncomputable def sc (e : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ e

/-- The prescribed levels in `[0, E_*]`: the five special ones and all `g` with `P^g` dyadic. -/
def IsLevel (N : ℕ) (g : ℝ) : Prop :=
  g ∈ Icc 0 EStar ∧ (g ∈ ({0, cStar, lStar, aStar, EStar} : Set ℝ) ∨ ∃ l : ℕ, sc (g * eP) N = 2 ^ l)

/-- The reference path `(X̄(u), V̄(u))` of the mark `z`. -/
def ref (φ : ℝ → ℝ → Phase → Phase) (t₀ u : ℝ) (z : Phase) : Phase := φ (t₀ + u) t₀ z

/-- The two reference paths meet within `10 r` at relative speed at most `20 V`, at some time of `[0,2H]`. -/
def Meet (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ r V : ℝ) (z z' : Phase) : Prop :=
  ∃ u ∈ Icc 0 (2 * sc eH N), ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ 10 * r ∧ ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ 20 * V

/-- The two criteria which join two marks. -/
def Linked (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) (z z' : Phase) : Prop :=
  (‖z.1 - z'.1‖ ≤ 200 * sc (eH + eWr) N ∧ ‖z.2 - z'.2‖ ≤ 100 * sc eWr N) ∨
    Meet φ N t₀ (sc ebs N) (sc eUm N) z z' ∨ Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z'

/-- The graph on the labels, and the group (connected component) of a label. -/
def linkGraph {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j => Linked φ N t₀ (Z i) (Z j)

noncomputable def group {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => (linkGraph φ t₀ Z).Reachable i j

/-- Some pair in the group of `i` meets within `10 B_g` at relative speed at most `20 U_* P^{-g}`. -/
def LevelMeet {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) (g : ℝ) : Prop :=
  ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ Meet φ N t₀ (sc (eB g) N) (sc (eU - g * eP) N) (Z j) (Z k)

def Secondary {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) : Prop :=
  ∃ g, IsLevel N g ∧ lStar ≤ g ∧ g ≤ aStar ∧ LevelMeet φ t₀ Z i g

/-- The direct medium criterion. -/
def DirectMedium {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) : Prop :=
  ¬ Secondary φ t₀ Z i ∧ ∃ g, IsLevel N g ∧ LevelMeet φ t₀ Z i g

/-- The additional medium criterion, applied after the omission of the labels `O`: contact with a surviving secondary group of size at most `m₀`. -/
def AddMedium {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (O : Finset (Fin N)) (i : Fin N) : Prop :=
  ¬ Secondary φ t₀ Z i ∧ ¬ DirectMedium φ t₀ Z i ∧
    ∃ j ∈ group φ t₀ Z i, ∃ k, k ∉ O ∧ Secondary φ t₀ Z k ∧ (group φ t₀ Z k).card ≤ m₀ ∧ Meet φ N t₀ (sc ebs N) (sc eU N) (Z j) (Z k)

/-- The three classes. -/
inductive Cls
  | primary | medium | secondary
  deriving DecidableEq

noncomputable def cls {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (O : Finset (Fin N)) (i : Fin N) : Cls :=
  if Secondary φ t₀ Z i then .secondary else if DirectMedium φ t₀ Z i ∨ AddMedium φ t₀ Z m₀ O i then .medium else .primary

/-- Exponents of `b_j`, and of `\hat b_j` (`b_m` on medium groups). -/
noncomputable def ebCls : Cls → ℝ
  | .primary => eb
  | .medium => eB aStar
  | .secondary => ebs
noncomputable def ebHat : Cls → ℝ
  | .primary => eb
  | .medium => eB lStar
  | .secondary => ebs

/-- The velocity guards `e_j`: `4 D_{E_*}`, `4 D_{a_*}`, `d_s`. -/
noncomputable def guard (N : ℕ) : Cls → ℝ
  | .primary => 4 * sc (eD EStar) N
  | .medium => 4 * sc (eD aStar) N
  | .secondary => sc eds N

/-- `min(h₀, b'/min(U^{3/2},1))`. -/
noncomputable def tubeWidth (N : ℕ) (b' U : ℝ) : ℝ := min (sc eh0 N) (b' / min (U ^ (3 / 2 : ℝ)) 1)

/-- `B^mid_{j,U}`. -/
noncomputable def midWidth (N : ℕ) (U : ℝ) : ℝ := min (sc ehe N) (sc (eB aStar) N + sc (eb + aStar / 2 * eP) N / min 1 (U ^ (3 / 2 : ℝ)))

/-- The labels of `J` whose reference path is within `w` of the reference path of `z`, at relative speed at most `16 U`, at some time of `I`. -/
noncomputable def tubeCount {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (J : Finset (Fin N)) (I : Set ℝ) (w U : ℝ) (z : Phase) :
    Finset (Fin N) :=
  J.filter fun j => ∃ u ∈ I, ‖(ref φ t₀ u z).1 - (ref φ t₀ u (Z j)).1‖ ≤ w ∧ ‖(ref φ t₀ u z).2 - (ref φ t₀ u (Z j)).2‖ ≤ 16 * U

/-- The labels of `J` with reference position in the ball of radius `r` about `x` at the time `u`. -/
noncomputable def ballCount {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (J : Finset (Fin N)) (u r : ℝ) (x : Pos) : Finset (Fin N) :=
  J.filter fun j => ‖(ref φ t₀ u (Z j)).1 - x‖ ≤ r

/-- The surviving labels satisfying `Q`. -/
noncomputable def live {N : ℕ} (O : Finset (Fin N)) (Q : Fin N → Prop) : Finset (Fin N) := Finset.univ.filter fun j => j ∉ O ∧ Q j

/-- `O` is a union of groups. -/
def GroupClosed {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O : Finset (Fin N)) : Prop :=
  ∀ i ∈ O, group φ t₀ Z i ⊆ O

/-- The parameters of Lemma `ad:lemma` in the application: `ν = 6η`, `k`, and the scales of the table. -/
noncomputable def params (β : ℝ) (N : ℕ) (k : ℝ) : Sparse.Params :=
  ⟨6 * eta, likelihoodScale N, k, coreRadius β N, sc eH N, sc eWr N, sc eW N⟩

/-- `M(V) = 1 + N H_V³ V⁶`. -/
noncomputable def markMean (P : Sparse.Params) (N : ℕ) (V : ℝ) : ℝ := 1 + N * P.HV N V ^ 3 * V ^ 6

/-- **The reference tests** on the labels outside `O` (L1258-1290, L1364-1492), with constant `C`; `K` is the constant of the widths of the additional medium class. -/
structure RefTests {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ β k : ℝ) (Z : Config N) (m₀ : ℕ) (K C : ℝ) (O : Finset (Fin N)) : Prop where
  size : ∀ i, i ∉ O → (group φ t₀ Z i).card ≤ m₀
  speed : ∀ i, i ∉ O → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N
  ball : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x, ((ballCount φ t₀ Z (live O fun _ => True) u (10 * logScale N * scD N) x).card : ℝ) ≤ C * logScale N ^ 3
  ball_medium : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x,
    ((ballCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .medium) u (20 * sc (eB aStar) N) x).card : ℝ) ≤ C
  ball_secondary : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x,
    ((ballCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .secondary) u (20 * sc ebs N) x).card : ℝ) ≤ C
  /-- `groups:tracks`; the additional medium labels are left out. -/
  tracks : ∀ κ : Cls, ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc eh0 N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = κ ∧ ¬ AddMedium φ t₀ Z m₀ O j) (Icc u₁ u₂)
        (10000 * tubeWidth N (sc (ebHat κ) N) U) U z).card : ℝ) ≤ C * logScale N
  /-- The same test for the primary labels with `(h₀,b)` replaced by `(h₀ P^{-α}, b P^{α/2})` (L1494-1501), for the levels `α` and `α = 2 c_*`. -/
  tracks_alpha : ∀ α : ℝ, (IsLevel N α ∨ α = 2 * cStar) → ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc (eh0 - α * eP) N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .primary) (Icc u₁ u₂)
        (10000 * min (sc (eh0 - α * eP) N) (sc (eb + α / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1)) U z).card : ℝ) ≤ C * logScale N
  /-- The shorter test of duration `h_s/U`, all classes. -/
  tracks_short : ∀ l : ℕ, let U := 2 ^ l * sc eUm N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc ehs N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun _ => True) (Icc u₁ u₂) (10000 * (sc (ehs + eds) N / min 1 U)) U z).card : ℝ) ≤ C * logScale N
  /-- The mixed test for all medium labels, of duration `h_e/U`. -/
  tracks_mid : ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc ehe N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .medium) (Icc u₁ u₂) (10000 * midWidth N U) U z).card : ℝ) ≤ C * logScale N
  /-- The regular crossing test for the additional medium labels, at width `K max(b_m, b/U)`. -/
  tracks_add : ∀ e ∈ ({eUm, eU, eW} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    sc eUm N ≤ U → U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc eh0 N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => AddMedium φ t₀ Z m₀ O j) (Icc u₁ u₂) (K * max (sc (eB lStar) N) (sc eb N / U)) U z).card : ℝ) ≤ C * logScale N
  /-- `ad:count`: the launch marks in the coordinates of the two families of `ad:lemma`. -/
  marks : ∀ V, (params β N k).IsSize N V → ∀ n : ℕ, n * (params β N k).HV N V ≤ 3 * sc eH N → ∀ c : Phase,
    ((Sparse.near (live O fun _ => True) ((params β N k).HV N V) (n * (params β N k).HV N V) 0 (20000 * logScale N ^ 2 * V) c Z).card : ℝ) ≤
      C * logScale N ^ 40 * markMean (params β N k) N V

end S3

end ChaosF
