module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section3.WorkDefs
public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 9.1: the signed work on several consecutive blocks (L9912-11178), definitions

The long interval joins `longN` blocks; its nominal length is `T' = N^{-0.160558}` (the paper's local `T`), its true length at most `2T'`.  The exponents below are those of the table L9958-9966, with their sign:
the scale is `sc x N = N^x`.  A long interval is a `S3.Block` (reference flow, start, `β`, `k`, `ζ`, omitted set, physical path, final time); the field `m₀` is not used, and groups, classes, entries and tests are
defined here with the longer scales.  `H` is the block length `sc eH N`, `b = sc xb N`.

Convention for enlargements: every fixed or logarithmic enlargement of a test is `≤ Λv = N^{κ/20}`, and the counting bounds lose a factor `N^κ`, with `κ ≤ 10^{-5}` smaller than all strict margins.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S9

open S3 (sc eH eW Block Entries VisitTest ref tubeCount ballCount live)

/-! ## Exponents -/

noncomputable def xT : ℝ := -160558 * eta
/-- `D`, the last level `D_J`, `D_s`, `W_r`, `U_s`, `b`, `V°`. -/
noncomputable def xD : ℝ := -163409 * eta
noncomputable def xe : ℝ := -210398 * eta
noncomputable def xf : ℝ := -128662 * eta
noncomputable def xr : ℝ := -86398 * eta
noncomputable def xs : ℝ := -91806 * eta
noncomputable def xb : ℝ := -394450 * eta
noncomputable def xo : ℝ := -20000 * eta
/-- `D_mid`, `U_mid`. -/
noncomputable def xDm : ℝ := (xD + xf) / 2
noncomputable def xUm : ℝ := xs + (xD - xf) / 2
/-- `ρ = n - 2d - 4v_s`, `n = 1 - 3t`. -/
noncomputable def xrho : ℝ := 1 + 3 * xT + 2 * xD + 4 * xs
/-- `D_†`, `V_†`. -/
noncomputable def xDd : ℝ := -183291 * eta
noncomputable def xVd : ℝ := -74185 * eta

/-- The levels `D_j = sc x N`: `x = xe` (the last one), `x = xD` (`D_0 = D`), and all `x` between with `D/D_j` a power of two. -/
def IsLvl (N : ℕ) (x : ℝ) : Prop := x ∈ Icc xe xD ∧ (x = xe ∨ x = xD ∨ ∃ l : ℕ, sc (xD - x) N = 2 ^ l)
/-- `x'` is the level preceding `x < xD`: the least one above it. -/
def IsPrev (N : ℕ) (x x' : ℝ) : Prop := IsLvl N x' ∧ x < x' ∧ ∀ y, IsLvl N y → x < y → x' ≤ y

/-- Affine interpolation in the level, with the value `y₀` at `D` and `y₁` at `D_J`. -/
noncomputable def lev (y₀ y₁ x : ℝ) : ℝ := y₀ + (xD - x) / (xD - xe) * (y₁ - y₀)
/-- `V_j^*`, `V'_j`. -/
noncomputable def xVs (x : ℝ) : ℝ := lev (-64764 * eta) (-33438 * eta) x
noncomputable def xVp (x : ℝ) : ℝ := lev (-72764 * eta) (-50502 * eta) x

/-! ## Groups -/

section Block
variable {N : ℕ} (D : Block N)

/-- Launch positions at distance `≤ 200 T' W_r` and velocities at distance `≤ 100 W_r`. -/
def linkG : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j => ‖(D.γ 0 i).1 - (D.γ 0 j).1‖ ≤ 200 * sc (xT + xr) N ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 100 * sc xr N
noncomputable def grp (i : Fin N) : Finset (Fin N) := Finset.univ.filter fun j => (linkG D).Reachable i j

/-- The references come within `r` at relative speed at most `V`. -/
def Meets (r V : ℝ) (i j : Fin N) : Prop := ∃ u ∈ Icc 0 (2 * sc xT N), ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ r ∧ ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ V

def Sec (i : Fin N) : Prop := ∃ j ∈ grp D i, ∃ j' ∈ grp D i, j ≠ j' ∧ Meets D (100 * sc (xT + xD) N) (10 * sc xs N) j j'
/-- Strong secondary groups. -/
def Strong (i : Fin N) : Prop := Sec D i ∧ ∃ j ∈ grp D i, ∃ j' ∈ grp D i, j ≠ j' ∧ Meets D (100 * sc (xT + xDm) N) (10 * sc xUm N) j j'

/-- The velocity guard of a regular label. -/
noncomputable def guard (i : Fin N) : ℝ := if Sec D i then sc xf N else 2 * sc xD N
def Closed (O : Finset (Fin N)) : Prop := ∀ i ∈ O, grp D i ⊆ O

noncomputable def par : Sparse.Params := ⟨6 * eta, likelihoodScale N, D.k, D.ε, sc xT N, sc xr N, sc eW N⟩

structure Physical (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  flow : ReferenceFlow T pad f D.φ
  start : D.t₀ ∈ Icc 0 T
  range : 0 ≤ D.tf ∧ D.tf ≤ 2 * sc xT N
  beta : BetaRange D.β
  cut : Cutoff D.ζ
  system : Sparse.IsSystem D.ζ D.ε Finset.univ 0 D.tf D.γ (fun _ _ => 0)
  omitted : Closed D D.O

/-! ## The history of entries -/

variable (H : Entries N)

noncomputable def before (n : ℕ) : Finset (Fin N) := D.O ∪ (Finset.range (min n H.len)).biUnion fun i => grp D (H.rep i)
noncomputable def cur (u : ℝ) : Finset (Fin N) := D.O ∪ ((Finset.range H.len).filter fun i => H.time i ≤ u).biUnion fun i => grp D (H.rep i)
noncomputable def entry (j : Fin N) : ℝ := if j ∈ D.O then 0 else sInf ({D.tf + 1} ∪ {t | ∃ i < H.len, j ∈ grp D (H.rep i) ∧ t = H.time i})
def Current (n : ℕ) (u : ℝ) : Prop := n ≤ H.len ∧ 0 ≤ u ∧ u ≤ D.tf ∧ (∀ i < n, H.time i ≤ u) ∧ (n < H.len → u ≤ H.time n)

/-- The left side of `macro:trigger`, stopped at the entry: the impulse within `b` from all labels outside the group. -/
noncomputable def imp (v : ℝ) (i : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..(min v (entry D H i)), ∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l
/-- The total impulse within `b`, internal partners included, stopped at the entry. -/
noncomputable def tot (v : ℝ) (i : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..(min v (entry D H i)), ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ D.r u i l ≤ sc xb N), D.F u i l
/-- The first time at which `tot` reaches `a` (`tf + 1` if it does not), and the same for `imp`. -/
noncomputable def att (a : ℝ) (i : Fin N) : ℝ := sInf ({D.tf + 1} ∪ {u | u ∈ Icc 0 D.tf ∧ a ≤ tot D H u i})
noncomputable def trg (a : ℝ) (i : Fin N) : ℝ := sInf ({D.tf + 1} ∪ {u | u ∈ Icc 0 D.tf ∧ a ≤ imp D H u i})

/-- Marking by crowding, as in Section 3 with the longer scales. -/
def Marked (n : ℕ) (u : ℝ) (j : Fin N) : Prop :=
  ∃ n' ≤ n, ∃ u' ≤ u, Current D H n' u' ∧ ∃ V c, (par D).IsSize N V ∧ Sparse.IsLattice V c ∧
    ((V ≤ (par D).R1 N ∧ (par D).crowd N V ≤ ((Sparse.near (before D H n') (par D).H 0 u' (10 * V) c (D.γ u')).card : ℝ) ∧
        ‖Sparse.mark (par D).H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V) ∨
      ((par D).R1 N / logScale N ^ 5 < V ∧ ∃ l : ℕ, let a := l * (par D).HV N V
        u' ∈ Icc a (a + (par D).HV N V) ∧
        (par D).crowd N V ≤ ((Sparse.near (before D H n') ((par D).HV N V) a u' (Sparse.bigRadius N V) c (D.γ u')).card : ℝ) ∧
        ‖Sparse.mark ((par D).HV N V) a 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V))
/-- The slow encounter rule and the rule `macro:trigger`. -/
def EncRule (B : Finset (Fin N)) (u : ℝ) (j : Fin N) : Prop := ∃ i ∈ B, D.r u i j ≤ sc (xT + xr) N ∧ D.w u i j ≤ sc xr N
def TrgRule (u : ℝ) (j : Fin N) : Prop := sc xD N ≤ imp D H u j

/-- A history of entries; the marked groups have priority. -/
structure IsHistory : Prop where
  mono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j
  range : ∀ i < H.len, H.time i ∈ Icc 0 D.tf
  new : ∀ i < H.len, H.rep i ∉ before D H i
  cause : ∀ n < H.len, (∃ j ∈ grp D (H.rep n), Marked D H n (H.time n) j) ∨
    ((∀ j, Marked D H n (H.time n) j → j ∈ before D H n) ∧ ∃ j ∈ grp D (H.rep n), EncRule D (before D H n) (H.time n) j ∨ TrgRule D H (H.time n) j)
  complete : ∀ u ∈ Icc 0 D.tf, ∀ j, j ∉ cur D H u → ¬ Marked D H H.len u j ∧ ¬ EncRule D (cur D H u) u j ∧ ¬ TrgRule D H u j

/-- Entry by a mark, by the impulse rule, by the encounter rule only. -/
def ByMark (i : ℕ) : Prop := ∃ j ∈ grp D (H.rep i), Marked D H i (H.time i) j
def ByTrigger (i : ℕ) : Prop := ¬ ByMark D H i ∧ ∃ j ∈ grp D (H.rep i), TrgRule D H (H.time i) j
def ByEncounter (i : ℕ) : Prop := ¬ ByMark D H i ∧ ¬ ByTrigger D H i
noncomputable def enteredBy (Q : ℕ → Prop) (n : ℕ) : Finset (Fin N) := ((Finset.range (min n H.len)).filter Q).biUnion fun i => grp D (H.rep i)

/-- `E_𝓑(t)`, `E_𝓤(t)`. -/
noncomputable def extB (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ∑ i ∈ cur D H u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ cur D H u), D.F u i j
noncomputable def extU (n : ℕ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ∑ i ∈ before D H n, ∑ j ∈ Finset.univ.filter (fun j => j ∉ before D H n), D.F u i j

/-- A prefix before the provisional stop: at most `k` labels, `E_𝓑 ≤ C_*' k T'`. -/
def Prefix (Cs : ℝ) (n : ℕ) (t : ℝ) : Prop := Current D H n t ∧ ((before D H n).card : ℝ) ≤ D.k ∧ extB D H t ≤ Cs * (D.k * sc xT N)

/-- The impulse within `b` up to `v` received by `i` from the regular labels `l ≠ i` before the individual times `stop l`, at relative speed at least `X`. -/
noncomputable def partI (stop : Fin N → ℝ) (X v : ℝ) (i : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..(min v (entry D H i)),
    ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ∉ cur D H u ∧ u ≤ stop l ∧ D.r u i l ≤ sc xb N ∧ X ≤ D.w u i l), D.F u i l
/-- The same from the regular labels outside the group, at all speeds. -/
noncomputable def crossP (v : ℝ) (i : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..(min v (entry D H i)), ∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N), D.F u i l
/-- Secondary sources up to the end, ordinary ones up to the attainment of `D_†`. -/
noncomputable def stopD (l : Fin N) : ℝ := if Sec D l then D.tf + 1 else att D H (sc xDd N) l

/-- The impulse received by `i` on `[t₁,t₂]` within `b` from `𝓑` at speeds between `U/2` and `2U` relative to the reference of `i`. -/
noncomputable def shellB (U t₁ t₂ : ℝ) (i : Fin N) : ℝ :=
  ∫ u in t₁..t₂, ∑ l ∈ (cur D H u).filter (fun l => D.r u l i ≤ sc xb N ∧ U / 2 ≤ ‖(D.γ u l).2 - (D.bar u i).2‖ ∧ ‖(D.γ u l).2 - (D.bar u i).2‖ ≤ 2 * U), D.F u l i

end Block

/-! ## The tests -/

/-- The parameters of the tests: bound of the group sizes, degree of all polynomial bounds, power of the logarithm in the counts, loss `κ`, constants, and the exponents `ξ` of the slabs `T' N^{-ξ}`. -/
structure Pm where
  (m₀ m mc : ℕ)
  (κ C CR γ : ℝ)
  𝒵 : Finset ℝ

structure Pm.Big (P : Pm) (m₁ : ℕ) (κ₀ : ℝ) (𝒵₀ : Finset ℝ) : Prop where
  m : m₁ ≤ P.m
  κ : 0 < P.κ ∧ P.κ ≤ κ₀
  𝒵 : 𝒵₀ ⊆ P.𝒵 ∧ ∀ x ∈ P.𝒵, 0 < x
  pos : 0 < P.C ∧ 1 ≤ P.CR ∧ 0 < P.γ ∧ P.γ ≤ 4

/-- **Budget of `κ`**: a single test uses at most 18 enlargements, hence loses `≤ N^{9κ/10}`, and `witness_count` is applied with `κ/10`; so a count in `ListTests`, `SourceTests` loses at most `N^κ`, where `mean` is the mean of the test before the enlargements.
The comparisons of exponents with the smallest margins (`6·10^{-5}`, and `10^{-5}` in `level_exponents`) lose at most a fixed multiple of `κ`; `κ₀` in the nodes is chosen accordingly.

`Λv = N^{κ/20}` (enlargements) and `C L^{mc}` (counts). -/
noncomputable def Pm.Lv (P : Pm) (N : ℕ) : ℝ := (N : ℝ) ^ (P.κ / 20)
noncomputable def Pm.Lc (P : Pm) (N : ℕ) : ℝ := P.C * logScale N ^ P.mc

/-- **The uniform counts of visits** to Vlasov paths by the references launched at `t₀` from `Z`, for the labels outside `Er` with the property `Q`, with the additional factor `g` (L10376-10400). -/
def TubeCounts {N : ℕ} (P : Pm) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (Er : Finset (Fin N)) (Q : Fin N → Prop) (g : ℝ) : Prop :=
  ∀ z : Phase, ‖z‖ ≤ (N : ℝ) ^ P.m → ∀ u₁ l y U : ℝ, 0 ≤ u₁ → u₁ + l ≤ 3 * sc xT N → y ≤ l * U →
    (∀ x ∈ ({l, y, U} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ P.m) →
      ((tubeCount φ t₀ Z (live Er Q) (Icc u₁ (u₁ + l)) y U z).card : ℝ) ≤ P.Lc N * (1 + g * (N * l * y ^ 2 * (U * min 1 (U ^ 3))))

section Tests
variable {N : ℕ} (P : Pm) (D : Block N)

/-- **The launch tests** (L10040-10056, L10166-10180), with the visit counts of the paragraphs on regular partners (L10376-10412). -/
structure LaunchTests : Prop where
  size : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀
  speed : ∀ i, i ∉ D.O → ‖(D.γ 0 i).2‖ ≤ logScale N ^ 2 ∧ ‖D.γ 0 i‖ ≤ N
  ball : ∀ u ∈ Icc 0 (3 * sc xT N), ∀ x, ((ballCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) u (10 * logScale N * scD N) x).card : ℝ) ≤ P.Lc N
  ball_sec : ∀ u ∈ Icc 0 (3 * sc xT N), ∀ x, ((ballCount D.φ D.t₀ (D.γ 0) (live D.O (Sec D)) u (100 * sc (xT + xf) N) x).card : ℝ) ≤ P.Lc N
  /-- The phase balls for `macro:occupation`; here `R = T' D ≥ N^{-1/3}`. -/
  phase : ∀ u ∈ Icc 0 (3 * sc xT N), ∀ x v,
    (((live D.O fun _ => True).filter fun j => ‖(D.bar u j).1 - x‖ ≤ 100 * sc (xT + xD) N ∧ ‖(D.bar u j).2 - v‖ ≤ 100 * sc xo N).card : ℝ) ≤ P.Lc N
  /-- `ad:count` at the longer scales. -/
  marks : ∀ V, (par D).IsSize N V → ∀ n : ℕ, n * (par D).HV N V ≤ 3 * sc xT N → ∀ c : Phase,
    ((Sparse.near (live D.O fun _ => True) ((par D).HV N V) (n * (par D).HV N V) 0 (20000 * logScale N ^ 2 * V) c (D.γ 0)).card : ℝ) ≤ P.Lc N * S3.markMean (par D) N V
  tubes : TubeCounts P D.φ D.t₀ (D.γ 0) D.O (fun _ => True) 1
  tubes_sec : TubeCounts P D.φ D.t₀ (D.γ 0) D.O (Sec D) (sc xrho N)
  tubes_strong : TubeCounts P D.φ D.t₀ (D.γ 0) D.O (Strong D) (sc (xrho + (xD - xf)) N)

/-- The reference of `l` comes within `y` of the path of the mark `z` at relative speed at most `U`. -/
def Near (z : Phase) (y U : ℝ) (l : Fin N) : Prop :=
  ∃ u ∈ Icc 0 (2 * sc xT N), ‖(ref D.φ D.t₀ u z).1 - (D.bar u l).1‖ ≤ y ∧ ‖(ref D.φ D.t₀ u z).2 - (D.bar u l).2‖ ≤ U

/-- `χ_†`. -/
noncomputable def xchi : ℝ := min (2 * (xD - xDd)) (min (-(2 * xf + 4 * xs) - (1 + 3 * xT)) (-(2 * xf + 4 * xVd) - (1 + 3 * xT)))

/-- **The launch tests for the sources** which have attained `D_†` (L10764-10812, L10905-10926): the slow encounter graph, the counts of sources with one of the three witnesses near a prescribed path, and the counts of
sources near a prescribed path with launch mark near a prescribed centre. -/
structure SourceTests : Prop where
  slow : ∀ i, i ∉ D.O → ((Finset.univ.filter fun j =>
    (SimpleGraph.fromRel fun l l' => l ∉ D.O ∧ l' ∉ D.O ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l').Reachable i j).card : ℝ) ≤ P.m₀
  witness : ∀ z : Phase, ‖z‖ ≤ (N : ℝ) ^ P.m → ∀ U ∈ Icc (sc xVd N) ((N : ℝ) ^ P.m),
    (((live D.O fun l => ¬ Sec D l).filter fun l => Near D z (P.Lv N * sc (xT + xD) N) (P.Lv N * U) l ∧ ∃ l' ∉ D.O, l' ≠ l ∧
      ((Sec D l' ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l') ∨
        (¬ Sec D l' ∧ Meets D (P.Lv N * sc (xT + xDd) N) (P.Lv N * sc xVd N) l l') ∨
        (¬ Sec D l' ∧ Meets D (P.Lv N * sc (xT + xD) N) (P.Lv N * sc xVd N) l l' ∧
          ∃ l'' ∉ D.O, l'' ≠ l ∧ l'' ≠ l' ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l' l''))).card : ℝ) ≤
      (N : ℝ) ^ P.κ * (1 + sc (2 * (1 + 3 * xT + 2 * xD) + 4 * xVd - xchi) N * (U * min 1 (U ^ 3)))
  centre : ∀ z c : Phase, ‖z‖ ≤ (N : ℝ) ^ P.m → ‖c‖ ≤ (N : ℝ) ^ P.m → ∀ U ∈ Icc (sc xVd N) ((N : ℝ) ^ P.m),
    (((live D.O fun _ => True).filter fun l => Near D z (P.Lv N * sc (xT + xD) N) (P.Lv N * U) l ∧
      ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N).card : ℝ) ≤ P.Lc N

/-- **The tests at the slab starts** (L10444-10464), for the actual configuration there; the erased labels are used only for counting. -/
def SlabTests : Prop :=
  ∀ x ∈ P.𝒵, ∀ l : ℕ, l * sc (xT - x) N ≤ D.tf →
    ∃ Er : Finset (Fin N), (Er.card : ℝ) ≤ P.C * likelihoodScale N ∧ TubeCounts P D.φ (D.t₀ + l * sc (xT - x) N) (D.γ (l * sc (xT - x) N)) Er (fun _ => True) 1

/-- The fixed-time force tests above `b`, integrated up to the end. -/
structure ForceTests (f : ℝ → Phase → ℝ) : Prop where
  signed : ∀ j, ∀ t₁ ∈ Icc 0 D.tf, ∀ t₂ ∈ Icc t₁ D.tf,
    ∫ u in t₁..t₂, ‖charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc xb N < D.r u i j), coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1) -
        E f (D.t₀ + u) (D.γ u j).1‖ ≤
      P.Lc N * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) * (sc xb N + Real.sqrt (likelihoodScale N * charge N / sc xb N) + likelihoodScale N * charge N / sc xb N ^ 2)
  absolute : ∀ j, ∀ t₁ ∈ Icc 0 D.tf, ∀ t₂ ∈ Icc t₁ D.tf,
    ∫ u in t₁..t₂, ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc xb N < D.r u i j), D.F u i j ≤ P.Lc N * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ))

/-! ## The outcomes of the sample for prescribed lists -/

/-- An admissible visit test on the long interval. -/
structure LOk (τ : VisitTest) : Prop where
  path : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ P.m ∧ (τ.path = (fun u => ref D.φ D.t₀ u z) ∨ (τ.path = fun u => (z.1 + u • z.2, z.2)) ∧ τ.B ≤ τ.U ^ 2)
  slab : 0 ≤ τ.start ∧ τ.start + τ.len ≤ 3 * sc xT N
  mesh : τ.B / τ.U ≤ τ.len
  poly : ∀ x ∈ ({τ.B, τ.U} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ P.m

/-- The label `i` visits the test at the time `u`. -/
def Hits (τ : VisitTest) (u : ℝ) (i : Fin N) : Prop := τ.Hit D.φ D.t₀ (P.Lv N) u (D.γ 0 i)

/-- The common form of the bounds: catalogue length, `p/L`, and the mean with the loss `N^κ`. -/
noncomputable def cap (len mean : ℝ) : ℝ := P.C * (len + likelihoodScale N / logScale N + (N : ℝ) ^ P.κ * mean)

/-- Pairs of labels outside `O` whose groups are pairwise disjoint. -/
def Apart (𝓜 : Finset (Fin N × Fin N)) : Prop :=
  (∀ e ∈ 𝓜, e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2) ∧ ∀ e ∈ 𝓜, ∀ e' ∈ 𝓜, e ≠ e' → Disjoint (grp D e.1 ∪ grp D e.2) (grp D e'.1 ∪ grp D e'.2)

/-- `a U B²`, the cost of a second visit before the division by the cube of the separation. -/
noncomputable def cost (τ : VisitTest) : ℝ := τ.len * τ.U * τ.B ^ 2

/-- One list; two lists with visits separated by `D'`; one list with a restriction of the launch velocity. -/
def OneVisit : Prop := ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, LOk P D τ) →
  ((live D.O fun i => ∃ τ ∈ Lst, ∃ u, Hits P D τ u i).card : ℝ) ≤ cap (N := N) P Lst.card (N * ∑ τ ∈ Lst, τ.mean) ∧
  ((live D.O fun i => Sec D i ∧ ∃ τ ∈ Lst, ∃ u, Hits P D τ u i).card : ℝ) ≤ cap (N := N) P Lst.card (sc xrho N * (N * ∑ τ ∈ Lst, τ.mean))
def TwoVisit : Prop := ∀ (L₁ L₂ : Finset VisitTest) (D' : ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ D' → (∀ τ ∈ L₁ ∪ L₂, LOk P D τ ∧ τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * D') →
  let M := N * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ'
  ((live D.O fun i => ∃ τ ∈ L₁, ∃ τ' ∈ L₂, ∃ u u', D' ≤ |u - u'| ∧ Hits P D τ u i ∧ Hits P D τ' u' i).card : ℝ) ≤ cap (N := N) P (L₁.card + L₂.card) M ∧
  ((live D.O fun i => Sec D i ∧ ∃ τ ∈ L₁, ∃ τ' ∈ L₂, ∃ u u', D' ≤ |u - u'| ∧ Hits P D τ u i ∧ Hits P D τ' u' i).card : ℝ) ≤
    cap (N := N) P (L₁.card + L₂.card) (sc xrho N * M)
def VelVisit : Prop := ∀ (Lst : Finset VisitTest) (Vs : Finset Pos) (V : ℝ), (∀ τ ∈ Lst, LOk P D τ) → (∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ P.m) → V ∈ Icc ((N : ℝ) ^ (-(P.m : ℝ))) 1 →
  ((live D.O fun i => (∃ v ∈ Vs, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * V) ∧ ∃ τ ∈ Lst, ∃ u, Hits P D τ u i).card : ℝ) ≤
    cap (N := N) P (Lst.card + Vs.card) (Vs.card * (N * ∑ τ ∈ Lst, cost τ * V ^ 3))

/-- Ordinary labels visiting a list, with a partner met slowly; for a secondary partner the additional factor `N^ρ`. -/
def PartnerVisit : Prop := ∀ (Lst : Finset VisitTest) (y V : ℝ), (∀ τ ∈ Lst, LOk P D τ) → (∀ x ∈ ({y, V} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x) → V ≤ 1 → y ≤ sc xT N * V →
  ∀ 𝓜 : Finset (Fin N × Fin N), Apart D 𝓜 → (∀ e ∈ 𝓜, ¬ Sec D e.1 ∧ (∃ τ ∈ Lst, ∃ u, Hits P D τ u e.1) ∧ Meets D (P.Lv N * y) (P.Lv N * V) e.1 e.2) →
    let M := (N * ∑ τ ∈ Lst, τ.mean) * (N * sc xT N * y ^ 2 * V ^ 4)
    (𝓜.card : ℝ) ≤ cap (N := N) P Lst.card M ∧ ((∀ e ∈ 𝓜, Sec D e.2) → (𝓜.card : ℝ) ≤ cap (N := N) P Lst.card (sc xrho N * M))
/-- Pairs `(i, l)`: `l` visits the first list; `i` comes within `y` of `l` and visits the second list, at times separated by `D'`. -/
def SourceVisit : Prop := ∀ (L₁ L₂ : Finset VisitTest) (y D' : ℝ), (∀ τ ∈ L₁ ∪ L₂, LOk P D τ) → (∀ x ∈ ({y, D'} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x) → y ≤ (N : ℝ) ^ (-P.κ) * D' →
  (∀ τ ∈ L₂, τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * D') → D' ≤ 1 →
  ∀ 𝓜 : Finset (Fin N × Fin N), Apart D 𝓜 → (∀ e ∈ 𝓜, (∃ τ ∈ L₁, ∃ u, Hits P D τ u e.2) ∧ ∃ τ' ∈ L₂, ∃ u' u, D' ≤ |u - u'| ∧ Hits P D τ' u' e.1 ∧
      u ∈ Icc 0 (2 * sc xT N) ∧ ‖(D.bar u e.1).1 - (D.bar u e.2).1‖ ≤ P.Lv N * y ∧ ‖(D.bar u e.1).2 - (D.bar u e.2).2‖ ≤ P.Lv N) →
    (𝓜.card : ℝ) ≤ cap (N := N) P (L₁.card + L₂.card) ((N * ∑ τ ∈ L₁, τ.mean) * (N * sc xT N * y ^ 2 * (∑ τ' ∈ L₂, cost τ') / D' ^ 3))
/-- The same with the launch mark of `l` within `V` of a prescribed centre, in the coordinates `(x/T', v)`. -/
def CentreVisit : Prop := ∀ (Cen : Finset Phase) (L₂ : Finset VisitTest) (y D' V : ℝ), (∀ c ∈ Cen, ‖c‖ ≤ (N : ℝ) ^ P.m) → (∀ τ ∈ L₂, LOk P D τ ∧ τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * D') →
  (∀ x ∈ ({y, D', V} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x) → y ≤ (N : ℝ) ^ (-P.κ) * D' → D' ≤ 1 → V ≤ 1 →
  ∀ 𝓜 : Finset (Fin N × Fin N), Apart D 𝓜 → (∀ e ∈ 𝓜, (∃ c ∈ Cen, ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 e.2) - c‖ ≤ P.Lv N * V) ∧ ∃ τ' ∈ L₂, ∃ u' u, D' ≤ |u - u'| ∧ Hits P D τ' u' e.1 ∧
      u ∈ Icc 0 (2 * sc xT N) ∧ ‖(D.bar u e.1).1 - (D.bar u e.2).1‖ ≤ P.Lv N * y ∧ ‖(D.bar u e.1).2 - (D.bar u e.2).2‖ ≤ P.Lv N) →
    (𝓜.card : ℝ) ≤ cap (N := N) P (Cen.card + L₂.card) ((Cen.card * (N * sc xT N ^ 3 * V ^ 6)) * (N * sc xT N * y ^ 2 * (∑ τ' ∈ L₂, cost τ') / D' ^ 3))

/-- The lists of the forest estimate: visit tests with a velocity tolerance. -/
structure ForestLists (lists : Finset (VisitTest × ℝ)) : Prop where
  ok : ∀ e ∈ lists, LOk P D e.1 ∧ (N : ℝ) ^ (-(P.m : ℝ)) ≤ e.2 ∧ e.2 ≤ 1
  card : (lists.card : ℝ) ≤ (N : ℝ) ^ (-(2 * P.κ)) * D.k
  mean : N * ∑ e ∈ lists, cost e.1 * e.2 ^ 3 ≤ (N : ℝ) ^ (-(2 * P.κ))

/-- The member `i` visits a test of the list and has launch velocity near `v`. -/
def Qual (lists : Finset (VisitTest × ℝ)) (i : Fin N) (v : Pos) : Prop := ∃ e ∈ lists, (∃ u, Hits P D e.1 u i) ∧ ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * e.2

/-- The rooted construction of `S`, as `S3.IsBuilt`, with the groups of the long interval. -/
structure IsBuilt (lists : Finset (VisitTest × ℝ)) (S R : Finset (Fin N)) (Aux : Finset Pos) {n : ℕ} (T : Fin n → Finset (Fin N)) : Prop where
  union : S = R ∪ Finset.univ.biUnion T
  disjoint : (∀ i, Disjoint R (T i)) ∧ ∀ i j, i ≠ j → Disjoint (T i) (T j)
  tree : ∀ i, (T i).Nonempty ∧ (T i).card ≤ P.m₀ ∧ ((linkG D).induce (T i : Set (Fin N))).Connected
  aux : ∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m
  parent : ∀ i, ∃ j ∈ T i, ∃ v : Pos, Qual P D lists j v ∧ (v ∈ Aux ∨ (∃ l ∈ R, v = (D.γ 0 l).2) ∨ ∃ i' < i, ∃ l ∈ T i', v = (D.γ 0 l).2)

/-- **The forest estimate**: a set of `k/2` to `k` labels needs more than `γ k` roots. -/
def ForestOK : Prop :=
  ∀ lists, ForestLists P D lists → ∀ (S R : Finset (Fin N)) (Aux : Finset Pos) (n : ℕ) (T : Fin n → Finset (Fin N)), IsBuilt P D lists S R Aux T →
    D.k / 2 ≤ S.card → (S.card : ℝ) ≤ D.k → P.γ * D.k < R.card + Aux.card

structure ListTests : Prop where
  one : OneVisit P D
  two : TwoVisit P D
  vel : VelVisit P D
  partner : PartnerVisit P D
  source : SourceVisit P D
  centre : CentreVisit P D
  forest : ForestOK P D

/-- All data and tests on a long interval. -/
structure Ready (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  data : ChaosData T pad Cf cf f
  physical : Physical D T pad f
  /-- a polynomial box for all labels, also the omitted ones -/
  box : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2
  k_low : likelihoodScale N ≤ D.k
  k_up : D.k ≤ P.CR * likelihoodScale N
  launch : LaunchTests P D
  sources : SourceTests P D
  slabs : SlabTests P D
  force : ForceTests P D f
  lists : ListTests P D

end Tests

/-! ## The long intervals of the frame -/

noncomputable def longN (T : ℝ) (N : ℕ) : ℕ := ⌈powScale (-160558) N / blockLen T N⌉₊
noncomputable def longLen (T : ℝ) (N : ℕ) : ℝ := longN T N * blockLen T N

/-- The long interval number `g`, with the bound `k` and the omitted set `O`. -/
noncomputable def longBlock {N : ℕ} (E : Env) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (k : ℝ) (O : Finset (Fin N)) : Block N where
  φ := E.φ
  t₀ := startOf (longLen E.T N) g
  β := E.β
  k := k
  m₀ := 0
  ζ := E.ζ
  O := O
  γ := fun u => Z (startOf (longLen E.T N) g + u)
  tf := endOf (longLen E.T N) te g - startOf (longLen E.T N) g

/-- The long interval lies over the blocks of a valid run. -/
structure Over {N : ℕ} (pad Cf cf : ℝ) (r : RunConst) (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N) : Prop where
  good : E.Good pad Cf cf
  sol : E.Solution Z
  te_mem : te ∈ Icc 0 E.T
  idx : g < nSteps (longLen E.T N) te
  eq : D = longBlock E Z te g D.k D.O
  valid : R.Valid E Z te pad Cf cf r

/-- `𝓤_I`, the fixed set of the block containing the time `u` of the long interval. -/
noncomputable def oldU {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ) (D : Block N) (u : ℝ) : Finset (Fin N) := R.U E Z te ⌊(D.t₀ + u) / blockLen E.T N⌋₊

/-- The deferred terms: the impulse within `b` of the regular members of `𝓤_I` from labels outside their groups. -/
noncomputable def deferred {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ) (D : Block N) (H : Entries N) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, ∑ i ∈ oldU R E Z te D u \ cur D H u, ∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l

/-! ## Definitions used by the statements of `LongNodes` and `OmittedNodes` -/

/-- The final lists of the level `x` for the impulse `D'`: straight tubes of width about `T' D_j`, fewer than `N^{-2κ} k D/D'`, with `∑ a U ≤ Λv k (D/D') T' s²/D`. -/
structure FinalList (P : Pm) {N : ℕ} (D : Block N) (D' x : ℝ) (Lst : Finset VisitTest) : Prop where
  ok : ∀ τ ∈ Lst, LOk P D τ ∧ τ.B ≤ P.Lv N * sc (xT + x) N ∧ τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * sc (xT + x - xD) N
  card : (Lst.card : ℝ) ≤ (N : ℝ) ^ (-(3 * P.κ)) * (D.k * (sc xD N / D'))
  mass : ∑ τ ∈ Lst, τ.len * τ.U ≤ P.Lv N * (D.k * (sc xD N / D') * (sc xT N * (charge N / D.ε) / sc xD N))

/-- The score work inside a fixed set on the long interval. -/
noncomputable def setWork {N : ℕ} (E : Env) (D : Block N) (S : Finset (Fin N)) : ℝ := ∫ u in (0 : ℝ)..D.tf, charge N * pairSum S (pairScore E.f (E.K N) (D.t₀ + u)) (D.γ u)

/-- `d_- = min(d, b)`. -/
noncomputable def dm (N : ℕ) : ℝ := min (scd N) (S3.sc S3.eb N)
/-- `F_{ii'} ω_{ii'}`, `ω = min(1, r + |w|)`, for a configuration. -/
noncomputable def Fω {N : ℕ} (E : Env) (Z : Config N) (i i' : Fin N) : ℝ :=
  charge N * ‖E.K N ((Z i).1 - (Z i').1)‖ * min 1 (‖(Z i).1 - (Z i').1‖ + ‖(Z i).2 - (Z i').2‖)

end S9

end ChaosF
