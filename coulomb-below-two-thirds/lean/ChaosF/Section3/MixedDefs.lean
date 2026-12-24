module

public import ChaosF.Section3.Regular
public import ChaosF.Section3.SamplingDefs
public import ChaosF.Section3.WorkBounds

/-! # Part F, Section 3: the impulse between the two sets and the counting of entries (L2000-3146; nodes F-G17 to F-G28), definitions

All estimates concern a prefix of a history: the first `n` entries and a time `t` with `H.Current D n t`.  The final set is `𝓤 = H.before D n`; for `u < t` the current set `H.cur D u` is contained in it.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

variable {N : ℕ}

/-- `K` is a width constant for which `regular_bounds` holds: `regular_bounds` is `∃ K, 0 < K ∧ RegK T pad Cf cf K`. -/
def RegK (T pad Cf cf K : ℝ) : Prop :=
  ∀ (m₀ m₁ : ℕ) (CR : ℝ), 0 < CR → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.Physical T pad f → D.m₀ = m₀ → likelihoodScale N ≤ D.k → D.k ≤ CR * likelihoodScale N →
      RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O → D.ForceTests f (CR * logScale N ^ m₁) CR →
        ∀ H : Entries N, H.IsHistory D → H.RegularBounds D f C c m

/-- The constant of `regular_bounds`. -/
theorem exists_regK (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ RegK T pad Cf cf K := regular_bounds T pad Cf cf

/-- The data and the deterministic tests on a block: reference tests (`groups_tests`) and force tests. -/
structure Block.Ready (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (f : ℝ → Phase → ℝ) (D : Block N) : Prop where
  data : ChaosData T pad Cf cf f
  physical : D.Physical T pad f
  m₀_eq : D.m₀ = m₀
  k_low : likelihoodScale N ≤ D.k
  k_up : D.k ≤ CR * likelihoodScale N
  ref : RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O
  /-- a polynomial box for all labels, also the omitted ones -/
  box : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2
  force : D.ForceTests f (CR * logScale N ^ m₁) CR
  /-- the width constant of the tests is one for which `regular_bounds` holds -/
  reg : RegK T pad Cf cf K

namespace Entries
variable (D : Block N) (H : Entries N)

/-- The prefix `(n,t)` before the stop: at most `k` labels, and `Y ≤ k H`. -/
def Prefix (n : ℕ) (t : ℝ) : Prop := H.Current D n t ∧ ((H.before D n).card : ℝ) ≤ D.k ∧ H.Y D t ≤ D.k * sc eH N

/-- The mixed impulse to the labels of the class `c`, each up to its individual stop, from the current particles satisfying `S u i j` (`Y'`, L2098-2114). -/
noncomputable def mixed (c : Cls) (stop : Fin N → ℝ) (S : ℝ → Fin N → Fin N → Prop) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => D.kind j = c), ∫ u in (0 : ℝ)..(min t (stop j)),
    ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧ S u i j), D.F u i j

/-- The impulse received by `j` on `[t₁,t₂]` within `b_j` from current particles whose speed relative to the reference of `j` is between `U/2` and `2U`. -/
noncomputable def shellImpulse (U t₁ t₂ : ℝ) (j : Fin N) : ℝ :=
  ∫ u in t₁..t₂, ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u j).2‖ ∧ ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ 2 * U), D.F u i j

/-- `A(g)`: the primary and medium labels whose group maximum `𝒜_j` reaches `D_g` by the time `t`. -/
noncomputable def reach (t g : ℝ) : Finset (Fin N) := Finset.univ.filter fun j => D.kind j ≠ .secondary ∧ sc (eD g) N ≤ H.Amax D t j

/-- `U_{c,r}(g)`, `T_r(g)`, `J_r(g)`, `θ_r = H P^{-T_r}` for `r = 1, 2` (`true` is the first). -/
noncomputable def Uc (N : ℕ) (r : Bool) (g : ℝ) : ℝ := sc (-(if r then v1 g else v2 g) * eP) N
noncomputable def Tr (r : Bool) (g : ℝ) : ℝ := if r then T1 g else T2 g
noncomputable def Jr (N : ℕ) (r : Bool) (g : ℝ) : ℝ := if r then 1 else J2 N g
noncomputable def thetaR (N : ℕ) (r : Bool) (g : ℝ) : ℝ := sc (eH - Tr r g * eP) N

/-- The entry number `i` is by a mark; otherwise by the encounter rule only, or by the velocity or the impulse rule. -/
def ByMark (i : ℕ) : Prop := ∃ j ∈ D.grp (H.rep i), H.Marked D i (H.time i) j
def ByPush (i : ℕ) : Prop := ¬ H.ByMark D i ∧ ∃ j ∈ D.grp (H.rep i), VelRule D (H.time i) j ∨ H.ImpRule D (H.time i) j
def ByEncounter (i : ℕ) : Prop := ¬ H.ByMark D i ∧ ¬ H.ByPush D i

/-- The labels which enter in the entries `i < n` with the property `Q`. -/
noncomputable def enteredBy (Q : ℕ → Prop) (n : ℕ) : Finset (Fin N) :=
  ((Finset.range (min n H.len)).filter Q).biUnion fun i => D.grp (H.rep i)

/-- The outcomes of the sample at the block start for the lists (`ListOK` for the two-list estimate and for `gg:partners`, `VisitOK`, the two forests), and the one-visit tests at the
additional deterministic starts `l h'`, `h' = H P^{-Z}`, for the actual configurations there (L2724-2752), for each of finitely many prescribed exponents `Z ∈ 𝒵`; the gaps `κ` of the lists are in the finite set `𝒦`.  The tests are
monotone in all parameters, so the choices of the different theorems can be combined. -/
structure SampleTests (D : Block N) (m m₀ : ℕ) (K c₁ Λ C γ : ℝ) (𝒦 𝒵 : Finset ℝ) : Prop where
  visits : VisitOK D.φ D.t₀ (D.γ 0) D.O m K C
  lists : ∀ κ ∈ 𝒦, ListOK D.φ D.t₀ (D.γ 0) D.O m m₀ K κ c₁ C
  forest₁ : ForestOK₁ D.φ D.t₀ D.β D.k (D.γ 0) m m₀ K Λ C
  forest₂ : ForestOK₂ D.φ D.t₀ D.β D.k (D.γ 0) m m₀ K Λ γ
  restart : ∀ x ∈ 𝒵, ∀ l : ℕ, l * sc (eH - x * eP) N ≤ D.tf → OneListOK D.φ (D.t₀ + l * sc (eH - x * eP) N) D.k (D.γ (l * sc (eH - x * eP) N)) m K C

end Entries

end S3

end ChaosF
