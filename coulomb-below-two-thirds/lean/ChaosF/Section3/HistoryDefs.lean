module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.GroupsDefs

/-! # Part F, Section 3: the history of entries on a block (L1708-1800; node F-G14), definitions

`γ u` is the physical configuration at the block time `u ∈ [0, tf]`, `tf ≤ 2H`; the marks of the block are `γ 0`.  A history is a finite sequence of entering groups with
non-decreasing times.  Several groups may enter at the same time, one after the other; `H.before n` is the current set just before the `n`-th entry and `H.at u` the current set at the
time `u` after all entries at `u` (right-continuous).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

/-- The fixed data of a block: reference flow, start, exponent, `k`, `m₀`, the cutoff of the force, the omitted set and the physical path. -/
structure Block (N : ℕ) where
  φ : ℝ → ℝ → Phase → Phase
  t₀ : ℝ
  β : ℝ
  k : ℝ
  m₀ : ℕ
  ζ : ℝ → ℝ
  O : Finset (Fin N)
  γ : ℝ → Config N
  tf : ℝ

namespace Block
variable {N : ℕ} (D : Block N)

noncomputable def ε : ℝ := coreRadius D.β N
noncomputable def par : Sparse.Params := params D.β N D.k
noncomputable def grp (j : Fin N) : Finset (Fin N) := group D.φ D.t₀ (D.γ 0) j
noncomputable def kind (j : Fin N) : Cls := cls D.φ D.t₀ (D.γ 0) D.m₀ D.O j
/-- The reference of the label `j`. -/
def bar (u : ℝ) (j : Fin N) : Phase := ref D.φ D.t₀ u (D.γ 0 j)
noncomputable def F (u : ℝ) (i j : Fin N) : ℝ := Sparse.pairF D.ζ D.ε (D.γ u) i j
noncomputable def r (u : ℝ) (i j : Fin N) : ℝ := ‖(D.γ u i).1 - (D.γ u j).1‖
noncomputable def w (u : ℝ) (i j : Fin N) : ℝ := ‖(D.γ u i).2 - (D.γ u j).2‖
/-- `b_j`, `(δ°_j, g°_j)`: `(d₀, E_*)` on primary, `(d_m, a_*)` on medium labels (not used on secondary ones). -/
noncomputable def bj (j : Fin N) : ℝ := sc (ebCls (D.kind j)) N
noncomputable def δ₀ (j : Fin N) : ℝ := if D.kind j = .primary then sc ed0 N else sc (eD lStar) N
noncomputable def g₀ (j : Fin N) : ℝ := if D.kind j = .primary then EStar else aStar

end Block

/-- A finite sequence of entering groups, given by a member `rep n`, with times. -/
structure Entries (N : ℕ) where
  len : ℕ
  rep : ℕ → Fin N
  time : ℕ → ℝ

namespace Entries
variable {N : ℕ} (D : Block N) (H : Entries N)

/-- The current set just before the entry number `n`. -/
noncomputable def before (n : ℕ) : Finset (Fin N) := D.O ∪ (Finset.range (min n H.len)).biUnion fun i => D.grp (H.rep i)

/-- The current set `𝓑(u)`. -/
noncomputable def cur (u : ℝ) : Finset (Fin N) := D.O ∪ ((Finset.range H.len).filter fun i => H.time i ≤ u).biUnion fun i => D.grp (H.rep i)

/-- The time of entry of a label; `0` on the omitted labels and `tf + 1` on the labels which never enter. -/
noncomputable def entry (j : Fin N) : ℝ :=
  if j ∈ D.O then 0 else sInf ({D.tf + 1} ∪ {t | ∃ i < H.len, j ∈ D.grp (H.rep i) ∧ t = H.time i})

/-- `A_j(v)`: the mixed impulse within `b_j` up to `v`, stopped at the entry of `j`. -/
noncomputable def A (v : ℝ) (j : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..(min v (H.entry D j)), ∑ i ∈ (H.cur D u).filter (fun i => i ≠ j ∧ D.r u i j ≤ D.bj j), D.F u i j

/-- `𝒜_j`, the maximum of `A` over the group of `j`. -/
noncomputable def Amax (v : ℝ) (j : Fin N) : ℝ := sSup ((fun i => H.A D v i) '' (D.grp j : Set (Fin N)))

/-- Primary or medium, regular, and displaced at the time `u`. -/
def Displaced (u : ℝ) (i : Fin N) : Prop := D.kind i ≠ .secondary ∧ i ∉ H.cur D u ∧ D.δ₀ i ≤ H.Amax D u i

/-- `C_j(v)`: the impulse within `b` from displaced regular labels outside the group of `j`, stopped at the entry of `j`. -/
noncomputable def Cimp (v : ℝ) (j : Fin N) : ℝ :=
  ∫ u in (0 : ℝ)..(min v (H.entry D j)), ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i ∧ i ∉ D.grp j ∧ D.r u i j ≤ sc eb N), D.F u i j

/-- The set current at the time `u` during the processing of the entries: `before n`, with all entries before `n` made by `u`, and the entry `n` not made before `u`. -/
def Current (n : ℕ) (u : ℝ) : Prop := n ≤ H.len ∧ 0 ≤ u ∧ u ≤ D.tf ∧ (∀ i < n, H.time i ≤ u) ∧ (n < H.len → u ≤ H.time n)

/-- `j` is marked by the crowding of a centre of the first or the second family, caused by one of the sets current before the entry number `n` at a time at most `u`. -/
def Marked (n : ℕ) (u : ℝ) (j : Fin N) : Prop :=
  ∃ n' ≤ n, ∃ u' ≤ u, H.Current D n' u' ∧ ∃ V c, D.par.IsSize N V ∧ Sparse.IsLattice V c ∧
    ((V ≤ D.par.R1 N ∧ D.par.crowd N V ≤ ((Sparse.near (H.before D n') D.par.H 0 u' (10 * V) c (D.γ u')).card : ℝ) ∧
        ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V) ∨
      (D.par.R1 N / logScale N ^ 5 < V ∧ ∃ l : ℕ, let a := l * D.par.HV N V
        u' ∈ Icc a (a + D.par.HV N V) ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n') (D.par.HV N V) a u' (Sparse.bigRadius N V) c (D.γ u')).card : ℝ) ∧
        ‖Sparse.mark (D.par.HV N V) a 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V))

/-- The velocity rule. -/
def VelRule (u : ℝ) (j : Fin N) : Prop := guard N (D.kind j) ≤ ‖(D.γ u j).2 - (D.bar u j).2‖
/-- The encounter rule, relative to the set `B`. -/
def EncRule (B : Finset (Fin N)) (u : ℝ) (j : Fin N) : Prop := ∃ i ∈ B, D.r u i j ≤ 10 * sc ehe N ∧ D.w u i j ≤ sc eWr N
/-- The impulse rule. -/
def ImpRule (u : ℝ) (j : Fin N) : Prop :=
  D.kind j ≠ .secondary ∧ (sc (eD (D.g₀ j)) N ≤ H.Amax D u j ∨ D.δ₀ j + H.Amax D u j ≤ H.Cimp D u j)

/-- **A history of entries** according to the rules of L1728-1760: groups enter only for a cause (`cause`), with priority to the marked ones, and as soon as there is a cause (`complete`). -/
structure IsHistory : Prop where
  mono : ∀ i j, i ≤ j → j < H.len → H.time i ≤ H.time j
  range : ∀ i < H.len, H.time i ∈ Icc 0 D.tf
  new : ∀ i < H.len, H.rep i ∉ H.before D i
  cause : ∀ n < H.len, (∃ j ∈ D.grp (H.rep n), H.Marked D n (H.time n) j) ∨
    ((∀ j, H.Marked D n (H.time n) j → j ∈ H.before D n) ∧ ∃ j ∈ D.grp (H.rep n),
      VelRule D (H.time n) j ∨ EncRule D (H.before D n) (H.time n) j ∨ H.ImpRule D (H.time n) j)
  complete : ∀ u ∈ Icc 0 D.tf, ∀ j, j ∉ H.cur D u →
    ¬ H.Marked D H.len u j ∧ ¬ VelRule D u j ∧ ¬ EncRule D (H.cur D u) u j ∧ ¬ H.ImpRule D u j

/-- `Y(t)`, the total mixed impulse within `b_j`. -/
noncomputable def Y (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ D.r u i j ≤ D.bj j), D.F u i j

/-- `E_𝓑(t)` with the membership at the time of integration, and `E_𝓤(t)`; the final set `𝓤` is `before n` with `H.Current D n t` (several groups may enter at the
time `t`). -/
noncomputable def extB (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ∑ i ∈ H.cur D u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), D.F u i j
noncomputable def extU (n : ℕ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ∑ i ∈ H.before D n, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.before D n), D.F u i j

end Entries

end S3

end ChaosF
