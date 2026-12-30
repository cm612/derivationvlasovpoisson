module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section2.ExteriorDefs
public import ChaosF.Setting.CutoffBound
public import ChaosF.Gen.Defs

/-! # Part F, Sections 4 to 9: the common frame (nodes F-H0), definitions

* `Env`: the data of the problem (`f`, its characteristic flow, `ζ`, `β`, `T`); `Env.Solution`: a physical path on `[0,T]` in absolute time.
* `Tested`: "outside probability `e^{-ap}` for the product law at each of polynomially many deterministic times, ...".  By `likelihood_transfer` such an event holds for the
  physical path up to the stop, outside probability `O_B(e^{-cp})`.  All conclusions are deterministic consequences of the tests, at each observation time `te` of a mesh of spacing `N^{-10}`
  (all partitions are shortened at `te`).
* The deterministic partition: blocks of length about `H`, outer steps (`h₁`), inner steps (`h`), averaging intervals (`τ`).
* `Run`: the omitted sets and the histories of entries of all blocks; `Run.Valid`: the conclusions of Section 3.
* `Step`: one step, inner or outer, with its contact graph and the lists of retained labels.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

export RepulsiveChaos (centredScore pairScore pairSum primitiveP primitiveB)

/-- The data of the problem. -/
structure Env where
  f : ℝ → Phase → ℝ
  φ : ℝ → ℝ → Phase → Phase
  ζ : ℝ → ℝ
  β : ℝ
  T : ℝ
  /-- The velocity field of the pair weight. -/
  s : ℝ → Phase → Pos := score f
  /-- Its potential: `s = grad_v h`. -/
  h : ℝ → Phase → ℝ := fun t z => -Real.log (f t z)

namespace Env
variable (E : Env) {N : ℕ}

structure Good (pad Cf cf : ℝ) : Prop where
  data : BaseData E.T pad Cf cf E.f
  flow : ReferenceFlow E.T pad E.f E.φ
  cut : Cutoff E.ζ
  beta : BetaRange E.β
  /-- `ζ` is fixed in the text; the constants depend on it through this bound (`Cutoff.exists_bound`). -/
  core : CutoffBound Cf E.ζ
  pot : PotData E.T pad Cf E.h E.s
  /-- `log f` is Lipschitz in the position. -/
  logx : LogLipX E.T Cf E.f

/-- The base data of a good environment (the bounds of the score are not needed; see `BaseData`). -/
theorem Good.base {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) : BaseData E.T pad Cf cf E.f :=
  hE.data

/-- The density data of a good environment. -/
theorem Good.dens {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) : DensData E.T pad Cf cf E.f :=
  hE.data.toDensData

noncomputable def ε (N : ℕ) : ℝ := coreRadius E.β N
/-- The physical kernel `K_ε`. -/
noncomputable def K (N : ℕ) : Pos → Pos := coreForce E.ζ (E.ε N)

/-- A physical path without coincidences on `[0,T]` (in fact on `ℝ`). -/
def Solution (Z : ℝ → Config N) : Prop :=
  (∀ t, DistinctPositions (Z t)) ∧ ∀ t, HasDerivAt Z (newtonField E.ζ E.β (Z t)) t

/-- The Vlasov characteristic of the label `i` from its physical mark at the time `s`. -/
def bar (Z : ℝ → Config N) (s u : ℝ) (i : Fin N) : Phase := E.φ u s (Z s i)

end Env

/-- The mesh of observation times. -/
def obsMesh (T : ℝ) (N : ℕ) : Set ℝ := {t | ∃ l : ℕ, t = min T (l * (N : ℝ) ^ (-10 : ℝ))}

/-- `Q Z te` holds, for every observation time `te` and every physical path `Z`, if the path passes the tests made before `te`; the tests are at polynomially many deterministic times, each of
confidence `a` for the product law at that time. -/
def Tested {N : ℕ} (E : Env) (a : ℝ) (mt : ℕ) (Q : (ℝ → Config N) → ℝ → Prop) : Prop :=
  ∃ (𝒯 : Finset ℝ) (G : ℝ → Set (Config N)), (𝒯.card : ℝ) ≤ (N : ℝ) ^ mt ∧
    (∀ s ∈ 𝒯, s ∈ Icc 0 E.T ∧ SampleGood a 1 (productLaw E.f s N) (G s)) ∧
    ∀ te ∈ obsMesh E.T N, ∀ Z : ℝ → Config N, E.Solution Z → (∀ s ∈ 𝒯, s ≤ te → Z s ∈ G s) → Q Z te

/-! ## The partition -/

noncomputable def blockLen (T : ℝ) (N : ℕ) : ℝ := T / ⌈T / scBigH N⌉₊
/-- The number of outer steps in a block, of inner steps in an outer step, of outer steps in an averaging interval. -/
noncomputable def nOuter (T : ℝ) (N : ℕ) : ℕ := ⌈blockLen T N / sch1 N⌉₊
noncomputable def outerLen (T : ℝ) (N : ℕ) : ℝ := blockLen T N / nOuter T N
noncomputable def nInner (T : ℝ) (N : ℕ) : ℕ := ⌈outerLen T N / scH N⌉₊
noncomputable def innerLen (T : ℝ) (N : ℕ) : ℝ := outerLen T N / nInner T N
noncomputable def nAvg (T : ℝ) (N : ℕ) : ℕ := ⌊scTau N / outerLen T N⌋₊
noncomputable def avgLen (T : ℝ) (N : ℕ) : ℝ := nAvg T N * outerLen T N

/-- The number of intervals of length `l` before the time `te`; the interval number `j` is `[j l, min ((j+1) l) te]`. -/
noncomputable def nSteps (l te : ℝ) : ℕ := ⌈te / l⌉₊
noncomputable def startOf (l : ℝ) (j : ℕ) : ℝ := j * l
noncomputable def endOf (l te : ℝ) (j : ℕ) : ℝ := min ((j + 1) * l) te

/-! ## The blocks -/

/-- The omitted sets and the histories of all blocks. -/
structure Run (N : ℕ) where
  k : ℝ
  m₀ : ℕ
  O : ℕ → Finset (Fin N)
  H : ℕ → S3.Entries N

/-- The constants in the conclusions of Section 3. -/
structure RunConst where
  m₀ : ℕ
  m₁ : ℕ
  m : ℕ
  K : ℝ
  CR : ℝ
  C : ℝ
  c : ℝ

def RunConst.Pos (r : RunConst) : Prop := 1 ≤ r.CR ∧ 0 < r.K ∧ 0 < r.C ∧ 0 < r.c

namespace Run
variable {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)

/-- The block number `l`, in the notation of Section 3. -/
noncomputable def block (l : ℕ) : S3.Block N where
  φ := E.φ
  t₀ := startOf (blockLen E.T N) l
  β := E.β
  k := R.k
  m₀ := R.m₀
  ζ := E.ζ
  O := R.O l
  γ := fun u => Z (startOf (blockLen E.T N) l + u)
  tf := endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l

/-- `𝓤`, the fixed set at the end of the (possibly shortened) block. -/
noncomputable def U (l : ℕ) : Finset (Fin N) := (R.H l).before (R.block E Z te l) (R.H l).len

/-- The conclusions of Section 3 on all blocks before `te`. -/
def Valid (pad Cf cf : ℝ) (r : RunConst) : Prop :=
  ∀ l < nSteps (blockLen E.T N) te, let D := R.block E Z te l
    D.Ready E.T pad Cf cf r.m₀ r.m₁ r.K r.CR E.f ∧ (R.H l).IsHistory D ∧ ((R.U E Z te l).card : ℝ) ≤ R.k ∧
      (R.H l).Y D D.tf ≤ (N : ℝ) ^ (-r.c) * R.k * min (scBigH N) (scds N) ∧ (R.H l).RegularBounds D E.f r.C r.c r.m

end Run

/-! ## One step -/

/-- A step `[a,b]` of nominal length `h` with contact radius `d`, the set `J` which the retained labels must avoid, and the allowance `P` for omissions. -/
structure Step (N : ℕ) where
  a : ℝ
  b : ℝ
  h : ℝ
  d : ℝ
  J : Finset (Fin N)
  P : ℝ

namespace Step
variable {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)

/-- The graph of the contacts within `d` on the step; `phys i i'`: the same physical component. -/
def graph : SimpleGraph (Fin N) := SimpleGraph.fromRel fun i i' => ∃ u ∈ Icc I.a I.b, ‖(Z u i).1 - (Z u i').1‖ ≤ I.d
noncomputable def comp (i : Fin N) : Finset (Fin N) := Finset.univ.filter fun i' => (I.graph Z).Reachable i i'
/-- The components of the graph restricted to the complement of `J`. -/
def regGraph : SimpleGraph (Fin N) := SimpleGraph.fromRel fun i i' => i ∉ I.J ∧ i' ∉ I.J ∧ (I.graph Z).Adj i i'
noncomputable def regComp (i : Fin N) : Finset (Fin N) := Finset.univ.filter fun i' => (I.regGraph Z).Reachable i i'
/-- The labels of the physical components meeting `J`; their number is `m_I`. -/
noncomputable def touched : Finset (Fin N) := Finset.univ.filter fun i => ∃ i' ∈ I.J, i' ∈ I.comp Z i

/-- A list of retained labels: a union of whole physical components which avoid `J`, have at most `m₁` members and speeds at most `2L²`, missing at most `Λ P` labels. -/
structure IsList (Λ : ℝ) (m₁ : ℕ) (S : Finset (Fin N)) : Prop where
  closed : ∀ i ∈ S, I.comp Z i ⊆ S
  avoid : Disjoint S I.J
  bounded : ∀ i ∈ S, (I.comp Z i).card ≤ m₁
  speed : ∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2
  missing : (Sᶜ.card : ℝ) ≤ Λ * I.P

/-- The start and the end of the step in the forward (`back = false`) or the backward direction. -/
def from' (back : Bool) : ℝ := if back then I.b else I.a
def to' (back : Bool) : ℝ := if back then I.a else I.b

/-- The Vlasov array issued from the start of the step in the given direction. -/
def ref (back : Bool) (u : ℝ) (i : Fin N) : Phase := E.bar Z (I.from' back) u i

/-- `e_i(t) = (h⁻¹(X_i - \bar X_i), V_i - \bar V_i)(t)`. -/
noncomputable def dev (back : Bool) (t : ℝ) (i : Fin N) : Phase :=
  (I.h⁻¹ • ((Z t i).1 - (I.ref E Z back t i).1), (Z t i).2 - (I.ref E Z back t i).2)

/-- The impulse `A_{ik}` on the reference array, over the whole step. -/
noncomputable def imp (back : Bool) (i k : Fin N) : Phase :=
  impulseVec I.h (I.from' back) (I.to' back) fun u =>
    charge N • E.K N ((I.ref E Z back u i).1 - (I.ref E Z back u k).1) - ((N : ℝ) - 1)⁻¹ • ChaosF.E E.f u (I.ref E Z back u i).1

/-- `R_i = |e_i - ∑_{k ≠ i} A_{ik}|` at the end of the step. -/
noncomputable def err (back : Bool) (i : Fin N) : ℝ :=
  ‖I.dev E Z back (I.to' back) i - ∑ k ∈ Finset.univ.erase i, I.imp E Z back i k‖

/-- The time integral over the step of `q ∑_{i<j ∈ S} H_u(K)°(z_i(u), z_j(u))`. -/
noncomputable def work (K : Pos → Pos) (S : Finset (Fin N)) (z : ℝ → Config N) : ℝ :=
  ∫ u in I.a..I.b, charge N * pairSum S (centredS E.s E.f K u) (z u)

end Step

namespace Run
variable {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ)

/-- The step `j` of the uniform partition into intervals of length `l`, relative to the fixed set of its block, with the contact radius `d`; the allowance is `P_I = p + m_I`. -/
noncomputable def bare (l h d : ℝ) (j : ℕ) : Step N where
  a := startOf l j
  b := endOf l te j
  h := h
  d := d
  J := R.U E Z te ⌊startOf l j / blockLen E.T N⌋₊
  P := 0

/-- The inner step number `j`. -/
noncomputable def inner (j : ℕ) : Step N :=
  let I := R.bare E Z te (innerLen E.T N) (scH N) (scd N) j
  { I with P := likelihoodScale N + (I.touched Z).card }

end Run

/-! ## The scales of the steps -/

/-- `h_c = min(h, D W^{-2/3})`, `h_c' = D w^{-2/3}` with `w = W N^{-28314 η}`. -/
noncomputable def hc (h : ℝ) (N : ℕ) : ℝ := min h (scD N * scW N ^ (-(2 / 3 : ℝ)))
noncomputable def hc' (N : ℕ) : ℝ := scD N * powScale (-108590) N ^ (-(2 / 3 : ℝ))
noncomputable def muPlus (h : ℝ) (N : ℕ) : ℝ := 1 + h / hc h N
noncomputable def pPlus (h : ℝ) (N : ℕ) : ℝ := likelihoodScale N * muPlus h N

/-- `a₀ = D p^{1/3} + q/d²`, `Ω`, `C_+` for `h, d`. -/
noncomputable def a0 (d : ℝ) (N : ℕ) : ℝ := scD N * likelihoodScale N ^ (1 / 3 : ℝ) + charge N / d ^ 2
noncomputable def Omega (ε h : ℝ) (N : ℕ) : ℝ := 1 + (h ^ 5 * charge N ^ 2 / (likelihoodScale N * ε ^ 6)) ^ (1 / 4 : ℝ)
noncomputable def CPlus (ε h d : ℝ) (N : ℕ) : ℝ := Real.sqrt (N * h ^ 3) + likelihoodScale N * Omega ε h N * (a0 d N + h)

/-! ## The splitting of the force -/

/-- `\widetilde K_ρ`: smooth, odd, radial, equal to the Coulomb force outside `ρ`, with the bounds `|∇^j \widetilde K_ρ| ≤ B_j (ρ+|x|)^{-2-j}`, and `K_ε - \widetilde K_ρ` has vanishing moments
of the orders `0 ≤ j < 8`. -/
structure IsSmoothed (B : ℕ → ℝ) (Kε : Pos → Pos) (ρ : ℝ) (Kt : Pos → Pos) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Kt
  radial : ∃ g : ℝ → ℝ, ∀ x, Kt x = g ‖x‖ • x
  outside : ∀ x, ρ ≤ ‖x‖ → Kt x = CoulombCutoff.coulombKernel 1 x
  bounds : ∀ (j : ℕ) x, ‖iteratedFDeriv ℝ j Kt x‖ ≤ B j * (ρ + ‖x‖) ^ (-(2 + (j : ℝ)))
  moments : ∀ j < 8, ∀ w : Fin j → Pos, ∫ x, (∏ i, inner ℝ (w i) x) • (Kε x - Kt x) = 0

/-- `K^R = χ(|·|/R) K_ε`, `R = τ`; `K^mid = χ(|·|/R) \widetilde K_ρ`; the fine difference `K_ε - \widetilde K_ρ` (supported in `B_ρ`). -/
noncomputable def nearK (E : Env) (χ : ℝ → ℝ) (N : ℕ) : Pos → Pos := radialForce χ (E.K N) (scTau N)
noncomputable def midK (χ : ℝ → ℝ) (Kt : Pos → Pos) (N : ℕ) : Pos → Pos := radialForce χ Kt (scTau N)
noncomputable def fineK (E : Env) (Kt : Pos → Pos) (N : ℕ) : Pos → Pos := fun x => E.K N x - Kt x

/-- The score work inside the fixed set `𝓤` of the block `l`: `∫ ∑_{i<i' ∈ 𝓤} F_{ii'} n_{ii'}·(A(Z_i) - A(Z_{i'}))`. -/
noncomputable def Run.scoreWork {N : ℕ} (R : Run N) (E : Env) (Z : ℝ → Config N) (te : ℝ) (l : ℕ) : ℝ :=
  ∫ u in (startOf (blockLen E.T N) l)..(endOf (blockLen E.T N) te l), charge N * pairSum (R.U E Z te l) (pairS E.s (E.K N) u) (Z u)

end ChaosF
