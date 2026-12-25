module

public import ChaosF.Section3.Proofs.MxCnt
public import ChaosF.Section3.Proofs.MxPath
public import ChaosF.Section3.Proofs.MxJ
public import ChaosF.Section3.Proofs.MkDataA
public import ChaosF.Section3.WorkUnif
public import ChaosF.Section3.Proofs.MxBalA2a
public import ChaosF.Section3.Proofs.MxG1C2

/-! # Part F, Section 3: `mixed_impulse`, the data of one application and the statements of the analytic steps (prefix `mx_`, `mxd_`)

One application: a block `D`, a history `H`, a prefix `(n,t)`, a class `κ`, stops `σ j` (not later than the entry, the first marking and `t`),
and the speed weight: `res = true` is the speed restricted version (`vs = 1/U_c(g)`), `res = false` the unrestricted one (`vs = 0`).
Sources: the labels of class `κ` outside `O`, moving along the continued paths `mx_X`; targets: the current particles.

* `mxd_PermStmt`: the permanent test;  * `mxd_AddStmt`: the additional test;  * `mxd_AnnStmt`: the annular term;
* `mxd_IntStmt`: integrability of the two quantities.
The final assembly `mixed_impulse_of` (file `MxFinal`) uses exactly these four. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The parameters of one application. -/
structure mx_Par (N : ℕ) where
  D : Block N
  H : Entries N
  n : ℕ
  t : ℝ
  κ : Cls
  σ : Fin N → ℝ
  g : ℝ
  res : Bool

namespace mx_Par

variable {N : ℕ} (x : mx_Par N)

/-- The inverse speed of the weight: `1/U_c(g)` on the restricted version, else `0`. -/
noncomputable def vs : ℝ := if x.res then (Entries.Uc N false x.g)⁻¹ else 0
/-- The sources: the labels of the class outside the omitted set. -/
noncomputable def J : Finset (Fin N) := Finset.univ.filter fun j => x.D.kind j = x.κ ∧ j ∉ x.D.O
/-- The fixed set of the work estimates. -/
noncomputable def A : Finset (Fin N) := x.H.before x.D x.n
/-- The current particles. -/
noncomputable def B (u : ℝ) : Finset (Fin N) := Sparse.members x.A (x.H.entry x.D) u
/-- The source paths (constant for negative times). -/
noncomputable def X (j : Fin N) (u : ℝ) : Pos := mx_X x.D (x.σ j) j (max u 0)
noncomputable def V (j : Fin N) (u : ℝ) : Pos := (x.D.bar (max u 0) j).2
/-- Relative position and velocity of the particle `i` with respect to the source `j`. -/
noncomputable def xr (u : ℝ) (i j : Fin N) : Pos := (x.D.γ u i).1 - x.X j u
noncomputable def vr (u : ℝ) (i j : Fin N) : Pos := (x.D.γ u i).2 - x.V j u
/-- The temporary scales. -/
noncomputable def hh (_x : mx_Par N) : ℝ := mx_hh N _x.κ
noncomputable def A0 (_x : mx_Par N) : ℝ := mx_A0 N _x.κ
noncomputable def bb (_x : mx_Par N) : ℝ := mx_bcl N _x.κ
/-- `s² = q/ε`. -/
noncomputable def s2 : ℝ := charge N / x.D.ε
noncomputable def pwv (v : Pos) : ℝ := mx_pw x.hh x.A0 x.bb (sc eW N) v
noncomputable def Gam (M : ℕ) (v : Pos) : ℝ := mx_Gam x.vs (sc eW N) M v
/-- The first marking of `j` (or `t`). -/
noncomputable def tau (j : Fin N) : ℝ := sInf ({x.t} ∪ {u | 0 ≤ u ∧ u ≤ x.t ∧ x.H.Marked x.D x.n u j})
/-- `k Hs s² / h₀`, the size of every admissible term. -/
noncomputable def Zz : ℝ := x.D.k * sc eH N * x.s2 / x.hh

/-- The summand of `𝒬_*`: `s² Γ |v|² c_W/(ε+|x|)` in the inner ball. -/
noncomputable def qs (M : ℕ) (u : ℝ) (i j : Fin N) : ℝ :=
  x.s2 * x.Gam M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 * mx_c (sc eW N) (x.vr u i j) / (x.D.ε + ‖x.xr u i j‖) *
    (if ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j) then 1 else 0)

/-- `χ(v/W) Γ (c_{Wr} - c_W)` (the `mx_F2` of the additional test). -/
noncomputable def F2 (M : ℕ) (v : Pos) : ℝ :=
  mx_h (‖v‖ ^ 2 / (sc eW N) ^ 2) * x.Gam M v * (mx_c (sc eWr N) v - mx_c (sc eW N) v)

/-- The summand of `𝒬_e`: the unmarked sources only. -/
noncomputable def qe (M : ℕ) (u : ℝ) (i j : Fin N) : ℝ :=
  if u < x.tau j then
    x.s2 * x.F2 M (x.vr u i j) * ‖x.vr u i j‖ ^ 2 / (x.D.ε + ‖x.xr u i j‖) *
      (if ‖x.xr u i j‖ ≤ x.pwv (x.vr u i j) then 1 else 0)
  else 0

/-- The summand of the annular term. -/
noncomputable def qa (M : ℕ) (u : ℝ) (i j : Fin N) : ℝ :=
  x.s2 * x.Gam M (x.vr u i j) / x.pwv (x.vr u i j) *
    (if x.pwv (x.vr u i j) ≤ ‖x.xr u i j‖ ∧ ‖x.xr u i j‖ ≤ 2 * x.pwv (x.vr u i j) then 1 else 0)

/-- The sum over current particles and sources. -/
noncomputable def Sm (q : ℝ → Fin N → Fin N → ℝ) (u : ℝ) : ℝ := ∑ i ∈ x.B u, ∑ j ∈ x.J, q u i j
noncomputable def Qs (M : ℕ) : ℝ := ∫ u in (0 : ℝ)..x.t, x.Sm (x.qs M) u
noncomputable def Qe (M : ℕ) : ℝ := ∫ u in (0 : ℝ)..x.t, x.Sm (x.qe M) u
noncomputable def Ann (M : ℕ) : ℝ := ∫ u in (0 : ℝ)..x.t, x.Sm (x.qa M) u

end mx_Par

/-- The deterministic facts of one application. -/
structure mx_Hyp (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (x : mx_Par N) : Prop where
  ready : x.D.Ready T pad Cf cf m₀ m₁ K CR f
  zeta : x.D.ζ = ζ
  hist : x.H.IsHistory x.D
  pref : x.H.Prefix x.D x.n x.t
  tpos : 0 < x.t
  level : IsLevel N x.g ∧ cStar ≤ x.g
  res_prim : x.res = true → x.κ = .primary
  sig : ∀ j, 0 ≤ x.σ j ∧ x.σ j ≤ x.t
  sig_entry : ∀ j, x.σ j ≤ x.H.entry x.D j
  sig_mark : ∀ j, x.σ j ≤ x.tau j
  pos : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ∀ U : ℝ, 0 < U → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) →
    ‖(x.D.γ (min u (x.σ j)) j).1 - (x.D.bar (min u (x.σ j)) j).1‖ ≤ mx_width N x.κ U
  vel : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, u ≤ x.σ j → ‖(x.D.γ u j).2 - (x.D.bar u j).2‖ ≤ guard N x.κ
  posg : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, u ≤ x.σ j → ‖(x.D.γ u j).1 - (x.D.bar u j).1‖ ≤ 2 * sc eH N * guard N x.κ
  enc : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, u < x.σ j → ∀ i ∈ x.H.cur x.D u,
    ‖(x.D.γ u i).1 - (x.D.γ u j).1‖ ≤ 10 * sc ehe N → sc eWr N < ‖(x.D.γ u i).2 - (x.D.γ u j).2‖
  cur : ∀ u ∈ Ico 0 x.t, x.B u = x.H.cur x.D u
  acc_ref : ∀ j, ∀ u ∈ Icc 0 x.t, ‖E f (x.D.t₀ + u) (x.D.bar u j).1‖ ≤ CE
  data : Work.Data ζ ⟨sc eW N, x.D.ε, x.D.k, 2 * sc eH N * sc eW N / x.D.ε, 0⟩ (1 / 100000) C₀ 3 x.A (x.H.entry x.D) x.D.γ x.t
  ext : ∫ u in (0 : ℝ)..x.t, ∑ i ∈ x.B u, ‖Work.acc ζ x.D.ε (x.B u) (x.D.γ u) i‖ ≤ C₀ * x.D.k * sc eH N

/-- The common quantifiers of the analytic statements: the constants depend on the data of the block problem, on the bounds `CE`, `C₀` and on the
exponent `M` of the speed weight (large), and not on `N`, `f` or the application. -/
def mxd_Forall (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (P : ∀ N : ℕ, mx_Par N → ℕ → ℝ → ℝ → ℕ → Prop) : Prop :=
  ∀ CE C₀ : ℝ, 0 < CE → 0 < C₀ → ∀ M : ℕ, 10 ^ 7 ≤ M → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ p N₀ : ℕ,
    ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      P N x M C c p

/-- **The permanent test.** -/
def mxd_PermStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C c p =>
    x.Qs M ≤ C * logScale N ^ p * (x.Zz + x.Ann M) + (N : ℝ) ^ (-c) * x.Qs M

/-- **The additional test**, with the sources not yet marked. -/
def mxd_AddStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C c p =>
    x.Qe M ≤ C * logScale N ^ p * x.Zz + (N : ℝ) ^ (-c) * (x.Qs M + x.Qe M)

/-- **The annular term.** -/
def mxd_AnnStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C _c p => x.Ann M ≤ C * logScale N ^ p * x.Zz

/-- **Integrability**, source by source, of the integrands of the three quantities. -/
def mxd_IntStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun _ x M _ _ _ => ∀ j ∈ x.J,
    IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qs M u i j) volume 0 x.t ∧
      IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qe M u i j) volume 0 x.t ∧
      IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qa M u i j) volume 0 x.t

/-! ## Intermediate statements (the pieces) -/

namespace mx_Par

variable {N : ℕ} (x : mx_Par N)

/-- The reference path of a source (constant for negative times). -/
noncomputable def Xb (j : Fin N) (u : ℝ) : Pos := (x.D.bar (max u 0) j).1
/-- The permanent test `g_*`: the sum of `mx_gs` over all sources, never removed. -/
noncomputable def gP (M : ℕ) : ℝ → Phase → ℝ :=
  mx_fam x.J (fun z => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) (fun _ => x.t) x.X x.V
/-- The full difference of the velocity gradients of a test against the pair force, over the current pairs
(`Work.Zv` plus the spatial part). -/
noncomputable def pairDiff (g : ℝ → Phase → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
    (Work.Ag g u (x.D.γ u i).1 (x.D.γ u i).2 - Work.Ag g u (x.D.γ u l).1 (x.D.γ u l).2)
      (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))
/-- The spatial part of `pairDiff`. -/
noncomputable def spaceDiff (g : ℝ → Phase → ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
    (Work.Ag g u (x.D.γ u i).1 (x.D.γ u i).2 - Work.Ag g u (x.D.γ u l).1 (x.D.γ u i).2)
      (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1))
/-- The data of the work estimates. -/
noncomputable def pars : Work.Pars := ⟨sc eW N, x.D.ε, x.D.k, 2 * sc eH N * sc eW N / x.D.ε, 0⟩

end mx_Par

/-- **Count of the sources at a point**, with the weight (`ay:pos`, `groups:tracks`). -/
def mxd_SumStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C _c p => ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
    ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (q.2 - x.V j u) else 0)
      ≤ C * logScale N ^ p

/-- **Occupation next to an unmarked source** (`ad:active`): `K_u(z_e) ≲ U` and `#{f : u_ef ≤ U} ≲ n(U)`. -/
def mxd_OccStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x _M C _c p => ∀ u ∈ Ico 0 x.t, ∀ e ∈ x.B u, ∀ j ∈ x.J, u < x.tau j →
    ∀ U : ℝ, sc eWr N ≤ U → U ≤ 8 * sc eW N → ‖x.vr u e j‖ ≤ U → ‖x.xr u e j‖ ≤ sc eH N * U →
      Sparse.level x.D.par x.A (x.H.entry x.D) x.D.γ u (Sparse.mark x.D.par.H 0 u (x.D.γ u e)) ≤ C * U ∧
      ((x.A.filter fun f => Sparse.relSize x.D.par.H (x.D.γ u e) (x.D.γ u f) ≤ U).card : ℝ) ≤
        C * logScale N ^ p * x.D.par.crowd N U

/-- Permanent test, the balance: transport, endpoints, reference acceleration, exterior forces. -/
def mxd_PermAStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C _c p =>
    x.Qs M ≤ C * logScale N ^ p * (x.Zz + x.Ann M) - C * ∫ u in (0 : ℝ)..x.t, x.pairDiff (x.gP M) u

/-- Permanent test, the spatial part of the internal forces (`ay:abs`). -/
def mxd_PermBStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M _C c _p =>
    IntervalIntegrable (x.spaceDiff (x.gP M)) volume 0 x.t ∧
    -(∫ u in (0 : ℝ)..x.t, x.spaceDiff (x.gP M) u) ≤ (N : ℝ) ^ (-c) * (x.Qs M + x.Zz)

/-- Permanent test, the velocity part (`sel:signed`); `pairDiff - spaceDiff` is the integrand of `Work.Zv`. -/
def mxd_PermCStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C c p =>
    IntervalIntegrable (fun u => x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u) volume 0 x.t ∧
    |∫ u in (0 : ℝ)..x.t, (x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u)| ≤
      C * logScale N ^ p * x.Zz + (N : ℝ) ^ (-c) * (x.Qs M + x.Zz)

/-- The annular term at one dyadic speed `U` with `B' = 2 width(U) < h₀/1000`, along the reference paths. -/
def mxd_AnnLevelStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x _M C _c p => ∀ l : ℕ, let U := 2 ^ l * sc eWr N
    U ≤ (N : ℝ) ^ 5 → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) → 2000 * mx_width N x.κ U < x.hh →
      (∫ u in (0 : ℝ)..x.t, x.Sm (fun u i j => x.s2 / (2 * mx_width N x.κ U) *
        (if ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧ U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U then 1 else 0)) u)
        ≤ C * logScale N ^ p * x.Zz

end ChaosF.Proofs
