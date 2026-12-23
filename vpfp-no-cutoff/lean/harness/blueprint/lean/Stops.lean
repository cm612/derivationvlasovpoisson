import Hierarchy
import VPFPChaos.Stops.AngularDefs
import VPFPChaos.Setting.SecondaryStatements
import VPFPChaos.Infra.Wiener.MaxBound

/-! Blueprint statements for STOPS.md (all proofs `sorry`). Imports the scratch files `Dynkin`, `Hierarchy`. -/

open MeasureTheory ProbabilityTheory CoulombCutoff Filter Topology Set
open scoped NNReal ENNReal

set_option warn.classDefReducibility false

namespace VPFPChaos.Blueprint.Stops
open VPFPChaos.Blueprint VPFPChaos.Blueprint.Hier

/-! ## 0. Exit sets, the data of the estimates, weighted exit masses -/

section defs

/-- Two particles at distance `≤ r` (modulo the lattice). -/
def BadR (G : Geometry) (N : ℕ) (r : ℝ) (z : Config N) : Prop :=
  ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ r

/-- A speed `|V_i| ≥ M √L`, in the original velocities `V = V' - B_0`. -/
def BadV (G : Geometry) (N : ℕ) (M : ℝ) (B0 : Pos) (z : Config N) : Prop :=
  ∃ i, M * Real.sqrt (Lg N) ≤ ‖(z i).2 - B0eff G B0‖

/-- A row sum `Q_i ≥ A`. -/
def BadQ (G : Geometry) (N : ℕ) (A : ℝ) (z : Config N) : Prop :=
  ∃ i, A ≤ Qi G N z i

/-- Two neighbours of one particle within `R`: the matching condition fails. -/
def BadM (G : Geometry) (N : ℕ) (z : Config N) : Prop :=
  ∃ i j j', j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧ rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N

/-- `Good` is the complement of the union of the four closed bad sets: so the first exit from `Good` is of (at least) one kind. -/
theorem good_iff_not_bad (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) (z : Config N) :
    Good ε G N M A B0 z ↔
      ¬ (BadR G N (rStarE N ε) z ∨ BadV G N M B0 z ∨ BadQ G N A z ∨ BadM G N z) := by sorry

/-- The set `𝒜_k` of the paper (L527-529): among the first `k` labels, `r_ij > r_*`, the edges of length `≤ R` form a matching,
and `N^{-1} ∑_{j ≤ k} Q(r_ij) < A` for each `i ≤ k`. -/
def Aset (ε : ℝ) (G : Geometry) (N : ℕ) (A : ℝ) (k : ℕ) : Set (Fin k → Phase) :=
  {z | (∀ i j, i ≠ j → rStarE N ε < rd G (z i).1 (z j).1) ∧
    (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N)) ∧
    (∀ i : Fin k, (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd G (z i).1 (z j).1) < A)}

/-- Translation of all positions by `a` (velocities unchanged). -/
def translate {k : ℕ} (a : Pos) (z : Fin k → Phase) : Fin k → Phase := fun l => ((z l).1 + a, (z l).2)

/-- Common shift of all positions by `a` and of all velocities by `b`. -/
def shift {k : ℕ} (a b : Pos) (z : Fin k → Phase) : Fin k → Phase := fun l => ((z l).1 + a, (z l).2 + b)

/-- The free weight `ω^{-1/(p-1)} e^{-(λ_0/2)|v|²/(p-1)}` (`p = 256`), the integrand of the dual bound once the potential is removed:
`ω(x_1)` on `ℝ³`, `∏ω(x_i)` on the torus (`omegaFac`). -/
noncomputable def freeW (G : Geometry) (l0 : ℝ) {k : ℕ} (hk : 0 < k) (z : Fin k → Phase) : ℝ :=
  (omegaFac G hk z) ^ (-(1 / 255 : ℝ)) * Real.exp (-(l0 / 2) * ∑ i, ‖(z i).2‖ ^ 2 / 255)

/-- **All the data of an exit estimate** (everything a lemma of this blueprint quantifies over, bundled): the interaction `I` is fixed;
`N`, the initial density `f_in` (`IsInitialDensity`), the ball radius `ρ_0` of the truncation, the parameters `A_0, A, M, C_s, λ_0, κ`, the horizon `T`,
a regularised kernel `K̃` (`ρ = r_*/2`), a Wiener measure `W`, the regularised process `Z_r` from the marks `ν = nuH(f_in^{⊗N}|_{B_{ρ_0}})`,
and the **conclusion of `prop_weights`** (`hY`, `hJ`): `Y_k(t) ≤ C_0^k` for `k ≤ N`, `t ≤ T`, and the flux bound. -/
structure ExitData (I : Interaction) where
  N : ℕ
  [hN : NeZero N]
  α : ℝ
  Mα : ℝ
  Λ : ℝ
  fIn : Phase → ℝ
  ρ0 : ℝ
  A0 : ℝ
  A : ℝ
  M : ℝ
  Cs : ℝ
  l0 : ℝ
  κ : ℝ
  C0 : ℝ
  CA : ℝ
  T : ℝ≥0
  Kt : Pos → Pos
  W : Measure C(ℝ≥0, Pos)
  Zr : ℝ≥0 → Samp (UH N) N → Config N
  hα : 0 < α
  hf : IsInitialDensity I.geom α Mα Λ fIn
  hl0 : 0 < l0
  h4l0 : 4 * l0 < α
  h2c : 2 * I.c * l0 ≤ 1
  hκ : 0 ≤ κ
  hCs : 0 ≤ Cs
  hT : (T : ℝ) * κ ≤ Real.log 2
  hC0 : 1 ≤ C0
  hCA : 0 ≤ CA
  hA : A0 < A
  hM : 1 ≤ M
  hK : RegKernel I (rStarE N I.ε / 2) Kt
  hW : IsWienerMeasure W
  hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ
    (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr
  hY : ∀ t : ℝ≥0, t ≤ T → ∀ (k : ℕ) (hk : 0 < k) (hkN : k ≤ N),
    Ynorm I N hk l0 κ t
      (muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
      ≤ ENNReal.ofReal (C0 ^ k)
  hJ : ∀ t : ℝ≥0, t ≤ T → ∀ (k : ℕ) (hk : 0 < k) (hlt : k < N) (i : Fin k),
    LpW I N hk l0 κ t (Jflux I N k i
      (muK I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
      ≤ ENNReal.ofReal (CA * C0 ^ (k + 1))

namespace ExitData
variable {I : Interaction} (D : ExitData I)

instance : NeZero D.N := D.hN

/-- The law of the marks. -/
noncomputable def ν : Measure (UH D.N) := nuH I D.N (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn) D.ρ0

instance : IsFiniteMeasure D.ν := by sorry

/-- The sampling measure `ν ⊗ W^{⊗N}`. -/
noncomputable def P : Measure (Samp (UH D.N) D.N) := Pr D.ν D.W

/-- The stop `ζ_1`. -/
noncomputable def z1 : Samp (UH D.N) D.N → ℝ≥0∞ := zeta1 I.ε D.A0 D.A D.M I.geom D.Zr

/-- The weight `e^{-A_t}` of survival of the clock. -/
noncomputable def surv (t : ℝ≥0) (p : Samp (UH D.N) D.N) : ℝ :=
  Real.exp (-Aint I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p)

/-- The measure `g_k(t) dz` of `HIERARCHY`. -/
noncomputable def mu {k : ℕ} (hk : k ≤ D.N) (t : ℝ≥0) : Measure (Fin k → Phase) :=
  muK I.ε D.A0 D.A D.M D.Cs I.geom D.ν D.W D.Zr hk t

open Classical in
/-- `E[1_{t<ζ} h(Z_t)]` for the full configuration (clock averaged out): `∫ 1_{t<ζ_1} e^{-A_t} h(Z_t) d(ν ⊗ W)`. -/
noncomputable def E (t : ℝ≥0) (h : Config D.N → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p, (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) * h (D.Zr t p) else 0) ∂D.P

open Classical in
/-- Weighted mass of the exits at the time `ζ_1 ≤ T` (`ζ_1 = 0` allowed, but not on the initial discard) whose frozen configuration satisfies `Ex`:
`∫ 1_{ζ_1 ≤ T, ¬Disc, Ex(Z_{ζ_1})} e^{-A_{ζ_1}} d(ν ⊗ W)`. This is `P(ζ ≤ T, the exit is of type Ex)` for the full stop `ζ = ζ_1 ∧ clock`. -/
noncomputable def exitMass (Ex : UH D.N → Config D.N → Prop) : ℝ≥0∞ :=
  ∫⁻ p, (if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ Ex p.1 (D.Zr (D.z1 p).toNNReal p)
      then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0) ∂D.P

/-- Mass of the initial discard: `ν{Disc}` (here `ζ_1 = 0`). -/
noncomputable def discMass : ℝ≥0∞ := D.ν {u | Disc I.geom D.N D.A0 u.1}

/-- Mass of the clock ringing before `ζ_1 ∧ T`: `∫ (1 - e^{-A_T}) d(ν ⊗ W)`. -/
noncomputable def clockMass : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (1 - D.surv D.T p) ∂D.P

/-- `P(ζ ≤ T)` for the full stop, as a mass: `ν(univ) - μ^{(N)}_T(univ)`. -/
noncomputable def totalExit : ℝ≥0∞ := D.ν Set.univ - D.mu (le_refl D.N) D.T Set.univ

end ExitData

end defs

/-! ## 1. Reductions (group Q): decomposition of `P(ζ ≤ T)`, the clock, the support, the dual bound -/

section reductions
variable {I : Interaction} (D : ExitData I)

/-- **Decomposition of the exit mass** (paper L527-529 "all exits by time `T`"): `1 - 1_{T<ζ_1} e^{-A_T} = (1 - e^{-A_T}) + 1_{ζ_1 ≤ T} e^{-A_{ζ_1}}`
(the stopped integral), and at `ζ_1 ≤ T` finite the process is in the closed set `¬Good` (continuity and `good_isOpen`), i.e. in one of the four bad sets
(`good_iff_not_bad`); the initial discard is `ζ_1 = 0`. -/
theorem exit_decomposition :
    D.totalExit ≤ D.discMass + D.clockMass +
      (D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) + D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z)
        + D.exitMass (fun _ z => BadQ I.geom D.N D.A z) + D.exitMass (fun _ z => BadM I.geom D.N z)) := by sorry

/-- **Clock mass as a rate integral.** `1 - e^{-A_T} = ∫_0^T c_u 1_{u<ζ_1} e^{-A_u} du` (`A` absolutely continuous), and the integrand is `μ^{(N)}_u`-integrated
(`integral_survMeasure`, `clock_survival`). Here `c = min(W_N, C_* N² L)` as in `cW`. -/
theorem clock_mass_eq :
    D.clockMass = ∫⁻ u in Set.Icc (0 : ℝ) D.T, ∫⁻ z, ENNReal.ofReal (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N))
      ∂(D.mu (le_refl D.N) u.toNNReal) := by sorry

/-- **Clock mass through the pair marginal.** `min(W_N, ·) ≤ W_N = C_* ∑_{i<j} U_ij 1_{r_ij ≤ R}`, and the marginal of the pair `(i,j)` of `μ^{(N)}_u` is, for
every `i ≠ j`, the same as the marginal of `(1,2)` *for the relabelled process in the frame centred at `i`* (relabelling, see `dual_relabel`; the integrand is
translation invariant). With `(N choose 2) ≤ N²/2` terms: `≤ (C_* N²/2) ∫_0^T ∫ U_12 1_{r_12 ≤ R} dμ^{(2)}_u du` *with `μ^{(2)}` replaced by the
expectation `E` of the relabelled version* (all pairs); in the statement we keep the sum over pairs to avoid the relabelling in the *statement*. -/
theorem clock_pair_reduction (hN2 : 2 ≤ D.N) :
    D.clockMass ≤ ∫⁻ u in Set.Icc (0 : ℝ) D.T, ∑ i : Fin D.N, ∑ j : Fin D.N,
      (if i < j then D.E u.toNNReal (fun z => ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0))) else 0) := by sorry

/-- **Support.** The measure `μ^{(k)}_t` is carried by `𝒜_k` (before `ζ_1` the whole configuration is `Good`, and `Q ≥ 0` so partial row sums are
`≤` full row sums). -/
theorem mu_supported {k : ℕ} (hk : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.mu hk t (Aset I.ε I.geom D.N D.A k)ᶜ = 0 := by sorry

/-- `E` for a function of the first `k` labels is the integral against `μ^{(k)}_t` (`integral_survMeasure`, `lintegral_map`). -/
theorem E_eq_mu {k : ℕ} (hk : k ≤ D.N) (t : ℝ≥0) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂(D.mu hk t) = D.E t (fun z => h (fun i => z (Fin.castLE hk i))) := by sorry

/-- **`eq:dual` for any labels (the relabelling lemma, PLAN I6).** For distinct labels `ι(1), …, ι(k)` and `h ≥ 0` measurable and *translation invariant in the positions*
(all our events are: distances, `Q_i`, row sums, velocities in the primed variables),
`E[1_{t<ζ} h(Z_{ι(1)}, …, Z_{ι(k)})] ≤ C_0^{k/p} (∫_{𝒜_k} h^{p'} w_k^{-1/(p-1)})^{1/p'}`, with `p = 256`.
Proof: the datum `ν` is built from `μ_N = f^{⊗N}|_{ball}` symmetric; for `π` with `π(1) = ι(1)` the relabelled datum has the frame centred at `ι(1)`; it differs from the
frame centred at `1` by a translation of all positions (the same marks), under which `Good`, `ζ_1`, `A_t` and `h` are invariant (`frame_shift`); the relabelled
process is the process of the same blueprint for the relabelled data (symmetry of `W^{⊗N}`), so `hY` (hence `Y_k ≤ C_0^k`) and `dual_estimate` apply to it
with `ι(1)` as the first label. -/
theorem dual_relabel {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T)
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z) :
    D.E t (fun z => h (fun l => z (ι l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      (∫⁻ z in Aset I.ε I.geom D.N D.A k, h z ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by sorry

/-- **Removing the potential from the dual weight.** `w_k^{-1/(p-1)} = Ω^{-1/(p-1)} e^{-λH_k/(p-1)}`, `λ ∈ [λ_0/2, λ_0]` (`0 ≤ t ≤ T`, `κT ≤ log 2`), and
`-λH_k ≤ -λ∑|v_i|² + λ B` on a set where `-(2/N)∑_{i<j} g ≤ B`. Hence for `h` vanishing off such a set `S ⊆ 𝒜_k`:
`E[1_{t<ζ} h(Z∘ι)] ≤ C_0^{k/p} e^{λ_0 B/p} (∫ h^{p'} freeW)^{1/p'}`, with `freeW` a Gaussian in the velocities. -/
theorem dual_free_bound {k : ℕ} (hk : 0 < k) (ι : Fin k → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T)
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) (hinv : ∀ a z, h (translate a z) = h z)
    (S : Set (Fin k → Phase)) (hS : S ⊆ Aset I.ε I.geom D.N D.A k) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ S, -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ B)
    (hS0 : ∀ z, z ∉ S → h z = 0) :
    D.E t (fun z => h (fun l => z (ι l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      ENNReal.ofReal (Real.exp (D.l0 * B / 256)) *
      (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z)) ^ (255 / 256 : ℝ) := by sorry

end reductions

/-! ## 2. The potential on the sets of the dual bound (group P, pure analysis) -/

section potential
variable (I : Interaction)

/-- **Lower bound of `g`** (`g_whole`, `g_singular`, `g_periodic`, compactness of the cell): `g(x) ≥ -c/rd(x) - C_g` off the periods (for `ε = 1` even
`g ≥ -C_g`). -/
theorem g_lower_bound : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, x ∉ I.geom.periods →
    -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x ∧ (I.ε = 1 → -Cg ≤ I.g x) := by sorry

/-- **Potential on `𝒜_k`.** On `𝒜_k` (all `r_ij > r_*`, with `r_* = (NL)^{-1}` for `ε = -1`): `-(2/N)∑_{i<j} g ≤ k²(cL + C_g/N)` for `ε = -1`
and `≤ k² C_g/N` for `ε = 1`. -/
theorem potential_on_Aset : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (N : ℕ) [NeZero N] (A : ℝ) (k : ℕ) (z : Fin k → Phase),
    z ∈ Aset I.ε I.geom N A k →
      -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
        (k : ℝ) ^ 2 * ((if I.ε = 1 then 0 else I.c * Lg N) + Cg / N) := by sorry

/-- **Potential on `R`-separated points.** If all `r_ij > R` then `-(2/N)∑_{i<j} g ≤ k²(c/(N R) + C_g/N)` (`≤ o(1)` for `k ≤ log N + 2`, `R = N^{-13/20}`). -/
theorem potential_separated : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (N : ℕ) [NeZero N] (k : ℕ) (z : Fin k → Phase),
    (∀ i j, i ≠ j → Rr N < rd I.geom (z i).1 (z j).1) →
      -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
        (k : ℝ) ^ 2 * (I.c / (N * Rr N) + Cg / N) := by sorry

end potential

/-! ## 3. The initial events (group I) -/

section initial
variable (I : Interaction)

/-- **`eq:iid` and the initial discard** (paper L350-354, L545-560 of `eq:initial`-type bounds): there is `A_0` (depending on `α, M_α, Λ`) such that
`ν{Disc} ≤ C N^{-1/4}`. (a) `Q_i ≥ A_0`: Chernoff for the row sum of `N-1` i.i.d. copies with `Q ≤ N^{3/4}` (`e^u ≤ 1+(e-1)u`, `∫Q(|x-y|)ρ ≲ 1` by Hölder,
`ρ(x) = ∫f dv ≤ C`): `≤ N exp(1-(A_0-C)N^{1/4}) ≲ N^{-10}`. (b) a pair at distance `≤ D²`: `N² C D⁶ ‖ρ‖²_{L²} = O(N^{-1/4})`. -/
theorem initial_discard (α Mα Λ : ℝ) (hα : 0 < α) : ∃ A0m C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    A0m ≤ D.A0 → N0 ≤ D.N → D.discMass ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by sorry

/-- **Initial speeds** (`eq:initial`): `P(|V_i| ≥ M√L) ≤ M_α e^{-αM²L} = M_α N^{-αM²}`; union over `N` labels: `≤ N^{-10}` for `αM² ≥ 11`. -/
theorem initial_speed (α Mα Λ : ℝ) (hα : 0 < α) : ∃ M1 C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    M1 ≤ D.M → N0 ≤ D.N → D.ν {u | BadV I.geom D.N D.M u.2 u.1} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(10 : ℝ))) := by sorry

/-- **Initial matching** (paper "At zero use independence"): `P(∃ i, j ≠ j': r_ij, r_ij' ≤ R) ≤ N³ (C R³)² = C N³ R⁶` (bounded position density `ρ ≤ C`). -/
theorem initial_matching (α Mα Λ : ℝ) (hα : 0 < α) : ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    N0 ≤ D.N → D.ν {u | BadM I.geom D.N u.1} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ 3 * Rr D.N ^ 6) := by sorry

end initial

/-! ## 4. Pathwise and combinatorial lemmas for the mesh arguments (group M) -/

section mesh

/-- `Q(r') ≥ Q(r)/4` when `|r - r'| ≤ R/5`, for `N` large (`(r ∨ D)/(r' ∨ D) ≤ 1 + R/(5D)`, and `R/D = N^{-11/40} → 0`). -/
theorem Qf_move : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → |r - r'| ≤ Rr N / 5 → Qf N r ≤ 4 * Qf N r' := by sorry

variable {I : Interaction} (D : ExitData I)

/-- **Distances move slowly before `ζ_1`.** For `s ≤ t ≤ ζ_1`: `|r_ij(t) - r_ij(s)| ≤ 2 (t - s) M √L` (`|V_i - V_j| < 2M√L` before `ζ_1`, by continuity also at `ζ_1`;
`rd` is 1-Lipschitz, being an `infDist`; the velocity difference is the same in primed and original variables). -/
theorem rd_move : ∀ᵐ p ∂D.P, ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) ≤ D.z1 p → ∀ i j : Fin D.N,
    |rd I.geom (D.Zr t p i).1 (D.Zr t p j).1 - rd I.geom (D.Zr s p i).1 (D.Zr s p j).1| ≤
      2 * ((t : ℝ) - s) * D.M * Real.sqrt (Lg D.N) := by sorry

/-- **Closing the exit at a preceding mesh point (`Q`).** With step `δ = R/(10 M √L)`: if `ζ_1 ∈ (0,T]` and `Q_i ≥ A` at `ζ_1`, there is a mesh point `mδ < ζ_1`,
`m ≤ T/δ`, with `Q_i(mδ) ≥ A/4` (`rd_move`, `Qf_move`; distances change by `≤ R/5`). -/
theorem exitQ_mesh (hN : Classical.choose (Qf_move) ≤ D.N) : ∀ᵐ p ∂D.P, 0 < D.z1 p → D.z1 p ≤ D.T →
    BadQ I.geom D.N D.A (D.Zr (D.z1 p).toNNReal p) →
      ∃ m : ℕ, (m : ℝ) ≤ D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N))) ∧
        ((((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        ∃ i, D.A / 4 ≤ Qi I.geom D.N (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p) i := by sorry

/-- **Closing the exit at a preceding mesh point (matching).** Same mesh: if two neighbours of `i` are within `R` at `ζ_1`, then at the preceding mesh point
`r_ij, r_ij' ≤ R + R/5 ≤ 2R`. -/
theorem exitM_mesh : ∀ᵐ p ∂D.P, 0 < D.z1 p → D.z1 p ≤ D.T → BadM I.geom D.N (D.Zr (D.z1 p).toNNReal p) →
    ∃ m : ℕ, (m : ℝ) ≤ D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N))) ∧
      ((((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
      ∃ i j j' : Fin D.N, j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧
        rd I.geom (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p i).1
          (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p j).1 ≤ 2 * Rr D.N ∧
        rd I.geom (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p i).1
          (D.Zr ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal p j').1 ≤ 2 * Rr D.N := by sorry

/-- **The noise event** (velocity mesh `h = N^{-3}`): all noise increments from the left end of every mesh interval are `< r_0 := 1/(2√σ)`-small, except with probability
`≤ C N^{-10}`. (`wiener_osc_tail_uniform` with `h = N^{-3}`, `r = r_0`: `C e^{-r_0² N³/C}`; union over `N` labels and `T N³` intervals.) -/
theorem noise_event : ∃ C : ℝ, ∀ T0 : ℝ≥0, ∃ N0 : ℕ, ∀ D : ExitData I, D.T ≤ T0 → N0 ≤ D.N →
    D.P {p | ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)} ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(10 : ℝ))) := by sorry

/-- **Closing the exit at a preceding mesh point (speed).** Mesh `δ = N^{-3}`. Outside the noise event, the force is `≤ C(NL)²` before `ζ_1` and the noise increment
`< 1`, so a speed `|V_i| ≥ M√L` at `ζ_1` forces `|V'_i - B_0| ≥ M√L - 3` at the preceding mesh point: stated for the primed velocity `|V'_i| ≥ M√L - 4` (`|B_0| ≤ 1`). -/
theorem exitV_mesh : ∃ N0 : ℕ, ∀ T0 : ℝ≥0, ∀ D : ExitData I, D.T ≤ T0 → N0 ≤ D.N →
    ∀ᵐ p ∂D.P, ¬ (∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)) →
      0 < D.z1 p → D.z1 p ≤ D.T → BadV I.geom D.N D.M p.1.2 (D.Zr (D.z1 p).toNNReal p) →
      ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
        ((((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        D.M * Real.sqrt (Lg D.N) - 4 ≤ ‖(D.Zr (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) p i).2‖ := by sorry

/-- **Greedy ordered choices** (the combinatorial step of the `Q`-exit, paper L535-541): if `q ≥ 0`, `∑ q ≥ η`, and after any prefix of fewer than `l` choices the excluded
set `E(prefix)` has `q`-mass `≤ η`, then the sum over admissible ordered `l`-tuples of `∏ q(j_s)` is `≥ (∑ q - η)^l`. Induction on `l` (peel the first choice). -/
theorem ordered_sum_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (hq : ∀ j, 0 ≤ q j) (l : ℕ) (E : List ι → Finset ι)
    (η : ℝ) (hη : η ≤ ∑ j, q j) (hE : ∀ pre : List ι, pre.length < l → ∑ j ∈ E pre, q j ≤ η) :
    (∑ j, q j - η) ^ l ≤ ∑ tup : Fin l → ι, (if ∀ s : Fin l, tup s ∉ E ((List.ofFn tup).take s) then ∏ s, q (tup s) else 0) := by sorry

end mesh

/-! ## 5. The exit estimates (groups X) -/

section exits
variable {I : Interaction}

/-- **Velocity exit** (paper L546-553). For `M ≥ M_1` (depending on `λ_0` only, through `c_1 = λ_0/(2(p-1))`): the mass of the exits by speed is `≤ C N^{-5}`.
At zero: `initial_speed`. At positive times: outside `noise_event`, `exitV_mesh` gives a label `i` and a mesh point `m ≤ T N³` with `|V'_i| ≥ M√L - 4` and `mδ < ζ_1`;
`dual_free_bound` with `k = 1`, `h = 1_{|v| ≥ M√L - 4}`, `∫ h^{p'}freeW = ∫ω^{-1/(p-1)}dx ∫_{|v| ≥ s}e^{-λ_0|v|²/(2·255)}dv ≲ e^{-c_1 s²}`, `s²≥ M²L/2`: `C N^{-c_1M²/2}` per label and mesh
point, times `N · T N³`: `≤ C N^{4 - c_1 M²/2} ≤ C N^{-5}` for `M² ≥ 18/c_1`. (Translation invariance of `h`: the event only uses velocities, and the frame is irrelevant by `dual_relabel`.) -/
theorem exit_V (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∃ M1 : ℝ, ∀ M : ℝ, M1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by sorry

/-- **`Q`-exit** (paper L531-543). There is `A_1` depending only on `(l0, C0)` (not on `M`, `T`, `A_0`, `κ`, `C_s`) such that for `A ≥ A_1` the mass of the `Q`-exits is `≤ C_M N^{-5}`.
Proof: `exitQ_mesh`; keep terms `r_ij ≤ 1` (lose `≤ 1` since `Q ≤ 1` beyond); choose `l = ⌈L⌉` ordered neighbours (`ordered_sum_lower` with `q_j = Q(r_ij)1_{R<r_ij ≤ 1}/N`,
`E` = `{i, partner of i, earlier choices, their partners}`, each excluded point has `q ≤ D^{-2}/N = N^{-1/4}`, so `η = (2l+2)N^{-1/4}`; `∑ q ≥ A/4 - 1 - (partners) `): so `(A/8)^l ≤ ∑_{tuples} ∏ Q/N`
on the event. Markov, then `dual_free_bound` with `k = l + 1`, all `l+1` points mutually `> R` apart (neighbours `> R` from `i` by matching, from each other by the exclusion of partners),
`potential_separated`: `B ≤ (l+1)² (c/(NR) + C_g/N) = o(1)`; `h = ∏_s Q(r_{i j_s})1_{R<r ≤ 1}` with `i` as origin, `‖Q1_{r ≤ 1}‖_{L^{p'}} ≲ 1` (`2p' < 3`), the normalisation `N^{-l}` against `N^l` choices.
`E[∑ ∏ Q/N] ≤ C_1^{l+1}` with `C_1` independent of `A, M`; hence `P ≤ (8 C_1/A)^l C_1 ≤ N^{-7}` for `A ≥ 8C_1e^8`; union over `N` labels and `T/δ = 10 T M √L/R` mesh points. -/
theorem exit_Q (l0 C0 : ℝ) : ∃ A1 : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → A1 ≤ D.A → N0 ≤ D.N →
      D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by sorry

/-- **Matching exit** (paper L544-548). At zero: `initial_matching`, `C N³R⁶ ≤ C N^{-9/10}`. At positive times: `exitM_mesh`, a triple with two distances `≤ 2R` at a mesh
point; `dual_free_bound` with `k = 3`, `B = k²(cL + C_g/N)` (`potential_on_Aset`; `e^{λ_0B/p} ≤ C N^{c λ_0 · 9 L/ (p L)} `: precisely `exp(l0·B/256) ≤ C N^{9/256}` as `2cl_0 ≤ 1`), `h = 1_{r_ij, r_ij' ≤ 2R}`, `∫ h^{p'} freeW ≲ (R³)^{2}`; i.e. per triple and mesh point
`≲ N^{3/p} R^{2d_0}` with `d_0 = 3(1-1/p)`; union `N³ · T/δ = N³ · 10TM√L/R`: `C_M √L N^{3+3/p} R^{2d_0 - 1} = O(N^{-571/2560})`. -/
theorem exit_M (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadM I.geom D.N z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by sorry

/-- **Clock exit** (paper L549-552): by `clock_mass_eq`, `clock_pair_reduction`, `dual_free_bound` with `k = 2`, `h = r_12^{-1}1_{r_12 ≤ R}` (translation invariant), `B = 4(cL+C_g/N)`, `e^{λ_0B/p} ≤ N^{1/p}`,
`‖h‖_{L^{p'}} = R^{d_0 - 1}` (as `∫_{r ≤ R} r^{-p'} r² dr` converges: `p' < 3`), `T` times `N²` pairs times `C_*`: `C N^{1 + 1/p} R^{d_0 - 1}`, exponent `-0.288 ≤ -1/4`. -/
theorem exit_clock (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∀ T0 : ℝ≥0, ∀ Cs0 : ℝ, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.T ≤ T0 → D.Cs ≤ Cs0 → N0 ≤ D.N →
      D.clockMass ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by sorry

end exits

/-! ## 6. First approach to the singularity (group A: the one analytic input beyond the dual estimate) -/

section first
variable {I : Interaction} (D : ExitData I)

/-- **Stopped-value form of the weak hierarchy** (new, used only here; `hier_weak_ineq` with the restriction `1_{T<ζ_1}` removed). For `ψ ≥ 0` of class `C³_b` on `k = 2` labels,
`E[1_{¬Disc} e^{-A_{T∧ζ_1}} ψ(Z_{T∧ζ_1})] ≤ ∫ψ dμ^{(2)}_0 + ∫_0^T [∫(𝒢^{int}ψ - W_2ψ) dμ^{(2)}_u + ((N-2)/N)∫ ∑_i⟨K(x_i - y), ∇_{v_i}ψ⟩ dμ^{(3)}_u] du`.
Proof: `dynkin_killed` (D8) for the frozen system (`StoppedSys`, `ζ = ζ_1`), killing rate `c = W_N` (`KillRate`): `E[e^{-A_T}ψ(Z_{T∧ζ_1})] = Eψ(Z_0) + E∫_0^T 1_{u<ζ_1}e^{-A_u}(𝓛ψ - cψ)(Z_u)du`
(Itô formula replaced by Dynkin: no martingale is needed); the same splitting `b = b⁰ + ext`, the same exchangeability (`k = 2 < N`), `c ≥ W_2 ≥ 0` and `ψ ≥ 0` as in `hier_weak_ineq`; the difference is that the left side is the
*stopped* value, which is where the exit contributes. -/
theorem hier_stopped_ineq (h2 : 2 ≤ D.N) (h3 : 3 ≤ D.N) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫ p in {p | ¬ Disc I.geom D.N D.A0 (D.Zr 0 p)}, Real.exp (-Aint I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.T p) *
        ψ (Zk I.ε D.A0 D.A D.M I.geom D.Zr h2 D.T p) ∂D.P
      ≤ ∫ z, ψ z ∂(D.mu h2 0) + ∫ u in (0 : ℝ)..(D.T : ℝ),
        ((∫ z, (genK I.σ ψ z (intForce I D.N z) - Wk I.geom D.N 2 D.Cs z * ψ z) ∂(D.mu h2 u.toNNReal))
          + (((D.N : ℝ) - 2) / D.N) * ∫ zyu : Fin 3 → Phase, ∑ i : Fin 2,
              inner ℝ (I.K ((zyu (Fin.castLE (by omega) i)).1 - (zyu (Fin.last 2)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin 2 => zyu (Fin.castLE (by omega) j)) i
                  ((zyu (Fin.castLE (by omega) i)).1, v))) (zyu (Fin.castLE (by omega) i)).2)
              ∂(D.mu h3 u.toNNReal)) := by sorry

/-- **What happens at the first approach** (pathwise, in the paper "If this pair reaches `r_*` at `0 < ζ ≤ T` then `s ≥ 0` by differentiability of `r` and `|u| ≤ 2M√L` by continuity").
If the pair `(i,j)` is at distance `≤ r_*` at `ζ_1 ≤ T` (and no discard), then `0 < ζ_1`; the distance is exactly `r_*`, attained from above: at the lattice representative `z = x_i - x_j - y` of
norm `r_*`, `z · u ≤ 0` (`r(t) ≥ r_*` for `t < ζ_1` and `C¹`: the derivative `z·u/r` at `ζ_1` is `≤ 0`), and `|u| = |V_i - V_j| ≤ 2M√L` (continuity from `|V_i - B_0|, |V_j - B_0| < M√L`).
`N_0` ensures `D² > r_*` (the initial pair distance `> D²`). -/
theorem hit_sign : ∃ N0 : ℕ, ∀ D : ExitData I, N0 ≤ D.N → ∀ᵐ p ∂D.P, D.z1 p ≤ D.T → ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) →
    ∀ i j : Fin D.N, i ≠ j →
      rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 ≤ rStarE D.N I.ε →
      0 < D.z1 p ∧ ∃ y ∈ I.geom.periods,
        ‖(D.Zr (D.z1 p).toNNReal p i).1 - (D.Zr (D.z1 p).toNNReal p j).1 - y‖ = rStarE D.N I.ε ∧
        inner ℝ ((D.Zr (D.z1 p).toNNReal p i).1 - (D.Zr (D.z1 p).toNNReal p j).1 - y)
          ((D.Zr (D.z1 p).toNNReal p i).2 - (D.Zr (D.z1 p).toNNReal p j).2) ≤ 0 ∧
        ‖(D.Zr (D.z1 p).toNNReal p i).2 - (D.Zr (D.z1 p).toNNReal p j).2‖ ≤ 2 * D.M * Real.sqrt (Lg D.N) := by sorry

end first

section firstApproach
variable {I : Interaction}

/-- **Mass of the hits of `r_*` by a given pair (attraction)**: `≤ C e^{4M²} d²`, `d = r_*√L`, uniformly in the pair. Uses `lem:angular` (`AngularStatement`, a hypothesis here; proved in `Stops/Angular*`):
with `Φ` the test function at `λ_0, r_0 = 1/8`, `ψ(z) = Φ(x_i-x_j, v_i-v_j)` (torus: through the nearest lattice representative, `r_0 < 1/4`) modified inside `r < r_*/2`
to be `C³_b` (never visited before `ζ_1`, and at `ζ_1` we have `r ≥ r_*`), `ψ ≥ 0`. By `hit_sign`, `Φ ≥ e^{-4M²}/2` at a hit. So
`(e^{-4M²}/2)·hitMass ≤ E[e^{-A_{ζ_1∧T}}ψ(Z_{ζ_1∧T})]` (other exits: `ψ ≥ 0`), and `hier_stopped_ineq` (relabelled: `dual_relabel`'s argument, `ψ` is translation invariant) bounds the right side by
`∫Φ g_2(0) + ∫_0^T∫((𝒟Φ)_+ g_2 + |∇_uΦ||J|) ≲ d²`: terms `∫Φ g_2(0)`, `∫(𝒟Φ)_+ g_2` by Hölder against `‖·‖_*` (`dual_estimate`, `‖Φ‖_*, ‖(𝒟Φ)_+‖_* ≲ d²`, `ŵ ≲ w_2`),
and `∫|∇_uΦ||J| ≤ ‖∇_uΦ‖_* ‖J‖_{L^p(w_2)}` with `‖J‖^p_{L^p(w_2)} ≤ C_A C_0^3` (`hJ`-type bound: `Jflux` bound of `prop_weights`), on the torus with the regular part of the mutual
acceleration added to `J`. The drift terms `-W_2ψ ≤ 0`. -/
theorem first_approach_pair (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → ∀ ι : Fin 2 → Fin D.N, Function.Injective ι →
        D.exitMass (fun _ z => rd I.geom (z (ι 0)).1 (z (ι 1)).1 ≤ rStarE D.N I.ε) ≤
          ENNReal.ofReal (C * Real.exp (4 * M ^ 2) * dStar D.N ^ 2) := by sorry

/-- **`R`-exit, attraction** (eq:survive): union over the `N²` pairs, `N² d² = N² r_*² L = 1/L`: mass `≤ C e^{4M²}/log N`. -/
theorem exit_R_attractive (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤
        ENNReal.ofReal (C * Real.exp (4 * M ^ 2) / Lg D.N) := by sorry

/-- **`R`-exit, repulsion** (`rem:rep`): with `r_* = (NL²)^{-1}` (`rStarE`), `r_ij(0) > D² > 2 r_*` after the discard, a hit needs the pair to spend time `≥ r_*/(2M√L)` in `r ∈ [r_*, 2r_*]` before `ζ_1`
(speeds `< M√L` before the exit, relative speed `< 2M√L`). Markov: `P ≤ (2M√L/r_*) E∫_0^{T∧ζ}1_{r_12 ∈ [r_*,2r_*]}dt`; `dual_free_bound` with `k = 2` (the repulsive potential only improves it: `g ≥ 0` up to `C_g`, in fact the weight carries
`e^{-λ a/(255 r)}`, with `a/r ≥ cL²` for `r ≤ 2r_*`, `e^{-c' L²}`), `‖h‖ ≲ r_*^{d_0}`: per pair `≲ C √L r_*^{d_0-1} e^{-c'L²}`, times `N²` pairs: super-polynomially small. -/
theorem exit_R_repulsive (hε : I.ε = 1) (l0 C0 : ℝ) :
    ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by sorry

end firstApproach

/-! ## 7. Total exit probability and the link with the particle system (group A) -/

section total
variable {I : Interaction}

/-- **`P(ζ ≤ T)`** (eq:survive and the auxiliary exits): choose `A_0` (`initial_discard`), then `M ≥ M_1` (`exit_V`, `initial_speed`), then `A ≥ A_1` (`exit_Q`); with the horizon `T` (from `prop_weights`)
the total exit mass is `≤ C q_N`, `q_N = failureRate I N` (`1/log N` for `ε = -1`, `N^{-1/5}` for `ε = 1`). Adds `exit_decomposition`, `initial_discard` (`N^{-1/4}`), `exit_clock` (`N^{-1/4}`),
`exit_V` (`N^{-5}`), `exit_Q` (`N^{-5}`), `exit_M` (`N^{-1/5}`), `exit_R_attractive` (`1/log N`) or `exit_R_repulsive` (`N^{-1/5}`).
The two initial contributions `initial_speed` (`N^{-10}`), `initial_matching` are included in `exit_V`, `exit_M`. -/
theorem exit_total (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ A0m : ℝ, ∀ l0 C0 : ℝ, ∃ A1 M1 : ℝ, ∀ M : ℝ, max M1 1 ≤ M → ∀ (CA : ℝ) (T0 : ℝ≥0) (Cs0 : ℝ), ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I,
      D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 → D.Cs ≤ Cs0 →
        A0m ≤ D.A0 → A1 ≤ D.A → N0 ≤ D.N →
        D.totalExit ≤ ENNReal.ofReal (C * failureRate I D.N) := by sorry

/-- The full stop `ζ = ζ_1 ∧ (clock)`: the clock rings at the first `t` with `A_t ≥ e`, `e ~ Exp(1)` the independent mark. -/
noncomputable def zetaFull (D : ExitData I) (q : Samp (UH D.N × ℝ) D.N) : ℝ≥0∞ :=
  min (D.z1 (q.1.1, q.2)) (⨅ (t : ℝ≥0) (_ : q.1.2 ≤ Aint I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t (q.1.1, q.2)), (t : ℝ≥0∞))

/-- `totalExit` is `P(ζ ≤ T)` for the full stop: `P(ζ > T) = E[1_{T<ζ_1}e^{-A_T}]` (`clock_survival`; the law of the clock mark is `Exp(1)`; `ν` is finite: apply `clock_survival` to `ν/ν(univ)`). -/
theorem totalExit_eq (D : ExitData I) :
    D.totalExit = (Pr (N := D.N) (D.ν.prod (ProbabilityTheory.expMeasure 1)) D.W) {q | zetaFull D q ≤ (D.T : ℝ≥0∞)} := by sorry

/-- The stop `ζ_1` never exceeds the lifetime of the particle system (hence `ξ_N ≥ ζ_1 ≥ ζ` and `P(ξ_N ≤ T) ≤ P(ζ ≤ T)`): while `t < ζ_1`, `Good ⇒ r_ij > r_* > ρ = r_*/2`, so the regularised
process is `ρ`-separated and, by `regProcess_eq_solOf` (D11), the singular solution exists on `[0,t]`. -/
theorem z1_le_lifetime (D : ExitData I) : ∀ᵐ p ∂D.P, D.z1 p ≤ lifetime I p.2 p.1.1 := by sorry

/-- **Invariance of the lifetime under the frame change** (`theta`): `lifetime I w (θ(z,Y,B_0)) = lifetime I w z` (the system is invariant under translations
of the positions and Galilean shifts of the velocities; `frame_shift` and uniqueness (`isParticleSol_unique`), the torus has `θ = id`). -/
theorem lifetime_theta (I : Interaction) {N : ℕ} [NeZero N] (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) (Y B : Pos) :
    lifetime I w (Hier.theta I N z Y B) = lifetime I w z := by sorry

/-- The solution at time `t` (junk value `z0` after the lifetime). -/
noncomputable def solAt (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) (t : ℝ≥0) : Config N :=
  open Classical in if h : (t : ℝ≥0∞) < lifetime I w z0 then solOf I h t else z0

/-- **Structural properties of the stop** needed by the comparison paths of ENDGAME (gap G-E1; all are properties of the construction of `stop_in_original_variables`, no new estimate).
With `ζ' (z_0, e, w) = ζ ((z_0, w), e)` (the sample space `Samp (Config N × ℝ) N` of DYNKIN):
(v) `ζ'` is a stopping time of `filt` (so that `τ_i` and the comparison drift `δ_i` are progressive);
(vi) `ζ'` is invariant under relabelling `(z_0 ∘ σ, e, w ∘ σ)` (exchangeability of the comparison paths);
(vii) `solAt(t ∧ ζ)` is `ℱ_t`-measurable (adapted; `regProcess_eq_solOf` identifies it with the adapted regularised process up to `ζ`);
(viii) for **every** sample point: `ζ = 0 ∨ ζ = ⊤ ∨ ζ < lifetime` (`ζ = 0` when the datum is bad: `w(0) ≠ 0`, `z_0` a collision, or `¬Good` at time `0`; otherwise `ζ` is the first exit time at which the configuration is `r_*`-separated, so by `lt_lifetime_of_sep` the solution exists beyond `ζ`).
Everywhere, not almost everywhere: `Z(t ∧ ζ)` must be continuous for every `p` so that `IsProg`/`IsStopTime` for the comparison hold pointwise. -/
def StopExtras (I : Interaction) {N : ℕ} (ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞) : Prop :=
  IsStopTime (fun p : Samp (Config N × ℝ) N => ζ ((p.1.1, p.2), p.1.2)) ∧
  (∀ (σ : Equiv.Perm (Fin N)) (p : Samp (Config N × ℝ) N),
    ζ (((fun i => p.1.1 (σ i)), fun i => p.2 (σ i)), p.1.2) = ζ ((p.1.1, p.2), p.1.2)) ∧
  (∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp (Config N × ℝ) N =>
    solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ ((p.1.1, p.2), p.1.2))).toNNReal)) ∧
  (∀ ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ, ζ ω = 0 ∨ ζ ω = ⊤ ∨ ζ ω < lifetime I ω.1.2 ω.1.1)

/-- **The stop in the original variables** (the interface used by `OccupationPart` and by the comparison paths of ENDGAME).
For the data class of the theorem (`∀ I α Mα Λ`) there are `T, C, A, M, l_0, κ, C_0` such that for every initial density and every `N ≥ 3` there is a **measurable** stop
`ζ(z_0, w, e)` with: (i) `ζ ≤ lifetime`; (ii) `P(ζ ≤ T) ≤ C q_N`; (iii) before `ζ` the configuration is `Good` (original variables, `B_0 = 0`); (iv) **the dual bound for the original
process**: for every injective `ι`, `t ≤ T` and `h ≥ 0` invariant under common shifts of the positions *and of the velocities* (the marked process has the velocities `V + B_0`), `E[1_{t<ζ} h(Z_t∘ι)] ≤ C_0^{k/p}(∫_{𝒜_k}h^{p'}w_k^{-1/(p-1)})^{1/p'}`.
Construction: `ζ := ζ_1 ∧ clock` computed from the *regularised* process with `Kt` (so that it is a measurable function of `(z_0, w, e)` *everywhere*: `regSol` is continuous in `(z_0,w)`;
set `ζ := 0` on the null set `{∃ i, w_i(0) ≠ 0}`) and with `B_0 = 0`; `ζ_1` is invariant under the frame change (`Good` uses `V'-B_0`, `Disc` and `Good` are translation invariant), so
`ζ` has the law of the `ζ` of `exit_total` for the marked process; (i) is `z1_le_lifetime` and `lifetime_theta` (for *every* `(z_0, w)` with `w(0) = 0`, from `lt_lifetime_of_sep` in `Infra/ODE/Measurability`);
(ii) is `exit_total` and `totalExit_eq` after `ρ_0 → ∞` (monotone convergence; on the torus the ball restriction is void for `ρ_0 ≥ 2`; `ν(univ) → 1`);
(iv) is `dual_relabel` for each `ρ_0`, then monotone convergence in `ρ_0` (`Ynorm` bounds are uniform in `ρ_0`, `prop_weights`). For `N < N_0` take `ζ = 0` (then (ii) holds with `C ≥ 1/q_3` and (iv) is trivial).
**Added after ENDGAME (gap G-E1)**: `StopExtras` (stopping time, relabelling invariance, adaptedness of `solAt(t ∧ ζ)`, `ζ = 0 ∨ ⊤ ∨ < lifetime` everywhere). Two further consequences, `FluxBound` and `DynkinPair`, are stated with their definitions in ENDGAME.md (E0) because they use `fluxTerm`, `IsC3b`: see section T5 of STOPS.md. -/
theorem stop_in_original_variables (hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T : ℝ≥0) (C A M l0 κ C0 : ℝ), 0 < T ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N → ∃ ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞,
        Measurable ζ ∧ StopExtras I ζ ∧ (∀ ω, ζ ω ≤ lifetime I ω.1.2 ω.1.1) ∧
        (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
          (ProbabilityTheory.expMeasure 1)) {ω | ζ ω ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal (C * failureRate I N) ∧
        (∀ (ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I ω.1.2 ω.1.1), (t : ℝ≥0∞) < ζ ω →
          Good I.ε I.geom N M A 0 (solOf I h t)) ∧
        (∀ (k : ℕ) (hk : 0 < k) (ι : Fin k → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
          ∀ h : (Fin k → Phase) → ℝ≥0∞, Measurable h → (∀ a b z, h (shift a b z) = h z) →
            ∫⁻ ω, (if (t : ℝ≥0∞) < ζ ω then h (fun l => solAt I ω.1.2 ω.1.1 t (ι l)) else 0)
              ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
                (ProbabilityTheory.expMeasure 1))
            ≤ ENNReal.ofReal (C0 ^ k) ^ (1 / 256 : ℝ) *
              (∫⁻ z in Aset I.ε I.geom N A k, h z ^ (256 / 255 : ℝ) *
                ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)) := by sorry

end total

/-! ## 8. `RepulsionNoExplosionPart` (group R) -/

section repulsion

/-- **Energy exit probability for repulsion** (for a fixed `N`, no uniformity needed). For `ε = 1`, `g ≥ -C_g` (`g_lower_bound`), so `h := H_N + C_gN + 1 ≥ 1 + ∑|v_i|²` (`Hk`, `k = N`). Let `Ψ_E` be smooth,
concave, nondecreasing, `= s` on `[0,E]`, constant on `[E+1, ∞)`. Then `ψ = Ψ_E ∘ h` is smooth on the whole configuration space (it is constant near collisions, where `h ≥ E+1`), `0 ≤ ψ`, and
`𝓛ψ = Ψ_E'(h)·6σN + σΨ_E''(h)·4∑|v_i|² ≤ 6σN` (the energy is conserved by the drift: `𝒯H = 0`). Choose `ρ = ρ(E+1) > 0` with `h(z) ≤ E+1 ⇒ z` is `ρ`-separated (`g(r) → ∞`, `ε = 1`), and `K̃` a `ρ`-regularised
kernel: `𝓛_{K̃}ψ = 𝓛ψ` everywhere (`ψ` is locally constant where `K̃ ≠ K`). `dynkin_killed` with `c = 0` applied to the regularised process with the hitting time `τ_E` of `{h ≥ E}` (D6: `isStopTime_hitting`), `ψ ≤ E + 1`... gives
`E[ψ(Z_{T∧τ_E})] ≤ ψ(z_0) + 6σNT`, hence `P(τ_E ≤ T) ≤ (h(z_0) + 6σNT)/E` (`ψ(Z_{τ_E}) ≥ E`). On `{τ_E > T}` the process is `ρ`-separated on `[0,T]`. -/
theorem energy_exit_prob (I : Interaction) (hε : I.ε = 1) : ∃ Cg0 : ℝ, 0 ≤ Cg0 ∧ ∀ (N : ℕ) [NeZero N] (z0 : Config N), z0 ∈ collisionFree I.geom N → ∀ (E : ℝ), 1 ≤ E →
    ∀ (T : ℝ≥0) (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∃ (ρ : ℝ) (Kt : Pos → Pos) (Zr : ℝ≥0 → Samp Unit N → Config N), 0 < ρ ∧ RegKernel I ρ Kt ∧
        IsRegProcess Kt (fun _ : Unit => z0) I.σ (Measure.dirac ()) W Zr ∧
        (Pr (N := N) (Measure.dirac ()) W) {p | ¬ ∀ t : ℝ≥0, t ≤ T → IsSep I ρ (Zr t p)} ≤
          ENNReal.ofReal ((Hk I N z0 + Cg0 * N + 1 + 6 * I.σ * N * T) / E) := by sorry

/-- **`RepulsionNoExplosionPart`.** From `energy_exit_prob` with `E = m → ∞` and `regProcess_eq_solOf` (D11): on `{∀ t ≤ T, IsSep ρ (Z_t)}` the singular solution exists on `[0,T]`, so
`P(lifetime ≤ T) ≤ (H(z_0) + C_gN + 1 + 6σNT)/E → 0` for every `T ∈ ℕ`; hence `lifetime = ⊤` a.s. (`ν = δ_{z_0}`, so no initial discard and no weights are involved). -/
theorem repulsion_no_explosion : VPFPChaos.RepulsionNoExplosionPart := by sorry

end repulsion

end VPFPChaos.Blueprint.Stops
