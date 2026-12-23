module

public import VPFPChaos.Hierarchy.JointDensity
public import VPFPChaos.Hierarchy.InitialBound
public import VPFPChaos.Hierarchy.InitMarg
public import VPFPChaos.Hierarchy.Flux
public import VPFPChaos.Setting.Limit

/-! # Section S0 of `STOPS`: the exit data and the basic objects

The definitions of the exit estimates (paper L526-748). `ExitData I` bundles the data of one estimate: the
interaction `I`, the number of particles `N`, the initial density, the truncation radius `ρ_0`, the parameters
`A_0, A, M, C_s, λ_0, κ`, the horizon `T`, the regularised kernel and Wiener measure, the regularised process `Z_r`,
and the conclusion of `prop_weights` (`hY`, `hJ`).

Derived objects (`ν`, `P`, `z1`, `surv`, `mu`, `E`, `exitMass`, `discMass`, `clockMass`, `totalExit`) live in
`namespace ExitData`. Measurability and finiteness facts used later are proved here: finiteness of `ν` and `P`,
measurability of `z1` and `surv`, and measurability of the bad sets and of `Aset`.

The names are in the namespace `VPFPChaos.Stops` (the blueprint used `VPFPChaos.Blueprint.Stops`; the project
convention is `VPFPChaos`). `muK`, `zeta1`, `Aint` take the particle number `N` as an explicit argument, so the
calls use `D.N` there (the blueprint omitted it). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace VPFPChaos.Stops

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
      (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
      ≤ ENNReal.ofReal (C0 ^ k)
  hJ : ∀ t : ℝ≥0, t ≤ T → ∀ (k : ℕ) (hk : 0 < k) (hlt : k < N) (i : Fin k),
    LpW I N hk l0 κ t (Jflux I N k i
      (muK N I.ε A0 A M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
      ≤ ENNReal.ofReal (CA * C0 ^ (k + 1))

namespace ExitData
variable {I : Interaction} (D : ExitData I)

instance : NeZero D.N := D.hN

/-- The law of the marks. -/
noncomputable def ν : Measure (UH D.N) := nuH I D.N (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn) D.ρ0

/-- The law of the marks is finite (it is the restriction of a probability measure to a ball, times a probability measure on velocities). -/
instance : IsFiniteMeasure D.ν := by
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  unfold ν nuH
  infer_instance

/-- The sampling measure `ν ⊗ W^{⊗N}`. -/
noncomputable def P : Measure (Samp (UH D.N) D.N) := Pr D.ν D.W

/-- The sampling measure is finite (`W` is a probability measure). -/
instance : IsFiniteMeasure D.P := by
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  unfold P Pr
  infer_instance

/-- The stop `ζ_1`. -/
noncomputable def z1 : Samp (UH D.N) D.N → ℝ≥0∞ := zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr

/-- The weight `e^{-A_t}` of survival of the clock. -/
noncomputable def surv (t : ℝ≥0) (p : Samp (UH D.N) D.N) : ℝ :=
  Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p)

/-- The measure `g_k(t) dz` of `HIERARCHY`. -/
noncomputable def mu {k : ℕ} (hk : k ≤ D.N) (t : ℝ≥0) : Measure (Fin k → Phase) :=
  muK D.N I.ε D.A0 D.A D.M D.Cs I.geom D.ν D.W D.Zr hk t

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

/-! ### Measurability and finiteness (used by all groups) -/

/-- The stop `ζ_1` is measurable (it is a stopping time of the regularised process). -/
theorem measurable_z1 : Measurable D.z1 :=
  measurable_stopTime' (isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted)

/-- The survival weight `e^{-A_t}` is measurable in the sample. -/
theorem measurable_surv (t : ℝ≥0) : Measurable (D.surv t) := by
  have hstop := isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
  have hAt : Measurable (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t) :=
    (Aint_adapted D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont D.hZ.adapted hstop t).mono (filt_le t) le_rfl
  exact Real.continuous_exp.measurable.comp hAt.neg

end ExitData

/-! ### Measurability of the sets of the exit decomposition -/

/-- The function `r ↦ Q(r)` is measurable. -/
theorem measurable_Qf (N : ℕ) : Measurable fun r : ℝ => Qf N r := by
  unfold Qf
  exact (measurable_id.max measurable_const).pow_const _

/-- The set `{z | BadR G N r z}` is measurable. -/
theorem measurableSet_BadR (G : Geometry) (N : ℕ) (r : ℝ) :
    MeasurableSet {z : Config N | BadR G N r z} := by
  have : {z : Config N | BadR G N r z} = ⋃ i : Fin N, ⋃ j : Fin N,
      {z : Config N | i ≠ j ∧ rd G (z i).1 (z j).1 ≤ r} := by
    ext z; simp [BadR]
  rw [this]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, true_and]
    exact measurableSet_le (measurable_rd_coord G i j) measurable_const

/-- The set `{z | BadV G N M B0 z}` is measurable. -/
theorem measurableSet_BadV (G : Geometry) (N : ℕ) (M : ℝ) (B0 : Pos) :
    MeasurableSet {z : Config N | BadV G N M B0 z} := by
  have : {z : Config N | BadV G N M B0 z} = ⋃ i : Fin N,
      {z : Config N | M * Real.sqrt (Lg N) ≤ ‖(z i).2 - B0eff G B0‖} := by
    ext z; simp [BadV]
  rw [this]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
  exact (continuous_norm.comp (((continuous_snd.comp (continuous_apply i)).sub continuous_const))).measurable

/-- The set `{z | BadQ G N A z}` is measurable. -/
theorem measurableSet_BadQ (G : Geometry) (N : ℕ) (A : ℝ) :
    MeasurableSet {z : Config N | BadQ G N A z} := by
  have : {z : Config N | BadQ G N A z} = ⋃ i : Fin N, {z : Config N | A ≤ Qi G N z i} := by
    ext z; simp [BadQ]
  rw [this]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
  unfold Qi
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    (measurable_Qf N).comp (measurable_rd_coord G i j))

/-- The set `{z | BadM G N z}` is measurable. -/
theorem measurableSet_BadM (G : Geometry) (N : ℕ) :
    MeasurableSet {z : Config N | BadM G N z} := by
  have : {z : Config N | BadM G N z} = ⋃ i : Fin N, ⋃ j : Fin N, ⋃ j' : Fin N,
      {z : Config N | j ≠ i ∧ j' ≠ i ∧ j ≠ j' ∧ rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N} := by
    ext z; simp [BadM]
  rw [this]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun j' => ?_
  have hS : MeasurableSet {z : Config N | rd G (z i).1 (z j).1 ≤ Rr N ∧ rd G (z i).1 (z j').1 ≤ Rr N} :=
    (measurableSet_le (measurable_rd_coord G i j) measurable_const).inter
      (measurableSet_le (measurable_rd_coord G i j') measurable_const)
  convert (MeasurableSet.const (j ≠ i ∧ j' ≠ i ∧ j ≠ j')).inter hS using 1
  ext z
  simp only [mem_setOf_eq, mem_inter_iff]
  tauto

/-- The set `𝒜_k` is measurable. -/
theorem measurableSet_Aset (ε : ℝ) (G : Geometry) (N : ℕ) (A : ℝ) (k : ℕ) :
    MeasurableSet (Aset ε G N A k) := by
  have h1 : MeasurableSet {w : Fin k → Phase | ∀ i j : Fin k, i ≠ j → rStarE N ε < rd G (w i).1 (w j).1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_rd_coord G i j)
  have h2 : MeasurableSet {w : Fin k → Phase | ∀ i j j' : Fin k, j ≠ i → j' ≠ i → j ≠ j' →
      ¬ (rd G (w i).1 (w j).1 ≤ Rr N ∧ rd G (w i).1 (w j').1 ≤ Rr N)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact MeasurableSet.imp ((measurableSet_le (measurable_rd_coord G i j) measurable_const).inter
      (measurableSet_le (measurable_rd_coord G i j') measurable_const)) (MeasurableSet.const False)
  have h3 : MeasurableSet {w : Fin k → Phase | ∀ i : Fin k,
      (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd G (w i).1 (w j).1) < A} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_lt (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (measurable_Qf N).comp (measurable_rd_coord G i j))) measurable_const
  unfold Aset
  convert (h1.inter h2).inter h3 using 1
  ext z
  simp only [mem_setOf_eq, mem_inter_iff, and_assoc]

end defs

end VPFPChaos.Stops
