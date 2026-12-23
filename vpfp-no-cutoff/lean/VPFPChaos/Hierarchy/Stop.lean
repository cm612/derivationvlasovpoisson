module

public import VPFPChaos.Hierarchy.Scales
public import VPFPChaos.Infra.Dynkin.Glue
public import VPFPChaos.Infra.Dynkin.Hitting
public import VPFPChaos.Infra.Dynkin.Surviving

/-!
# Stop: the stopping time `ζ_1`, the clock, the frame change and the stopped systems (S3-S5)

Blueprint `harness/blueprint/HIERARCHY.md`, sections S3 (`zeta1`, `isStopTime_zeta1`), S4 (`cW`,
`Aint`, the killing rate) and S5 (marks `UH`, `thetaInit` (the blueprint's `theta`, renamed because
`VPFPChaos.theta` is the ODE map), `unifBall`, `nuH`, `Zk`, `muK`; the change of frame is in `FrameShift.lean`).

Deviations from the blueprint signatures: the parameters `ε A0 A M Cs` and the dimension `N` are
explicit arguments (the blueprint omits them in some signatures). `zeta1` takes `N` first.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin
open scoped NNReal ENNReal
open Classical

/-- The transformed marks `(z_0', B_0)`: the initial datum and the velocity shift. -/
abbrev UH (N : ℕ) : Type := Config N × Pos

section stop

variable (N : ℕ)

/-- The stop `ζ_1`: `0` on the initial discard and for marks with `|B_0| > 1` (a null event for `nuH`,
`nuH_B0_le`; it gives a velocity bound for all marks), otherwise the first time the regularised process
leaves `Good` (with the mark `B_0 = p.1.2`). -/
noncomputable def zeta1 (ε A0 A M : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (p : Samp (UH N) N) : ℝ≥0∞ :=
  if Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖ then 0
  else ⨅ (t : ℝ≥0) (_ : ¬ Good ε G N M A p.1.2 (Zr t p)), (t : ℝ≥0∞)

/-- The truncated killing rate `W_N` of the clock (S4). -/
noncomputable def cW (Cs : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N) (u : ℝ≥0)
    (p : Samp (UH N) N) : ℝ :=
  min (Wk G N N Cs (Zr u p)) (Cs * (N : ℝ) ^ 2 * Lg N)

/-- `A_t = ∫_0^{t ∧ ζ_1} W_N(Z_s) ds`. -/
noncomputable def Aint (ε A0 A M Cs : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (t : ℝ≥0) (p : Samp (UH N) N) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), (if live (zeta1 N ε A0 A M G Zr p) u then cW N Cs G Zr u.toNNReal p else 0)

/-- The frame change of the initial datum (paper `eq:frame` at `t = 0`): `X_i' = X_i - X_1(0) + Y`,
`V_i' = V_i + B_0`; the identity on the torus (and for `N = 0`). -/
noncomputable def thetaInit (I : Interaction) (N : ℕ) (z : Config N) (Y B0 : Pos) : Config N :=
  if I.geom = .torus then z
  else if h : 0 < N then fun i => ((z i).1 - (z ⟨0, h⟩).1 + Y, (z i).2 + B0) else z

/-- The normalised uniform measure on the unit ball of `ℝ³`. -/
noncomputable def unifBall : Measure Pos :=
  (volume (Metric.ball (0 : Pos) 1))⁻¹ • volume.restrict (Metric.ball (0 : Pos) 1)

/-- The law of the marks (not renormalised): positions restricted to `B_{ρ_0}`, `Y, B_0` independent
uniform on the unit ball, pushed forward by the frame change. A finite measure. -/
noncomputable def nuH (I : Interaction) (N : ℕ) (μN : Measure (Config N)) (ρ0 : ℝ) :
    Measure (UH N) :=
  ((μN.restrict {z | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map
    (fun q => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2))

/-- The first `k` particles of the process, frozen at `ζ_1`. -/
noncomputable def Zk (ε A0 A M : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    {k : ℕ} (hk : k ≤ N) (t : ℝ≥0) (p : Samp (UH N) N) : Fin k → Phase :=
  fun i => Zr (stopT (zeta1 N ε A0 A M G Zr p) t) p (Fin.castLE hk i)

/-- The unnormalised law `g_k(t) dz` of the first `k` particles on `{t < ζ}`, `ζ = ζ_1 ∧ clock`. -/
noncomputable def muK (ε A0 A M Cs : ℝ) (G : Geometry) (ν : Measure (UH N))
    (W : Measure C(ℝ≥0, Pos)) (Zr : ℝ≥0 → Samp (UH N) N → Config N) {k : ℕ} (hk : k ≤ N)
    (t : ℝ≥0) : Measure (Fin k → Phase) :=
  survMeasure ν W (zeta1 N ε A0 A M G Zr) (Zk N ε A0 A M G Zr hk) (Aint N ε A0 A M Cs G Zr) t

/-- `ζ_1` is a positive time on `{t < ζ_1}` only where `Good` holds. -/
theorem good_of_lt_zeta1 (ε A0 A M : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (p : Samp (UH N) N) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p) :
    Good ε G N M A p.1.2 (Zr t p) := by
  by_contra hng
  have hle : zeta1 N ε A0 A M G Zr p ≤ (t : ℝ≥0∞) := by
    unfold zeta1
    split_ifs with hD
    · exact zero_le
    · exact iInf₂_le t hng
  exact absurd ht (not_lt.2 hle)

/-- `r_*` is positive for `N ≥ 2`. -/
theorem rStarE_pos (hN : 2 ≤ N) (ε : ℝ) : 0 < rStarE N ε := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos hN'
  have hNp : (0 : ℝ) < N := by linarith
  unfold rStarE rStar
  split_ifs
  · exact inv_pos.2 (mul_pos hNp (pow_pos hL 2))
  · exact inv_pos.2 (mul_pos hNp hL)

/-- The inverse of `r_*` is at most `N² L` (for `N ≥ 1`). -/
theorem inv_rStarE_le (hN : 1 ≤ N) (ε : ℝ) : (rStarE N ε)⁻¹ ≤ (N : ℝ) ^ 2 * Lg N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 ≤ Lg N := Real.log_nonneg hN'
  have hLN : Lg N ≤ N := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith)
    unfold Lg; linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  unfold rStarE rStar Lg at *
  split_ifs
  · rw [inv_inv]
    nlinarith [mul_nonneg hN0 hL0, mul_le_mul_of_nonneg_left hLN (mul_nonneg hN0 hL0)]
  · rw [inv_inv]
    nlinarith [mul_nonneg hN0 hL0]

/-- `Good` implies `ρ`-separation with `ρ = r_*/2` (for `N ≥ 2`). -/
theorem isSep_of_good (I : Interaction) (hN : 2 ≤ N) (ε : ℝ) {z : Config N}
    (hz : ∀ i j, i ≠ j → rStarE N ε < rd I.geom (z i).1 (z j).1) :
    IsSep I (rStarE N ε / 2) z := by
  refine (isSep_iff_perDist I _ z).2 fun i j hij => ?_
  have h := hz i j hij
  have hp := rStarE_pos N hN ε
  unfold perDist
  unfold rd at h
  linarith

/-- For `t < ζ_1` (with `N ≥ 2`) the frame-changed drift is the particle force. -/
theorem forceKt_eq_force_of_lt (I : Interaction) (hN : 2 ≤ N) (ε : ℝ) {Kt : Pos → Pos}
    (hK : RegKernel I (rStarE N ε / 2) Kt) {z : Config N}
    (hz : ∀ i j, i ≠ j → rStarE N ε < rd I.geom (z i).1 (z j).1) (i : Fin N) :
    forceKt Kt N z i = force I N z i := by
  refine forceKt_eq_force hK (fun i j hij => ?_) i
  have h := hz i j hij
  have hp := rStarE_pos N hN ε
  unfold perDist
  unfold rd at h
  linarith

/-- The Wiener-free nonnegativity of the truncated killing rate `W_N`. -/
theorem Wk_nonneg (G : Geometry) (Cs : ℝ) (hCs : 0 ≤ Cs) (z : Fin N → Phase) :
    0 ≤ Wk G N N Cs z := by
  unfold Wk
  refine mul_nonneg hCs (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · unfold Uij
    exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) (Metric.infDist_nonneg))
  · exact le_rfl

/-- The mark `p ↦ p.1.2` is `filt t`-measurable (the mark is not changed by the stopping). -/
theorem measurable_mark_filt (t : ℝ≥0) :
    Measurable[filt t] (fun p : Samp (UH N) N => p.1.2) := by
  have h0 : Measurable[filt t] (past t : Samp (UH N) N → Samp (UH N) N) :=
    comap_measurable (past t)
  have h1 : Measurable[filt t] (fun p : Samp (UH N) N => (past t p).1) :=
    measurable_fst.comp h0
  exact measurable_snd.comp h1

/-- **S3.** `ζ_1` is a stopping time (blueprint `isStopTime_zeta1`): the hitting time of the closed
set of non-good pairs `(z, B_0)` by `(Z_t, B_0)`, on the discard event (`ℱ_0`-measurable) equal to `0`. -/
theorem isStopTime_zeta1 (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    IsStopTime (zeta1 N ε A0 A M G Zr) := by
  let S : UH N → Set (Config N × Pos) := fun _ => {q | ¬ Good ε G N M A q.2 q.1}
  have hS : ∀ u, IsClosed (S u) := fun _ => (good_isOpen_joint ε G N M A).isClosed_compl
  have hZm : ∀ t, Measurable[filt t] (fun p : Samp (UH N) N => (Zr t p, p.1.2)) :=
    fun t => (hZa t).prodMk (measurable_mark_filt N t)
  have hcont : ∀ p, Continuous fun t => (Zr t p, p.1.2) :=
    fun p => (hZc p).prodMk continuous_const
  have hmeas : ∀ z : Config N × Pos, Measurable fun u : UH N => Metric.infEDist z (S u) :=
    fun z => by simp only [S]; exact measurable_const
  have hhit := isStopTime_hitting (fun t p => (Zr t p, p.1.2)) hZm hcont S hS hmeas
  intro t
  have hB : Measurable (B0eff G) := by
    by_cases h : G = .torus
    · have e : B0eff G = fun _ => 0 := funext fun b => by simp [B0eff, h]
      rw [e]; exact measurable_const
    · have e : B0eff G = id := funext fun b => by simp [B0eff, h]
      rw [e]; exact measurable_id
  have hf0 : Measurable[filt 0] (fun p : Samp (UH N) N => ‖B0eff G p.1.2‖) :=
    measurable_norm.comp (hB.comp (measurable_mark_filt N 0))
  have hX0 : MeasurableSet[filt 0] {p : Samp (UH N) N | 1 < ‖B0eff G p.1.2‖} :=
    (measurableSet_Ioi (a := (1 : ℝ))).preimage hf0
  have hD0 : MeasurableSet[filt t] {p : Samp (UH N) N | Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖} := by
    have h1 : MeasurableSet[filt 0] {p : Samp (UH N) N | Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖} :=
      ((hZa 0) (disc_isClosed G N A0).measurableSet).union hX0
    exact (filt_mono (zero_le (a := t))) _ h1
  have hset : {p : Samp (UH N) N | zeta1 N ε A0 A M G Zr p ≤ (t : ℝ≥0∞)} =
      {p : Samp (UH N) N | Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖} ∪
        ({p : Samp (UH N) N | Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖}ᶜ ∩
          {p : Samp (UH N) N | (⨅ (s : ℝ≥0) (_ : (Zr s p, p.1.2) ∈ S p.1), (s : ℝ≥0∞)) ≤ (t : ℝ≥0∞)}) := by
    ext p
    by_cases h : Disc G N A0 (Zr 0 p) ∨ 1 < ‖B0eff G p.1.2‖
    · simp [zeta1, h]
    · simp [zeta1, h, S]
  rw [hset]
  exact hD0.union (hD0.compl.inter (hhit t))

/-- The mark of a point of `{t < ζ_1}` has `‖B_0‖ ≤ 1` (otherwise `ζ_1 = 0`). -/
theorem norm_B0eff_le_of_lt_zeta1 (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (p : Samp (UH N) N) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p) :
    ‖B0eff G p.1.2‖ ≤ 1 := by
  by_contra h
  have h1 : 1 < ‖B0eff G p.1.2‖ := not_le.1 h
  have h0 : zeta1 N ε A0 A M G Zr p = 0 := by
    unfold zeta1
    rw [if_pos (Or.inr h1)]
  rw [h0] at ht
  exact (not_lt.2 (zero_le (a := (t : ℝ≥0∞)))) ht

/-- Velocities of particles before `ζ_1` are bounded by `M √L + 1`
(from `Good` and `‖B_0‖ ≤ 1` on `{t < ζ_1}`). -/
theorem vel_lt_of_lt_zeta1 (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (p : Samp (UH N) N) (t : ℝ≥0) (ht : (t : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p) (i : Fin N) :
    ‖(Zr t p i).2‖ ≤ M * Real.sqrt (Lg N) + 1 := by
  have hg := (good_of_lt_zeta1 N ε A0 A M G Zr p t ht).2.1 i
  have hB := norm_B0eff_le_of_lt_zeta1 N ε A0 A M G Zr p t ht
  calc ‖(Zr t p i).2‖
      = ‖((Zr t p i).2 - B0eff G p.1.2) + B0eff G p.1.2‖ := by rw [sub_add_cancel]
    _ ≤ ‖(Zr t p i).2 - B0eff G p.1.2‖ + ‖B0eff G p.1.2‖ := norm_add_le _ _
    _ ≤ M * Real.sqrt (Lg N) + 1 := add_le_add hg.le hB

/-- **Truncation inactive before `ζ_1`.** On `Good` configurations each row of `W_N` has at most one
nonzero term (matching), each at most `1/(N r_*)`; hence `W_N ≤ C_s/r_* ≤ C_s N² L`. -/
theorem Wk_le_of_good (ε M A : ℝ) (G : Geometry) (B0 : Pos) (hN : 1 ≤ N) (Cs : ℝ) (hCs : 0 ≤ Cs)
    {z : Config N} (hz : Good ε G N M A B0 z) :
    Wk G N N Cs z ≤ Cs * ((N : ℝ) ^ 2 * Lg N) := by
  obtain ⟨hsep, -, -, hmatch⟩ := hz
  rcases Nat.lt_or_ge N 2 with hlt | hN2
  · have hzero : Wk G N N Cs z = 0 := by
      unfold Wk
      have hno : ∀ i j : Fin N, ¬ (i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N) := by
        rintro i j ⟨hij, -⟩
        have h1 := Fin.lt_def.1 hij
        have h2 := j.isLt
        omega
      simp [hno]
    rw [hzero]
    exact mul_nonneg hCs (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hN)))
  · have hp := rStarE_pos N hN2 ε
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    set a : ℝ := ((N : ℝ) * rStarE N ε)⁻¹ with ha
    have ha0 : 0 ≤ a := inv_nonneg.2 (mul_nonneg hNpos.le hp.le)
    have hrow : ∀ i : Fin N,
        (∑ j : Fin N, if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0)
          ≤ a := by
      intro i
      rw [← Finset.sum_filter]
      set s := Finset.univ.filter (fun j : Fin N => i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N) with hs
      rcases s.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
      · rw [h0, Finset.sum_empty]
        exact ha0
      · have hmem : ∀ j ∈ s, j = j0 := by
          intro j hj
          by_contra hne
          have hj' := Finset.mem_filter.1 hj
          have hj0' := Finset.mem_filter.1 hj0
          exact hmatch i j j0 hj'.2.1.ne' hj0'.2.1.ne' hne ⟨hj'.2.2, hj0'.2.2⟩
        have hsing : s = {j0} := Finset.eq_singleton_iff_unique_mem.2 ⟨hj0, hmem⟩
        rw [hsing, Finset.sum_singleton]
        have hj0' := Finset.mem_filter.1 hj0
        have hr := hsep i j0 hj0'.2.1.ne
        have hA : 0 < (N : ℝ) * rd G (z i).1 (z j0).1 := mul_pos hNpos (hp.trans hr)
        have hB : 0 < (N : ℝ) * rStarE N ε := mul_pos hNpos hp
        unfold Uij
        rw [ha]
        exact (inv_le_inv₀ hA hB).2 (mul_le_mul_of_nonneg_left hr.le hNpos.le)
    have hS : (∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0) ≤ (N : ℝ) * a := by
      calc _ ≤ ∑ _i : Fin N, a := Finset.sum_le_sum fun i _ => hrow i
        _ = (N : ℝ) * a := by simp
    have hNa : (N : ℝ) * a = (rStarE N ε)⁻¹ := by
      rw [ha]
      field_simp
    unfold Wk
    exact (mul_le_mul_of_nonneg_left (hS.trans hNa.le) hCs).trans
      (mul_le_mul_of_nonneg_left (inv_rStarE_le N hN ε) hCs)

/-- `W_N` is measurable on configurations. -/
theorem measurable_Wk (G : Geometry) (Cs : ℝ) : Measurable fun z : Config N => Wk G N N Cs z := by
  unfold Wk
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have hrd := (continuous_rd_config G i j).measurable
  refine Measurable.ite
    ((MeasurableSet.const (i < j)).inter (measurableSet_le hrd measurable_const)) ?_ measurable_const
  exact (measurable_const.mul hrd).inv

/-- The process is jointly measurable in time and path. -/
theorem measurable_zr_joint (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    Measurable fun q : ℝ≥0 × Samp (UH N) N => Zr q.1 q.2 :=
  measurable_uncurry_of_continuous_of_measurable hZc (fun t => (hZa t).mono (filt_le t) le_rfl)

/-- **S5 (glue).** The first `k` particles frozen at `ζ_1` form a stopped system of the regularised
process with `ρ = r_*/2` (`N ≥ 2`), via `stoppedSys_of_regProcess`. The velocity bound `hM` is taken
as a hypothesis for all marks; it cannot be derived for all marks (see the report). -/
theorem stoppedSys_Zk (I : Interaction) (hN : 2 ≤ N) (ε A0 A M : ℝ) {Kt : Pos → Pos}
    (hK : RegKernel I (rStarE N ε / 2) Kt) {ν : Measure (UH N)} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {k : ℕ} (hk : k ≤ N) (hM0 : 0 ≤ M) :
    ∃ C : ℝ, StoppedSys hk I.σ ν W (zeta1 N ε A0 A M I.geom Zr) (Zk N ε A0 A M I.geom Zr hk)
      (fun t p i => if (t : ℝ≥0∞) < zeta1 N ε A0 A M I.geom Zr p then
        forceKt Kt N (Zr t p) (Fin.castLE hk i) else 0) C (M * Real.sqrt (Lg N) + 1) :=
  stoppedSys_of_regProcess I hK hW hZ hk (zeta1 N ε A0 A M I.geom Zr)
    (isStopTime_zeta1 N ε A0 A M I.geom Zr hZ.cont hZ.adapted)
    (fun p t ht => isSep_of_good N I hN ε (good_of_lt_zeta1 N ε A0 A M I.geom Zr p t ht).1)
    (M * Real.sqrt (Lg N) + 1)
    (add_nonneg (mul_nonneg hM0 (Real.sqrt_nonneg _)) zero_le_one)
    (fun p t ht i => vel_lt_of_lt_zeta1 N ε A0 A M I.geom Zr p t ht i)

/-- The threshold `min(t, ζ)` is `filt t`-measurable for a stopping time `ζ`. -/
theorem measurable_min_filt (ζ : Samp (UH N) N → ℝ≥0∞) (hζ : IsStopTime ζ) (t : ℝ≥0) :
    Measurable[filt t] (fun p => min (t : ℝ≥0∞) (ζ p)) := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : (t : ℝ≥0∞) ≤ x
  · have hu : (fun p => min (t : ℝ≥0∞) (ζ p)) ⁻¹' Iic x = univ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (min_le_left _ _).trans hx
    rw [hu]
    exact MeasurableSet.univ
  · push_neg at hx
    have hxt : x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hx le_top)
    obtain ⟨x', rfl⟩ : ∃ x' : ℝ≥0, x = (x' : ℝ≥0∞) := ⟨x.toNNReal, (ENNReal.coe_toNNReal hxt).symm⟩
    have hx't : x' ≤ t := (ENNReal.coe_lt_coe.1 hx).le
    have hset : (fun p => min (t : ℝ≥0∞) (ζ p)) ⁻¹' Iic (x' : ℝ≥0∞) = {p | ζ p ≤ (x' : ℝ≥0∞)} := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_setOf_eq]
      constructor
      · intro h
        rcases min_le_iff.1 h with h1 | h1
        · exact absurd h1 (not_le.2 hx)
        · exact h1
      · intro h
        exact (min_le_right _ _).trans h
    rw [hset]
    exact (filt_mono hx't) _ (hζ x')

/-- **S4.** The clock integral `A_t = ∫_0^t 1_{u<ζ_1} W_N(Z_u) du` is `filt t`-measurable. -/
theorem Aint_adapted (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t))
    (hstop : IsStopTime (zeta1 N ε A0 A M G Zr)) (t : ℝ≥0) :
    Measurable[filt t] (fun p => Aint N ε A0 A M Cs G Zr t p) := by
  letI : MeasurableSpace (Samp (UH N) N) := filt t
  have hE : Measurable (fun p : Samp (UH N) N => min (t : ℝ≥0∞) (zeta1 N ε A0 A M G Zr p)) :=
    measurable_min_filt N _ hstop t
  have hZt : Measurable fun q : ℝ≥0 × Samp (UH N) N => Zr (min q.1 t) q.2 :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun s p => Zr (min s t) p)
      (fun p => (hZc p).comp (continuous_id.min continuous_const))
      (fun s => (hZa (min s t)).mono (filt_mono (min_le_right s t)) le_rfl)
  have hcomp : Measurable fun q : ℝ × Samp (UH N) N => (q.1.toNNReal, q.2) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hcW : Measurable fun q : ℝ × Samp (UH N) N => cW N Cs G Zr (min q.1.toNNReal t) q.2 := by
    have h1 : Measurable fun q : ℝ × Samp (UH N) N => Zr (min q.1.toNNReal t) q.2 :=
      hZt.comp hcomp
    exact ((measurable_Wk N G Cs).comp h1).min measurable_const
  set Φ : ℝ × Samp (UH N) N → ℝ := fun q =>
    if min (t : ℝ≥0∞) (zeta1 N ε A0 A M G Zr q.2) ≤ (q.1.toNNReal : ℝ≥0∞) then 0
    else cW N Cs G Zr (min q.1.toNNReal t) q.2 with hΦdef
  have hΦ : Measurable Φ := by
    refine Measurable.ite ?_ measurable_const hcW
    exact measurableSet_le (hE.comp measurable_snd)
      (Measurable.coe_nnreal_ennreal (measurable_real_toNNReal.comp measurable_fst))
  have hint : Measurable fun p : Samp (UH N) N => ∫ u in Set.Ioc (0 : ℝ) t, Φ (u, p) := by
    have hsw : Measurable fun q : Samp (UH N) N × ℝ => Φ (q.2, q.1) := hΦ.comp measurable_swap
    exact (hsw.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))).measurable
  have hEq : (fun p => Aint N ε A0 A M Cs G Zr t p) =
      fun p => ∫ u in Set.Ioc (0 : ℝ) t, Φ (u, p) := by
    funext p
    unfold Aint
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(Set.countable_singleton (t : ℝ)).ae_notMem volume] with u hut hu
    have hu' : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1.le
    have hlt : (u.toNNReal : ℝ) < (t : ℝ) := by
      rw [hu']
      exact lt_of_le_of_ne hu.2 (fun h => hut (by simpa using h))
    have hlt' : u.toNNReal < t := NNReal.coe_lt_coe.1 hlt
    have hmin : min u.toNNReal t = u.toNNReal := min_eq_left hlt'.le
    simp only [hΦdef]
    by_cases hl : (u.toNNReal : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p
    · have hl' : live (zeta1 N ε A0 A M G Zr p) u := hl
      rw [if_pos hl', if_neg, hmin]
      exact not_le.2 (lt_min (ENNReal.coe_lt_coe.2 hlt') hl)
    · have hl' : ¬ live (zeta1 N ε A0 A M G Zr p) u := hl
      rw [if_neg hl', if_pos]
      exact (min_le_right _ _).trans (not_lt.1 hl)
  rw [hEq]
  exact hint

/-- **S4.** The killing rate `cW` with the clock `A = Aint` is a `KillRate` for `ζ_1`
(blueprint S4; bounds `0 ≤ cW ≤ C_s N² L`, progressive measurability, adaptedness of `A`). -/
theorem killRate_cW (ε A0 A M Cs : ℝ) (G : Geometry) (hCs : 0 ≤ Cs) (hN : 1 ≤ N)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t))
    (hstop : IsStopTime (zeta1 N ε A0 A M G Zr)) :
    KillRate (zeta1 N ε A0 A M G Zr) (fun u p => cW N Cs G Zr u p)
      (Cs * (N : ℝ) ^ 2 * Lg N) (Aint N ε A0 A M Cs G Zr) where
  nonneg := fun u p => le_min (Wk_nonneg N G Cs hCs _)
    (mul_nonneg (mul_nonneg hCs (sq_nonneg _)) (Real.log_nonneg (by exact_mod_cast hN)))
  bdd := fun u p => min_le_right _ _
  meas := ((measurable_Wk N G Cs).comp (measurable_zr_joint N Zr hZc hZa)).min measurable_const
  A_def := fun p t => rfl
  A_adapted := fun t => Aint_adapted N ε A0 A M Cs G Zr hZc hZa hstop t


/-- The mark map `B_0 ↦ B0eff G B_0` is measurable. -/
theorem measurable_B0eff (G : Geometry) : Measurable (B0eff G) := by
  by_cases h : G = .torus
  · have e : B0eff G = fun _ => 0 := funext fun b => by simp [B0eff, h]
    rw [e]; exact measurable_const
  · have e : B0eff G = id := funext fun b => by simp [B0eff, h]
    rw [e]; exact measurable_id

/-- The frame map `(z, Y, B_0) ↦ thetaInit` is measurable. -/
theorem measurable_thetaInit (I : Interaction) (N : ℕ) :
    Measurable (fun q : Config N × (Pos × Pos) => thetaInit I N q.1 q.2.1 q.2.2) := by
  unfold thetaInit
  by_cases hg : I.geom = .torus
  · simp only [if_pos hg]; exact measurable_fst
  · simp only [if_neg hg]
    by_cases hN0 : 0 < N
    · simp only [dif_pos hN0]
      have hpos1 : ∀ j : Fin N, Measurable fun q : Config N × (Pos × Pos) => (q.1 j).1 :=
        fun j => measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
      have hpos2 : ∀ j : Fin N, Measurable fun q : Config N × (Pos × Pos) => (q.1 j).2 :=
        fun j => measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)
      have hY : Measurable fun q : Config N × (Pos × Pos) => q.2.1 := measurable_fst.comp measurable_snd
      have hB : Measurable fun q : Config N × (Pos × Pos) => q.2.2 := measurable_snd.comp measurable_snd
      exact measurable_pi_iff.2 fun i =>
        ((((hpos1 i).sub (hpos1 ⟨0, hN0⟩)).add hY).prodMk ((hpos2 i).add hB))
    · simp only [dif_neg hN0]; exact measurable_fst

/-- On the unit ball the mark `B_0` has `‖B0eff‖ ≤ 1`, `unifBall`-almost everywhere. -/
theorem ae_unifBall_B0 (G : Geometry) : ∀ᵐ b ∂(unifBall : Measure Pos), ‖B0eff G b‖ ≤ 1 := by
  by_cases h : G = .torus
  · exact Filter.Eventually.of_forall fun b => by simp [B0eff, h]
  · have hb : ∀ᵐ b ∂(unifBall : Measure Pos), b ∈ Metric.ball (0 : Pos) 1 := by
      rw [MeasureTheory.ae_iff]
      have hset : {a : Pos | ¬ a ∈ Metric.ball (0 : Pos) 1} = (Metric.ball (0 : Pos) 1)ᶜ := rfl
      unfold unifBall
      rw [hset, Measure.smul_apply, Measure.restrict_apply measurableSet_ball.compl,
        Set.compl_inter_self, measure_empty, smul_zero]
    filter_upwards [hb] with b hb'
    have e : B0eff G b = b := by simp [B0eff, h]
    rw [e]
    exact (mem_ball_zero_iff.1 hb').le

/-- **Mark bound for `nuH`.** The mark `B_0` of `nuH` satisfies `‖B_0‖ ≤ 1` almost surely
(the mark is carried by the unit ball). Needed to see that `ζ_1` does not change `muK`. -/
theorem nuH_B0_le (I : Interaction) (N : ℕ) (μN : Measure (Config N)) (ρ0 : ℝ) :
    ∀ᵐ u ∂(nuH I N μN ρ0), ‖B0eff I.geom u.2‖ ≤ 1 := by
  have hf : Measurable (fun q : Config N × (Pos × Pos) =>
      (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInit I N).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hfin : IsFiniteMeasure (unifBall : Measure Pos) := by
    constructor
    unfold unifBall
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (measure_ball_pos volume (0 : Pos) one_pos))
      measure_ball_lt_top
  haveI : IsFiniteMeasure ((unifBall : Measure Pos).prod (unifBall : Measure Pos)) := inferInstance
  have hprod : ∀ᵐ q ∂((μN.restrict {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod
      ((unifBall : Measure Pos).prod (unifBall : Measure Pos))), ‖B0eff I.geom q.2.2‖ ≤ 1 := by
    rw [MeasureTheory.ae_iff]
    have hE : (unifBall : Measure Pos) {b : Pos | ¬ ‖B0eff I.geom b‖ ≤ 1} = 0 :=
      MeasureTheory.ae_iff.1 (ae_unifBall_B0 I.geom)
    have hA : {q : Config N × (Pos × Pos) | ¬ ‖B0eff I.geom q.2.2‖ ≤ 1} =
        Set.univ ×ˢ (Set.univ ×ˢ {b : Pos | ¬ ‖B0eff I.geom b‖ ≤ 1}) := by
      ext q; simp
    rw [hA, Measure.prod_prod, Measure.prod_prod, hE, mul_zero, mul_zero]
  have hmeas : MeasurableSet {x : UH N | ‖B0eff I.geom x.2‖ ≤ 1} :=
    measurableSet_le (measurable_norm.comp ((measurable_B0eff I.geom).comp measurable_snd))
      measurable_const
  unfold nuH
  refine (MeasureTheory.ae_map_iff (p := fun u : UH N => ‖B0eff I.geom u.2‖ ≤ 1)
    hf.aemeasurable hmeas).2 ?_
  filter_upwards [hprod] with q hq
  have hidem : B0eff I.geom (B0eff I.geom q.2.2) = B0eff I.geom q.2.2 := by
    by_cases h : I.geom = .torus
    · simp [B0eff, h]
    · simp [B0eff, h]
  rw [hidem]
  exact hq

end stop

end VPFPChaos.Hierarchy
