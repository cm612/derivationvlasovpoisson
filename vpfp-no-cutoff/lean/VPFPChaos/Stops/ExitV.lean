module

public import VPFPChaos.Stops.ExitMass
public import VPFPChaos.Stops.ExitTools
public import VPFPChaos.Stops.Mesh
public import VPFPChaos.Stops.Initial

/-! # The velocity exit estimate (Section 5, `exit_V`)

Exits by speed: outside the noise event, an exit by speed is witnessed at a mesh point by a label
`i` with `|V_i| ≥ M√L - 4` (`exitV_mesh`). The reduction `exitMass_mesh` bounds the exit mass by the
time-zero part (`initial_speed`), the noise (`noise_event`) and the sum over mesh points and labels of
the `E`-operator of the speed indicator. Each term is bounded by `dual_free_bound` with `k = 1` and
the Gaussian velocity tail of the free weight. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction} (D : ExitData I)

/-- The speed indicator on one particle: `1{s ≤ |v_0|}`. -/
noncomputable def speedInd (s : ℝ) (w : Fin 1 → Phase) : ℝ≥0∞ :=
  if s ≤ ‖(w 0).2‖ then 1 else 0

theorem measurable_speedInd (s : ℝ) : Measurable (speedInd s) := by
  unfold speedInd
  exact Measurable.ite (measurableSet_le measurable_const
      ((measurable_snd.comp (measurable_pi_apply 0)).norm)) measurable_const measurable_const

/-- The free weight of one particle factors into the position and the velocity weight. -/
theorem ofReal_freeW_one (G : Geometry) (l0 : ℝ) (hk : 0 < 1) (w : Fin 1 → Phase) :
    ENNReal.ofReal (freeW G l0 hk w) = omegaWt (w 0).1 * qv l0 (w 0).2 := by
  have hexp : -(l0 / 2) * ∑ i, ‖(w i).2‖ ^ 2 / 255 = -(l0 / 510) * ‖(w 0).2‖ ^ 2 := by
    rw [Fin.sum_univ_one]
    ring
  have hom : omegaFac G hk w = omegaW (w 0).1 := by
    cases G with
    | whole =>
      unfold omegaFac
      rw [if_pos rfl]
      rfl
    | torus =>
      unfold omegaFac
      rw [if_neg (by decide), Fin.prod_univ_one]
  have ha : 0 ≤ omegaFac G hk w ^ (-(1 / 255 : ℝ)) :=
    Real.rpow_nonneg (omegaFac_pos G hk w).le _
  unfold freeW qv omegaWt
  rw [hexp, hom] at *
  rw [ENNReal.ofReal_mul ha]

/-- **One-particle speed integral.** The free-weight integral against the speed indicator is at
most `(∫ω) · e^{-(l0/1020) s²} · ∫ e^{-(l0/1020)|v|²}` for `s ≥ 0`. -/
theorem one_particle_integral (G : Geometry) (l0 : ℝ) (hl0 : 0 < l0) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ w : Fin 1 → Phase, speedInd s w * ENNReal.ofReal (freeW G l0 (by norm_num) w) ≤
      (∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (-(l0 / 1020) * s ^ 2)) *
        ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2))) := by
  set g : Phase → ℝ≥0∞ := fun u =>
    omegaWt u.1 * ((if s ≤ ‖u.2‖ then 1 else 0) * qv l0 u.2) with hg
  have hgm : Measurable g :=
    (measurable_omegaWt.comp measurable_fst).mul
      (((Measurable.ite (measurableSet_le measurable_const measurable_snd.norm) measurable_const
        measurable_const)).mul ((measurable_qv l0).comp measurable_snd))
  have hpt : ∀ w : Fin 1 → Phase, speedInd s w * ENNReal.ofReal (freeW G l0 (by norm_num) w) =
      g (MeasurableEquiv.piUnique (fun _ : Fin 1 => Phase) w) := by
    intro w
    rw [ofReal_freeW_one]
    show (if s ≤ ‖(w 0).2‖ then 1 else 0) * (omegaWt (w 0).1 * qv l0 (w 0).2) =
      omegaWt (w 0).1 * ((if s ≤ ‖(w 0).2‖ then 1 else 0) * qv l0 (w 0).2)
    ring
  have hpoint : ∀ v : Pos, (if s ≤ ‖v‖ then (1 : ℝ≥0∞) else 0) * qv l0 v ≤
      ENNReal.ofReal (Real.exp (-(l0 / 1020) * s ^ 2)) *
        ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2)) := by
    intro v
    by_cases h : s ≤ ‖v‖
    · rw [if_pos h, one_mul, qv, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hsq : s ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith
      nlinarith
    · rw [if_neg h, zero_mul]
      exact zero_le
  calc ∫⁻ w : Fin 1 → Phase, speedInd s w * ENNReal.ofReal (freeW G l0 (by norm_num) w)
      = ∫⁻ w : Fin 1 → Phase, g (MeasurableEquiv.piUnique (fun _ : Fin 1 => Phase) w) :=
        lintegral_congr fun w => hpt w
    _ = ∫⁻ u : Phase, g u :=
        (measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure Phase))).lintegral_comp hgm
    _ = (∫⁻ x : Pos, omegaWt x) * ∫⁻ v : Pos, (if s ≤ ‖v‖ then (1 : ℝ≥0∞) else 0) * qv l0 v := by
        have hvol : (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) :=
          rfl
        rw [hvol]
        exact lintegral_prod_mul (measurable_omegaWt.aemeasurable)
          ((Measurable.ite (measurableSet_le measurable_const measurable_norm) measurable_const
            measurable_const).mul (measurable_qv l0)).aemeasurable
    _ ≤ (∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (-(l0 / 1020) * s ^ 2)) *
          ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        calc ∫⁻ v : Pos, (if s ≤ ‖v‖ then (1 : ℝ≥0∞) else 0) * qv l0 v
            ≤ ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(l0 / 1020) * s ^ 2)) *
                ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2)) := lintegral_mono hpoint
          _ = ENNReal.ofReal (Real.exp (-(l0 / 1020) * s ^ 2)) *
                ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


/-- The speed indicator is translation invariant (it only sees the velocities). -/
theorem speedInd_translate (s : ℝ) (a : Pos) (w : Fin 1 → Phase) :
    speedInd s (translate a w) = speedInd s w := rfl

/-- A `{0,1}`-valued function raised to a positive power is unchanged. -/
theorem speedInd_rpow (s : ℝ) (q : ℝ) (hq : 0 < q) (w : Fin 1 → Phase) :
    speedInd s w ^ q = speedInd s w := by
  unfold speedInd
  split_ifs
  · exact ENNReal.one_rpow _
  · exact ENNReal.zero_rpow_of_pos hq

/-- **Single label.** For one label `i` and `s ≥ 0`, the exit-by-speed weight at time `t ≤ T`
is bounded by the dual free estimate with `k = 1`. -/
theorem E_speed_bound [NeZero D.N] (i : Fin D.N) {t : ℝ≥0} (ht : t ≤ D.T) {s : ℝ} (hs : 0 ≤ s) :
    D.E t (fun z => if s ≤ ‖(z i).2‖ then 1 else 0) ≤
      ENNReal.ofReal (D.C0 ^ 1) ^ (1 / 256 : ℝ) *
        ((∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (-(D.l0 / 1020) * s ^ 2)) *
          ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(D.l0 / 1020) * ‖v‖ ^ 2)))) ^ (255 / 256 : ℝ) := by
  have hk : (0 : ℕ) < 1 := Nat.one_pos
  set ι : Fin 1 → Fin D.N := fun _ => i with hι
  have hinj : Function.Injective ι := fun a b _ => Subsingleton.elim a b
  have hmI : Measurable ((Aset I.ε I.geom D.N D.A 1).indicator (speedInd s)) :=
    (measurable_speedInd s).indicator (measurableSet_Aset _ _ _ _ _)
  have hinvI : ∀ a z, (Aset I.ε I.geom D.N D.A 1).indicator (speedInd s) (translate a z) =
      (Aset I.ε I.geom D.N D.A 1).indicator (speedInd s) z :=
    fun a z => indicator_Aset_translate I.ε I.geom D.N D.A 1 (fun a z => speedInd_translate s a z) a z
  have hE : D.E t (fun z => if s ≤ ‖(z i).2‖ then 1 else 0) =
      D.E t (fun z => speedInd s (fun l => z (ι l))) := rfl
  rw [hE, E_indicator_Aset D hk ι hinj ht (measurable_speedInd s) (fun a z => speedInd_translate s a z)]
  have hB : ∀ z ∈ Aset I.ε I.geom D.N D.A 1,
      -(2 / (D.N : ℝ)) * ∑ a : Fin 1, ∑ b : Fin 1,
        (if a < b then I.g ((z a).1 - (z b).1) else 0) ≤ 0 := by
    intro z _
    simp [Fin.sum_univ_one]
  have hS0 : ∀ z, z ∉ Aset I.ε I.geom D.N D.A 1 →
      (Aset I.ε I.geom D.N D.A 1).indicator (speedInd s) z = 0 :=
    fun z hz => Set.indicator_of_notMem hz _
  have hd := dual_free_bound D hk ι hinj ht hmI hinvI (Aset I.ε I.geom D.N D.A 1) subset_rfl 0
    le_rfl hB hS0
  refine hd.trans ?_
  have hpow : ∀ z, (Aset I.ε I.geom D.N D.A 1).indicator (speedInd s) z ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (freeW I.geom D.l0 hk z) ≤ speedInd s z * ENNReal.ofReal (freeW I.geom D.l0 hk z) := by
    intro z
    by_cases hz : z ∈ Aset I.ε I.geom D.N D.A 1
    · rw [Set.indicator_of_mem hz, speedInd_rpow s _ (by norm_num)]
    · rw [Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
      exact zero_le
  have hint := lintegral_mono (μ := (volume : Measure (Fin 1 → Phase))) hpow
  have hint2 := one_particle_integral I.geom D.l0 D.hl0 hs
  have hexp1 : ENNReal.ofReal (Real.exp (D.l0 * 0 / 256)) = 1 := by simp
  rw [hexp1, mul_one]
  exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (hint.trans hint2) (by norm_num)) zero_le

/-- The finite velocity-position constant of the one-particle weight. -/
noncomputable def velKr (l0 : ℝ) : ℝ :=
  ((∫⁻ x : Pos, omegaWt x) * ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2))).toReal

theorem velKr_nonneg (l0 : ℝ) : 0 ≤ velKr l0 := ENNReal.toReal_nonneg

theorem mul_lt_top_velKr (l0 : ℝ) (hl0 : 0 < l0) :
    (∫⁻ x : Pos, omegaWt x) * ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2)) ≠ ⊤ :=
  ENNReal.mul_ne_top omegaWt_lintegral_lt_top.ne (gauss_lintegral_lt_top (l0 / 1020) (by positivity)).ne

/-- **Single label, real form.** `E[1{|V_i| ≥ s}] ≤ C0^{1/256} (Kr e^{-(l0/1020) s²})^{255/256}`. -/
theorem E_speed_real [NeZero D.N] (hl0 : 0 < D.l0) (i : Fin D.N) {t : ℝ≥0} (ht : t ≤ D.T)
    {s : ℝ} (hs : 0 ≤ s) :
    D.E t (fun z => if s ≤ ‖(z i).2‖ then 1 else 0) ≤
      ENNReal.ofReal (D.C0 ^ (1 / 256 : ℝ) *
        (velKr D.l0 * Real.exp (-(D.l0 / 1020) * s ^ 2)) ^ (255 / 256 : ℝ)) := by
  have h1 := E_speed_bound D i ht hs
  have hfin := mul_lt_top_velKr D.l0 hl0
  have hK : ENNReal.ofReal (velKr D.l0) = (∫⁻ x : Pos, omegaWt x) *
      ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(D.l0 / 1020) * ‖v‖ ^ 2)) :=
    ENNReal.ofReal_toReal hfin
  have hrw : (∫⁻ x : Pos, omegaWt x) * (ENNReal.ofReal (Real.exp (-(D.l0 / 1020) * s ^ 2)) *
      ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(D.l0 / 1020) * ‖v‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (-(D.l0 / 1020) * s ^ 2)) * ENNReal.ofReal (velKr D.l0) := by
    rw [hK]; ring
  rw [hrw, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (velKr_nonneg _)) (by norm_num)] at h1
  refine h1.trans (le_of_eq ?_)
  have hC : (0 : ℝ) ≤ D.C0 := zero_le_one.trans D.hC0
  rw [pow_one, ENNReal.ofReal_rpow_of_nonneg hC (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
  congr 1
  rw [mul_comm (Real.exp _)]

/-- **Gaussian tail in power form.** For `M²log N ≥ 64` and `s = M√(log N) - 4`,
`e^{-(l0/1020)s²} ≤ N^{-(l0/4080)M²}`. -/
theorem exp_tail_le (l0 M : ℝ) (hl0 : 0 < l0) (hM : 0 < M) (N : ℕ) (hN : 1 ≤ N)
    (hL : 64 ≤ M ^ 2 * Real.log N) (s : ℝ) (hs : s = M * Real.sqrt (Real.log N) - 4) :
    Real.exp (-(l0 / 1020) * s ^ 2) ≤ (N : ℝ) ^ (-(l0 / 4080 * M ^ 2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hsq : Real.sqrt (Real.log N) ^ 2 = Real.log N := Real.sq_sqrt hL0
  have hM2 : (M * Real.sqrt (Real.log N)) ^ 2 = M ^ 2 * Real.log N := by rw [mul_pow, hsq]
  have hMs0 : 0 ≤ M * Real.sqrt (Real.log N) := mul_nonneg hM.le (Real.sqrt_nonneg _)
  have h8 : 8 ≤ M * Real.sqrt (Real.log N) := by nlinarith
  have hs2 : M * Real.sqrt (Real.log N) / 2 ≤ s := by rw [hs]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hsq2 : M ^ 2 * Real.log N / 4 ≤ s ^ 2 := by
    have := mul_le_mul hs2 hs2 (by positivity) hs0
    nlinarith
  have hexp : -(l0 / 1020) * s ^ 2 ≤ -(l0 / 4080 * M ^ 2) * Real.log N := by
    have := mul_le_mul_of_nonneg_left hsq2 (by positivity : (0 : ℝ) ≤ l0 / 1020)
    nlinarith
  rw [Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.2
  have hcomm : Real.log N * (-(l0 / 4080 * M ^ 2)) = -(l0 / 4080 * M ^ 2) * Real.log N := mul_comm _ _
  linarith

/-- **Single label, power form.** For `M²log N ≥ 64` the exit-by-speed term of one label and one
mesh time is at most `C N^{-(l0/4080)(255/256)M²}`. -/
theorem E_speed_power (D : ExitData I) [NeZero D.N] (hl0 : 0 < D.l0) {M : ℝ} (hM : 0 < M)
    (hL : 64 ≤ M ^ 2 * Real.log D.N) (i : Fin D.N) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.E t (fun z => if M * Real.sqrt (Real.log D.N) - 4 ≤ ‖(z i).2‖ then 1 else 0) ≤
      ENNReal.ofReal (D.C0 ^ (1 / 256 : ℝ) * velKr D.l0 ^ (255 / 256 : ℝ) *
        (D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2 * (255 / 256 : ℝ)))) := by
  have hN1 : 1 ≤ D.N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hL0 : 0 ≤ Real.log D.N := Real.log_nonneg (by exact_mod_cast hN1)
  have hsq : Real.sqrt (Real.log D.N) ^ 2 = Real.log D.N := Real.sq_sqrt hL0
  have hM2 : (M * Real.sqrt (Real.log D.N)) ^ 2 = M ^ 2 * Real.log D.N := by rw [mul_pow, hsq]
  have hMs0 : 0 ≤ M * Real.sqrt (Real.log D.N) := mul_nonneg hM.le (Real.sqrt_nonneg _)
  have h8 : 8 ≤ M * Real.sqrt (Real.log D.N) := by nlinarith
  have hs0 : (0 : ℝ) ≤ M * Real.sqrt (Real.log D.N) - 4 := by linarith
  have hE := E_speed_real D hl0 i ht hs0
  have hexp := exp_tail_le D.l0 M hl0 hM D.N hN1 hL _ rfl
  have hC : (0 : ℝ) ≤ D.C0 ^ (1 / 256 : ℝ) := Real.rpow_nonneg (zero_le_one.trans D.hC0) _
  have hNnn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  have key : (velKr D.l0 * Real.exp (-(D.l0 / 1020) * (M * Real.sqrt (Real.log D.N) - 4) ^ 2)) ^
      (255 / 256 : ℝ) ≤ velKr D.l0 ^ (255 / 256 : ℝ) *
        (D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2 * (255 / 256 : ℝ))) := by
    calc (velKr D.l0 * Real.exp (-(D.l0 / 1020) * (M * Real.sqrt (Real.log D.N) - 4) ^ 2)) ^
          (255 / 256 : ℝ) ≤ (velKr D.l0 * (D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2))) ^ (255 / 256 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg (velKr_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hexp (velKr_nonneg _)) (by norm_num)
      _ = velKr D.l0 ^ (255 / 256 : ℝ) * ((D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2))) ^ (255 / 256 : ℝ) :=
          Real.mul_rpow (velKr_nonneg _) (Real.rpow_nonneg hNnn _)
      _ = velKr D.l0 ^ (255 / 256 : ℝ) * (D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2 * (255 / 256 : ℝ))) := by
          rw [← Real.rpow_mul hNnn]
          congr 2
          ring
  refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
  calc D.C0 ^ (1 / 256 : ℝ) * (velKr D.l0 * Real.exp (-(D.l0 / 1020) *
          (M * Real.sqrt (Real.log D.N) - 4) ^ 2)) ^ (255 / 256 : ℝ)
      ≤ D.C0 ^ (1 / 256 : ℝ) * (velKr D.l0 ^ (255 / 256 : ℝ) *
          (D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2 * (255 / 256 : ℝ)))) :=
        mul_le_mul_of_nonneg_left key hC
    _ = D.C0 ^ (1 / 256 : ℝ) * velKr D.l0 ^ (255 / 256 : ℝ) *
          (D.N : ℝ) ^ (-(D.l0 / 4080 * M ^ 2 * (255 / 256 : ℝ))) := by ring

/-- The noise event of the mesh (as in `noise_event`) is measurable. -/
theorem measurableSet_noise (D : ExitData I) :
    MeasurableSet {p : Samp (UH D.N) D.N | ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)} := by
  have hset : {p : Samp (UH D.N) D.N | ∃ (m : ℕ) (i : Fin D.N), (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3 ∧
      1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal)
        (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)} =
      ⋃ (m : ℕ), ⋃ (i : Fin D.N), ({p : Samp (UH D.N) D.N | (m : ℝ) ≤ D.T * (D.N : ℝ) ^ 3} ∩
        {p : Samp (UH D.N) D.N | 1 / Real.sqrt (2 * I.σ) ≤ VPFPChaos.oscSup
          (((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (((D.N : ℝ) ^ (-(3 : ℝ))).toNNReal) (p.2 i)}) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [hset]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun i => ?_
  refine (MeasurableSet.const _).inter ?_
  exact measurableSet_le measurable_const
    ((measurable_oscSup _ _).comp ((measurable_pi_apply i).comp measurable_snd))

/-- A mesh time `m N^{-3} ≤ T` for `m ≤ ⌊T N³⌋`. -/
theorem mesh_time_le (T : ℝ≥0) (N : ℕ) (hN : 1 ≤ N) (m : ℕ) (hm : m ≤ ⌊(T : ℝ) * (N : ℝ) ^ 3⌋₊) :
    ((m : ℝ) * (N : ℝ) ^ (-(3 : ℝ))).toNNReal ≤ T := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hfl : (m : ℝ) ≤ (T : ℝ) * (N : ℝ) ^ 3 :=
    (Nat.cast_le.2 hm).trans (Nat.floor_le (mul_nonneg hT0 (by positivity)))
  have hinv : (N : ℝ) ^ (-(3 : ℝ)) * (N : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg hNpos.le, ← Real.rpow_natCast]
    norm_num
    exact inv_mul_cancel₀ (by positivity)
  rw [Real.toNNReal_le_iff_le_coe]
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_nonneg hNpos.le _
  calc (m : ℝ) * (N : ℝ) ^ (-(3 : ℝ)) ≤ ((T : ℝ) * (N : ℝ) ^ 3) * (N : ℝ) ^ (-(3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hfl hpos
    _ = (T : ℝ) := by
        have h' : ((T : ℝ) * (N : ℝ) ^ 3) * (N : ℝ) ^ (-(3 : ℝ)) =
            ((N : ℝ) ^ (-(3 : ℝ)) * (N : ℝ) ^ 3) * (T : ℝ) := by ring
        rw [h', hinv, one_mul]

/-- **Counting.** The sum over `K + 1 ≤ (T0+1) N³` mesh points and `N` labels of `C N^{-κ}` is at
most `(T0+1) C N^{-5}` when `κ ≥ 9`. -/
theorem count_bound (N K : ℕ) (hN : 1 ≤ N) (T0 : ℝ) (hT0 : 0 ≤ T0) (hK : (K : ℝ) ≤ T0 * (N : ℝ) ^ 3)
    (Cb κ : ℝ) (hCb : 0 ≤ Cb) (hκ : 9 ≤ κ) :
    ((K : ℝ) + 1) * (N : ℝ) * (Cb * (N : ℝ) ^ (-κ)) ≤ (T0 + 1) * Cb * (N : ℝ) ^ (-(5 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hn1
  have hKn : (K : ℝ) + 1 ≤ (T0 + 1) * (N : ℝ) ^ 3 := by nlinarith
  have hpow : (N : ℝ) ^ (-κ + 4) = (N : ℝ) ^ (-κ) * (N : ℝ) ^ (4 : ℕ) := by
    rw [Real.rpow_add hn0]
    congr 1
    exact_mod_cast Real.rpow_natCast (N : ℝ) 4
  have hle : (N : ℝ) ^ (-κ + 4) ≤ (N : ℝ) ^ (-(5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc ((K : ℝ) + 1) * (N : ℝ) * (Cb * (N : ℝ) ^ (-κ))
      ≤ ((T0 + 1) * (N : ℝ) ^ 3) * (N : ℝ) * (Cb * (N : ℝ) ^ (-κ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKn hn0.le)
          (mul_nonneg hCb (Real.rpow_nonneg hn0.le _))
    _ = (T0 + 1) * Cb * ((N : ℝ) ^ (-κ) * (N : ℝ) ^ (4 : ℕ)) := by ring
    _ = (T0 + 1) * Cb * (N : ℝ) ^ (-κ + 4) := by rw [hpow]
    _ ≤ (T0 + 1) * Cb * (N : ℝ) ^ (-(5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (by linarith) hCb)

/-- **Velocity exit (`exit_V`).** For `M ≥ M_1` the mass of the exits by speed is at most
`C N^{-5}`. -/
theorem exit_V (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∃ M1 : ℝ, ∀ M : ℝ, M1 ≤ M → ∀ T0 : ℝ≥0,
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 →
      D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by
  by_cases hl0 : 0 < l0
  · obtain ⟨M1i, Ci, N0i, hinit⟩ := initial_speed (I := I) α Mα Λ hα
    obtain ⟨N0m, hmesh0⟩ := exitV_mesh (I := I)
    obtain ⟨Cn, hnoise⟩ := noise_event (I := I)
    refine ⟨max M1i (max 1 (9 * 4080 * 256 / (l0 * 255))), fun M hM T0 => ?_⟩
    have hM1i : M1i ≤ M := (le_max_left _ _).trans hM
    have hM1 : 1 ≤ M := (le_max_left (1 : ℝ) _).trans ((le_max_right M1i _).trans hM)
    have hQM : 9 * 4080 * 256 / (l0 * 255) ≤ M := (le_max_right (1 : ℝ) _).trans ((le_max_right M1i _).trans hM)
    obtain ⟨N0n, hn⟩ := hnoise T0
    refine ⟨max Ci 0 + max Cn 0 + ((T0 : ℝ) + 1) * (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ)),
      max (max N0i N0m) (max N0n (⌈Real.exp (64 / M ^ 2)⌉₊ + 1)), ?_⟩
    intro D hα' hMα' hΛ' hl hC0' hD hT hN
    have hNi : N0i ≤ D.N := ((le_max_left N0i N0m).trans (le_max_left _ _)).trans hN
    have hNm : N0m ≤ D.N := ((le_max_right N0i N0m).trans (le_max_left _ _)).trans hN
    have hNn : N0n ≤ D.N := ((le_max_left N0n (⌈Real.exp (64 / M ^ 2)⌉₊ + 1)).trans (le_max_right _ _)).trans hN
    have hNc : ⌈Real.exp (64 / M ^ 2)⌉₊ + 1 ≤ D.N :=
      ((le_max_right N0n (⌈Real.exp (64 / M ^ 2)⌉₊ + 1)).trans (le_max_right _ _)).trans hN
    have hxN : Real.exp (64 / M ^ 2) ≤ (D.N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (64 / M ^ 2)⌉₊ ≤ D.N))
    have hNpos : 0 < D.N := Nat.cast_pos.1 (lt_of_lt_of_le (Real.exp_pos _) hxN)
    haveI : NeZero D.N := ⟨by omega⟩
    have hN1 : 1 ≤ D.N := hNpos
    have hMpos : 0 < D.M := by rw [hD]; linarith
    have hlog : 64 / M ^ 2 ≤ Real.log D.N := by
      have := Real.log_le_log (Real.exp_pos _) hxN
      rwa [Real.log_exp] at this
    have hL : 64 ≤ D.M ^ 2 * Real.log D.N := by
      rw [hD]
      have h64 : M ^ 2 * (64 / M ^ 2) = 64 := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg M)]
    have hκ : 9 ≤ l0 / 4080 * D.M ^ 2 * (255 / 256) := by
      rw [hD]
      have hQ : 9 * 4080 * 256 / (l0 * 255) ≤ M ^ 2 := by nlinarith
      have e : l0 / 4080 * (255 / 256) * (9 * 4080 * 256 / (l0 * 255)) = 9 := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ l0 / 4080 * (255 / 256))]
    have hTT : (D.T : ℝ) ≤ (T0 : ℝ) := NNReal.coe_le_coe.2 hT
    have hN3 : (0 : ℝ) ≤ (D.N : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
    have hK : ((⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ : ℕ) : ℝ) ≤ (T0 : ℝ) * (D.N : ℝ) ^ 3 :=
      (Nat.floor_le (mul_nonneg (NNReal.coe_nonneg D.T) hN3)).trans (mul_le_mul_of_nonneg_right hTT hN3)
    have hmap : Measurable (fun u : UH D.N => (u.2, u.1)) := measurable_snd.prodMk measurable_fst
    have hEx0 : MeasurableSet {u : UH D.N | BadV I.geom D.N D.M u.2 u.1} :=
      hmap (measurableSet_BadV_joint I.geom D.N D.M)
    have hF : ∀ j : Fin D.N, MeasurableSet {z : Config D.N | D.M * Real.sqrt (Real.log D.N) - 4 ≤ ‖(z j).2‖} :=
      fun j => measurableSet_le measurable_const ((measurable_snd.comp (measurable_pi_apply j)).norm)
    have hE := exitMass_mesh D (fun u z => BadV I.geom D.N D.M u.2 z) hEx0
      (fun (j : Fin D.N) (z : Config D.N) => D.M * Real.sqrt (Real.log D.N) - 4 ≤ ‖(z j).2‖) hF _
      (measurableSet_noise D) ((D.N : ℝ) ^ (-(3 : ℝ))) ⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊
      (by
        filter_upwards [hmesh0 T0 D hT hNm] with p hp hpN hpos hle hEx
        obtain ⟨m, i, hm, hlt, hFi⟩ := hp hpN hpos hle hEx
        exact ⟨m, Nat.le_floor hm, hlt, i, hFi⟩)
    refine hE.trans ?_
    have hl0D : 0 < D.l0 := by rw [hl]; exact hl0
    have hC0nn : (0 : ℝ) ≤ C0 := by linarith [D.hC0, hC0']
    have hCb : (0 : ℝ) ≤ C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hC0nn _) (Real.rpow_nonneg (velKr_nonneg _) _)
    have hN1r : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN1
    have hNr0 : (0 : ℝ) ≤ (D.N : ℝ) := by linarith
    have h1 := hinit D hα' hMα' hΛ' (by rw [hD]; exact hM1i) hNi
    have h2 := hn D hT hNn
    have hE_term : ∀ m ∈ Finset.range (⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ + 1), ∀ j : Fin D.N,
        D.E ((m : ℝ) * (D.N : ℝ) ^ (-(3 : ℝ))).toNNReal
          (fun z => if D.M * Real.sqrt (Real.log D.N) - 4 ≤ ‖(z j).2‖ then 1 else 0) ≤
          ENNReal.ofReal (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ) *
            (D.N : ℝ) ^ (-(l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ)))) := by
      intro m hm j
      have ht := mesh_time_le D.T D.N hN1 m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      have := E_speed_power D hl0D hMpos hL j ht
      rw [hC0', hl] at this
      exact this
    have hcount : ∑ m ∈ Finset.range (⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ + 1), ∑ j : Fin D.N,
        ENNReal.ofReal (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ) *
          (D.N : ℝ) ^ (-(l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ)))) =
        ENNReal.ofReal (((⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) *
          (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ) *
            (D.N : ℝ) ^ (-(l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ))))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcb : ((⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) *
          (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ) *
            (D.N : ℝ) ^ (-(l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ)))) ≤
        ((T0 : ℝ) + 1) * (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ)) * (D.N : ℝ) ^ (-(5 : ℝ)) := by
      have hc := count_bound D.N ⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ hN1 (T0 : ℝ) (NNReal.coe_nonneg T0) hK _
        (l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ)) hCb hκ
      have e : ((⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) *
          (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ) *
            (D.N : ℝ) ^ (-(l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ)))) =
          (((⌊(D.T : ℝ) * (D.N : ℝ) ^ 3⌋₊ : ℕ) : ℝ) + 1) * (D.N : ℝ) *
          ((C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ)) *
            (D.N : ℝ) ^ (-(l0 / 4080 * D.M ^ 2 * (255 / 256 : ℝ)))) := by
        push_cast
        ring
      rw [e]
      exact hc
    have hsum := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hE_term m hm j
    have hpos_a : (0 : ℝ) ≤ max Ci 0 * (D.N : ℝ) ^ (-(5 : ℝ)) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hNr0 _)
    have hpos_b : (0 : ℝ) ≤ max Cn 0 * (D.N : ℝ) ^ (-(5 : ℝ)) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hNr0 _)
    have hpos_c : (0 : ℝ) ≤ ((T0 : ℝ) + 1) * (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ)) *
        (D.N : ℝ) ^ (-(5 : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) hCb) (Real.rpow_nonneg hNr0 _)
    have hN10 : (D.N : ℝ) ^ (-(10 : ℝ)) ≤ (D.N : ℝ) ^ (-(5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    have hA : ENNReal.ofReal (Ci * (D.N : ℝ) ^ (-(10 : ℝ))) ≤ ENNReal.ofReal (max Ci 0 * (D.N : ℝ) ^ (-(5 : ℝ))) :=
      ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hNr0 _)).trans (mul_le_mul_of_nonneg_left hN10 (le_max_right _ _)))
    have hB : ENNReal.ofReal (Cn * (D.N : ℝ) ^ (-(10 : ℝ))) ≤ ENNReal.ofReal (max Cn 0 * (D.N : ℝ) ^ (-(5 : ℝ))) :=
      ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hNr0 _)).trans (mul_le_mul_of_nonneg_left hN10 (le_max_right _ _)))
    calc _ ≤ ENNReal.ofReal (max Ci 0 * (D.N : ℝ) ^ (-(5 : ℝ))) +
          ENNReal.ofReal (max Cn 0 * (D.N : ℝ) ^ (-(5 : ℝ))) +
          ENNReal.ofReal (((T0 : ℝ) + 1) * (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ)) *
            (D.N : ℝ) ^ (-(5 : ℝ))) := by
          refine add_le_add (add_le_add (h1.trans hA) (h2.trans hB)) ?_
          exact hsum.trans ((le_of_eq hcount).trans (ENNReal.ofReal_le_ofReal hcb))
      _ = ENNReal.ofReal (max Ci 0 * (D.N : ℝ) ^ (-(5 : ℝ)) + max Cn 0 * (D.N : ℝ) ^ (-(5 : ℝ)) +
          ((T0 : ℝ) + 1) * (C0 ^ (1 / 256 : ℝ) * velKr l0 ^ (255 / 256 : ℝ)) *
            (D.N : ℝ) ^ (-(5 : ℝ))) := by
          rw [ENNReal.ofReal_add (add_nonneg hpos_a hpos_b) hpos_c, ENNReal.ofReal_add hpos_a hpos_b]
      _ = _ := by congr 1; ring

  · refine ⟨0, fun M _ T0 => ⟨0, 2, fun D _ _ _ hl _ _ _ _ => absurd (by rw [← hl]; exact D.hl0) hl0⟩⟩

end VPFPChaos.Stops

end
