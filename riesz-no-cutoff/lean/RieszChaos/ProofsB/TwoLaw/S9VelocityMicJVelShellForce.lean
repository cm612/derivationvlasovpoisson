module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellForce
public import RieszChaos.ProofsB.TwoLaw.S9VelocityMicJVelFlowBasic
public import RieszChaos.ProofsB.TwoLaw.S9VelocityMicJVelShellTerm
public import RieszChaos.ProofsB.TwoLaw.ShellVisits

/-! Version for two laws of
`RieszChaos.ProofsB.S9.Velocity.MicJVelShellForce`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}
set_option maxHeartbeats 790000 in

lemma micJVel_force_weighted_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd1 : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlpos : 0 < lval)
    (hlh : lval ≤ signH row N)
    {Cw : ℝ} (hCw0 : 0 ≤ Cw) {h0w : ℝ} (hh0wpos : 0 < h0w)
    (hweighted : ∀ r h s u : ℝ, 0 < r → r ≤ h → 0 < h → h ≤ h0w →
      s ∈ Set.Icc (0 : ℝ) T → 0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
        ∫⁻ zj : Phase, ENNReal.ofReal
            (Set.indicator {zj : Phase |
                ‖position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
          ∂(vlasovMeasure lawD s)
          ≤ ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + (row.d : ℝ))))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) (k : ℕ)
    (hc_le_h : micJVelC row lval k ≤ signH row N)
    (hh0w : ((3 / 2 : ℝ) * (2 : ℝ) ^ (predictionP row)) * signH row N ≤ h0w) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∫ z' : Phase, (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
        ∂(vlasovMeasure lawD s) ≤ micJVelQ row Cw lval k u := by
  have hd12 : (row.d : ℝ) < 1 / 2 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  intro u hu
  set p : ℝ := predictionP row with hpdef
  set d : ℝ := (row.d : ℝ) with hddef
  set Cr : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ p with hCrdef
  have hp0 : 0 < p := by rw [hpdef]; exact predictionP_pos_s1 hd1
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hp1 : 1 ≤ p := by
    rw [hpdef]
    unfold predictionP
    rw [le_div_iff₀ (by linarith : 0 < 1 - (row.d : ℝ))]
    linarith [hd0]
  have h2p_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1
  have hCrpos : 0 < Cr := by rw [hCrdef]; positivity
  have hCr_ge1 : 1 ≤ Cr := by rw [hCrdef]; nlinarith [h2p_ge2]
  set U : ℝ := micJVelU k with hUdef
  set c : ℝ := micJVelC row lval k with hcdef
  have hU0 : 0 < U := by rw [hUdef]; exact micJVelU_pos k
  have hc0 : 0 < c := by rw [hcdef]; exact micJVelC_pos hlpos k
  have hU_eq : U = (1 / 2 : ℝ) ^ k := by rw [hUdef]; rfl
  have hc_eq : c = lval * U ^ (-p) := by rw [hcdef, hUdef, hpdef]; rfl
  have hposH : 0 < signH row N := signH_pos' row hN
  have hhle1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hh0w' : Cr * signH row N ≤ h0w := by
    simpa [hCrdef, hpdef] using hh0w
  set r : ℝ := Cr * c with hrdef
  have hr : 0 < r := by rw [hrdef]; exact mul_pos hCrpos hc0
  have hrh0w : r ≤ h0w := by
    rw [hrdef]
    calc Cr * c ≤ Cr * signH row N := by gcongr
      _ ≤ h0w := hh0w'
  have huw : u ≤ h0w := by
    calc u ≤ signH row N := hu.2
      _ ≤ h0w := by nlinarith [hposH, hh0w', hCr_ge1]
  have hu1 : u ≤ 1 := le_trans hu.2 hhle1
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsuprof : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu1]⟩
  have hFlowCont : Continuous (fun zj : Phase => flow.Φ (s + u) s zj) :=
    RieszChaos.ProofsB.flow_two_time_continuous_gen hframe hsprof hsuprof
  have hpos_cont : Continuous (fun q : Phase => position q) := by
    simpa [position] using (continuous_fst : Continuous (fun q : Phase => q.1))
  have hBall_meas : MeasurableSet {z' : Phase |
      ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤ 2 * r} := by
    have h1 : Measurable (fun z' : Phase =>
        ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖) :=
      ((continuous_const.sub (hpos_cont.comp hFlowCont)).norm).measurable
    exact measurableSet_le h1 measurable_const
  have hRint : Integrable (fun z' : Phase =>
      (if ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤ 2 * r
        then (1 : ℝ) else 0) *
        ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure lawD s) := by
    have heq : (fun z' : Phase =>
        (if ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤ 2 * r
          then (1 : ℝ) else 0) *
          ‖rieszKernel α (position z' - ζ)‖) =
        {z' : Phase |
          ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤ 2 * r}.indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) := by
      funext z'
      by_cases h : ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤ 2 * r
      · simp [h]
      · simp [h]
    rw [heq]
    exact micJVel_set_kernel_integrable_gen (f := f) hbase hα hs ζ hBall_meas
  have hpoint : ∀ z' : Phase,
      (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z' ≤
      (if ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤ 2 * r
        then (1 : ℝ) else 0) * ‖rieszKernel α (position z' - ζ)‖ := by
    intro z'
    by_cases hz : z' ∈ micJVelForceSet (f := f) flow row N lval s z k u
    · rw [Set.indicator_of_mem hz]
      have hWmem : velocity (independentRel flow.Φ s u z z') ∈
          micJVelShellSet row N lval k := hz.1
      have hgeom := micJVel_shell_geometry (row := row) hd1 hN hlpos hlh hWmem
      obtain ⟨_, _, _, _, _, hBle, _, _⟩ := hgeom
      have hBle' : predictionRadius row N lval
          (velocity (independentRel flow.Φ s u z z')) ≤ (2 : ℝ) ^ p * c := by
        simpa [hpdef, hU_eq, hc_eq] using hBle
      have hYle : ‖position (independentRel flow.Φ s u z z')‖ ≤
          3 * ((2 : ℝ) ^ p * c) := by
        calc ‖position (independentRel flow.Φ s u z z')‖
            ≤ 3 * predictionRadius row N lval
                (velocity (independentRel flow.Φ s u z z')) := hz.2
          _ ≤ 3 * ((2 : ℝ) ^ p * c) := by gcongr
      have hcond : ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ ≤
          2 * r := by
        have heq : ‖position (flow.Φ (s + u) s z) - position (flow.Φ (s + u) s z')‖ =
            ‖position (independentRel flow.Φ s u z z')‖ := by
          simp [independentRel, position]
        rw [heq]
        have h2r : 2 * r = 3 * ((2 : ℝ) ^ p * c) := by
          rw [hrdef, hCrdef]
          ring
        rw [h2r]
        exact hYle
      rw [if_pos hcond, one_mul]
    · rw [Set.indicator_of_notMem hz]
      split_ifs <;> simp [norm_nonneg]
  have hIntMono := integral_mono_of_nonneg
    (μ := vlasovMeasure lawD s)
    (Eventually.of_forall (fun z' => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z'))
    hRint (Eventually.of_forall hpoint)
  have hw := micJVel_weighted_force_le_gen (flow := flow) (hbase := hbase)
    (hframe := hframe) (hα := hα) (hCw0 := hCw0) (hweighted := hweighted)
    (r := r) (h := h0w) (s := s) (u := u)
    hr hrh0w hh0wpos le_rfl hs hu.1 huw hu1 ζ z
  have hBforce_eq : micJVelBforce row Cw = Cw * Cr ^ 3 := by
    rw [micJVelBforce, hCrdef, hpdef]
  have hQbound : Cw * r ^ 3 * (r + u) ^ (-2 + d) ≤ micJVelQ row Cw lval k u := by
    have hcu_pos : 0 < c + u := by linarith [hc0, hu.1]
    have hcu_le : c + u ≤ r + u := by
      have hcr : c ≤ r := by
        rw [hrdef]
        nlinarith [hc0, hCr_ge1]
      linarith
    have hpow : (r + u) ^ (-2 + d) ≤ (c + u) ^ (-2 + d) :=
      Real.rpow_le_rpow_of_nonpos hcu_pos hcu_le (by linarith [hd12])
    have hr3 : r ^ 3 = Cr ^ 3 * c ^ 3 := by rw [hrdef]; ring
    have hBnn : 0 ≤ micJVelBforce row Cw * c ^ 3 := by
      rw [hBforce_eq]
      exact mul_nonneg (mul_nonneg hCw0 (pow_nonneg hCrpos.le 3)) (pow_nonneg hc0.le 3)
    calc Cw * r ^ 3 * (r + u) ^ (-2 + d)
        = Cw * (Cr ^ 3 * c ^ 3) * (r + u) ^ (-2 + d) := by rw [hr3]
      _ = (Cw * Cr ^ 3) * c ^ 3 * (r + u) ^ (-2 + d) := by ring
      _ = micJVelBforce row Cw * c ^ 3 * (r + u) ^ (-2 + d) := by
          rw [← hBforce_eq]
      _ ≤ micJVelBforce row Cw * c ^ 3 * (c + u) ^ (-2 + d) := by gcongr
      _ = micJVelQ row Cw lval k u := by
          simp only [micJVelQ, hcdef, hddef]
  exact hIntMono.trans (hw.trans hQbound)
set_option maxHeartbeats 790000 in

lemma micJVel_force_coord_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd1 : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlpos : 0 < lval)
    (hlh : lval ≤ signH row N)
    {Cv : ℝ} (hCv0 : 0 ≤ Cv) {u₀ : ℝ} (hu0pos : 0 < u₀)
    (hcoord : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) u₀,
      ∀ z ζ, ∀ b R : ℝ, 0 < b → b ≤ 1 / 4 → 0 < R →
        ∫ z' : Phase,
          (if ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
              ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R
            then (1 : ℝ) else 0) *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s)
          ≤ Cv * R ^ 3 * b ^ (1 + (row.d : ℝ)))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) (k : ℕ)
    (hc_le_h : micJVelC row lval k ≤ signH row N)
    (hu0h : signH row N ≤ u₀)
    (hsmall : 3 * (2 : ℝ) ^ (predictionP row) * signH row N ≤ 1 / 4)
    (hk : 1 ≤ k) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∫ z' : Phase, (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
        ∂(vlasovMeasure lawD s) ≤ micJVelForceCoordBnd row Cv lval k := by
  intro u hu
  set p : ℝ := predictionP row with hpdef
  set d : ℝ := (row.d : ℝ) with hddef
  set U : ℝ := micJVelU k with hUdef
  set c : ℝ := micJVelC row lval k with hcdef
  have hU0 : 0 < U := by rw [hUdef]; exact micJVelU_pos k
  have hc0 : 0 < c := by rw [hcdef]; exact micJVelC_pos hlpos k
  have hU_eq : U = (1 / 2 : ℝ) ^ k := by rw [hUdef]; rfl
  have hc_eq : c = lval * U ^ (-p) := by rw [hcdef, hUdef, hpdef]; rfl
  have hhle1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hsmall' : 3 * (2 : ℝ) ^ p * signH row N ≤ 1 / 4 := by
    simpa [hpdef] using hsmall
  have hU1 : U ≤ 1 / 2 := by
    rw [hU_eq]
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [hj, pow_succ']
    have hpowj : (1 / 2 : ℝ) ^ j ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [hpowj]
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := le_trans hu.2 hhle1
  set b : ℝ := 3 * (2 : ℝ) ^ p * c with hbdef
  set R : ℝ := 2 * U with hRdef
  have hbpos : 0 < b := by rw [hbdef]; positivity
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hb_le14 : b ≤ 1 / 4 := by
    rw [hbdef]
    calc 3 * (2 : ℝ) ^ p * c ≤ 3 * (2 : ℝ) ^ p * signH row N := by gcongr
      _ ≤ 1 / 4 := hsmall'
  have hcoord_u := hcoord s hs u ⟨hu0, le_trans hu.2 hu0h⟩ z ζ b R hbpos hb_le14 hRpos
  have hcont := micJVel_indPath_contDiff_gen (f := f) hframe hs hu0 hu1
  have hpos_cont : Continuous (fun q : Phase => position q) := by
    simpa [position] using (continuous_fst : Continuous (fun q : Phase => q.1))
  have hvel_cont : Continuous (fun q : Phase => velocity q) := by
    simpa [velocity] using (continuous_snd : Continuous (fun q : Phase => q.2))
  have hYcont : Continuous (fun z' : Phase =>
      position (independentRel flow.Φ s u z z')) := by
    have h1 : Continuous (fun z' : Phase =>
        position (independentPath flow.Φ s u z')) :=
      hpos_cont.comp hcont.continuous
    have heq : (fun z' : Phase => position (independentRel flow.Φ s u z z')) =
        fun z' => position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z') := by
      funext z'; simp [independentRel, independentPath, position]
    rw [heq]; exact continuous_const.sub h1
  have hWcont : Continuous (fun z' : Phase =>
      velocity (independentRel flow.Φ s u z z')) := by
    have h1 : Continuous (fun z' : Phase =>
        velocity (independentPath flow.Φ s u z')) :=
      hvel_cont.comp hcont.continuous
    have heq : (fun z' : Phase => velocity (independentRel flow.Φ s u z z')) =
        fun z' => velocity (independentPath flow.Φ s u z) -
          velocity (independentPath flow.Φ s u z') := by
      funext z'; simp [independentRel, independentPath, velocity]
    rw [heq]; exact continuous_const.sub h1
  have hCoord_meas : MeasurableSet {z' : Phase |
      ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
      ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R} := by
    have h1 : MeasurableSet {z' : Phase |
        ‖position (independentRel flow.Φ s u z z')‖ ≤ b} :=
      measurableSet_le hYcont.norm.measurable measurable_const
    have h2 : MeasurableSet {z' : Phase |
        ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R} :=
      measurableSet_le hWcont.norm.measurable measurable_const
    exact h1.inter h2
  have hRint : Integrable (fun z' : Phase =>
      (if ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
          ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R
        then (1 : ℝ) else 0) *
        ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure lawD s) := by
    have heq : (fun z' : Phase =>
        (if ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
            ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R
          then (1 : ℝ) else 0) *
          ‖rieszKernel α (position z' - ζ)‖) =
        {z' : Phase |
          ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
          ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R}.indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) := by
      funext z'
      by_cases h : ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
          ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R
      · simp [h]
      · simp [h]
    rw [heq]
    exact micJVel_set_kernel_integrable_gen (f := f) hbase hα hs ζ hCoord_meas
  have hpoint : ∀ z' : Phase,
      (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z' ≤
      (if ‖position (independentRel flow.Φ s u z z')‖ ≤ b ∧
          ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R
        then (1 : ℝ) else 0) * ‖rieszKernel α (position z' - ζ)‖ := by
    intro z'
    by_cases hz : z' ∈ micJVelForceSet (f := f) flow row N lval s z k u
    · rw [Set.indicator_of_mem hz]
      have hWmem : velocity (independentRel flow.Φ s u z z') ∈
          micJVelShellSet row N lval k := hz.1
      have hgeom := micJVel_shell_geometry (row := row) hd1 hN hlpos hlh hWmem
      obtain ⟨_, _, _, hρle, _, hBle, _, _⟩ := hgeom
      have hBle' : predictionRadius row N lval
          (velocity (independentRel flow.Φ s u z z')) ≤ (2 : ℝ) ^ p * c := by
        simpa [hpdef, hU_eq, hc_eq] using hBle
      have hYle : ‖position (independentRel flow.Φ s u z z')‖ ≤ b := by
        calc ‖position (independentRel flow.Φ s u z z')‖
            ≤ 3 * predictionRadius row N lval
                (velocity (independentRel flow.Φ s u z z')) := hz.2
          _ ≤ 3 * ((2 : ℝ) ^ p * c) := by gcongr
          _ = b := by rw [hbdef]; ring
      have hρleU : predictionRho row N lval
          (velocity (independentRel flow.Φ s u z z')) ≤ U := by
        rw [hU_eq]
        simpa using hρle
      have hWle : ‖velocity (independentRel flow.Φ s u z z')‖ ≤ R := by
        have hnorm := micJVel_norm_le_of_rho_le (row := row) hd1 hN hlpos hlh
          (U := U) hU0 hU1 hρleU
        rw [hRdef]
        exact hnorm
      rw [if_pos ⟨hYle, hWle⟩, one_mul]
    · rw [Set.indicator_of_notMem hz]
      split_ifs <;> simp [norm_nonneg]
  have hIntMono := integral_mono_of_nonneg
    (μ := vlasovMeasure lawD s)
    (Eventually.of_forall (fun z' => Set.indicator_nonneg (fun _ _ => norm_nonneg _) z'))
    hRint (Eventually.of_forall hpoint)
  have hR3 : R ^ 3 = 8 * U ^ 3 := by rw [hRdef]; ring
  have hbpow : b ^ (1 + d) = (3 * (2 : ℝ) ^ p) ^ (1 + d) * c ^ (1 + d) := by
    rw [hbdef, Real.mul_rpow (by positivity) hc0.le]
  have hAforce_eq : micJVelAforce row Cv =
      Cv * 8 * (3 * (2 : ℝ) ^ p) ^ (1 + d) := by
    rw [micJVelAforce, hpdef, hddef]
  have htail : Cv * R ^ 3 * b ^ (1 + d) =
      micJVelAforce row Cv * U ^ 3 * c ^ (1 + d) := by
    calc Cv * R ^ 3 * b ^ (1 + d)
        = Cv * (8 * U ^ 3) * ((3 * (2 : ℝ) ^ p) ^ (1 + d) * c ^ (1 + d)) := by
            rw [hR3, hbpow]
      _ = (Cv * 8 * (3 * (2 : ℝ) ^ p) ^ (1 + d)) * U ^ 3 * c ^ (1 + d) := by ring
      _ = micJVelAforce row Cv * U ^ 3 * c ^ (1 + d) := by
            rw [← hAforce_eq]
  have hfin := hIntMono.trans (hcoord_u.trans (le_of_eq htail))
  simpa [micJVelForceCoordBnd, hUdef, hcdef, hddef] using hfin
set_option maxHeartbeats 790000 in

lemma micJVel_shellTerm_le_force_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd1 : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlpos : 0 < lval)
    (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) (ζ : Pos) (k : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    micJVelShellTerm_gen lawD (f := f) flow row N lval s z ζ k u ≤
      micJVelCoeffBnd row lval k *
        ∫ z' : Phase, (micJVelForceSet (f := f) flow row N lval s z k u).indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
          ∂(vlasovMeasure lawD s) := by
  have hhle1 : signH row N ≤ 1 := signH_le_one' row hrow hN
  have hu1 : u ≤ 1 := le_trans hu.2 hhle1
  set coeffBound : ℝ := micJVelCoeffBnd row lval k with hcoeffdef
  have hSmeas := measurableSet_micJVelForceSet_gen (f := f) flow hframe row hN hlpos hs
    hu.1 hu1 z k
  have hSint : Integrable (fun z' : Phase =>
      (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z')
      (vlasovMeasure lawD s) :=
    micJVel_set_kernel_integrable_gen (f := f) hbase hα hs ζ hSmeas
  have hRint : Integrable (fun z' : Phase =>
      coeffBound * (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z')
      (vlasovMeasure lawD s) :=
    hSint.const_mul coeffBound
  have hpoint : ∀ z' : Phase,
      micJVelShellCoeff row N lval flow.Φ s z k (u, z') *
        ‖rieszKernel α (position z' - ζ)‖ ≤
      coeffBound * (micJVelForceSet (f := f) flow row N lval s z k u).indicator
        (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z' := by
    intro z'
    by_cases hz : z' ∈ micJVelForceSet (f := f) flow row N lval s z k u
    · have hWmem : velocity (independentRel flow.Φ s u z z') ∈
          micJVelShellSet row N lval k := hz.1
      have hshellcond : (1 / 2 : ℝ) ^ (k + 1) <
            predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ∧
          predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ≤
            (1 / 2 : ℝ) ^ k := by
        simpa [micJVelShellSet] using hWmem
      rw [micJVelShellCoeff_apply, if_pos hshellcond, Set.indicator_of_mem hz]
      have hJC : predictionJCoeff row N lval flow.Φ s z z' u =
          1 / (predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) *
            predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z z')) ^ (2 - (row.d : ℝ))) := by
        simp [predictionJCoeff, hz.2]
      rw [hJC]
      have hgeom := micJVel_shell_geometry (row := row) hd1 hN hlpos hlh hWmem
      obtain ⟨_, _, _, _, _, _, _, hcoeff⟩ := hgeom
      have hcoeff' : 1 / (predictionRho row N lval
            (velocity (independentRel flow.Φ s u z z')) *
            predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z z')) ^ (2 - (row.d : ℝ))) ≤
          coeffBound := by
        simpa [hcoeffdef, micJVelCoeffBnd, micJVelU, micJVelC] using hcoeff
      exact mul_le_mul_of_nonneg_right hcoeff' (norm_nonneg _)
    · by_cases hWmem : velocity (independentRel flow.Φ s u z z') ∈
          micJVelShellSet row N lval k
      · have hYgt : ¬ ‖position (independentRel flow.Φ s u z z')‖ ≤
            3 * predictionRadius row N lval
              (velocity (independentRel flow.Φ s u z z')) := by
          intro hY; exact hz ⟨hWmem, hY⟩
        have hshellcond : (1 / 2 : ℝ) ^ (k + 1) <
              predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ∧
            predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ≤
              (1 / 2 : ℝ) ^ k := by
          simpa [micJVelShellSet] using hWmem
        rw [micJVelShellCoeff_apply, if_pos hshellcond]
        have hJC0 : predictionJCoeff row N lval flow.Φ s z z' u = 0 := by
          simp [predictionJCoeff, hYgt]
        rw [hJC0, Set.indicator_of_notMem hz, zero_mul, mul_zero]
      · have hshellcond : ¬ ((1 / 2 : ℝ) ^ (k + 1) <
              predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ∧
            predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ≤
              (1 / 2 : ℝ) ^ k) := by
          simpa [micJVelShellSet] using hWmem
        rw [micJVelShellCoeff_apply, if_neg hshellcond,
          Set.indicator_of_notMem hz, zero_mul, mul_zero]
  calc micJVelShellTerm_gen lawD (f := f) flow row N lval s z ζ k u
      = ∫ z' : Phase, micJVelShellCoeff row N lval flow.Φ s z k (u, z') *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s) := rfl
    _ ≤ ∫ z' : Phase,
        coeffBound * (micJVelForceSet (f := f) flow row N lval s z k u).indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
          ∂(vlasovMeasure lawD s) := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall (fun z' => ?_)) hRint (Eventually.of_forall hpoint)
      exact mul_nonneg
        (micJVelShellCoeff_nonneg hrow hN hlpos flow.Φ s z k u z') (norm_nonneg _)
    _ = coeffBound * ∫ z' : Phase,
        (micJVelForceSet (f := f) flow row N lval s z k u).indicator
          (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖) z'
          ∂(vlasovMeasure lawD s) := integral_const_mul _ _
end RieszChaos
