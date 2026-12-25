module

public import RieszChaos.ProofsB.S9.MicJWeightedAux
public import RieszChaos.ProofsB.S5.S5Independent
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Proofs.BackwardErrorQ
public import RieszChaos.ProofsB.ShlM2
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# S9 velocity shell: basic independent-flow regularity

Continuity and Taylor estimates for the independent Vlasov flow and its
relative path, used by the coordinate-change estimate.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma micJVel_mem_profile {T s u : ℝ} (hT : 0 ≤ T) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    s ∈ profileTimeInterval T ∧ s + u ∈ profileTimeInterval T := by
  refine ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1, hu0], by linarith [hs.2, hu1]⟩⟩

/-- The two-time characteristic `Φ r' r` is `C¹` in the phase variable. -/
lemma micJVel_flow_contDiff (hframe : IsVlasovFrame α T f Φ)
    {r r' : ℝ} (hr : r ∈ profileTimeInterval T) (hr' : r' ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun z : Phase => Φ r' r z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hcomp : (fun z : Phase => Φ r' r z) =
      (fun y : Phase => Φ r' 0 y) ∘ (fun z : Phase => Φ 0 r z) := by
    funext z
    exact (hframe.characteristics.composition r' hr' 0 h0 r hr z).symm
  rw [hcomp]
  exact (RieszChaos.Proofs.rk_flow_contDiff hframe hr').comp
    (RieszChaos.Proofs.bf_phys_contDiff hframe hr)

/-- The independent path is `C¹` in the initial phase. -/
lemma micJVel_indPath_contDiff (hframe : IsVlasovFrame α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ContDiff ℝ 1 (fun z : Phase => independentPath Φ s u z) := by
  have hT : 0 ≤ T := by linarith [hs.1, hs.2]
  obtain ⟨hs', hsu'⟩ := micJVel_mem_profile hT hs hu0 hu1
  simpa [independentPath] using micJVel_flow_contDiff hframe hs' hsu'

/-- Continuity of the Riesz field along an independent characteristic. -/
lemma micJVel_E_continuous
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (z : Phase) :
    ContinuousOn (fun r : ℝ =>
      rieszField α f (s + r) (position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) u) := by
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ s r z)
      (Set.Icc (0 : ℝ) u) :=
    continuousOn_independentPath hframe.characteristics hs hbase.hT.le hu1 z
  have hpos_cont : Continuous (fun p : Phase => position p) := by
    simpa [position] using (continuous_fst : Continuous (fun p : Phase => p.1))
  have hpos : ContinuousOn (fun r : ℝ =>
      position (independentPath Φ s r z)) (Set.Icc (0 : ℝ) u) :=
    hpos_cont.comp_continuousOn hpath
  have hmap : ContinuousOn (fun r : ℝ =>
      (s + r, position (independentPath Φ s r z))) (Set.Icc (0 : ℝ) u) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk hpos
  have hmaps : Set.MapsTo (fun r : ℝ => (s + r, position (independentPath Φ s r z)))
      (Set.Icc (0 : ℝ) u) (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    intro r hr
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hu1]
  exact (RieszChaos.ProofsB.rieszField_continuousOn hα hbase.toC2).comp hmap hmaps

/-- Velocity integral formula along an independent characteristic. -/
lemma micJVel_velocity_eq_integral
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (z : Phase) :
    velocity (independentPath Φ s u z) =
      velocity z + ∫ r in (0 : ℝ)..u,
        rieszField α f (s + r) (position (independentPath Φ s r z)) :=
  independentPath_velocity_eq_integral hframe.characteristics hs hbase.hT.le
    hu0 hu1 z (micJVel_E_continuous hbase hframe hα hs hu0 hu1 z)

/-- Position integral formula along an independent characteristic. -/
lemma micJVel_position_eq_integral
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (z : Phase) :
    position (independentPath Φ s u z) =
      position z + ∫ r in (0 : ℝ)..u,
        velocity (independentPath Φ s r z) :=
  independentPath_position_eq_integral hframe.characteristics hs hbase.hT.le
    hu0 hu1 z

/-- Continuity in time of the velocity component along an independent path. -/
lemma micJVel_indPath_velocity_continuousOn
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu1 : u ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ => velocity (independentPath Φ s r z)) (Set.Icc (0 : ℝ) u) := by
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ s r z)
      (Set.Icc (0 : ℝ) u) :=
    continuousOn_independentPath hframe.characteristics hs hbase.hT.le hu1 z
  have hvel_cont : Continuous (fun p : Phase => velocity p) := by
    simpa [velocity] using (continuous_snd : Continuous (fun p : Phase => p.2))
  exact hvel_cont.comp_continuousOn hpath

/-- Continuity in time of the position component along an independent path. -/
lemma micJVel_indPath_position_continuousOn
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu1 : u ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ => position (independentPath Φ s r z)) (Set.Icc (0 : ℝ) u) := by
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ s r z)
      (Set.Icc (0 : ℝ) u) :=
    continuousOn_independentPath hframe.characteristics hs hbase.hT.le hu1 z
  have hpos_cont : Continuous (fun p : Phase => position p) := by
    simpa [position] using (continuous_fst : Continuous (fun p : Phase => p.1))
  exact hpos_cont.comp_continuousOn hpath

/-- Short-time position Taylor estimate for the independent path (restated). -/
lemma micJVel_position_taylor
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        L * t ^ 2 ≤ 1 → ∀ (x v₁ v₂ : Pos),
          ‖position (independentPath Φ s t (x, v₁)) -
              position (independentPath Φ s t (x, v₂)) - t • (v₁ - v₂)‖ ≤
            (L / 2) * t ^ 3 * ‖v₁ - v₂‖ := by
  obtain ⟨L, hL0, hL⟩ := RieszChaos.ProofsB.trajectory_position_taylor hbase hframe
  refine ⟨L, hL0, fun {s t} hs ht0 ht1 hLt x v₁ v₂ => ?_⟩
  have hT : 0 ≤ T := by linarith [hs.1, hs.2]
  obtain ⟨hs', hst'⟩ := micJVel_mem_profile hT hs ht0 ht1
  have h := hL s hs' (s + t) hst' (by simpa [abs_of_nonneg ht0] using hLt) x v₁ v₂
  simpa [independentPath, add_sub_cancel_left, abs_of_nonneg ht0] using h


/-- Velocity variation estimate for two independent paths with the same
initial position: their final velocity difference is the initial velocity
difference up to `O(u^2)`. -/
lemma micJVel_vel_diff_bound
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1),
        L * u ^ 2 ≤ 1 → ∀ z₁ z₂ : Phase,
          position z₁ = position z₂ →
            ‖velocity (independentPath Φ s u z₁) -
                velocity (independentPath Φ s u z₂) -
                (velocity z₁ - velocity z₂)‖ ≤
              L * u ^ 2 * ‖velocity z₁ - velocity z₂‖ := by
  obtain ⟨L_E, hLE0, hLE⟩ := RieszChaos.ProofsB.field_lipschitz_bound hbase
  obtain ⟨L_T, hLT0, hLT⟩ := micJVel_position_taylor hbase hframe
  set L0 : ℝ := max L_E L_T with hL0def
  have hL00 : 0 ≤ L0 := le_trans hLE0 (le_max_left _ _)
  have hLE_le : L_E ≤ L0 := le_max_left _ _
  have hLT_le : L_T ≤ L0 := le_max_right _ _
  refine ⟨2 * L0, by positivity, fun {s u} hs hu0 hu1 hLu z₁ z₂ hpos => ?_⟩
  have hu_nonneg : 0 ≤ u := hu0
  have hL0u : L0 * u ^ 2 ≤ 1 / 2 := by nlinarith [hLu]
  rcases z₁ with ⟨x₁, v₁⟩
  rcases z₂ with ⟨x₂, v₂⟩
  simp only [position] at hpos
  subst hpos
  -- the two field functions along the independent paths
  let E1 : ℝ → Pos := fun r =>
    rieszField α f (s + r) (position (independentPath Φ s r (x₁, v₁)))
  let E2 : ℝ → Pos := fun r =>
    rieszField α f (s + r) (position (independentPath Φ s r (x₁, v₂)))
  have hE1cont : ContinuousOn E1 (Set.Icc (0 : ℝ) u) :=
    micJVel_E_continuous hbase hframe hα hs hu0 hu1 (x₁, v₁)
  have hE2cont : ContinuousOn E2 (Set.Icc (0 : ℝ) u) :=
    micJVel_E_continuous hbase hframe hα hs hu0 hu1 (x₁, v₂)
  have hE1int : IntervalIntegrable E1 volume (0 : ℝ) u :=
    hE1cont.intervalIntegrable_of_Icc hu0
  have hE2int : IntervalIntegrable E2 volume (0 : ℝ) u :=
    hE2cont.intervalIntegrable_of_Icc hu0
  have hv1 := micJVel_velocity_eq_integral hbase hframe hα hs hu0 hu1 (x₁, v₁)
  have hv2 := micJVel_velocity_eq_integral hbase hframe hα hs hu0 hu1 (x₁, v₂)
  have hEq : velocity (independentPath Φ s u (x₁, v₁)) -
        velocity (independentPath Φ s u (x₁, v₂)) -
        (velocity (x₁, v₁) - velocity (x₁, v₂)) =
      ∫ r in (0 : ℝ)..u, (E1 r - E2 r) := by
    rw [hv1, hv2]
    simp only [E1, E2]
    rw [intervalIntegral.integral_sub hE1int hE2int]
    abel
  have hnorm_le : ∀ r ∈ Set.Icc (0 : ℝ) u, ‖E1 r - E2 r‖ ≤ 2 * L0 * u * ‖v₁ - v₂‖ := by
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ u := hr.2
    have hrle1 : r ≤ 1 := le_trans hr1 hu1
    have hL0r : L0 * r ^ 2 ≤ 1 := by
      have hsq : r ^ 2 ≤ u ^ 2 := by nlinarith
      nlinarith [hL00, hsq, hL0u]
      -- need L0*r^2 ≤ L0*u^2 ≤ 1/2
    have hTaylor := hLT hs hr0 hrle1 (by
      have hLTr : L_T * r ^ 2 ≤ L0 * r ^ 2 := by nlinarith [hLT_le, sq_nonneg r]
      linarith) x₁ v₁ v₂
    have hX : ‖position (independentPath Φ s r (x₁, v₁)) -
          position (independentPath Φ s r (x₁, v₂))‖ ≤ 2 * r * ‖v₁ - v₂‖ := by
      calc ‖position (independentPath Φ s r (x₁, v₁)) -
              position (independentPath Φ s r (x₁, v₂))‖
          ≤ ‖position (independentPath Φ s r (x₁, v₁)) -
                position (independentPath Φ s r (x₁, v₂)) - r • (v₁ - v₂)‖ +
              ‖r • (v₁ - v₂)‖ := by
              simpa only [sub_add_cancel] using norm_add_le
                (position (independentPath Φ s r (x₁, v₁)) -
                  position (independentPath Φ s r (x₁, v₂)) - r • (v₁ - v₂))
                (r • (v₁ - v₂))
        _ ≤ (L_T / 2) * r ^ 3 * ‖v₁ - v₂‖ + r * ‖v₁ - v₂‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
              linarith [hTaylor]
        _ = (r + (L_T / 2) * r ^ 3) * ‖v₁ - v₂‖ := by ring
        _ ≤ 2 * r * ‖v₁ - v₂‖ := by
              have hposδ : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
              have hLTr2 : L_T * r ^ 2 ≤ 1 := by
                have h1 : L_T * r ^ 2 ≤ L0 * u ^ 2 := by
                  have : r ^ 2 ≤ u ^ 2 := by nlinarith
                  nlinarith [hLT_le, hL00, sq_nonneg r, this]
                linarith
              have hcube : (L_T / 2) * r ^ 3 ≤ r / 2 := by
                have : (L_T / 2) * r ^ 3 = (L_T * r ^ 2) * r / 2 := by ring
                rw [this]
                nlinarith [hLTr2, hr0]
              have : r + (L_T / 2) * r ^ 3 ≤ 2 * r := by linarith
              exact mul_le_mul_of_nonneg_right this hposδ
    have hEbound := hLE (s + r) (by
      refine ⟨by linarith [hs.1, hr0], by linarith [hs.2, hr1, hu1]⟩)
      (position (independentPath Φ s r (x₁, v₁)))
      (position (independentPath Φ s r (x₁, v₂)))
    calc ‖E1 r - E2 r‖ ≤ L_E * ‖position (independentPath Φ s r (x₁, v₁)) -
          position (independentPath Φ s r (x₁, v₂))‖ := hEbound
      _ ≤ L_E * (2 * r * ‖v₁ - v₂‖) := by
            gcongr
      _ ≤ L0 * (2 * u * ‖v₁ - v₂‖) := by
            have hδ : 0 ≤ ‖v₁ - v₂‖ := norm_nonneg _
            gcongr
      _ = 2 * L0 * u * ‖v₁ - v₂‖ := by ring
  calc ‖velocity (independentPath Φ s u (x₁, v₁)) -
        velocity (independentPath Φ s u (x₁, v₂)) -
        (velocity (x₁, v₁) - velocity (x₁, v₂))‖
      = ‖∫ r in (0 : ℝ)..u, (E1 r - E2 r)‖ := by rw [hEq]
    _ ≤ 2 * L0 * u * ‖v₁ - v₂‖ * |u - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro r hr
        rw [uIoc_of_le hu0] at hr
        exact hnorm_le r ⟨le_of_lt hr.1, hr.2⟩
    _ = 2 * L0 * u ^ 2 * ‖v₁ - v₂‖ := by
        rw [sub_zero, abs_of_nonneg hu_nonneg]; ring

end RieszChaos
