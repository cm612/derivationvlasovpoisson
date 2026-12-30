module

public import RieszChaos.ProofsB.S9.Velocity.MicJVelFlowBasic

/-!
# S9 velocity shell: fixed-velocity variation bound

The fixed-final-velocity Lipschitz bound for `x ↦ x(s+u)` along the
independent Vlasov flow.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Fixed-final-velocity bi-Lipschitz bound (TeX 1596–1608): if two
independent paths started at the same time have the same velocity at
offset `u`, their position difference at offset `u` is comparable to the
difference of their initial positions. -/
lemma micJVel_pos_fixedVel_lip
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (hu1 : u ≤ 1),
        C * u ^ 2 ≤ 1 → ∀ z₁ z₂ : Phase,
          velocity (independentPath Φ s u z₁) = velocity (independentPath Φ s u z₂) →
            (1 / 2 : ℝ) * ‖position z₁ - position z₂‖ ≤
                ‖position (independentPath Φ s u z₁) -
                  position (independentPath Φ s u z₂)‖ ∧
              ‖position (independentPath Φ s u z₁) -
                  position (independentPath Φ s u z₂)‖ ≤
                2 * ‖position z₁ - position z₂‖ := by
  obtain ⟨L_E, hLE0, hLE⟩ := RieszChaos.ProofsB.field_lipschitz_bound hbase
  set C : ℝ := 4 * (L_E + 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {s u} hs hu0 hu1 hCu z₁ z₂ hVeq => ?_⟩
  have hCu' : L_E * u ^ 2 ≤ 1 / 4 := by
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hLeC : L_E ≤ C := by rw [hCdef]; nlinarith
    have h1 : L_E * u ^ 2 ≤ C * u ^ 2 := by gcongr
    nlinarith [hCu, hu2, hLE0]
  -- local notation for the position and velocity along the paths
  let X : Phase → ℝ → Pos := fun z r => position (independentPath Φ s r z)
  let V : Phase → ℝ → Pos := fun z r => velocity (independentPath Φ s r z)
  let E : Phase → ℝ → Pos := fun z r =>
    rieszField α f (s + r) (position (independentPath Φ s r z))
  let ΔX : ℝ → Pos := fun r => X z₁ r - X z₂ r
  let ΔV : ℝ → Pos := fun r => V z₁ r - V z₂ r
  let ΔE : ℝ → Pos := fun r => E z₁ r - E z₂ r
  have hX1c : ContinuousOn (fun r => X z₁ r) (Set.Icc (0 : ℝ) u) :=
    micJVel_indPath_position_continuousOn hbase hframe hs hu1 z₁
  have hX2c : ContinuousOn (fun r => X z₂ r) (Set.Icc (0 : ℝ) u) :=
    micJVel_indPath_position_continuousOn hbase hframe hs hu1 z₂
  have hV1c : ContinuousOn (fun r => V z₁ r) (Set.Icc (0 : ℝ) u) :=
    micJVel_indPath_velocity_continuousOn hbase hframe hs hu1 z₁
  have hV2c : ContinuousOn (fun r => V z₂ r) (Set.Icc (0 : ℝ) u) :=
    micJVel_indPath_velocity_continuousOn hbase hframe hs hu1 z₂
  have hE1c : ContinuousOn (fun r => E z₁ r) (Set.Icc (0 : ℝ) u) :=
    micJVel_E_continuous hbase hframe hα hs hu0 hu1 z₁
  have hE2c : ContinuousOn (fun r => E z₂ r) (Set.Icc (0 : ℝ) u) :=
    micJVel_E_continuous hbase hframe hα hs hu0 hu1 z₂
  have hΔEc : ContinuousOn ΔE (Set.Icc (0 : ℝ) u) := hE1c.sub hE2c
  have hΔVc : ContinuousOn ΔV (Set.Icc (0 : ℝ) u) := hV1c.sub hV2c
  have hΔVnorm_c : ContinuousOn (fun r => ‖ΔV r‖) (Set.Icc (0 : ℝ) u) :=
    hΔVc.norm
  have hΔEc_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ u →
      IntervalIntegrable ΔE volume a b := by
    intro a b ha hab hbu
    exact (hΔEc.mono (by
      intro r hr
      exact ⟨le_trans ha hr.1, le_trans hr.2 hbu⟩)).intervalIntegrable_of_Icc hab
  have hΔVnorm_int : IntervalIntegrable (fun r => ‖ΔV r‖) volume (0 : ℝ) u :=
    hΔVnorm_c.intervalIntegrable_of_Icc hu0
  let Bv : ℝ := ∫ r in (0 : ℝ)..u, ‖ΔV r‖
  have hBv_nonneg : 0 ≤ Bv :=
    intervalIntegral.integral_nonneg hu0 (fun r _ => norm_nonneg _)
  -- norm of the integral of ΔV up to r is bounded by Bv
  have hBstep : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖∫ q in (0 : ℝ)..r, ΔV q‖ ≤ Bv := by
    intro r hr
    calc ‖∫ q in (0 : ℝ)..r, ΔV q‖ ≤ ∫ q in (0 : ℝ)..r, ‖ΔV q‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ q in (0 : ℝ)..u, ‖ΔV q‖ := by
          refine intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 ?_ hΔVnorm_int
          filter_upwards with q using norm_nonneg (ΔV q)
      _ = Bv := rfl
  -- position difference bound
  have hXdiff_le : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖ΔX r‖ ≤ ‖position z₁ - position z₂‖ + Bv := by
    intro r hr
    have hX1 := micJVel_position_eq_integral hbase hframe hs hr.1 (le_trans hr.2 hu1) z₁
    have hX2 := micJVel_position_eq_integral hbase hframe hs hr.1 (le_trans hr.2 hu1) z₂
    have hint1 : IntervalIntegrable (fun q => V z₁ q) volume (0 : ℝ) r :=
      (hV1c.mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hr.2⟩)).intervalIntegrable_of_Icc hr.1
    have hint2 : IntervalIntegrable (fun q => V z₂ q) volume (0 : ℝ) r :=
      (hV2c.mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 hr.2⟩)).intervalIntegrable_of_Icc hr.1
    have hΔXint : ΔX r = (position z₁ - position z₂) + ∫ q in (0 : ℝ)..r, ΔV q := by
      simp only [ΔX, X]
      rw [hX1, hX2, intervalIntegral.integral_sub hint1 hint2]
      abel
    calc ‖ΔX r‖ ≤ ‖position z₁ - position z₂‖ +
          ‖∫ q in (0 : ℝ)..r, ΔV q‖ := by
          rw [hΔXint]
          exact norm_add_le _ _
      _ ≤ ‖position z₁ - position z₂‖ + Bv := by
          gcongr
          exact hBstep r hr
  -- velocity difference identity on [t,u]
  have hΔVt_eq : ∀ t ∈ Set.Icc (0 : ℝ) u,
      ΔV t = -(∫ r in t..u, ΔE r) := by
    intro t ht
    have hV1_t := micJVel_velocity_eq_integral hbase hframe hα hs ht.1 (le_trans ht.2 hu1) z₁
    have hV2_t := micJVel_velocity_eq_integral hbase hframe hα hs ht.1 (le_trans ht.2 hu1) z₂
    have hV1_u := micJVel_velocity_eq_integral hbase hframe hα hs hu0 hu1 z₁
    have hV2_u := micJVel_velocity_eq_integral hbase hframe hα hs hu0 hu1 z₂
    have hint_t1 : IntervalIntegrable (fun r => E z₁ r) volume (0 : ℝ) t :=
      (hE1c.mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 ht.2⟩)).intervalIntegrable_of_Icc ht.1
    have hint_t2 : IntervalIntegrable (fun r => E z₂ r) volume (0 : ℝ) t :=
      (hE2c.mono (by intro q hq; exact ⟨hq.1, le_trans hq.2 ht.2⟩)).intervalIntegrable_of_Icc ht.1
    have hint_u1 : IntervalIntegrable (fun r => E z₁ r) volume (0 : ℝ) u :=
      hE1c.intervalIntegrable_of_Icc hu0
    have hint_u2 : IntervalIntegrable (fun r => E z₂ r) volume (0 : ℝ) u :=
      hE2c.intervalIntegrable_of_Icc hu0
    have hΔVt : ΔV t = (velocity z₁ - velocity z₂) + ∫ r in (0 : ℝ)..t, ΔE r := by
      simp only [ΔV, V]
      rw [hV1_t, hV2_t, intervalIntegral.integral_sub hint_t1 hint_t2]
      abel
    have hΔVu : ΔV u = (velocity z₁ - velocity z₂) + ∫ r in (0 : ℝ)..u, ΔE r := by
      simp only [ΔV, V]
      rw [hV1_u, hV2_u, intervalIntegral.integral_sub hint_u1 hint_u2]
      abel
    have hsplit : (∫ r in (0 : ℝ)..u, ΔE r) =
        (∫ r in (0 : ℝ)..t, ΔE r) + ∫ r in t..u, ΔE r :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hΔEc_int (a := 0) (b := t) le_rfl ht.1 ht.2)
        (hΔEc_int (a := t) (b := u) ht.1 ht.2 le_rfl)).symm
    have hzero : ΔV u = 0 := by
      dsimp only [ΔV, V]
      rw [sub_eq_zero]
      exact hVeq
    have h0 : (velocity z₁ - velocity z₂) +
        ((∫ r in (0 : ℝ)..t, ΔE r) + ∫ r in t..u, ΔE r) = 0 := by
      rw [← hsplit, ← hΔVu]
      exact hzero
    have hsum : ΔV t + ∫ r in t..u, ΔE r = 0 := by
      calc ΔV t + ∫ r in t..u, ΔE r
          = ((velocity z₁ - velocity z₂) + ∫ r in (0 : ℝ)..t, ΔE r) +
              ∫ r in t..u, ΔE r := by rw [hΔVt]
        _ = (velocity z₁ - velocity z₂) +
              ((∫ r in (0 : ℝ)..t, ΔE r) + ∫ r in t..u, ΔE r) := by abel
        _ = 0 := h0
    exact eq_neg_of_add_eq_zero_left hsum
  -- pointwise bound on ΔV
  have hΔV_bound : ∀ t ∈ Set.Icc (0 : ℝ) u,
      ‖ΔV t‖ ≤ L_E * u * (‖position z₁ - position z₂‖ + Bv) := by
    intro t ht
    have hnormint : ‖∫ r in t..u, ΔE r‖ ≤ ∫ r in t..u, ‖ΔE r‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.2
    have hEint : IntervalIntegrable (fun r => ‖ΔE r‖) volume t u :=
      (hΔEc.norm.mono (by
        intro r hr
        exact ⟨le_trans ht.1 hr.1, le_trans hr.2 le_rfl⟩)).intervalIntegrable_of_Icc ht.2
    have hLipInt : IntervalIntegrable (fun r => L_E * ‖ΔX r‖) volume t u := by
      refine IntervalIntegrable.const_mul ?_ L_E
      have hc : ContinuousOn (fun r => ‖ΔX r‖)
          (Set.Icc t u) := by
        have : ContinuousOn (fun r => ‖X z₁ r - X z₂ r‖) (Set.Icc t u) :=
          ((hX1c.sub hX2c).mono (by intro r hr; exact ⟨le_trans ht.1 hr.1, le_trans hr.2 le_rfl⟩)).norm
        simpa [ΔX] using this
      exact hc.intervalIntegrable_of_Icc ht.2
    have hmono : ∫ r in t..u, ‖ΔE r‖ ≤ ∫ r in t..u, L_E * ‖ΔX r‖ := by
      refine intervalIntegral.integral_mono_on ht.2 hEint hLipInt ?_
      intro r hr
      have hr_mem : r ∈ Set.Icc (0 : ℝ) u := ⟨le_trans ht.1 hr.1, hr.2⟩
      have h := hLE (s + r) (by
        refine ⟨by linarith [hs.1, hr_mem.1], by linarith [hs.2, hr_mem.2, hu1]⟩)
        (X z₁ r) (X z₂ r)
      simpa [E, ΔE, ΔX, X] using h
    have hmono2 : ∫ r in t..u, L_E * ‖ΔX r‖ ≤
        ∫ r in t..u, L_E * (‖position z₁ - position z₂‖ + Bv) := by
      refine intervalIntegral.integral_mono_on ht.2 hLipInt
        (intervalIntegrable_const) ?_
      intro r hr
      have hr_mem : r ∈ Set.Icc (0 : ℝ) u := ⟨le_trans ht.1 hr.1, hr.2⟩
      have hXle := hXdiff_le r hr_mem
      exact mul_le_mul_of_nonneg_left hXle hLE0
    have hconst : ∫ r in t..u, L_E * (‖position z₁ - position z₂‖ + Bv) =
        L_E * (‖position z₁ - position z₂‖ + Bv) * (u - t) := by
      rw [intervalIntegral.integral_const]
      simp
      ring
    have hupper : ‖ΔV t‖ ≤ L_E * (‖position z₁ - position z₂‖ + Bv) * (u - t) := by
      calc ‖ΔV t‖ = ‖∫ r in t..u, ΔE r‖ := by rw [hΔVt_eq t ht, norm_neg]
        _ ≤ ∫ r in t..u, ‖ΔE r‖ := hnormint
        _ ≤ ∫ r in t..u, L_E * ‖ΔX r‖ := hmono
        _ ≤ ∫ r in t..u, L_E * (‖position z₁ - position z₂‖ + Bv) := hmono2
        _ = L_E * (‖position z₁ - position z₂‖ + Bv) * (u - t) := hconst
    have hut : u - t ≤ u := by linarith [ht.1]
    have hfac : 0 ≤ L_E * (‖position z₁ - position z₂‖ + Bv) :=
      mul_nonneg hLE0 (add_nonneg (norm_nonneg _) hBv_nonneg)
    calc ‖ΔV t‖ ≤ L_E * (‖position z₁ - position z₂‖ + Bv) * (u - t) := hupper
      _ ≤ L_E * (‖position z₁ - position z₂‖ + Bv) * u := by
          gcongr
      _ = L_E * u * (‖position z₁ - position z₂‖ + Bv) := by ring
  -- integrate the pointwise bound
  have hBv_le : Bv ≤ L_E * u ^ 2 * (‖position z₁ - position z₂‖ + Bv) := by
    calc Bv = ∫ t in (0 : ℝ)..u, ‖ΔV t‖ := rfl
      _ ≤ ∫ t in (0 : ℝ)..u, L_E * u * (‖position z₁ - position z₂‖ + Bv) := by
          refine intervalIntegral.integral_mono_on hu0 hΔVnorm_int
            intervalIntegrable_const ?_
          intro t ht
          exact hΔV_bound t ht
      _ = L_E * u * (‖position z₁ - position z₂‖ + Bv) * (u - 0) := by
          rw [intervalIntegral.integral_const]; simp; ring
      _ = L_E * u ^ 2 * (‖position z₁ - position z₂‖ + Bv) := by ring
  -- conclude via elementary algebra
  set δ : ℝ := ‖position z₁ - position z₂‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hBv_ineq : Bv * (1 - L_E * u ^ 2) ≤ L_E * u ^ 2 * δ := by
    nlinarith [hBv_le]
  have hBv_le_delta : Bv ≤ (1 / 2 : ℝ) * δ := by
    have hcoef : 1 / 2 ≤ 1 - L_E * u ^ 2 := by linarith [hCu']
    have h1 : Bv * (1 / 2) ≤ Bv * (1 - L_E * u ^ 2) :=
      mul_le_mul_of_nonneg_left hcoef hBv_nonneg
    have h2 : Bv * (1 / 2) ≤ (1 / 4 : ℝ) * δ := by
      have : L_E * u ^ 2 * δ ≤ (1 / 4 : ℝ) * δ := by
        gcongr
      linarith [h1.trans hBv_ineq]
    linarith
  -- bounds on ΔX u
  have hX1u := micJVel_position_eq_integral hbase hframe hs hu0 hu1 z₁
  have hX2u := micJVel_position_eq_integral hbase hframe hs hu0 hu1 z₂
  have hint_u1 : IntervalIntegrable (fun q => V z₁ q) volume (0 : ℝ) u :=
    hV1c.intervalIntegrable_of_Icc hu0
  have hint_u2 : IntervalIntegrable (fun q => V z₂ q) volume (0 : ℝ) u :=
    hV2c.intervalIntegrable_of_Icc hu0
  have hΔXu : ΔX u = (position z₁ - position z₂) + ∫ q in (0 : ℝ)..u, ΔV q := by
    simp only [ΔX, X]
    rw [hX1u, hX2u, intervalIntegral.integral_sub hint_u1 hint_u2]
    abel
  have hIntNorm : ‖∫ q in (0 : ℝ)..u, ΔV q‖ ≤ Bv := hBstep u ⟨hu0, le_rfl⟩
  have hΔXu_upper : ‖ΔX u‖ ≤ 2 * δ := by
    calc ‖ΔX u‖ ≤ δ + ‖∫ q in (0 : ℝ)..u, ΔV q‖ := by
          rw [hΔXu]
          exact norm_add_le _ _
      _ ≤ δ + Bv := by gcongr
      _ ≤ δ + (1 / 2 : ℝ) * δ := by linarith [hBv_le_delta]
      _ ≤ 2 * δ := by linarith
  have hΔXu_lower : (1 / 2 : ℝ) * δ ≤ ‖ΔX u‖ := by
    have htri : δ ≤ ‖ΔX u‖ + ‖∫ q in (0 : ℝ)..u, ΔV q‖ := by
      calc δ = ‖position z₁ - position z₂‖ := rfl
        _ = ‖ΔX u - ∫ q in (0 : ℝ)..u, ΔV q‖ := by
              rw [hΔXu]; abel_nf
        _ ≤ ‖ΔX u‖ + ‖∫ q in (0 : ℝ)..u, ΔV q‖ := norm_sub_le _ _
    have h2 : δ ≤ ‖ΔX u‖ + Bv := by linarith [htri, hIntNorm]
    have : ‖ΔX u‖ ≥ δ - Bv := by linarith
    have h3 : δ - Bv ≥ (1 / 2 : ℝ) * δ := by linarith [hBv_le_delta]
    linarith
  exact ⟨hΔXu_lower, hΔXu_upper⟩

end RieszChaos
