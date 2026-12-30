module

public import RieszChaos.ProofsB.S5.Local.S5LocalDerivBase
public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

/-!
# Independent paths are a quadratic perturbation of free flow

Using the Lipschitz bound for the Vlasov field, the independent
characteristic satisfies

`pos(Φ_{s+u,s} z) - pos(Φ_{s+u,s} z') = (x - x') + u (v - v') + R`,

where `‖R‖ ≤ K e^{K u} u^2 / 2 · ‖z - z'‖`.  This is the Lipschitz
perturbation of free transport needed for the two-preimage estimates
without any `A h^2 ≤ b'` loss.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos

/-- Gronwall bound for the phase difference of two independent paths. -/
lemma norm_independentPath_sub_le_exp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u K : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (_hK0 : 0 ≤ K)
    (hKL : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖)
    (z z' : Phase) :
    ∀ q ∈ Set.Icc (0 : ℝ) u,
      ‖independentPath Φ s q z - independentPath Φ s q z'‖ ≤
        Real.exp (K * q) * ‖z - z'‖ := by
  let d : ℝ → Phase := fun q => independentPath Φ s q z - independentPath Φ s q z'
  let d' : ℝ → Phase := fun q =>
    vlasovField α f (s + q) (independentPath Φ s q z) -
      vlasovField α f (s + q) (independentPath Φ s q z')
  have hdcont : ContinuousOn d (Set.Icc (0 : ℝ) u) :=
    (continuousOn_independentPath hΦ hs hT hu1 z).sub
      (continuousOn_independentPath hΦ hs hT hu1 z')
  have hdderiv : ∀ q ∈ Set.Ico (0 : ℝ) u, HasDerivWithinAt d (d' q) (Set.Ici q) q := by
    intro q hq
    have h1 := hasDerivWithinAt_independentPath_right (Φ := Φ) hΦ hs hT
      (r := u) hu0 hu1 z q hq
    have h2 := hasDerivWithinAt_independentPath_right (Φ := Φ) hΦ hs hT
      (r := u) hu0 hu1 z' q hq
    exact h1.sub h2
  have hd0 : ‖d 0‖ ≤ ‖z - z'‖ := by
    have hs_mem : s ∈ profileTimeInterval T := mem_profileTimeInterval_of_mem_Icc hT hs
    have hz0 : independentPath Φ s 0 z = z := by
      simp [independentPath, hΦ.identity s hs_mem z]
    have hz0' : independentPath Φ s 0 z' = z' := by
      simp [independentPath, hΦ.identity s hs_mem z']
    simp [d, hz0, hz0']
  have hdbound : ∀ q ∈ Set.Ico (0 : ℝ) u, ‖d' q‖ ≤ K * ‖d q‖ + 0 := by
    intro q hq
    have hsq : s + q ∈ profileTimeInterval T := by
      refine ⟨by linarith [hs.1, hq.1], ?_⟩
      have hq1 : q ≤ 1 := le_trans hq.2.le hu1
      linarith [hs.2, hq1]
    have h := hKL (s + q) hsq (independentPath Φ s q z) (independentPath Φ s q z')
    simpa [d', d, add_zero] using h
  intro q hq
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := d) (f' := d') (δ := ‖z - z'‖) (K := K) (ε := 0)
    (a := 0) (b := u) hdcont hdderiv hd0 hdbound q hq
  have hgb : gronwallBound ‖z - z'‖ K 0 q = ‖z - z'‖ * Real.exp (K * q) :=
    gronwallBound_ε0 ‖z - z'‖ K q
  rw [sub_zero, hgb] at hgron
  simpa [d, mul_comm] using hgron

/-- Position representation of an independent path as free flow plus a
double integral of the Riesz field. -/
lemma position_independentPath_eq_free_add_doubleIntegral
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (w : Phase)
    (hcont : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath Φ s q w)))
      (Set.Icc (0 : ℝ) u)) :
    position (independentPath Φ s u w) =
      position w + u • velocity w +
        ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r,
          rieszField α f (s + q) (position (independentPath Φ s q w)) := by
  let rhs : ℝ → Pos := fun q =>
    rieszField α f (s + q) (position (independentPath Φ s q w))
  have hind : independentPath Φ s u w = integralUpdate rhs w u :=
    independentPath_eq_integralUpdate hΦ hs hT hu0 hu1 w hcont
  have hFcont : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs q)
      (Set.Icc (0 : ℝ) u) := continuousOn_intervalIntegral_primitive hu0 hcont
  have hFint : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs q)
        (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hconstint : IntervalIntegrable (fun _ : ℝ => velocity w) volume (0 : ℝ) u :=
    intervalIntegrable_const
  have hpos : position (integralUpdate rhs w u) =
      position w + ∫ r in (0 : ℝ)..u, (velocity w + ∫ q in (0 : ℝ)..r, rhs q) := rfl
  have hsplit := intervalIntegral.integral_add hconstint hFint
  have hconst : ∫ _r in (0 : ℝ)..u, velocity w = u • velocity w := by
    rw [intervalIntegral.integral_const]
    simp
  rw [hind, hpos, hsplit, hconst]
  abel

/-- **Free-flow perturbation with Lipschitz forcing.** -/
lemma norm_independentPath_position_sub_linear_le_exp
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u K : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hK0 : 0 ≤ K)
    (hKL : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖)
    (z z' : Phase)
    (hcont_z : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath Φ s q z)))
      (Set.Icc (0 : ℝ) u))
    (hcont_z' : ContinuousOn
      (fun q : ℝ => rieszField α f (s + q) (position (independentPath Φ s q z')))
      (Set.Icc (0 : ℝ) u)) :
    ‖position (independentPath Φ s u z) - position (independentPath Φ s u z') -
        (position z - position z') - u • (velocity z - velocity z')‖ ≤
      (K * Real.exp (K * u) * u ^ 2 / 2) * ‖z - z'‖ := by
  let az : ℝ → Pos := fun q =>
    rieszField α f (s + q) (position (independentPath Φ s q z))
  let az' : ℝ → Pos := fun q =>
    rieszField α f (s + q) (position (independentPath Φ s q z'))
  have hpos_z := position_independentPath_eq_free_add_doubleIntegral (Φ := Φ)
    hΦ hs hT hu0 hu1 z hcont_z
  have hpos_z' := position_independentPath_eq_free_add_doubleIntegral (Φ := Φ)
    hΦ hs hT hu0 hu1 z' hcont_z'
  let Dz : Pos := ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, az q
  let Dz' : Pos := ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, az' q
  have hdiff : position (independentPath Φ s u z) -
      position (independentPath Φ s u z') -
      (position z - position z') - u • (velocity z - velocity z') = Dz - Dz' := by
    dsimp [Dz, Dz']
    rw [hpos_z, hpos_z']
    change position z + u • velocity z + (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, az q) -
        (position z' + u • velocity z' + (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, az' q)) -
        (position z - position z') - u • (velocity z - velocity z') =
      (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, az q) -
        (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, az' q)
    rw [smul_sub]
    abel
  rw [hdiff]
  -- continuity/integrability
  have hinner_cont : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, az q)
      (Set.Icc (0 : ℝ) u) := continuousOn_intervalIntegral_primitive hu0 hcont_z
  have hinner_cont' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, az' q)
      (Set.Icc (0 : ℝ) u) := continuousOn_intervalIntegral_primitive hu0 hcont_z'
  have hinner_int : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, az q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, az q)
        (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hinner_int' : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, az' q)
      volume (0 : ℝ) u := by
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, az' q)
        (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hDz_sub : Dz - Dz' =
      ∫ r in (0 : ℝ)..u, ((∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)) := by
    dsimp [Dz, Dz']
    rw [intervalIntegral.integral_sub hinner_int hinner_int']
  rw [hDz_sub]
  have hnorm_outer := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun r : ℝ => (∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)) hu0
  -- inner bound
  have hinner_bound : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖(∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)‖ ≤
        r * (K * Real.exp (K * u) * ‖z - z'‖) := by
    intro r hr
    have hforce_cont : ContinuousOn (fun q : ℝ => az q - az' q) (Set.Icc (0 : ℝ) u) :=
      hcont_z.sub hcont_z'
    have hforce_r : ContinuousOn (fun q : ℝ => az q - az' q) (Set.Icc (0 : ℝ) r) :=
      hforce_cont.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
    have hint_diff_sub : IntervalIntegrable (fun q : ℝ => az q) volume (0 : ℝ) r := by
      have h' : ContinuousOn az (Set.uIcc (0 : ℝ) r) := by
        rw [Set.uIcc_of_le hr.1]
        exact hcont_z.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
      exact h'.intervalIntegrable
    have hint_diff_sub' : IntervalIntegrable (fun q : ℝ => az' q) volume (0 : ℝ) r := by
      have h' : ContinuousOn az' (Set.uIcc (0 : ℝ) r) := by
        rw [Set.uIcc_of_le hr.1]
        exact hcont_z'.mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
      exact h'.intervalIntegrable
    have hcombine : (∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q) =
        ∫ q in (0 : ℝ)..r, (az q - az' q) := by
      rw [intervalIntegral.integral_sub hint_diff_sub hint_diff_sub']
    rw [hcombine]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun q : ℝ => az q - az' q) hr.1
    have hint_norm : IntervalIntegrable (fun q : ℝ => ‖az q - az' q‖) volume (0 : ℝ) r := by
      have h' : ContinuousOn (fun q : ℝ => ‖az q - az' q‖) (Set.uIcc (0 : ℝ) r) := by
        rw [Set.uIcc_of_le hr.1]
        exact hforce_r.norm
      exact h'.intervalIntegrable
    have hmono : ∫ q in (0 : ℝ)..r, ‖az q - az' q‖ ≤
        ∫ _q in (0 : ℝ)..r, (K * Real.exp (K * u) * ‖z - z'‖) := by
      refine intervalIntegral.integral_mono_on hr.1 hint_norm intervalIntegrable_const ?_
      intro q hq
      have hqIcc : q ∈ Set.Icc (0 : ℝ) u := ⟨hq.1, le_trans hq.2 hr.2⟩
      have hsq : s + q ∈ profileTimeInterval T := by
        refine ⟨by linarith [hs.1, hqIcc.1], ?_⟩
        have hq1 : q ≤ 1 := le_trans hqIcc.2 hu1
        linarith [hs.2, hq1]
      have hforce : ‖az q - az' q‖ ≤
          ‖vlasovField α f (s + q) (independentPath Φ s q z) -
            vlasovField α f (s + q) (independentPath Φ s q z')‖ := by
        dsimp [az, az']
        rw [show rieszField α f (s + q) (position (independentPath Φ s q z)) -
              rieszField α f (s + q) (position (independentPath Φ s q z')) =
            (vlasovField α f (s + q) (independentPath Φ s q z) -
              vlasovField α f (s + q) (independentPath Φ s q z')).2 from rfl]
        have h := le_max_right
          ‖velocity (independentPath Φ s q z) - velocity (independentPath Φ s q z')‖
          ‖(vlasovField α f (s + q) (independentPath Φ s q z) -
              vlasovField α f (s + q) (independentPath Φ s q z')).2‖
        rw [Prod.norm_def]
        exact h
      have hKLq := hKL (s + q) hsq (independentPath Φ s q z) (independentPath Φ s q z')
      have hgron_q := norm_independentPath_sub_le_exp (Φ := Φ) hΦ hs hT hu0 hu1
        hK0 hKL z z' q hqIcc
      have hexp_le : Real.exp (K * q) ≤ Real.exp (K * u) := by
        apply Real.exp_le_exp.mpr
        have : K * q ≤ K * u := mul_le_mul_of_nonneg_left hqIcc.2 hK0
        exact this
      calc ‖az q - az' q‖
          ≤ ‖vlasovField α f (s + q) (independentPath Φ s q z) -
              vlasovField α f (s + q) (independentPath Φ s q z')‖ := hforce
        _ ≤ K * ‖independentPath Φ s q z - independentPath Φ s q z'‖ := hKLq
        _ ≤ K * (Real.exp (K * q) * ‖z - z'‖) :=
            mul_le_mul_of_nonneg_left hgron_q hK0
        _ ≤ K * (Real.exp (K * u) * ‖z - z'‖) := by
            gcongr
        _ = K * Real.exp (K * u) * ‖z - z'‖ := by ring
    have hconst : ∫ _q in (0 : ℝ)..r, (K * Real.exp (K * u) * ‖z - z'‖) =
        r * (K * Real.exp (K * u) * ‖z - z'‖) := by
      rw [intervalIntegral.integral_const]
      simp
    exact hnorm.trans (hmono.trans_eq hconst)
  have houter_mono :
      ∫ r in (0 : ℝ)..u, ‖(∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)‖ ≤
        ∫ r in (0 : ℝ)..u, r * (K * Real.exp (K * u) * ‖z - z'‖) := by
    have hnorm_cont : ContinuousOn (fun r : ℝ =>
        ‖(∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)‖)
        (Set.Icc (0 : ℝ) u) := by
      have h := (hinner_cont.sub hinner_cont').norm
      simpa only [Pi.sub_apply] using h
    have hnorm_int : IntervalIntegrable (fun r : ℝ =>
        ‖(∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)‖) volume (0 : ℝ) u := by
      have h' : ContinuousOn (fun r : ℝ =>
          ‖(∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)‖)
          (Set.uIcc (0 : ℝ) u) := by rwa [Set.uIcc_of_le hu0]
      exact h'.intervalIntegrable
    refine intervalIntegral.integral_mono_on hu0 hnorm_int ?_ hinner_bound
    have h' : ContinuousOn (fun r : ℝ => r * (K * Real.exp (K * u) * ‖z - z'‖))
        (Set.uIcc (0 : ℝ) u) := by
      rw [Set.uIcc_of_le hu0]
      exact (continuous_id.mul continuous_const).continuousOn
    exact h'.intervalIntegrable
  have hlin : ∫ r in (0 : ℝ)..u, r * (K * Real.exp (K * u) * ‖z - z'‖) =
      (K * Real.exp (K * u) * u ^ 2 / 2) * ‖z - z'‖ := by
    rw [intervalIntegral.integral_mul_const]
    have hid : ∫ r in (0 : ℝ)..u, r = u ^ 2 / 2 := by
      rw [integral_id]
      ring
    rw [hid]
    ring
  calc ‖∫ r in (0 : ℝ)..u, ((∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q))‖
      ≤ ∫ r in (0 : ℝ)..u, ‖(∫ q in (0 : ℝ)..r, az q) - (∫ q in (0 : ℝ)..r, az' q)‖ :=
        hnorm_outer
    _ ≤ ∫ r in (0 : ℝ)..u, r * (K * Real.exp (K * u) * ‖z - z'‖) := houter_mono
    _ = (K * Real.exp (K * u) * u ^ 2 / 2) * ‖z - z'‖ := hlin

end RieszChaos.ProofsB.S5TwoPreimage
