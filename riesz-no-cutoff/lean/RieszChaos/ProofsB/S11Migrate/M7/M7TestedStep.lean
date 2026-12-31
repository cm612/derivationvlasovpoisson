module

public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedUniform
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedPointwise
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedIntegral
public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationAssembly
public import RieszChaos.ProofsB.S3.GoodRowDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S5Additive

/-! ## The two exact remaining analytic inputs for the tested step -/

/-- The tested successor variation identity under `mathcalTs`: the velocity
variation of the next tested iterate is the boundary value plus the integral
of the derivative forcing, the position variation is the integral of that
velocity variation, and the relevant interval integrability statements hold.
This is the exact remaining differentiation-under-the-integral input (B3,
tested side). -/
structure M7TestedStepIdentity (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) : Prop where
  vel_eq : ∀ t : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    velocity (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) =
      m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z u
  pos_eq : ∀ t : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
    position (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) =
      ∫ r in (0 : ℝ)..u,
        m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r
  deriv_int : ∀ t : ℕ, IntervalIntegrable
    (m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z)
    volume (0 : ℝ) (signH row N)
  vel_int : ∀ t : ℕ, IntervalIntegrable
    (m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z)
    volume (0 : ℝ) (signH row N)
  coeff_int : ∀ t : ℕ, ∀ k ∈ predictionIndexSet i j,
    IntervalIntegrable
      (fun r => testedStepCoeffA α χ row flow.Φ n s N i j t Z k r)
      volume (0 : ℝ) (signH row N)
  ind_coeff_int : ∀ k ∈ predictionIndexSet i j,
    IntervalIntegrable
      (testedStepCoeffI row N flow.Φ s i k Z)
      volume (0 : ℝ) (signH row N)

/-- The exact perturbed-path comparison input for the tested step: the
majorant `M` along the actual relative tested/background path is at most
`9` times the independent majorant, the velocity radius is between `3/4` and
`5/4` of the independent radius, and the position difference is at most
`1/4` of the independent radius. -/
structure M7TestedStepComparison (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) : Prop where
  Mcomp : ∀ t : ℕ, ∀ k ∈ predictionIndexSet i j,
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionM row N (signB row N)
          (testedStepRelPos α χ row flow.Φ n s N i j t Z k r)
          (testedStepRelVel α χ row flow.Φ n s N i j t Z k r) ≤
        9 * predictionM row N (signB row N)
          (testedStepIndPos flow.Φ s N i k Z r)
          (testedStepIndVel flow.Φ s N i k Z r)
  Bhi : ∀ t : ℕ, ∀ k ∈ predictionIndexSet i j,
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionRadius row N (signB row N)
          (testedStepRelVel α χ row flow.Φ n s N i j t Z k r) ≤
        (5 / 4 : ℝ) * predictionRadius row N (signB row N)
          (testedStepIndVel flow.Φ s N i k Z r)
  Blo : ∀ t : ℕ, ∀ k ∈ predictionIndexSet i j,
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      (3 / 4 : ℝ) * predictionRadius row N (signB row N)
          (testedStepIndVel flow.Φ s N i k Z r) ≤
        predictionRadius row N (signB row N)
          (testedStepRelVel α χ row flow.Φ n s N i j t Z k r)
  Yclose : ∀ t : ℕ, ∀ k ∈ predictionIndexSet i j,
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖testedStepRelPos α χ row flow.Φ n s N i j t Z k r -
          testedStepIndPos flow.Φ s N i k Z r‖ ≤
        predictionRadius row N (signB row N)
          (testedStepIndVel flow.Φ s N i k Z r) / 4

/-- Boundary norm bound for the tested update, valid also on the diagonal
`i = j`. -/
lemma m7_norm_testedStepBoundary_le_source_all
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (i j : Fin N) (Z : Config N) :
    ‖testedStepBoundary α χ row N i j Z‖ ≤ predictionSource α χ row N i j Z := by
  classical
  by_cases hij : i = j
  · subst j
    let I : Finset (Fin N) := predictionIndexSet i i
    have hIdx : predictionIndexSet i i = Finset.univ.erase i := by
      ext p
      simp [predictionIndexSet]
    have hQvec : (∑ k ∈ predictionIndexSet i i,
          predictionQ α χ row N (signB row N)
            (position (Z i - Z k)) (velocity (Z i - Z k))) =
        ∑ k ∈ predictionIndexSet i i, predictionQ α χ row N (signB row N)
          (position (Z i) - position (Z k)) (velocity (Z i) - velocity (Z k)) := by
      rfl
    have hsub : testedStepBoundary α χ row N i i Z =
        (1 / (N : ℝ)) •
          ∑ k ∈ predictionIndexSet i i,
            (rieszKernel α (position (Z i) - position (Z k)) -
              predictionQ α χ row N (signB row N)
                (position (Z i) - position (Z k))
                (velocity (Z i) - velocity (Z k))) := by
      unfold testedStepBoundary newtonAccel
      rw [hIdx] at hQvec ⊢
      rw [hQvec, ← smul_sub]
      congr 1
      rw [Finset.sum_sub_distrib]
    rw [hsub]
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by have := i.isLt; omega)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
    have hnorm_sum : ‖∑ k ∈ predictionIndexSet i i,
          (rieszKernel α (position (Z i) - position (Z k)) -
            predictionQ α χ row N (signB row N)
              (position (Z i) - position (Z k))
              (velocity (Z i) - velocity (Z k)))‖ ≤
        ∑ k ∈ predictionIndexSet i i,
          ‖rieszKernel α (position (Z i) - position (Z k)) -
            predictionQ α χ row N (signB row N)
              (position (Z i) - position (Z k))
              (velocity (Z i) - velocity (Z k))‖ :=
      norm_sum_le _ _
    have hsrc : predictionSource α χ row N i i Z =
        (1 / (N : ℝ)) * ∑ k ∈ predictionIndexSet i i,
          ‖rieszKernel α (position (Z i) - position (Z k)) -
            predictionQ α χ row N (signB row N)
              (position (Z i) - position (Z k))
              (velocity (Z i) - velocity (Z k))‖ := by
      unfold predictionSource
      have hzero : rieszKernel α (position (Z i) - position (Z i)) = 0 := by
        simpa using rieszKernel_zero (α := α)
      rw [hzero, norm_zero, add_zero]
    rw [hsrc]
    exact mul_le_mul_of_nonneg_left hnorm_sum (one_div_pos.mpr hNpos).le
  · exact norm_testedStepBoundary_le_source α χ row N i j Z hij

/-- Fixed-`s` tested one-step inequality: the exact `mathcalTs` tested
successor identity and the perturbed-path comparison imply the tested
recurrence step with coefficient `c = 2` and scale `K`, provided
`K ≥ 18 Cq` where `Cq` is the derivative constant of `predictionQ`. -/
theorem m7TestedVariation_succ_le_of_step_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    {t : ℕ} {delta : Fin N → ℝ} {tau Cq K : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k)
    (htau_nonneg : 0 ≤ tau)
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j,
      ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j n k r Z) r ≤
          delta k)
    (htau_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t r Z) r ≤ tau)
    (hCq0 : 0 ≤ Cq)
    (hCq : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        Cq * (predictionM row N (signB row N) Y W * ‖v₁‖ +
          (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
            (predictionRho row N (signB row N) W *
              predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ))) * ‖v₂‖))
    (hK : 18 * Cq ≤ K)
    (hid : M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hcmp : M7TestedStepComparison α T f χ row flow n s N i j Z) :
    ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
        2 * predictionSource α χ row N i j Z +
          (∑ k ∈ predictionIndexSet i j,
            predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
          (predictionRowSum
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) * tau := by
  classical
  let I : Finset (Fin N) := predictionIndexSet i j
  let H : ℝ := signH row N
  have hHpos : 0 < H := signH_pos'' row hN
  have hKM9 : (0 : ℝ) ≤ 9 := by norm_num
  have hCbound0 := norm_integral_m7TestedStepDerivVariationTs_le
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    hα hχ hrow hd hdα flow
    (n := n) (s := s) (N := N) (i := i) (j := j) (t := t) (Z := Z)
    (delta := delta) (tau := tau) (Cq := Cq) (KM := 9)
    hN hdelta_nonneg htau_nonneg hdelta_bounds htau_bounds hCq0 hCq hKM9
    (fun k hk r hr => hcmp.Mcomp t k hk r hr)
    (fun k hk r hr => hcmp.Bhi t k hk r hr)
    (fun k hk r hr => hcmp.Blo t k hk r hr)
    (fun k hk r hr => hcmp.Yclose t k hk r hr)
    (fun k hk => hid.coeff_int t k hk)
    (fun k hk => hid.ind_coeff_int k hk)
    (hid.deriv_int t)
  have hmax94 : max (9 : ℝ) 4 = 9 := by norm_num
  have hCbound : ∀ v ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖∫ r in (0 : ℝ)..v,
          m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ ≤
        (Cq * 9) *
          ∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k) := by
    intro v hv
    have h := hCbound0 v hv
    simpa [hmax94, mul_assoc] using h
  let J : Fin N → ℝ := fun k => predictionJ row N (signB row N) flow.Φ s i k Z
  let Ssum : ℝ := ∑ k ∈ I, J k * (tau + delta k)
  let Cstep : ℝ := Cq * 9
  have hCstep_nn : 0 ≤ Cstep := mul_nonneg hCq0 (by norm_num)
  have hSsum_nn : 0 ≤ Ssum := by
    refine Finset.sum_nonneg ?_
    intro k hk
    have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
    exact mul_nonneg
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (add_nonneg htau_nonneg (hdelta_nonneg k hk'))
  have hboundary := m7_norm_testedStepBoundary_le_source_all α χ row N i j Z
  have hTVbound : ∀ v ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z v‖ ≤
        predictionSource α χ row N i j Z + Cstep * Ssum := by
    intro v hv
    have hvH : v ≤ H := by simpa [H] using hv.2
    have hIntv := hCbound v (by simpa [H] using hv)
    unfold m7TestedStepVelocityVariationTs
    calc ‖testedStepBoundary α χ row N i j Z +
          ∫ r in (0 : ℝ)..v,
            m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖
        ≤ ‖testedStepBoundary α χ row N i j Z‖ +
            ‖∫ r in (0 : ℝ)..v,
              m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ :=
          norm_add_le _ _
      _ ≤ predictionSource α χ row N i j Z + Cstep * Ssum := by
          have hIntv' : ‖∫ r in (0 : ℝ)..v,
              m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ ≤
              Cstep * Ssum := by
            simpa [Cstep, Ssum, J, I] using hIntv
          simpa [Ssum, J, I] using add_le_add hboundary hIntv'
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  intro u hu
  have hvariation : variationSize
      (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
        2 * (predictionSource α χ row N i j Z + Cstep * Ssum) := by
    have huIcc : u ∈ Set.Icc (0 : ℝ) H := by simpa [H] using hu
    have hTV_int_u : IntervalIntegrable
        (m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z)
        volume (0 : ℝ) u := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le huIcc.1).mpr ?_
      exact (hid.vel_int t).1.mono_set (Set.Ioc_subset_Ioc_right huIcc.2)
    have hTV_norm_int : IntervalIntegrable
        (fun r => ‖m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r‖)
        volume (0 : ℝ) u :=
      hTV_int_u.norm
    unfold variationSize
    have hvel_norm : ‖velocity
        (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z)‖ ≤
        predictionSource α χ row N i j Z + Cstep * Ssum := by
      rw [hid.vel_eq t u (by simpa [H] using hu)]
      exact hTVbound u (by simpa [H] using hu)
    have hpos_norm : ‖position
        (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z)‖ / u ≤
        predictionSource α χ row N i j Z + Cstep * Ssum := by
      by_cases hu0 : u = 0
      · subst hu0
        have hnn : (0 : ℝ) ≤ predictionSource α χ row N i j Z + Cstep * Ssum :=
          add_nonneg hsource_nn (mul_nonneg hCstep_nn hSsum_nn)
        simpa using hnn
      · have hupos : 0 < u := lt_of_le_of_ne huIcc.1 (Ne.symm hu0)
        rw [hid.pos_eq t u (by simpa [H] using hu)]
        have hnorm_int := intervalIntegral.norm_integral_le_integral_norm
          (μ := volume) hupos.le
          (f := m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z)
        have hmono : (∫ r in (0 : ℝ)..u,
              ‖m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r‖) ≤
            ∫ _r in (0 : ℝ)..u,
              (predictionSource α χ row N i j Z + Cstep * Ssum) := by
          refine intervalIntegral.integral_mono_on hupos.le hTV_norm_int
            intervalIntegrable_const ?_
          intro r hr
          exact hTVbound r ⟨hr.1, le_trans hr.2 (by simpa [H] using hu.2)⟩
        have hconst_int : (∫ _r in (0 : ℝ)..u,
              (predictionSource α χ row N i j Z + Cstep * Ssum)) =
            u * (predictionSource α χ row N i j Z + Cstep * Ssum) := by
          rw [intervalIntegral.integral_const]
          simp
        have hcombined : ‖∫ r in (0 : ℝ)..u,
              m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r‖ ≤
            u * (predictionSource α χ row N i j Z + Cstep * Ssum) :=
          hnorm_int.trans (hmono.trans_eq hconst_int)
        calc ‖∫ r in (0 : ℝ)..u,
              m7TestedStepVelocityVariationTs α T χ row flow.Φ n s N i j t Z r‖ / u
            ≤ (u * (predictionSource α χ row N i j Z + Cstep * Ssum)) / u :=
              div_le_div_of_nonneg_right hcombined hupos.le
          _ = predictionSource α χ row N i j Z + Cstep * Ssum := by
              field_simp [hupos.ne']
    calc ‖velocity
          (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z)‖ +
          ‖position
            (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z)‖ / u
        ≤ (predictionSource α χ row N i j Z + Cstep * Ssum) +
            (predictionSource α χ row N i j Z + Cstep * Ssum) :=
          add_le_add hvel_norm hpos_norm
      _ = 2 * (predictionSource α χ row N i j Z + Cstep * Ssum) := by ring
  have hvariation_u := hvariation
  have hstepK : 2 * Cstep ≤ K := by
    dsimp [Cstep]
    linarith [hK]
  have hSsum_nn' : 0 ≤ Ssum := hSsum_nn
  have hKterm : 2 * Cstep * Ssum ≤ K * Ssum :=
    mul_le_mul_of_nonneg_right hstepK hSsum_nn'
  have hsumJK : (∑ k ∈ I,
        predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
      (predictionRowSum
        (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z) I i) * tau =
      K * Ssum := by
    have hsum1 : (∑ k ∈ I,
          predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) =
        K * (∑ k ∈ I, J k * delta k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      dsimp [J, predictionJK]
      ring
    have hrowJK : predictionRowSum
          (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z) I i =
        K * predictionRowSum
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z) I i := by
      unfold predictionRowSum predictionJK
      rw [Finset.mul_sum]
    have hrow_eq : predictionRowSum
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z) I i =
        ∑ k ∈ I, J k := rfl
    rw [hsum1, hrowJK, hrow_eq]
    have hSsum_eq : Ssum =
        (∑ k ∈ I, J k * delta k) + (∑ k ∈ I, J k) * tau := by
      dsimp [Ssum]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring
    rw [hSsum_eq]
    ring
  calc variationSize
        (testedVariationTs α T χ row flow.Φ n s N i j i (t + 1) u Z) u
      ≤ 2 * (predictionSource α χ row N i j Z + Cstep * Ssum) := hvariation_u
    _ = 2 * predictionSource α χ row N i j Z + 2 * Cstep * Ssum := by ring
    _ ≤ 2 * predictionSource α χ row N i j Z + K * Ssum := by linarith
    _ = 2 * predictionSource α χ row N i j Z +
          ((∑ k ∈ I,
            predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
          (predictionRowSum
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z) I i) *
            tau) := by rw [hsumJK]
    _ = 2 * predictionSource α χ row N i j Z +
          (∑ k ∈ predictionIndexSet i j,
            predictionJK K row N (signB row N) flow.Φ s i k Z * delta k) +
          (predictionRowSum
            (fun k p => predictionJK K row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) * tau := by
        dsimp [I]
        ring

/-- Pointwise tested-step transfer from the two named inputs. -/
theorem m7TestedSteps_of_inputs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    {Cq K : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (hCq0 : 0 ≤ Cq)
    (hCq : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        Cq * (predictionM row N (signB row N) Y W * ‖v₁‖ +
          (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
            (predictionRho row N (signB row N) W *
              predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ))) * ‖v₂‖))
    (hK : 18 * Cq ≤ K)
    (hid : M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hcmp : M7TestedStepComparison α T f χ row flow n s N i j Z) :
    M7TestedSteps 2 K α T f χ row flow n s N i j Z := by
  intro t delta tau hdelta_nonneg htau_nonneg hdelta_bounds htau_bounds
  have hN : 1 ≤ N := by
    have := i.isLt
    omega
  exact m7TestedVariation_succ_le_of_step_identity (flow := flow)
    (n := n) (s := s) (N := N) (i := i) (j := j) (Z := Z) (t := t)
    (delta := delta) (tau := tau) (Cq := Cq) (K := K)
    hα hχ hrow hd hdα hN hdelta_nonneg htau_nonneg hdelta_bounds htau_bounds
    hCq0 hCq hK hid hcmp

/-- Pointwise tested-step transfer with the explicit uniform split constant. -/
theorem m7TestedSteps_of_inputs_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    {K : ℝ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (hK : 18 * m7UniformSplitC α row χ hχ ≤ K)
    (hid : M7TestedStepIdentity α T f χ row flow n s N i j Z)
    (hcmp : M7TestedStepComparison α T f χ row flow n s N i j Z) :
    M7TestedSteps 2 K α T f χ row flow n s N i j Z := by
  have hN : 1 ≤ N := by
    have := i.isLt
    omega
  have hCq0 : 0 ≤ m7UniformSplitC α row χ hχ :=
    m7UniformSplitC_nonneg hα row χ hχ
  have hCq : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        m7UniformSplitC α row χ hχ *
          (predictionM row N (signB row N) Y W * ‖v₁‖ +
            (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
              (predictionRho row N (signB row N) W *
                predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ))) *
              ‖v₂‖) :=
    m7_predictionQ_fderiv_split_uniform hα hχ row hrow hd hdα hN
      (signB_pos' row hN) (signBPrime_le_signB_le_signH row hrow hN).2
  exact m7TestedSteps_of_inputs (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) (Z := Z) (Cq := m7UniformSplitC α row χ hχ) (K := K)
    hα hχ hrow hd hdα hCq0 hCq hK hid hcmp


end RieszChaos.ProofsB.S11Migrate.M7
