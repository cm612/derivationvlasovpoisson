module

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.KernelDefs

public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds01

public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core

public import RieszChaos.ProofsB.M7Score.Zero.FiberZeroAux

/-!
# The unweighted fibre bound at `u = 0` without `m7rf_S5FiberInput`

The radial form of `m7rf_fiberGoodK` at `u = 0` from `Adapters.FiberZeroAux` is
integrated using the uniform spatial density bound, giving
`C N^η R_*^{1+d} = C N^η (0 + R_*) R_*^d`, with no logarithm.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

/-- The unweighted fibre bound at `u = 0` without `m7rf_S5FiberInput`: the kernel
is controlled by the uniform spatial density bound, giving
`C N^η R_*^{1+d} = C N^η (0 + R_*) R_*^d`. -/
lemma m7zz_fiber_expect_bound_at_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (flow : IndependentVlasovFlow α T f) {n : ℕ} {s : ℝ} {i j : Fin N},
        i ≠ j → 1 ≤ N → s ∈ Set.Icc (0 : ℝ) T →
        ∀ (hgood : MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z}),
        ∀ (Z : Config N),
          Integrable (m7rf_fiberGoodK α χ row flow n s N i j 0 Z) (oneParticleMeasure (f s)) ∧
          (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j 0 Z z
              ∂(oneParticleMeasure (f s))) ≤
            C * (N : ℝ) ^ η *
              ((0 + signRstar row N) * (signRstar row N) ^ (row.d : ℝ)) := by
  intro η hη
  obtain ⟨Mρ, hMρ0, hMρ⟩ := densityPackage_spatialDensity_uniform_bound hf.toBaseProfile.toC2
  have hd_lt_half := predictionRow_d_lt_half hrow
  have hd_nonneg := predictionRow_d_nonneg hrow
  let C : ℝ := 8 * (10 * Mρ) *
    (2 ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7)
  have hC0 : 0 ≤ C := by
    dsimp only [C]
    have hden : 0 < 1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)) :=
      one_sub_half_rpow_pos (by linarith)
    have hpos : 0 ≤ 2 ^ (1 + (row.d : ℝ)) /
        (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) := by positivity
    have hM : 0 ≤ 10 * Mρ := by positivity
    positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hNge
  intro flow n s i j hij hN hs hgood Z
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hMρ_s : ∀ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ≤ Mρ := by
    intro x
    have h := hMρ s hsprof x
    have hpos : 0 ≤ spatialDensity f s x :=
      (densityPackage_spatialDensity_pos hf.toBaseProfile.toC2 hsprof x).le
    rw [abs_of_nonneg hpos] at h
    simpa [spatialDensity] using h
  set x0 : Pos := position (Z i) with hx0
  set a : ℝ := signA row N with ha_def
  set R : ℝ := signRstar row N with hR_def
  set L : ℝ := 2 * R with hL_def
  set β : ℝ := 2 - (row.d : ℝ) with hβ_def
  have ha : 0 < a := by rw [ha_def]; exact signA_pos row hN
  have hRpos : 0 < R := by rw [hR_def]; exact signRstar_pos row hN
  have hL : 0 < L := by rw [hL_def]; positivity
  have hβ0 : 0 < β := by rw [hβ_def]; linarith
  have hβ3 : β < 3 := by rw [hβ_def]; linarith
  have haR : a ≤ R := by
    rw [ha_def, hR_def]
    exact signA_le_signRstar hrow hN
  have hYmeas : Measurable (fun z : Phase => ‖position z - x0‖) := by
    have hpos : Continuous (fun z : Phase => position z) := continuous_fst
    exact (hpos.sub continuous_const).measurable.norm
  have hYnn : ∀ z : Phase, 0 ≤ ‖position z - x0‖ := fun _ => norm_nonneg _
  have hzero : oneParticleMeasure (f s)
      (Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ 0}) = 0 := by
    have hset : Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ 0} =
        {z : Phase | position z = x0} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq]
      constructor
      · intro h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      · intro h
        rw [h, sub_self, norm_zero]
    rw [hset]
    exact m7zz_oneParticleMeasure_position_eq_zero hf hs x0
  -- Rewrite `m7rf_fiberGoodK` at `u = 0` in the radial form.
  have hK0eq := m7zz_fiberGoodK_zero_eq_indicator (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
    hij hsprof Z
  have hexp : -(2 : ℝ) + (row.d : ℝ) = -β := by rw [hβ_def]; ring
  -- Pointwise majorant by the `(a+Y)^{-β}` indicator.
  have hmajor : (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z)
        ∂(oneParticleMeasure (f s))) ≤
      ∫⁻ z : Phase, ENNReal.ofReal ((a + ‖position z - x0‖) ^ (-β)) *
        (Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L}).indicator
          (fun _ : Phase => (1 : ℝ≥0∞)) z ∂(oneParticleMeasure (f s)) := by
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z) ≤
      ENNReal.ofReal ((a + ‖position z - x0‖) ^ (-β)) *
        (Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L}).indicator
          (fun _ : Phase => (1 : ℝ≥0∞)) z
    rw [hK0eq]
    by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
    · rw [Set.indicator_of_mem hz]
      by_cases hle : ‖position z - x0‖ ≤ 2 * signRstar row N
      · have hmem : z ∈ Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L} := by
          refine ⟨Set.mem_univ _, ?_⟩
          rw [hL_def, hR_def]
          exact hle
        rw [Set.indicator_of_mem hmem, mul_one]
        apply ENNReal.ofReal_le_ofReal
        rw [if_pos hle]
        exact le_of_eq (by rw [hexp])
      · have hmem : z ∉ Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L} := by
          intro hm
          apply hle
          have h2 := hm.2
          rw [hL_def, hR_def] at h2
          exact h2
        rw [Set.indicator_of_notMem hmem, mul_zero, if_neg hle, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
      exact zero_le
  -- Apply the generic dyadic integration lemma.
  have hlin := lintegral_ofReal_rpow_indicator_le_tsum
    (μ := oneParticleMeasure (f s)) (G := Set.univ) MeasurableSet.univ
    hYmeas hYnn ha hL hβ0 hzero
  -- Bound each dyadic measure using the spatial density.
  have hterm_le : ∀ k : ℕ,
      ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        oneParticleMeasure (f s)
          (Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L * (1 / 2 : ℝ) ^ k}) ≤
      ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
        ((10 * Mρ) * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := by
    intro k
    have hc : 0 ≤ L * (1 / 2 : ℝ) ^ k := by positivity
    have hmeas := oneParticleMeasure_position_closedBall_le_of_density
      (hf := hf) (hs := hs) x0 hc hMρ0 hMρ_s
    have hset : Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L * (1 / 2 : ℝ) ^ k} =
        {z : Phase | position z ∈ Metric.closedBall x0 (L * (1 / 2 : ℝ) ^ k)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq,
        Metric.mem_closedBall, dist_eq_norm]
    have hmeas' : oneParticleMeasure (f s)
          (Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L * (1 / 2 : ℝ) ^ k}) ≤
        ENNReal.ofReal (10 * Mρ * (L * (1 / 2 : ℝ) ^ k) ^ 3) := by
      rw [hset]
      exact hmeas
    have hc_nonneg : 0 ≤ (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) :=
      Real.rpow_nonneg (by positivity) _
    calc ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
          oneParticleMeasure (f s)
            (Set.univ ∩ {z : Phase | ‖position z - x0‖ ≤ L * (1 / 2 : ℝ) ^ k})
        ≤ ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
            ENNReal.ofReal (10 * Mρ * (L * (1 / 2 : ℝ) ^ k) ^ 3) :=
          mul_le_mul' le_rfl hmeas'
      _ = ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
            ((10 * Mρ) * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := by
          rw [ENNReal.ofReal_mul hc_nonneg]
  -- Identify the real dyadic sum and compare with `tsum_dyadic_rpow_mul_cube_le`.
  set K3 : ℝ := 10 * Mρ with hK3
  have hK3nonneg : 0 ≤ K3 := by rw [hK3]; positivity
  set F : ℕ → ℝ := fun k =>
    (a + L * (1 / 2 : ℝ) ^ k) ^ (-β) * (L * (1 / 2 : ℝ) ^ k) ^ 3 with hF
  have hFsumm : Summable F := by
    rw [hF]; exact summable_dyadic_rpow_mul_cube ha hL.le hβ0
  have hFs : Summable (fun k : ℕ => F (k + 1)) := (summable_nat_add_iff 1).2 hFsumm
  have hg_eq : ∀ k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3) =
        8 * K3 * F (k + 1) := by
    intro k
    have hLk : L * (1 / 2 : ℝ) ^ k = 2 * (L * (1 / 2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    rw [hLk, hF]; ring
  have hg_nonneg : ∀ k : ℕ, 0 ≤ (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
      (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3) := by
    intro k
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg hK3nonneg (by positivity))
  have hg_summ : Summable (fun k : ℕ =>
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
        (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := by
    have h := (hFs.mul_left (8 * K3)).congr (fun k => (hg_eq k).symm)
    simpa using h
  have htsum_eq : (∑' k : ℕ, ENNReal.ofReal
        ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3))) =
      ENNReal.ofReal (∑' k : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) :=
    (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summ).symm
  have hsum_g : (∑' k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
        (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) =
      8 * K3 * ∑' k : ℕ, F (k + 1) := by
    calc (∑' k : ℕ,
          (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
            (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3))
        = ∑' k : ℕ, 8 * K3 * F (k + 1) := by
            apply tsum_congr
            intro k
            exact hg_eq k
      _ = 8 * K3 * ∑' k : ℕ, F (k + 1) := tsum_mul_left
  have hshift_le : (∑' k : ℕ, F (k + 1)) ≤ ∑' n : ℕ, F n := by
    have hsplit := hFsumm.sum_add_tsum_nat_add 1
    have hF0 : 0 ≤ F 0 := by
      rw [hF]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    simp only [Finset.range_one, Finset.sum_singleton] at hsplit
    linarith
  have hdyad := tsum_dyadic_rpow_mul_cube_le (a := a) (L := L) (β := β)
    ha hL hβ0 hβ3
  have h3β : 3 - β = 1 + (row.d : ℝ) := by rw [hβ_def]; ring
  have hLpow : L ^ (1 + (row.d : ℝ)) =
      2 ^ (1 + (row.d : ℝ)) * R ^ (1 + (row.d : ℝ)) := by
    rw [hL_def, Real.mul_rpow (by norm_num) hRpos.le]
  have hapow : a ^ (1 + (row.d : ℝ)) ≤ R ^ (1 + (row.d : ℝ)) :=
    Real.rpow_le_rpow ha.le haR (by linarith)
  have hsum_bound : (∑' k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
        (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) ≤
      8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
          (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
        R ^ (1 + (row.d : ℝ))) := by
    have h1 : (∑' k : ℕ, F (k + 1)) ≤ ∑' n : ℕ, F n := hshift_le
    have h2 : (∑' n : ℕ, F n) ≤
        (2 ^ (1 + (row.d : ℝ)) /
            (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
          R ^ (1 + (row.d : ℝ)) := by
      refine hdyad.trans ?_
      have hle := add_le_add (le_refl (2 ^ (1 + (row.d : ℝ)) *
          R ^ (1 + (row.d : ℝ)) / (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ)))))
        (mul_le_mul_of_nonneg_left hapow (by norm_num : (0 : ℝ) ≤ 8 / 7))
      calc L ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) +
            (8 / 7 : ℝ) * a ^ (3 - β)
          = (2 ^ (1 + (row.d : ℝ)) * R ^ (1 + (row.d : ℝ))) /
                (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) +
              (8 / 7 : ℝ) * a ^ (1 + (row.d : ℝ)) := by rw [h3β, hLpow]
        _ ≤ (2 ^ (1 + (row.d : ℝ)) * R ^ (1 + (row.d : ℝ))) /
                (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) +
              (8 / 7 : ℝ) * R ^ (1 + (row.d : ℝ)) := hle
        _ = (2 ^ (1 + (row.d : ℝ)) /
                (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
              R ^ (1 + (row.d : ℝ)) := by ring
    rw [hsum_g]
    calc 8 * K3 * (∑' k : ℕ, F (k + 1)) ≤ 8 * K3 * ∑' n : ℕ, F n := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
              (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
            R ^ (1 + (row.d : ℝ))) := by
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hRpow : R ^ (1 + (row.d : ℝ)) =
      (0 + R) * R ^ (row.d : ℝ) := by
    rw [zero_add, add_comm, Real.rpow_add hRpos, Real.rpow_one]
    ring
  have hNη : (1 : ℝ) ≤ (N : ℝ) ^ η := one_le_natCast_rpow hN hη
  have hRnn : 0 ≤ (0 + R) * R ^ (row.d : ℝ) := by
    have h := Real.rpow_nonneg hRpos.le (row.d : ℝ)
    positivity
  have hfinalR : 8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
        (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
      R ^ (1 + (row.d : ℝ))) =
      C * ((0 + R) * R ^ (row.d : ℝ)) := by
    rw [hRpow]
    dsimp only [C, K3]
    ring
  -- Assemble the `ℝ≥0∞` bound.
  have hbound_lin : (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z)
        ∂(oneParticleMeasure (f s))) ≤
      ENNReal.ofReal (C * (N : ℝ) ^ η * ((0 + R) * R ^ (row.d : ℝ))) := by
    calc (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodK α χ row flow n s N i j 0 Z z)
          ∂(oneParticleMeasure (f s)))
        ≤ ∑' k : ℕ, ENNReal.ofReal
            ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
              (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) :=
          hmajor.trans (hlin.trans (ENNReal.tsum_le_tsum hterm_le))
      _ = ENNReal.ofReal (∑' k : ℕ,
            (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
              (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := htsum_eq
      _ ≤ ENNReal.ofReal (8 * K3 * ((2 ^ (1 + (row.d : ℝ)) /
              (1 - (1 / 2 : ℝ) ^ (1 + (row.d : ℝ))) + 8 / 7) *
            R ^ (1 + (row.d : ℝ)))) := ENNReal.ofReal_le_ofReal hsum_bound
      _ = ENNReal.ofReal (C * ((0 + R) * R ^ (row.d : ℝ))) := by rw [hfinalR]
      _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ η *
            ((0 + R) * R ^ (row.d : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          have ha := mul_le_mul_of_nonneg_left hNη hRnn
          have ha' : (0 + R) * R ^ (row.d : ℝ) ≤
              (0 + R) * R ^ (row.d : ℝ) * (N : ℝ) ^ η := by simpa using ha
          have hc := mul_le_mul_of_nonneg_left ha' hC0
          calc C * ((0 + R) * R ^ (row.d : ℝ))
              ≤ C * (((0 + R) * R ^ (row.d : ℝ)) * (N : ℝ) ^ η) := hc
            _ = C * (N : ℝ) ^ η * ((0 + R) * R ^ (row.d : ℝ)) := by ring
  -- Measurability and integrability.
  have hKmeas : Measurable (m7rf_fiberGoodK α χ row flow n s N i j 0 Z) :=
    m7zz_measurable_fiberGoodK_zero hij hsprof hN hgood Z
  have hKnn : ∀ z : Phase, 0 ≤ m7rf_fiberGoodK α χ row flow n s N i j 0 Z z := by
    intro z
    exact m7rf_fiberGoodK_nonneg (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j)
      (u := 0) (Z := Z) (z := z) hN le_rfl
  have hFin : HasFiniteIntegral (m7rf_fiberGoodK α χ row flow n s N i j 0 Z)
      (oneParticleMeasure (f s)) := by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hKnn)]
    exact lt_of_le_of_lt hbound_lin (ENNReal.ofReal_lt_top)
  have hint : Integrable (m7rf_fiberGoodK α χ row flow n s N i j 0 Z)
      (oneParticleMeasure (f s)) :=
    ⟨hKmeas.aestronglyMeasurable, hFin⟩
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hKnn)
  have hreal : ENNReal.ofReal (∫ z : Phase, m7rf_fiberGoodK α χ row flow n s N i j 0 Z z
        ∂(oneParticleMeasure (f s))) ≤
      ENNReal.ofReal (C * (N : ℝ) ^ η * ((0 + R) * R ^ (row.d : ℝ))) := by
    rw [hof]
    exact hbound_lin
  have hRHSnn : 0 ≤ C * (N : ℝ) ^ η * ((0 + R) * R ^ (row.d : ℝ)) := by
    have h1 : 0 ≤ (0 + R) * R ^ (row.d : ℝ) := by positivity
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hRHSnn).mp hreal

end RieszChaos.ProofsB.S11.Adapters
