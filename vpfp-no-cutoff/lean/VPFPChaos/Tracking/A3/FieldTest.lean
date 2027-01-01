module

public import VPFPChaos.Tracking.A3.CouplingBound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A3 support: the smooth-test bound for `K * (η - η')`

Removes the mollifier from the fixed-coupling potential bound by the dominated
convergence theorem, obtaining the coupling/`L^{p'}` test estimate for the actual
Coulomb field difference `trkA3_field η - trkA3_field η'`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.Interface

/-- Smooth-test bound for `K * (η - η')` against a fixed probability coupling `π`. -/
lemma trkA3_field_test_bound
    {p q : ℝ} (hp : 1 < p) (hp_lt : p < 3 / 2) (hqeq : q = p / (p - 1))
    {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ)
    {C_A2 : ℝ}
    (hCA2 : ∀ (a r : ℝ), 0 < a → 2 ≤ r → ∀ (Q : Pos → Pos), Measurable Q →
      trkA2_lp r (trkA2_DKQ φ a Q) ≤
        ENNReal.ofReal (C_A2 * r) * trkA2_lp r Q)
    {M : ℝ} (hM : 0 < M)
    {η η' : Measure Pos} [IsProbabilityMeasure η] [IsProbabilityMeasure η']
    (hηdens : η ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (hη'dens : η' ≤ ENNReal.ofReal M • (volume : Measure Pos))
    {π : Measure (Pos × Pos)} [IsProbabilityMeasure π]
    (hπfst : π.map Prod.fst = η) (hπsnd : π.map Prod.snd = η')
    {Q : Pos → Pos} (hQ : ContDiff ℝ (⊤ : ℕ∞) Q) (hQs : HasCompactSupport Q) :
    ENNReal.ofReal |(∫ x : Pos,
        inner ℝ (trkA3_field η x - trkA3_field η' x) (Q x) ∂(volume : Measure Pos))| ≤
      ENNReal.ofReal (2 * (1024 / 3) * (2 * M) ^ (1 / q)) *
        (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
        (ENNReal.ofReal (((q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)) * (C_A2 * q)) *
          trkA3_lp q Q) := by
  have hQ1 : ContDiff ℝ 1 Q := hQ.of_le (by simp)
  -- pairings of the mollified field with `Q`
  have hpair_a : ∀ a : ℝ, 0 < a →
      (∫ x : Pos, inner ℝ (trkA3_fieldA φ a η x - trkA3_fieldA φ a η' x) (Q x)
          ∂(volume : Measure Pos)) =
        (∫ y : Pos, trkA2_w φ a Q y ∂η) - (∫ y : Pos, trkA2_w φ a Q y ∂η') := by
    intro a ha
    have hInt_eta : Integrable (fun x : Pos =>
        inner ℝ (trkA3_fieldA φ a η x) (Q x)) (volume : Measure Pos) := by
      have hcont : Continuous (fun x : Pos => inner ℝ (trkA3_fieldA φ a η x) (Q x)) :=
        (trkA3_fieldA_continuous hφ ha η).inner hQ1.continuous
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hQs.isCompact ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hQx : Q x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [hQx])
    have hInt_eta' : Integrable (fun x : Pos =>
        inner ℝ (trkA3_fieldA φ a η' x) (Q x)) (volume : Measure Pos) := by
      have hcont : Continuous (fun x : Pos => inner ℝ (trkA3_fieldA φ a η' x) (Q x)) :=
        (trkA3_fieldA_continuous hφ ha η').inner hQ1.continuous
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact hQs.isCompact ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hQx : Q x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (by simp [hQx])
    have hsub := integral_sub hInt_eta hInt_eta'
    have hcongr : (fun x : Pos =>
        inner ℝ (trkA3_fieldA φ a η x - trkA3_fieldA φ a η' x) (Q x)) =
        fun x : Pos => inner ℝ (trkA3_fieldA φ a η x) (Q x) -
          inner ℝ (trkA3_fieldA φ a η' x) (Q x) := by
      funext x
      simp only [inner_sub_left]
    rw [hcongr, hsub]
    rw [trkA3_fieldA_inner_eq_w hφ ha hQ1 hQs η,
      trkA3_fieldA_inner_eq_w hφ ha hQ1 hQs η']
  -- pointwise bound from `trkA3_w_pairing_bound` for each `a`
  have hbound_a : ∀ a : ℝ, 0 < a →
      ENNReal.ofReal |(∫ x : Pos,
          inner ℝ (trkA3_fieldA φ a η x - trkA3_fieldA φ a η' x) (Q x)
            ∂(volume : Measure Pos))| ≤
        ENNReal.ofReal (2 * (1024 / 3) * (2 * M) ^ (1 / q)) *
          (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂π) ^ (1 / p) *
          (ENNReal.ofReal (((q * (2 ^ q * 125 / (q - 1))) ^ (1 / q)) * (C_A2 * q)) *
            trkA3_lp q Q) := by
    intro a ha
    rw [hpair_a a ha]
    exact trkA3_w_pairing_bound hp hp_lt hqeq hφ hCA2 hM hηdens hη'dens hπfst hπsnd ha hQ hQs
  -- pass to the mollifier limit `a_n = 1/(n+1)`
  have hconv : Tendsto (fun n : ℕ => ∫ x : Pos,
      inner ℝ (trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x -
        trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x) (Q x) ∂(volume : Measure Pos))
      atTop (𝓝 (∫ x : Pos,
        inner ℝ (trkA3_field η x - trkA3_field η' x) (Q x) ∂(volume : Measure Pos))) := by
    obtain ⟨Cη, hCηpos, hCη⟩ := trkA3_fieldA_bounded_uniform hφ hM hηdens
    obtain ⟨Cη', hCη'pos, hCη'⟩ := trkA3_fieldA_bounded_uniform hφ hM hη'dens
    let Kb : ℝ := (Cη + Cη') * (1 + M)
    have hKb0 : 0 ≤ Kb := by
      have h1 : 0 ≤ 1 + M := by linarith
      positivity
    have hQnorm_int : Integrable (fun x : Pos => ‖Q x‖) (volume : Measure Pos) := by
      have hcs : HasCompactSupport (fun x : Pos => ‖Q x‖) :=
        hQs.comp_left (g := norm) (by simp)
      exact hQ1.continuous.norm.integrable_of_hasCompactSupport hcs
    have hbound_int : Integrable (fun x : Pos => Kb * ‖Q x‖) (volume : Measure Pos) :=
      hQnorm_int.const_mul Kb
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure Pos))
      (F := fun n x => inner ℝ
        (trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x -
          trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x) (Q x))
      (f := fun x => inner ℝ (trkA3_field η x - trkA3_field η' x) (Q x))
      (bound := fun x => Kb * ‖Q x‖) ?_ hbound_int ?_ ?_
    · intro n
      have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hcont : Continuous (fun x : Pos => inner ℝ
          (trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x -
            trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x) (Q x)) :=
        ((trkA3_fieldA_continuous hφ ha η).sub
          (trkA3_fieldA_continuous hφ ha η')).inner hQ1.continuous
      exact hcont.aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have ha1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h1 := hCη ha ha1 x
      have h2 := hCη' ha ha1 x
      calc ‖inner ℝ (trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x -
            trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x) (Q x)‖
          ≤ ‖trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x -
              trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x‖ * ‖Q x‖ := norm_inner_le_norm _ _
        _ ≤ (‖trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x‖ +
              ‖trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x‖) * ‖Q x‖ := by
            exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (Cη * (1 + M) + Cη' * (1 + M)) * ‖Q x‖ := by
            exact mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg _)
        _ = Kb * ‖Q x‖ := by dsimp [Kb]; ring
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 := trkA3_fieldA_tendsto_field hφ hM hηdens x
      have h2 := trkA3_fieldA_tendsto_field hφ hM hη'dens x
      have hsub := h1.sub h2
      have hcont : Continuous (fun w : Pos => inner ℝ w (Q x)) :=
        continuous_inner.comp (Continuous.prodMk continuous_id continuous_const)
      exact hcont.continuousAt.tendsto.comp hsub
  have ha_tend : Tendsto (fun n : ℕ => ENNReal.ofReal |(∫ x : Pos,
      inner ℝ (trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η x -
        trkA3_fieldA φ (1 / ((n : ℝ) + 1)) η' x) (Q x) ∂(volume : Measure Pos))|)
      atTop (𝓝 (ENNReal.ofReal |(∫ x : Pos,
        inner ℝ (trkA3_field η x - trkA3_field η' x) (Q x) ∂(volume : Measure Pos))|)) := by
    have h := hconv.abs
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact le_of_tendsto_of_tendsto' ha_tend tendsto_const_nhds
    (fun n => hbound_a (1 / ((n : ℝ) + 1)) (by positivity))

end VPFPChaos.Tracking.A3
