module

public import RieszChaos.ProofsB.N2Force.ShlUniform
public import RieszChaos.ProofsB.N2Force.N2ForceVisit

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma weighted_visit_le_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 2 - α → d < 1 / 2 →
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) h₁,
          ∀ a : ℝ, 0 < a → a ≤ h₁ → ∀ p : Phase,
            Integrable (fun x : Phase => forceWeight α p x *
                Set.indicator {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
                  (fun _ => (1 : ℝ)) x) (vlasovMeasure f s) ∧
              (∫ x : Phase, forceWeight α p x *
                  Set.indicator {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
                    (fun _ => (1 : ℝ)) x ∂(vlasovMeasure f s)) ≤
                C * a ^ 3 * (a + u) ^ (-2 + d) := by
  have hα0 : 0 < α := by linarith
  have hα3 : α < 3 := by linarith
  obtain ⟨h0, hh0pos, C0, hC00, hM2⟩ :=
    shl_M2_weighted_uniform (χ := fun _ : ℝ => (0 : ℝ)) hα1 hα2 (f := f) (Φ := Φ)
      hbase hframe
  obtain ⟨Cconv, hCconv0, hconv⟩ := force_weight_conv_le (α := α) (T := T)
    (f := f) (Φ := Φ) hα0 hα3 hbase hframe
  set h₁ : ℝ := min h0 (1 / 4) with hh₁def
  have hh₁pos : 0 < h₁ := lt_min hh0pos (by norm_num)
  have hh₁le0 : h₁ ≤ h0 := min_le_left _ _
  have hh₁le14 : h₁ ≤ 1 / 4 := min_le_right _ _
  refine ⟨h₁, hh₁pos, 2 * C0, by positivity, ?_⟩
  intro d hd0 hdα hd s hs u hu a ha hah p
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1], ?_⟩
    linarith [hs.2, hu.2, hh₁le14]
  have hu0 : 0 ≤ u := hu.1
  have huh0 : u ≤ h0 := le_trans hu.2 hh₁le0
  have hah0 : a / 2 ≤ h0 := by linarith [hah, hh₁le0, ha.le]
  have hM2app := hM2 d hd0 hdα hd (a / 2) h0 s u (by positivity) hah0 hh0pos le_rfl hs hu0 huh0
    (position p) p
  let E : Set Phase := {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
  let g : Phase → ℝ := fun x : Phase =>
    forceWeight α p x * Set.indicator E (fun _ => (1 : ℝ)) x
  change Integrable g (vlasovMeasure f s) ∧
    (∫ x : Phase, g x ∂(vlasovMeasure f s)) ≤
      (2 * C0) * a ^ 3 * (a + u) ^ (-2 + d)
  have hEmeas : MeasurableSet E :=
    measurableSet_relPos_row hframe hrI hsI p a
  have hKint : Integrable (fun x : Phase => forceWeight α p x) (vlasovMeasure f s) := by
    have h := (hconv s hsI (position p)).1
    simpa [forceWeight] using h
  have hKrev_meas : Measurable
      (fun x : Phase => ‖rieszKernel α (position x - position p)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm
  have hg_eq : g = Set.indicator E
      (fun x : Phase => ‖rieszKernel α (position x - position p)‖) := by
    funext x
    simp only [g]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      simp only [mul_one]
      rw [forceWeight_comm]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hG_meas : Measurable (Set.indicator E
      (fun x : Phase => ‖rieszKernel α (position x - position p)‖)) :=
    hKrev_meas.indicator hEmeas
  have hg_int : Integrable g (vlasovMeasure f s) := by
    rw [hg_eq]
    refine Integrable.mono' hKint hG_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hcomm : forceWeight α p x = ‖rieszKernel α (position x - position p)‖ := by
        rw [forceWeight_comm]
        rfl
      rw [← hcomm]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact forceWeight_nonneg α p x
  have hg_nonneg : ∀ x : Phase, 0 ≤ g x := by
    intro x
    exact mul_nonneg (forceWeight_nonneg α p x)
      (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  have hEeq : E = {x : Phase |
      ‖position (Φ (s + u) s p) - position (Φ (s + u) s x)‖ ≤ 2 * (a / 2)} := by
    rw [show 2 * (a / 2) = a by ring]
    ext x
    simp [E, relPos]
  have hlint_congr : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)) =
      ∫⁻ x : Phase, ENNReal.ofReal
        (Set.indicator {x : Phase |
          ‖position (Φ (s + u) s p) - position (Φ (s + u) s x)‖ ≤ 2 * (a / 2)}
          (fun x => ‖rieszKernel α (position x - position p)‖) x)
        ∂(vlasovMeasure f s) := by
    apply lintegral_congr_ae
    filter_upwards with x
    congr 1
    rw [hg_eq, hEeq]
  have hlint_bound : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)) ≤
      ENNReal.ofReal (C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d)) := by
    rw [hlint_congr]
    exact hM2app
  have hR0 : 0 ≤ C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d) := by
    have hpow : 0 ≤ (a / 2 + u) ^ (-2 + d) :=
      Real.rpow_nonneg (by positivity) _
    positivity
  have htoReal : (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)).toReal ≤
      C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d) :=
    ENNReal.toReal_le_of_le_ofReal hR0 hlint_bound
  refine ⟨hg_int, ?_⟩
  have hInt_nonneg : 0 ≤ ∫ x : Phase, g x ∂(vlasovMeasure f s) :=
    integral_nonneg hg_nonneg
  calc (∫ x : Phase, g x ∂(vlasovMeasure f s))
      = (ENNReal.ofReal (∫ x : Phase, g x ∂(vlasovMeasure f s))).toReal :=
        (ENNReal.toReal_ofReal hInt_nonneg).symm
    _ = (∫⁻ x : Phase, ENNReal.ofReal (g x) ∂(vlasovMeasure f s)).toReal := by
        rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)]
    _ ≤ C0 * (a / 2) ^ 3 * (a / 2 + u) ^ (-2 + d) := htoReal
    _ ≤ (2 * C0) * a ^ 3 * (a + u) ^ (-2 + d) := by
        have hrneg : -2 + d ≤ 0 := by linarith
        have hpos4 : 0 < (a + u) / 4 := by positivity
        have hle : (a / 2 + u) ^ (-2 + d) ≤ ((a + u) / 4) ^ (-2 + d) :=
          Real.rpow_le_rpow_of_nonpos hpos4 (by linarith) hrneg
        have hdiv : ((a + u) / 4) ^ (-2 + d) =
            ((1 / 4 : ℝ) ^ (-2 + d)) * ((a + u) ^ (-2 + d)) := by
          rw [show (a + u) / 4 = (a + u) * (1 / 4) by ring,
            Real.mul_rpow (by positivity) (by norm_num), mul_comm]
        have h14 : ((1 / 4 : ℝ) ^ (-2 + d)) ≤ 16 := by
          have h := Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4) (-2 + d)
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, h]
          rw [show (((4 : ℝ) ^ (-2 + d))⁻¹) = (4 : ℝ) ^ (-(-2 + d)) by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]]
          have hexp : -(-2 + d) ≤ 2 := by linarith [hd0]
          have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp
          have h16 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
          simpa [h16] using hpow
        have hcube : (a / 2) ^ (3 : ℕ) = a ^ 3 / 8 := by ring
        have hpow_nonneg : 0 ≤ (a + u) ^ (-2 + d) := Real.rpow_nonneg (by positivity) _
        have hhalf_le : (a / 2 + u) ^ (-2 + d) ≤
            16 * (a + u) ^ (-2 + d) := by
          calc (a / 2 + u) ^ (-2 + d)
              ≤ ((a + u) / 4) ^ (-2 + d) := hle
            _ = ((1 / 4 : ℝ) ^ (-2 + d)) * ((a + u) ^ (-2 + d)) := hdiv
            _ ≤ 16 * ((a + u) ^ (-2 + d)) := by
                exact mul_le_mul_of_nonneg_right h14 hpow_nonneg
        have hmul : (a / 2) ^ (3 : ℕ) * (a / 2 + u) ^ (-2 + d) ≤
            (a ^ 3 / 8) * (16 * (a + u) ^ (-2 + d)) := by
          rw [hcube]
          exact mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        have hC0le := mul_le_mul_of_nonneg_left hmul hC00
        calc C0 * (a / 2) ^ (3 : ℕ) * (a / 2 + u) ^ (-2 + d)
            = C0 * ((a / 2) ^ (3 : ℕ) * (a / 2 + u) ^ (-2 + d)) := by ring
          _ ≤ C0 * ((a ^ 3 / 8) * (16 * (a + u) ^ (-2 + d))) := hC0le
          _ = (2 * C0) * a ^ 3 * (a + u) ^ (-2 + d) := by ring
