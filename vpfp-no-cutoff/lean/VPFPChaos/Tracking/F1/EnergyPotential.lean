module

public import VPFPChaos.Tracking.F1.EnergyPair
public import VPFPChaos.Tracking.F1.InitNear
public import VPFPChaos.Tracking.F1.InitRestrict

/-!
# Block F1: initial potential energy bound

This file computes the spatial-pair marginal of the product initial configuration law and
bounds the potential part of the F1 truncated energy initially, uniformly in `n ≤ N`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The spatial-pair marginal of the product initial configuration law is the product of
spatial marginals. -/
lemma trkF1_pi_phase_pair_pos {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)]
    (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => initialMeasure fIn).map
        (fun z : Config n => ((z i).1, (z j).1))
      = (marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn)) := by
  classical
  haveI : IsProbabilityMeasure (marginalX (initialMeasure fIn)) := trkF1_marginal_isProb
  let Pn : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  let Pν : Measure (Fin n → Pos) := Measure.pi fun _ : Fin n => marginalX (initialMeasure fIn)
  have hproj : MeasurePreserving (fun z : Config n => fun k : Fin n => (z k).1) Pn Pν :=
    measurePreserving_pi (fun _ : Fin n => initialMeasure fIn)
      (fun _ : Fin n => marginalX (initialMeasure fIn))
      (fun _ => ⟨measurable_fst, rfl⟩)
  have hmap_f : Measurable (fun z : Config n => fun k : Fin n => (z k).1) :=
    measurable_pi_iff.2 fun k => measurable_fst.comp (measurable_pi_apply k)
  have hmap_g : Measurable (fun X : Fin n → Pos => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hcomp : (fun z : Config n => ((z i).1, (z j).1))
      = (fun X : Fin n → Pos => (X i, X j)) ∘ (fun z : Config n => fun k : Fin n => (z k).1) := rfl
  calc Pn.map (fun z : Config n => ((z i).1, (z j).1))
      = Pn.map ((fun X : Fin n → Pos => (X i, X j)) ∘
          (fun z : Config n => fun k : Fin n => (z k).1)) := by rw [← hcomp]
    _ = (Pn.map (fun z : Config n => fun k : Fin n => (z k).1)).map
          (fun X : Fin n → Pos => (X i, X j)) := by
        rw [Measure.map_map hmap_g hmap_f]
    _ = Pν.map (fun X : Fin n → Pos => (X i, X j)) := by rw [hproj.map_eq]
    _ = (marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn)) :=
        trkF1_pi_map_pair_pos n _ i j hij

/-- The initial potential part of the F1 energy is bounded uniformly in `n ≤ N`. -/
lemma trkF1_initial_potential_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (initialMeasure fIn)]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    (N n : ℕ) (hN : 2 ≤ N) (hn : (n : ℝ) ≤ (N : ℝ)) :
    (∫⁻ z : Config n,
        2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            trkF1_invLen ((z i).1 - (z j).1)
        ∂(Measure.pi fun _ : Fin n => initialMeasure fIn))
      ≤ ENNReal.ofReal (2 * (trkF1_cutK1 Cρ m
          + Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2))) := by
  classical
  haveI : IsProbabilityMeasure (marginalX (initialMeasure fIn)) := trkF1_marginal_isProb
  let μ : Measure Phase := initialMeasure fIn
  let Pn : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  set Cpair : ℝ := trkF1_cutK1 Cρ m
    + Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2) with hCpairdef
  have hCpairnonneg : 0 ≤ Cpair := by
    rw [hCpairdef]
    have hK1 := trkF1_cutK1_nonneg hCρ hm
    have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    have hCV : 0 ≤ Cρ * volume.real (Metric.ball (0 : Pos) 1) := mul_nonneg hCρ hV
    have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
    exact add_nonneg hK1 (mul_nonneg hCV h32)
  have hpair_int : ∀ i j : Fin n, i ≠ j →
      (∫⁻ z : Config n, trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
        ≤ ENNReal.ofReal Cpair := by
    intro i j hij
    have hmap := trkF1_pi_phase_pair_pos (fIn := fIn) n i j hij
    have hfun : Measurable (fun p : Pos × Pos => trkF1_invLen (p.1 - p.2)) :=
      trkF1_invLen_measurable.comp (measurable_fst.sub measurable_snd)
    have hpair_meas : Measurable (fun z : Config n => ((z i).1, (z j).1)) :=
      ((measurable_pi_apply i).fst).prodMk ((measurable_pi_apply j).fst)
    calc (∫⁻ z : Config n, trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
        = ∫⁻ p : Pos × Pos, trkF1_invLen (p.1 - p.2)
            ∂(Pn.map fun z : Config n => ((z i).1, (z j).1)) := by
          rw [lintegral_map hfun hpair_meas]
      _ = ∫⁻ p : Pos × Pos, trkF1_invLen (p.1 - p.2)
            ∂((marginalX (initialMeasure fIn)).prod (marginalX (initialMeasure fIn))) := by
          rw [hmap]
      _ ≤ ENNReal.ofReal Cpair := trkF1_pair_invLen_le hfm hCρ hm hρ N (by omega)
  have hterm_meas : ∀ i j : Fin n,
      Measurable (fun z : Config n => trkF1_invLen ((z i).1 - (z j).1)) := by
    intro i j
    exact trkF1_invLen_measurable.comp
      (((measurable_pi_apply i).fst).sub ((measurable_pi_apply j).fst))
  have hsum_le : (∫⁻ z : Config n,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
      ≤ (n : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal Cpair) := by
    have hfunsum_meas : ∀ i : Fin n, Measurable (fun z : Config n =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          trkF1_invLen ((z i).1 - (z j).1)) := by
      intro i
      refine Finset.measurable_sum _ fun j _ => ?_
      exact hterm_meas i j
    calc (∫⁻ z : Config n,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
        = ∑ i : Fin n, ∫⁻ z : Config n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              trkF1_invLen ((z i).1 - (z j).1) ∂Pn := by
          exact lintegral_finsetSum Finset.univ (fun i _ => hfunsum_meas i)
      _ ≤ ∑ _i : Fin n, (n : ℝ≥0∞) * ENNReal.ofReal Cpair := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hinner : (∫⁻ z : Config n,
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
              = ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  ∫⁻ z : Config n, trkF1_invLen ((z i).1 - (z j).1) ∂Pn := by
            exact lintegral_finsetSum _ (fun j _ => hterm_meas i j)
          rw [hinner]
          calc (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                ∫⁻ z : Config n, trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
              ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  ENNReal.ofReal Cpair := by
                refine Finset.sum_le_sum fun j hj => ?_
                exact hpair_int i j (Finset.mem_filter.mp hj).2.ne
            _ = ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℝ≥0∞)
                  * ENNReal.ofReal Cpair := by
                rw [Finset.sum_const]
                simp [nsmul_eq_mul]
            _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal Cpair := by
                refine mul_le_mul_of_nonneg_right ?_ zero_le
                have hcard : (Finset.univ.filter (fun j : Fin n => i < j)).card ≤ n := by
                  calc (Finset.univ.filter (fun j : Fin n => i < j)).card
                      ≤ (Finset.univ : Finset (Fin n)).card :=
                        Finset.card_le_card (Finset.filter_subset _ _)
                    _ = n := by simp
                exact_mod_cast hcard
      _ = (n : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal Cpair) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul, mul_assoc]
  -- Multiply by the potential coefficient and bound it by `2`.
  have hNnat : N ≠ 0 := by omega
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hNnat
  have hcoef_finite : (2 : ℝ≥0∞) * ((N : ℝ≥0∞) ^ 2)⁻¹ ≠ ⊤ := by
    apply ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    exact ENNReal.inv_ne_top.mpr (pow_ne_zero 2 hN0)
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNsq_ofReal : ((N : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    calc ((N : ℝ≥0∞) ^ 2) = (ENNReal.ofReal (N : ℝ)) ^ 2 := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((N : ℝ) ^ 2) :=
          (ENNReal.ofReal_pow (Nat.cast_nonneg N) 2).symm
  have hcoef_eq : (2 : ℝ≥0∞) * ((N : ℝ≥0∞) ^ 2)⁻¹
      = ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) := by
    rw [hNsq_ofReal, ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (p := (2 : ℝ)) (q := ((N : ℝ) ^ 2)⁻¹)
        (by norm_num : (0 : ℝ) ≤ 2)]
  have hcoef_bound : ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹)
      * ((n : ℝ≥0∞) * (n : ℝ≥0∞)) ≤ 2 := by
    have hnn : ((n : ℝ≥0∞) * (n : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ) * (n : ℝ)) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rw [hnn]
    have hreal : 2 * ((N : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (n : ℝ)) ≤ 2 := by
      have hn2 : (n : ℝ) * (n : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
        have hnn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hN0r : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        exact mul_le_mul hn hn hnn0 hN0r
      have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hratio : ((N : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (n : ℝ)) ≤ 1 := by
        calc ((N : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (n : ℝ))
            ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hn2 (inv_nonneg.mpr hN2pos.le)
          _ = 1 := by
              have hNne : (N : ℝ) ≠ 0 := hNposR.ne'
              field_simp [hNne]
      nlinarith
    calc ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹) * ENNReal.ofReal ((n : ℝ) * (n : ℝ))
        = ENNReal.ofReal (2 * ((N : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (n : ℝ))) := by
          rw [ENNReal.ofReal_mul (p := 2 * ((N : ℝ) ^ 2)⁻¹)
            (q := (n : ℝ) * (n : ℝ)) (by positivity)]
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hreal
      _ = 2 := by norm_num
  have hS_meas : Measurable (fun z : Config n =>
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        trkF1_invLen ((z i).1 - (z j).1)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    exact hterm_meas i j
  calc (∫⁻ z : Config n,
        2 * ((N : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            trkF1_invLen ((z i).1 - (z j).1) ∂Pn)
      = ((2 : ℝ≥0∞) * ((N : ℝ≥0∞) ^ 2)⁻¹)
          * ∫⁻ z : Config n,
              ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                trkF1_invLen ((z i).1 - (z j).1) ∂Pn := by
        rw [lintegral_const_mul' _ _ hcoef_finite]
    _ ≤ ((2 : ℝ≥0∞) * ((N : ℝ≥0∞) ^ 2)⁻¹)
          * ((n : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal Cpair)) :=
        mul_le_mul_of_nonneg_left hsum_le zero_le
    _ = (((2 : ℝ≥0∞) * ((N : ℝ≥0∞) ^ 2)⁻¹)
          * ((n : ℝ≥0∞) * (n : ℝ≥0∞))) * ENNReal.ofReal Cpair := by
        ring
    _ ≤ 2 * ENNReal.ofReal Cpair :=
        mul_le_mul_of_nonneg_right (by simpa [hcoef_eq] using hcoef_bound) zero_le
    _ = ENNReal.ofReal (2 * Cpair) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (p := (2 : ℝ)) (q := Cpair) (by norm_num : (0 : ℝ) ≤ 2)]
    _ = ENNReal.ofReal (2 * (trkF1_cutK1 Cρ m
          + Cρ * volume.real (Metric.ball (0 : Pos) 1) * (3 / 2))) := by
        rw [hCpairdef]

end VPFPChaos.Tracking.F1
