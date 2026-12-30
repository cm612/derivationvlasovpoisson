module

public import RieszChaos.ProofsB.Cut.TriOrdinaryGeometry
public import RieszChaos.ProofsB.Cut.TriMarkedChart
public import RieszChaos.ProofsB.Cut.TriMixedScalar
public import RieszChaos.ProofsB.Cut.TriAssemble

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Actual mixed E2 row for the ordinary score on the marked good law.
All density, cutoff and symbol constants stay visible in the bound. -/
theorem cut_tri_ordinary_mixed_row (D : CutTrial) (hD : cut_is_score D)
    {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let ν := (volume : Measure Pos).withDensity (cut_chart_weight C₀)
      let κ := ENNReal.ofReal C₀
      let μ := (productLaw (D.F N) s N).restrict (cut_tri_good_marks D s N δ)
      let V := 2 * (N : ℝ)^δ
      let M := 1 + C₁ * (1 + (N : ℝ)^δ)
      let b := signB D.row N
      let m := signm D.row N
      let p := predictionP D.row
      let d : ℝ := D.row.d
      let θ := predictionTheta D.row N b
      let F := ENNReal.ofReal (2 * C₂ * M) * ENNReal.ofReal
        ((4 * Real.pi * (2 : ℝ)^(1+d) / (1+d)) * signRstar D.row N ^ (1+d))
      let A := 2 * (C₃ * (1 + V)) + 1
      let Q := (2 * A^2 + (6 * (4 : ℝ)^p)^2) * cut_tri_scale D.row N
      let E := (6 / m * b)^2
      let K₂ := 3 * volume.real (Metric.ball (0 : Pos) 1) *
        (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
      let K₄ := (2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
        (1 / 3 + 1 / (4 * p - 3)))
      let U := 3200 * ((Nat.log 2 N + 3 : ℕ) + V)
      let B := κ * ENNReal.ofReal (U * (5400 * signM D.row N)) *
        (κ * (ENNReal.ofReal (2 * Q * K₂) + ENNReal.ofReal (2 * E * K₄ * θ ^ (3 - 4 * p))) +
          ENNReal.ofReal ((1 + V) * ((2 : ℝ)^p)^2 * (Q + E * ((2 : ℝ)^p)^2)) * ν univ)
      ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
      (∫⁻ Z, ENNReal.ofReal (cut_tri_integrand D n N s i j k u u 2 Z) ∂μ) ≤ 64 * F * B := by
  have hg := hD.1.toBaseProfile
  obtain ⟨C₀,hC₀,hν,hνb,hchart⟩ := cut_tri_marked_chart D hg hD.2.1 δ
  obtain ⟨C₂,hC₂,C₁,hC₁,hamp⟩ := cut_tri_ordinary_amplitude D hD δ
  obtain ⟨C₃,hC₃,hsupp⟩ := cut_tri_actual_support D hg hn
  refine ⟨C₀,hC₀,C₁,hC₁,C₂,hC₂,C₃,hC₃,?_⟩
  filter_upwards [hchart, hamp, hsupp, eventually_ge_atTop (1 : ℕ)] with N hchart hamp hsupp hN
  intro s hs ν κ μ V M b m p d θ F A Q E K₂ K₄ U B i j k hij hk u hu
  letI : IsFiniteMeasure ν := hν
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  let μroot := vlasovMeasure (D.F N) s
  letI : IsProbabilityMeasure μroot := D.prob N hN s hs'
  have hroot : μroot univ = 1 := measure_univ
  obtain ⟨hr,hm,hsym,hvel⟩ := hamp s hs n hn
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hG : MeasurableSet (cut_tri_good_marks D s N δ) := cut_tri_good_marks_measurable D hg s hs N δ
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hu.1, hu.2⟩
  have hbound := cut_tri_mixed_predicted_bound D n N s i j k u μ μroot ν hνb hN hr
    hC₂ hm hA (by norm_num : (0 : ℝ) ≤ 6) hV (hvel i j hij u hu') (hsym (s+u))
    ((ae_restrict_iff' hG).2 (ae_of_all _ fun Z hZ =>
      (hsupp s hs u hu u hu i j k Z hij hk hZ.1 V hV
        (cut_tri_good_mark_bounds D s N δ Z hZ).2).2.2))
    ((hchart s hs n hn i j hij u hu' k hk).1)
  have hscalar := cut_tri_mixed_scalar D.hrow hN μroot ν hνb
    (A := A) (by norm_num : (0 : ℝ) ≤ 6) hV
  have hb := hbound.trans (mul_le_mul' le_rfl hscalar)
  simpa [cut_tri_integrand, hroot, mul_one, mul_assoc, A, V, p, m, b, ν, κ,
    F, B, Q, E, U, K₂, K₄] using hb

end RieszChaos.ProofsB
