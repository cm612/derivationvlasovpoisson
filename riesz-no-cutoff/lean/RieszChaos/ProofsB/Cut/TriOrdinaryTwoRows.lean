module

public import RieszChaos.ProofsB.Cut.TriOrdinaryGeometry
public import RieszChaos.ProofsB.Cut.TriMarkedChart
public import RieszChaos.ProofsB.Cut.TriOrder
public import RieszChaos.ProofsB.Cut.TriPredictedBound
public import RieszChaos.ProofsB.Cut.TriRepeatedBound

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Actual restricted estimates for the two ordinary-score rows that
retain two predictions. The velocity truncation and shell count remain
explicit. -/
theorem cut_tri_ordinary_two_rows (D : CutTrial) (hD : cut_is_score D)
    {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    ∃ C₀ ≥ 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ C₃ ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      let ν := (volume : Measure Pos).withDensity (cut_chart_weight C₀)
      let μ := (productLaw (D.F N) s N).restrict (cut_tri_good_marks D s N δ)
      let V := 2 * (N : ℝ)^δ
      let M := 1 + C₁ * (1 + (N : ℝ)^δ)
      let p := predictionP D.row
      let d : ℝ := D.row.d
      let F := ENNReal.ofReal (2 * C₂ * M * (4 * Real.pi * (2 : ℝ)^(1+d) / (1+d)) *
        signRstar D.row N ^ (1+d))
      let A := C₃ * (1 + V)
      let G₀ := ENNReal.ofReal (1600 * ((Nat.log 2 N + 3 : ℕ) + V) *
        (2 * (4*A+1)^2 + (6 * (4 : ℝ)^p)^2) * cut_tri_scale D.row N)
      let G₁ := ENNReal.ofReal (270 * ((4*A)^3 + (12 * (Real.sqrt (1 + V^2))^p) ^ (3 / (1+p))) *
        cut_tri_scale D.row N)
      ∀ i j k : Fin N, i ≠ j → k ∈ predictionIndexSet i j →
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N),
      (∫⁻ Z, ENNReal.ofReal (cut_tri_integrand D n N s i j k u v 0 Z) ∂μ) ≤
        4096 * (ENNReal.ofReal C₀ * G₀ * ν univ) * F^2 ∧
      (∫⁻ Z, ENNReal.ofReal (cut_tri_integrand D n N s i j k u v 1 Z) ∂μ) ≤
        4096 * (ENNReal.ofReal C₀ * G₁ * ν univ) * F^2 := by
  have hg := hD.1.toBaseProfile
  obtain ⟨C₀,hC₀,hν,hνb,hchart⟩ := cut_tri_marked_chart D hg hD.2.1 δ
  obtain ⟨C₂,hC₂,C₁,hC₁,hamp⟩ := cut_tri_ordinary_amplitude D hD δ
  obtain ⟨C₃,hC₃,hsupp⟩ := cut_tri_actual_support D hg hn
  refine ⟨C₀,hC₀,C₁,hC₁,C₂,hC₂,C₃,hC₃,?_⟩
  filter_upwards [hchart, hamp, hsupp, eventually_ge_atTop (1 : ℕ)] with N hchart hamp hsupp hN
  intro s hs ν μ V M p d F A G₀ G₁
  letI : IsFiniteMeasure ν := hν
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  let μroot := vlasovMeasure (D.F N) s
  letI : IsProbabilityMeasure μroot := D.prob N hN s hs'
  have hroot : μroot univ = 1 := measure_univ
  obtain ⟨hr,hm,hsym,hvel⟩ := hamp s hs n hn
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG : MeasurableSet (cut_tri_good_marks D s N δ) := cut_tri_good_marks_measurable D hg s hs N δ
  have htime {t : ℝ} (ht : t ∈ Icc (20 * signm D.row N) (signH D.row N)) :
      t ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans ht.1, ht.2⟩
  have hcharts := hchart s hs n hn
  have hsupport := hsupp s hs
  have h₀ (i j k : Fin N) (hij : i ≠ j) (hk : k ∈ predictionIndexSet i j)
      (u : ℝ) (hu : u ∈ Icc (20 * signm D.row N) (signH D.row N))
      (v : ℝ) (hv : v ∈ Icc (20 * signm D.row N) (signH D.row N)) (huv : v ≤ u) :
      (∫⁻ Z, ENNReal.ofReal (cut_tri_integrand D n N s i j k u v 0 Z) ∂μ) ≤
        4096 * (ENNReal.ofReal C₀ * G₀ * ν univ) * F^2 := by
    have hk' := (mem_predictionIndexSet.mp hk).1.symm
    have hbound := cut_tri_distinct_predicted_bound D n N s i j k u v μ μroot ν (q := 4096) hνb hN hr hC₂ hm
      (A := 4*A+1) (L := 6) (V := V) (by positivity) (by norm_num) hV
      (hvel i j hij u (htime hu)) (hvel i k hk' v (htime hv)) (fun t _ => hsym (s+t))
    have hb := hbound ((ae_restrict_iff' hG).2 (ae_of_all _ fun Z hZ =>
      (hsupport u hu v hv i j k Z hij hk hZ.1 V hV (cut_tri_good_mark_bounds D s N δ Z hZ).2).1 huv))
      ((hcharts i j hij u (htime hu) k hk).2 v (htime hv))
    simpa [cut_tri_integrand, hroot, mul_assoc, A, G₀, F, p, d, V, M, ν, μ] using hb
  intro i j k hij hk u hu v hv
  refine ⟨?_,?_⟩
  · rcases le_total v u with h | h
    · exact h₀ i j k hij hk u hu v hv h
    · have hk' := (mem_predictionIndexSet.mp hk).1.symm
      have hj' := mem_predictionIndexSet.mpr ⟨hij.symm, (mem_predictionIndexSet.mp hk).2.symm⟩
      simp_rw [cut_tri_distinct_swap D n N s i j k u v]
      exact h₀ i k j hk' hj' v hv u hu h
  · have hk' := (mem_predictionIndexSet.mp hk).1.symm
    have hb := cut_tri_repeated_predicted_bound D n N s i j k u v μ μroot ν (q := 4096) hνb hN hr hC₂ hm
      (A := A) (L := 12 * (Real.sqrt (1 + V^2))^p) hA (by positivity)
      (hvel i j hij u (htime hu)) (hvel i k hk' v (htime hv)) (fun t _ => hsym (s+t))
      ((ae_restrict_iff' hG).2 (ae_of_all _ fun Z hZ =>
        (hsupport u hu v hv i j k Z hij hk hZ.1 V hV
          (cut_tri_good_mark_bounds D s N δ Z hZ).2).2.1))
      ((hcharts i j hij u (htime hu) k hk).2 v (htime hv))
    simpa [cut_tri_integrand, hroot, mul_assoc, G₁, F, A, p, d, V, M, ν, μ] using hb

end RieszChaos.ProofsB
