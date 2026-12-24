module
public import RepulsiveChaos.Stress.Pressure.CubeMeasure

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Packing by bounded multiplicity rather than choosing component
representatives. Balls around two labels from different components are
disjoint; overlap within a component costs at most its label count. -/
theorem ball_packing_multiplicity {ι : Type*} (S : Finset ι) (x : ι → Pos)
    (z : Pos) (R η C : ℝ) (hR : 0 ≤ R) (hη : 0 < η) (hC : 0 ≤ C)
    (hS : ∀ i ∈ S, ‖x i-z‖ ≤ R)
    (hcluster : ∀ i ∈ S, ((S.filter (fun j => ‖x j-x i‖ < 2*η)).card:ℝ) ≤ C) :
    (S.card:ℝ) ≤ C*((R+η)/η)^3 := by
  let B (i : ι) := Metric.ball (x i) η
  let A := Metric.ball z (R+η)
  let f (i : ι) := (B i).indicator (fun _ : Pos => (1:ℝ))
  have hBi (i : ι) : Integrable (f i) volume :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hAi : Integrable (A.indicator (fun _ : Pos => C)) volume :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hbound (y : Pos) : (∑ i ∈ S,f i y) ≤ A.indicator (fun _ : Pos => C) y := by
    let U := S.filter (fun i => y ∈ B i)
    have hcount : (∑ i ∈ S,f i y)=(U.card:ℝ) := by
      calc
        _ = ∑ i ∈ U,(1:ℝ) := by
          unfold f U
          rw [Finset.sum_filter]
          simp only [Set.indicator_apply]
        _ = _ := by simp
    rw [hcount]
    by_cases hU : U.Nonempty
    · obtain ⟨i,hi⟩ := hU
      have hiS := (Finset.mem_filter.mp hi).1
      have hiB := (Finset.mem_filter.mp hi).2
      have hyi : ‖y-x i‖ < η := by simpa [B,Metric.mem_ball,dist_eq_norm] using hiB
      have hyA : y ∈ A := by
        change dist y z < R+η
        rw [dist_eq_norm]
        have hh := norm_add_le (y-x i) (x i-z)
        rw [sub_add_sub_cancel] at hh
        linarith [hS i hiS]
      rw [Set.indicator_of_mem hyA]
      have hsub : U ⊆ S.filter (fun j => ‖x j-x i‖ < 2*η) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,?_⟩
        have hyj : ‖y-x j‖ < η := by simpa [B,Metric.mem_ball,dist_eq_norm] using (Finset.mem_filter.mp hj).2
        have hh := norm_add_le (x j-y) (y-x i)
        rw [sub_add_sub_cancel,norm_sub_rev (x j) y] at hh
        linarith
      have hh : (U.card:ℝ) ≤ ((S.filter (fun j => ‖x j-x i‖ < 2*η)).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      exact hh.trans (hcluster i hiS)
    · have hEmpty : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      rw [hEmpty,Finset.card_empty,Nat.cast_zero]
      exact Set.indicator_nonneg (fun _ _ => hC) y
  have hi := integral_mono (integrable_finsetSum _ fun i _ => hBi i) hAi hbound
  rw [integral_finsetSum _ (fun i _ => hBi i)] at hi
  have hmass := pressureBallMass_pos 3
  have hvol (i : ι) : ∫ y : Pos,f i y = η^3*pressureBallMass 3 := by
    unfold f
    rw [integral_indicator measurableSet_ball, setIntegral_const,Measure.real_def,
      pressure_volume_ball (by decide) _ hη.le,ENNReal.toReal_ofReal (mul_nonneg (by positivity) hmass.le),smul_eq_mul,mul_one]
  simp_rw [hvol] at hi
  rw [Finset.sum_const,nsmul_eq_mul,integral_indicator measurableSet_ball,setIntegral_const,
    Measure.real_def,pressure_volume_ball (by decide) _ (by positivity : 0 ≤ R+η),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) hmass.le),smul_eq_mul] at hi
  have hh : (S.card:ℝ)*η^3 ≤ C*(R+η)^3 := by
    apply le_of_mul_le_mul_right _ hmass
    convert hi using 1 <;> ring
  rw [div_pow,← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr hh

end RepulsiveChaos.StepRest
