module

public import RieszChaos.ProofsB.Cut.PairUniform

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

/-- For both weights the same tree and signed bounds suffice. -/
theorem cut_pair_assembly (H : cut_signed_rows) (H1 : cut_E1) (Ht : cut_pair_tree) :
    cut_E6a := by
  intro D
  unfold cut_uniform
  filter_upwards [cut_pair_uniform H H1 Ht D] with n h
  intro η hη
  obtain ⟨C,hC,hN⟩ := h η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hN,eventually_ge_atTop (1:ℕ)] with N hN hn
  intro s hs
  let h := signH D.row N
  let w := (Ioc 0 h).indicator (fun t => 1 - t/h)
  let L := cut_raw D n N
  have hh : 0 < h := lengthScale_pos _ hn
  have hw : Measurable w := Measurable.indicator (by fun_prop) measurableSet_Ioc
  have hw' (t : ℝ) : |w t| ≤ 1 := by
    by_cases ht : t ∈ Ioc 0 h
    · unfold w
      rw [indicator_of_mem ht]
      have ha := (div_le_one hh).mpr ht.2
      have hb := div_nonneg ht.1.le hh.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp [w,ht]
  constructor
  · have hp : cutP D.row L s = fun Z => (N:ℝ)⁻¹ * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), cut_pair_term D n N s w i j Z := by
      funext Z
      unfold cutP
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_of_le hh.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [w,indicator_of_mem (show t ∈ Ioc 0 h from ht),L]
        rfl
    rw [hp]
    exact hN s hs w hw hw'
  · have ha : (fun Z => signH D.row N * cutA D.row L s Z) = fun Z => (N:ℝ)⁻¹ *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          cut_pair_term D n N s (fun _ => 1) i j Z := by
      funext Z
      have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
      have hH : 0 < signH D.row N := hh
      simp only [cutA,cut_pair_term,one_mul,intervalIntegral.integral_of_le hH.le,L]
      field_simp
    rw [ha]
    exact hN s hs (fun _ => 1) measurable_const (by simp)

end RieszChaos.ProofsB
