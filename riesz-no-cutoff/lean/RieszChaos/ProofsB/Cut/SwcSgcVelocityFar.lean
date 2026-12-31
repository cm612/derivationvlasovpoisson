module

public import RieszChaos.ProofsB.Cut.SwcVelocityIntegral
public import RieszChaos.ProofsB.Cut.SwcSgcVelocityBase
public import RieszChaos.ProofsB.Cut.SwcSgcCloseness

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 500000 in
/-- On the one-row good event, the discrepancy in the predicted position
has the offset factor obtained by integrating the velocity discrepancy. -/
theorem cut_swc_sgc_velocity_good_displacement {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ Z : Config N,
      PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ u ∈ Icc 0 (signH row N),
      let P := fun t => testedPath α χ row flow.Φ n s N i j j n t Z
      let I := fun t => independentPath flow.Φ s t (Z j)
      let b := signBPrime row N
      let h := signH row N
      let ε := 2 * (signB row N / b) * predictionTarget row N 0
      ‖position (P u) - position (I u)‖ ≤ u * ((b/h) * ε) := by
  filter_upwards [cut_swc_sgc_all_closeness_row flow hα hf hχ hrow hd,
    eventually_ge_atTop (1 : ℕ)] with N H hN
  intro s hs n hn i j hij Z hZ u hu P I b h ε
  have hb : 0 < b := lengthScale_pos _ hN
  have hh : 0 < h := signH_pos row hN
  have hu1 : u ≤ 1 := hu.2.trans (signH_le_one hrow hN)
  have hclose := (H s hs n hn i j Z hij hZ).1 j (Or.inr rfl) n le_rfl
  have hP : ContinuousOn P (Icc 0 u) := hclose.2.mono (Icc_subset_Icc_right hu.2)
  have hI : ContinuousOn I (Icc 0 u) :=
    continuousOn_independentPath flow.characteristic hs hf.hT.le hu1 _
  have hp : position (P u) = position (Z j) + ∫ r in (0 : ℝ)..u, velocity (P r) := by
    simpa only [P, Nat.sub_add_cancel hn] using
      cut_swc_tested_position_eq (α := α) (χ := χ) (row := row) (n := n) flow.Φ s i j Z (n-1) u
  have hi : position (I u) = position (Z j) + ∫ r in (0 : ℝ)..u, velocity (I r) :=
    independentPath_position_eq_integral flow.characteristic hs hf.hT.le hu.1 hu1 _
  have hvelocity (t : ℝ) (ht : t ∈ Icc 0 u) :
      ‖velocity (P t - I t)‖ ≤ (b/h) * ε := by
    have hv := (velocity_norm_mul_le_norm_scalePhase hb hh _).trans
      (hclose.1 t ⟨ht.1, ht.2.trans hu.2⟩)
    calc
      _ = (b/h) * ((h/b) * ‖velocity (P t - I t)‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  have he : 0 ≤ ε := by
    have he' := hclose.1 0 ⟨le_rfl,hh.le⟩
    exact (norm_nonneg _).trans he'
  have H₀ := cut_swc_position_integral_error (v := (0 : Pos)) hu.1
    (show 0 ≤ (b/h)*ε from by positivity) hP hI
    (cut_swc_position_integral_sub hu.1 hP hI hp hi)
    (fun t ht => by rw [sub_zero]; exact hvelocity t ht)
  rw [smul_zero, sub_zero] at H₀
  exact H₀

end RieszChaos.ProofsB
