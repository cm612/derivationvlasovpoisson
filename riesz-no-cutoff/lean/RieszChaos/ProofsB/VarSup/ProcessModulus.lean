module

public import RieszChaos.ProofsB.VarSup.ProcessMesh
public import RieszChaos.Setting.Measures
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

/-- A uniform quadratic increment bound controls the probability of a large
oscillation over sufficiently short time windows. -/
theorem varSup_process_modulus {T : ℝ} (hT : 0 < T)
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → Config n → Set.Icc (0 : ℝ) T → ℝ)
    (hc : ∀ n z, Continuous (X n z)) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ (n : ℕ) (s t : Set.Icc (0 : ℝ) T),
      Integrable (fun z : Config n => (X n z t - X n z s)^2) (μ n) ∧
        (∫ z : Config n, (X n z t - X n z s)^2 ∂μ n) ≤ L * dist s t ^ 2)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n, μ n
      {z | ∃ s t, s ≤ t ∧ dist s t < r ∧ ε < |X n z t - X n z s|} ≤ δ := by
  by_cases hδ : δ = ⊤
  · exact ⟨T, hT, fun n => hδ.symm ▸ le_top⟩
  have hδ₀ : 0 < δ.toReal := ENNReal.toReal_pos hd.ne' hδ
  let c := L * T ^ 2 / δ.toReal + 1
  have hcpos : 0 < c := by unfold c; positivity
  let r := ε ^ 2 / c
  have hr : 0 < r := div_pos (sq_pos_of_pos he) hcpos
  have hthreshold : ε ^ 2 / r = c := by
    dsimp [r]
    field_simp
  refine ⟨r * T, mul_pos hr hT, fun n => ?_⟩
  let E (m : ℕ) (z : Config n) := varSupMeshEnergy hT m (X n z)
  have hE₀ (m : ℕ) (z : Config n) : 0 ≤ E m z := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hEi (m : ℕ) : Integrable (E m) (μ n) :=
    (integrable_finsetSum (Finset.range m) fun i _ =>
      (hb n (varSupProcessTimeMesh hT m i) (varSupProcessTimeMesh hT m (i+1))).1).const_mul (m : ℝ)
  have hEb (m : ℕ) : (∫ z, E m z ∂μ n) ≤ L * T ^ 2 := by
    by_cases hm : 0 < m
    · unfold E varSupMeshEnergy
      rw [integral_const_mul, integral_finsetSum _
        (fun i _ => (hb n (varSupProcessTimeMesh hT m i) (varSupProcessTimeMesh hT m (i+1))).1)]
      calc
        _ ≤ (m : ℝ) * ∑ _i ∈ Finset.range m, L * (T / (m : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
          rw [← varSup_mesh_step hT m i hm (Finset.mem_range.mp hi), dist_comm]
          exact (hb n (varSupProcessTimeMesh hT m i) (varSupProcessTimeMesh hT m (i+1))).2
        _ = L * T ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
    · rw [Nat.eq_zero_of_not_pos hm]
      simp only [E, varSupMeshEnergy, Nat.cast_zero, zero_mul, integral_zero]
      positivity
  let A (m : ℕ) : Set (Config n) := {z | c ≤ E m z}
  have hA (m : ℕ) : μ n (A m) ≤ δ := by
    have hmark : c * (μ n).real (A m) ≤ L * T ^ 2 :=
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hE₀ m)) (hEi m) c).trans (hEb m)
    have hsmall : (μ n).real (A m) ≤ δ.toReal := by
      apply le_of_mul_le_mul_left (a := c) _ hcpos
      have hcalc : L * T ^ 2 ≤ c * δ.toReal := by
        dsimp [c]
        rw [add_mul, div_mul_cancel₀ _ hδ₀.ne', one_mul]
        exact le_add_of_nonneg_right hδ₀.le
      exact hmark.trans hcalc
    have hreal := ENNReal.ofReal_le_ofReal hsmall
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal hδ] using hreal
  let B (m : ℕ) : Set (Config n) := ⋂ k ≥ m, A k
  have hB : Monotone B := fun _ _ hmn _ hz =>
    mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hz k (hmn.trans hk)
  have hsub : {z | ∃ s t, s ≤ t ∧ dist s t < r * T ∧ ε < |X n z t - X n z s|} ⊆ ⋃ m, B m := by
    rintro z ⟨s, t, hst, hdist, hinc⟩
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      (varSup_mesh_energy hT (hc n z) hst he hr hdist hinc)
    refine mem_iUnion.mpr ⟨m, mem_iInter₂.mpr fun k hk => ?_⟩
    change c ≤ E k z
    rw [← hthreshold]
    exact hm k hk
  refine (measure_mono hsub).trans ?_
  rw [hB.measure_iUnion]
  exact iSup_le fun m => (measure_mono (fun _ hz => mem_iInter₂.mp hz m le_rfl)).trans (hA m)

end RieszChaos.ProofsB
