module
public import RepulsiveChaos.Stress.Pressure.BudgetRows
public import RepulsiveChaos.Stress.Pressure.BudgetBScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureShellRow {n : ℕ} (a : StressPaths n) (u t : ℝ) (i : Fin n) : ℝ :=
  slowShellCount a t u i

noncomputable def pressureCountRow {n : ℕ} (a : StressPaths n) (u t : ℝ) (i : Fin n) : ℝ :=
  slowCount a t u i

noncomputable def pressureShellKernel (u r v : ℝ) : ℝ :=
  if u/2 < r ∧ r ≤ u ∧ v ≤ 1 then 1 else 0

noncomputable def pressureCountKernel (u r v : ℝ) : ℝ :=
  if r ≤ u ∧ v ≤ 1 then 1 else 0

theorem pressure_shellRow_eq {n : ℕ} (a : StressPaths n) (u : ℝ) :
    pressureShellRow a u = pressureRow a (pressureShellKernel u) := by
  funext t i
  unfold pressureShellRow slowShellCount pressureRow pressureShellKernel
  rw [← Finset.sum_filter]
  simp only [Finset.filter_filter,Finset.sum_const, nsmul_eq_mul, mul_one]

theorem pressure_countRow_eq {n : ℕ} (a : StressPaths n) (u : ℝ) :
    pressureCountRow a u = pressureRow a (pressureCountKernel u) := by
  funext t i
  unfold pressureCountRow slowCount pressureRow pressureCountKernel
  rw [← Finset.sum_filter]
  simp only [Finset.filter_filter,Finset.sum_const, nsmul_eq_mul, mul_one]

theorem pressure_shellRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) :
    PressureRowAdmissible s (pressureShellRow a u) := by
  rw [pressure_shellRow_eq]
  refine pressure_row_admissible p a ha s hs _ ?_ 1 (by norm_num) ?_
  · have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact measurable_const.ite ((measurableSet_lt measurable_const hf).inter
      ((measurableSet_le hf measurable_const).inter (measurableSet_le hv measurable_const))) measurable_const
  · intro r v
    unfold pressureShellKernel
    split <;> norm_num

theorem pressure_countRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) :
    PressureRowAdmissible s (pressureCountRow a u) := by
  rw [pressure_countRow_eq]
  refine pressure_row_admissible p a ha s hs _ ?_ 1 (by norm_num) ?_
  · have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact measurable_const.ite ((measurableSet_le hf measurable_const).inter
      (measurableSet_le hv measurable_const)) measurable_const
  · intro r v
    unfold pressureCountKernel
    split <;> norm_num

theorem pressure_shellRow_le_countRow {n : ℕ} (a : StressPaths n) (u t : ℝ) (i : Fin n) :
    pressureShellRow a u t i ≤ pressureCountRow a u t i := by
  rw [pressure_shellRow_eq,pressure_countRow_eq]
  unfold pressureRow pressureShellKernel pressureCountKernel
  apply Finset.sum_le_sum
  intro j _
  split
  · rename_i h
    rw [if_pos ⟨h.2.1,h.2.2⟩]
  · split <;> norm_num

theorem pressure_shellRow_energy {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (K : ℝ)
    (hMix : ∀ u > 0, dimForce p u*pressureRowCross s (pressureShellRow a u) (pressureCountRow a u) ≤ K)
    (u : ℝ) (hu : 0 < u) :
    pressureRowEnergy s (pressureShellRow a u) ≤ K/dimForce p u := by
  have h₁ := pressure_shellRow_admissible p a ha s hs u
  have h₂ := pressure_countRow_admissible p a ha s hs u
  have h := pressure_row_cross_mono h₁ h₁ h₁ h₂ (fun _ _ _ => le_rfl)
    (fun t _ i => pressure_shellRow_le_countRow a u t i)
  have hF := pressure_dimForce_pos p ha.valid u hu
  exact (le_div_iff₀ hF).2 (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h hF.le).trans (hMix u hu))

noncomputable def pressureFastMuKernel (r v : ℝ) : ℝ := if 1 < v then stressMu r else 0

noncomputable def pressureFastMuRow {n : ℕ} (a : StressPaths n) : ℝ → Fin n → ℝ :=
  pressureRow a pressureFastMuKernel

theorem pressure_fastMuRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) :
    PressureRowAdmissible s (pressureFastMuRow a) := by
  refine pressure_row_admissible p a ha s hs _ ?_ 1 (by norm_num) ?_
  · have hf : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
    have hv : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
    exact (stressMu_continuous.measurable.comp hf).ite (measurableSet_lt measurable_const hv) measurable_const
  · intro r v
    unfold pressureFastMuKernel
    split
    · exact ⟨(stressMu_pos_le_one r).1.le,(stressMu_pos_le_one r).2⟩
    · norm_num

theorem pressure_relV_norm_symm {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    ‖relV a t i j‖ = ‖relV a t j i‖ := by
  unfold relV
  exact norm_sub_rev _ _

theorem pressure_row_sum_eq_pairSum {n : ℕ} (a : StressPaths n) (t : ℝ)
    (g : ℝ → ℝ → ℝ) :
    (∑ i, pressureRow a g t i) = 2*pressurePairSum a g t := by
  unfold pressureRow pressurePairSum
  simp_rw [Finset.sum_filter]
  have h := pressure_ordered_pair_sum (Finset.univ : Finset (Fin n))
    (fun i j => g (relR a t i j) ‖relV a t i j‖)
    (fun i j => by rw [pressure_relR_symm a t i j,pressure_relV_norm_symm a t i j])
  simp_rw [show ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (fun j => i < j) from fun i => by ext j; simp]
  simpa only [Finset.sum_filter] using h

theorem pressure_fastMuRow_energy {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (K : ℝ) (hK : 0 ≤ K)
    (hFast : (∫ t in Icc 0 s, pressurePairSum a pressureFastMu t) ≤ K) :
    pressureRowEnergy s (pressureFastMuRow a) ≤ 2*(p.k:ℝ)*K := by
  have hA := pressure_fastMuRow_admissible p a ha s hs
  have hi := (pressure_fastMu_integrable p a ha s hs).const_mul (2*(p.k:ℝ))
  have hpoint (t : ℝ) :
      (∑ i, pressureFastMuRow a t i*pressureFastMuRow a t i) ≤
        (2*(p.k:ℝ))*pressurePairSum a pressureFastMu t := by
    rw [show 2*(p.k:ℝ)*pressurePairSum a pressureFastMu t =
      (p.k:ℝ)*(∑ i, pressureRow a pressureFastMu t i) by rw [pressure_row_sum_eq_pairSum]; ring,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold pressureFastMuRow pressureRow
    let L := Finset.univ.filter (fun j : Fin n => i ≠ j)
    have hcard : (L.card:ℝ) ≤ p.k := by
      exact_mod_cast (Finset.card_le_univ L |>.trans (by simpa using ha.count))
    have he (j : Fin n) : (pressureFastMuKernel (relR a t i j) ‖relV a t i j‖)^2 =
        pressureFastMu (relR a t i j) ‖relV a t i j‖ := by
      simp [pressureFastMuKernel,pressureFastMu,apply_ite (fun x : ℝ => x^2)]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ : Fin n => (1:ℝ))
      (fun j => pressureFastMuKernel (relR a t i j) ‖relV a t i j‖)
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,he] at hh
    change (∑ j ∈ L, pressureFastMuKernel (relR a t i j) ‖relV a t i j‖) *
        (∑ j ∈ L, pressureFastMuKernel (relR a t i j) ‖relV a t i j‖) ≤
      (p.k:ℝ)*(∑ j ∈ L, pressureFastMu (relR a t i j) ‖relV a t i j‖)
    rw [← pow_two]
    exact hh.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun j _ => by
      unfold pressureFastMu; split <;> positivity))
  have h := integral_mono (pressure_row_cross_integrable hA hA) hi hpoint
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hFast (by positivity))

end RepulsiveChaos
