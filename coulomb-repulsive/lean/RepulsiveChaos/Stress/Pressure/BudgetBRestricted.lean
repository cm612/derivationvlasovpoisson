module
public import RepulsiveChaos.Stress.Pressure.BudgetBMajorants

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureRestrictedRow {n : ℕ} (a : StressPaths n) (w : ℝ → ℝ)
    (gate : ℝ → ℝ → Prop) (t : ℝ) (i : Fin n) : ℝ :=
  pressureRow a (fun r v => if gate r v then w r else 0) t i

theorem pressure_restrictedRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (w : ℝ → ℝ) (gate : ℝ → ℝ → Prop)
    (hw : Measurable w) (hg : MeasurableSet {z : ℝ × ℝ | gate z.1 z.2})
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ r, 0 ≤ w r ∧ w r ≤ A) :
    PressureRowAdmissible s (pressureRestrictedRow a w gate) := by
  refine pressure_row_admissible p a ha s hs _ ?_ A hA ?_
  · exact (hw.comp measurable_fst).ite hg measurable_const
  · intro r v
    split
    · exact hb r
    · exact ⟨le_rfl,hA⟩

noncomputable def pressureClampedForce (p : StressParams) (r : ℝ) : ℝ :=
  dimForce p (max 0 r)

theorem pressure_clampedForce_meas (p : StressParams) : Measurable (pressureClampedForce p) := by
  unfold pressureClampedForce
  exact dimForce_clamp_measurable p

theorem pressure_clampedForce_bound (p : StressParams) (hp : p.Valid) (r : ℝ) :
    0 ≤ pressureClampedForce p r ∧ pressureClampedForce p r ≤ ProfileFamily.Cg * p.lam :=
  ⟨pressure_dimForce_nonneg p hp _ (le_max_left _ _),pressure_dimForce_le_lam p hp _ (le_max_left _ _)⟩

noncomputable def pressureCoveredForceRow {n : ℕ} (p : StressParams) (a : StressPaths n)
    (e : ℝ) : ℝ → Fin n → ℝ :=
  pressureRestrictedRow a (pressureClampedForce p) (fun r v => e < r ∧ v ≤ 1)

noncomputable def pressureFarMuRow {n : ℕ} (a : StressPaths n) : ℝ → Fin n → ℝ :=
  pressureRestrictedRow a stressMu (fun r v => 1 < r ∧ v ≤ 1)

noncomputable def pressureNearMuRow {n : ℕ} (a : StressPaths n) : ℝ → Fin n → ℝ :=
  pressureRestrictedRow a stressMu (fun r v => r ≤ 1 ∧ v ≤ 1)

theorem pressure_coveredForceRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (e : ℝ) :
    PressureRowAdmissible s (pressureCoveredForceRow p a e) := by
  exact pressure_restrictedRow_admissible p a ha s hs _ _ (pressure_clampedForce_meas p)
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_snd measurable_const))
    _ (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) ha.valid.2.2.2.2.2.2.2.1.le) (pressure_clampedForce_bound p ha.valid)

theorem pressure_farMuRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) :
    PressureRowAdmissible s (pressureFarMuRow a) := by
  exact pressure_restrictedRow_admissible p a ha s hs _ _ stressMu_continuous.measurable
    ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_snd measurable_const))
    1 (by norm_num) (fun r => ⟨(stressMu_pos_le_one r).1.le,(stressMu_pos_le_one r).2⟩)

theorem pressure_nearMuRow_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) :
    PressureRowAdmissible s (pressureNearMuRow a) := by
  exact pressure_restrictedRow_admissible p a ha s hs _ _ stressMu_continuous.measurable
    ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_const))
    1 (by norm_num) (fun r => ⟨(stressMu_pos_le_one r).1.le,(stressMu_pos_le_one r).2⟩)

theorem pressure_radius_polyCap {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (t : ℝ) (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    relR a t i j ≤ (p.N:ℝ)^p.D := by
  have h := ha.polyBound t ht i j
  have hT := ha.valid.2.2.1
  have hk : 0 ≤ (p.k:ℝ) := by positivity
  have hv := norm_nonneg (a.v t i)
  linarith

theorem pressure_coveredForceRow_le_majorant {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (m : ℕ) (hm : (p.N:ℝ)^p.D ≤ (2:ℝ)^m)
    (t : ℝ) (ht : t ∈ Icc 0 p.T) (i : Fin n) :
    pressureCoveredForceRow p a (((2:ℝ)^m)⁻¹) t i ≤ pressureForceMajorant p a m t i := by
  unfold pressureCoveredForceRow pressureRestrictedRow pressureForceMajorant pressureRow
  simp_rw [pressure_shellRow_eq,pressureRow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  have hg (q : Bool × ℕ) : 0 ≤ 4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*
      pressureShellKernel (pressureTransverseRadius q) (relR a t i j) ‖relV a t i j‖ := by
    have h := pressure_dimForce_nonneg p ha.valid _ (pressure_transverseRadius_pos q).le
    unfold pressureShellKernel
    split <;> positivity
  split
  · rename_i h
    obtain ⟨q,hq,hq₁,hq₂⟩ := pressure_radius_covered m _ h.1 ((pressure_radius_polyCap p a ha t ht i j).trans hm)
    refine le_trans ?_ (Finset.single_le_sum (fun q _ => hg q) hq)
    unfold pressureShellKernel pressureClampedForce
    rw [if_pos ⟨hq₁,hq₂,h.2⟩,mul_one,max_eq_right (show 0 ≤ relR a t i j from norm_nonneg _)]
    exact pressure_force_shell_upper p ha.valid _ _ (pressure_transverseRadius_pos q) hq₁ hq₂
  · exact Finset.sum_nonneg fun q _ => hg q

theorem pressure_farMuRow_le_majorant {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (m : ℕ) (hm : (p.N:ℝ)^p.D ≤ (2:ℝ)^m)
    (t : ℝ) (ht : t ∈ Icc 0 p.T) (i : Fin n) :
    pressureFarMuRow a t i ≤ pressureFarMuMajorant a m t i := by
  unfold pressureFarMuRow pressureRestrictedRow pressureFarMuMajorant pressureRow
  simp_rw [pressure_shellRow_eq,pressureRow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  have hg (l : ℕ) : 0 ≤ ((2:ℝ)^l)⁻¹*
      pressureShellKernel ((2:ℝ)^(l+1)) (relR a t i j) ‖relV a t i j‖ := by
    unfold pressureShellKernel
    split <;> positivity
  split
  · rename_i h
    obtain ⟨l,hl,h₁,h₂⟩ := pressure_dyadic_select m _ h.1 ((pressure_radius_polyCap p a ha t ht i j).trans hm)
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => hg l) (Finset.mem_range.mpr hl))
    unfold pressureShellKernel
    have hh : (2:ℝ)^(l+1)/2 = 2^l := by rw [pow_succ]; ring
    rw [if_pos ⟨by rwa [hh],h₂,h.2⟩,mul_one]
    exact pressure_mu_dyadic _ l h₁
  · exact Finset.sum_nonneg fun l _ => hg l

end RepulsiveChaos
