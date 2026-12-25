module
public import RepulsiveChaos.Stress.Pressure.BudgetBRows

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureForceMajorant {n : ℕ} (p : StressParams) (a : StressPaths n)
    (m : ℕ) (t : ℝ) (i : Fin n) : ℝ :=
  ∑ q ∈ (Finset.univ : Finset Bool).product (Finset.range m),
    4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*pressureShellRow a (pressureTransverseRadius q) t i

noncomputable def pressureFarMuMajorant {n : ℕ} (a : StressPaths n) (m : ℕ)
    (t : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.range m, ((2:ℝ)^j)⁻¹*pressureShellRow a ((2:ℝ)^(j+1)) t i

noncomputable def pressureForceGeomConstant (sigma : ℝ) : ℝ :=
  (1-pressureForceRatio sigma)⁻¹+2

theorem pressure_forceGeomConstant_pos (sigma : ℝ) (hσ : sigma < 1) :
    0 < pressureForceGeomConstant sigma := by
  have h := (pressure_forceRatio_mem sigma hσ).2
  unfold pressureForceGeomConstant
  have hh : 0 < 1-pressureForceRatio sigma := by linarith
  positivity

theorem pressure_forceMajorant_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (m : ℕ) :
    PressureRowAdmissible s (pressureForceMajorant p a m) := by
  apply pressure_row_admissible_sum
  intro q _
  exact pressure_row_admissible_mul_const
    (pressure_shellRow_admissible p a ha s hs (pressureTransverseRadius q)) _
    (mul_nonneg (by positivity) (pressure_dimForce_nonneg p ha.valid _ (pressure_transverseRadius_pos q).le))

theorem pressure_farMuMajorant_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (m : ℕ) :
    PressureRowAdmissible s (pressureFarMuMajorant a m) := by
  apply pressure_row_admissible_sum
  intro j _
  exact pressure_row_admissible_mul_const (pressure_shellRow_admissible p a ha s hs _) _ (by positivity)

theorem pressure_forceMajorant_energy {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (m : ℕ) (K : ℝ) (hK : 0 < K)
    (hMix : ∀ u > 0, dimForce p u*pressureRowCross s (pressureShellRow a u) (pressureCountRow a u) ≤ K) :
    pressureRowEnergy s (pressureForceMajorant p a m) ≤
      (4*ProfileFamily.Cg^2*Real.sqrt K*Real.sqrt p.lam*pressureForceGeomConstant p.sigma)^2 := by
  let L := (Finset.univ : Finset Bool).product (Finset.range m)
  let f (q : Bool × ℕ) (t : ℝ) (i : Fin n) :=
    4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*pressureShellRow a (pressureTransverseRadius q) t i
  let A (q : Bool × ℕ) := 4*ProfileFamily.Cg^2*Real.sqrt K*Real.sqrt (dimForce p (pressureTransverseRadius q))
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hF (q : Bool × ℕ) := pressure_dimForce_pos p ha.valid _ (pressure_transverseRadius_pos q)
  have hA (q : Bool × ℕ) : 0 < A q := by
    have h := hF q
    unfold A
    positivity
  have hf (q : Bool × ℕ) : PressureRowAdmissible s (f q) :=
    pressure_row_admissible_mul_const (pressure_shellRow_admissible p a ha s hs _) _ (mul_nonneg (by positivity) (hF q).le)
  have he (q : Bool × ℕ) : pressureRowEnergy s (f q) ≤ (A q)^2 := by
    unfold f A
    rw [pressure_row_energy_scale]
    simp only [mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt (hF q).le]
    refine (mul_le_mul_of_nonneg_left (pressure_shellRow_energy p a ha s hs K hMix _ (pressure_transverseRadius_pos q)) (by positivity)).trans_eq ?_
    have hh := (hF q).ne'
    field_simp
    <;> ring
  have hh := pressure_row_energy_sum_bound L s f A (fun q _ => hf q) (fun q _ => hA q) (fun q _ => he q)
  refine hh.trans ?_
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun q _ => (hA q).le) ?_ _
  unfold A
  rw [← Finset.mul_sum]
  have h : (∑ q ∈ L, Real.sqrt (dimForce p (pressureTransverseRadius q))) ≤
      pressureForceGeomConstant p.sigma*Real.sqrt p.lam := pressure_sqrt_force_sum p ha.valid m
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*ProfileFamily.Cg^2*Real.sqrt K)).trans_eq (by ring)

theorem pressure_farMuMajorant_energy {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (m : ℕ) (K : ℝ) (hK : 0 < K)
    (hMix : ∀ u > 0, dimForce p u*pressureRowCross s (pressureShellRow a u) (pressureCountRow a u) ≤ K) :
    pressureRowEnergy s (pressureFarMuMajorant a m) ≤
      ((m:ℝ)*(2*Real.sqrt K/Real.sqrt p.lam))^2 := by
  let f (j : ℕ) (t : ℝ) (i : Fin n) :=
    ((2:ℝ)^j)⁻¹*pressureShellRow a ((2:ℝ)^(j+1)) t i
  let A (_ : ℕ) := 2*Real.sqrt K/Real.sqrt p.lam
  have hL := ha.valid.2.2.2.2.2.2.2.1
  have hA (j : ℕ) : 0 < A j := by unfold A; positivity
  have hf (j : ℕ) : PressureRowAdmissible s (f j) :=
    pressure_row_admissible_mul_const (pressure_shellRow_admissible p a ha s hs _) _ (by positivity)
  have he (j : ℕ) : pressureRowEnergy s (f j) ≤ (A j)^2 := by
    unfold f A
    rw [pressure_row_energy_scale,div_pow,mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt hL.le]
    refine (mul_le_mul_of_nonneg_left (pressure_shellRow_energy p a ha s hs K hMix _ (by positivity)) (sq_nonneg _)).trans_eq ?_
    rw [pressure_dimForce_far p ha.valid _ (one_le_pow₀ (by norm_num)),
      Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^(j+1)),Real.rpow_two,pow_succ]
    have h0 : (2:ℝ)^j ≠ 0 := by positivity
    field_simp
    <;> ring
  have hh := pressure_row_energy_sum_bound (Finset.range m) s f A (fun j _ => hf j)
    (fun j _ => hA j) (fun j _ => he j)
  change pressureRowEnergy s (fun t i => ∑ j ∈ Finset.range m, f j t i) ≤ _
  simpa [A] using hh

end RepulsiveChaos
