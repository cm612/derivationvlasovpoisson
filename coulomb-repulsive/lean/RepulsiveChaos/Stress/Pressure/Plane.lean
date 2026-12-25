module
public import RepulsiveChaos.Stress.Pressure.CubeBound
public import RepulsiveChaos.Stress.Pressure.Assemble
public import RepulsiveChaos.Stress.Pressure.GridMeas

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

def pressurePlane (k : Fin 3) : CoordinateProj 2 := k.succAboveEmb

theorem pressure_projectMatrix_psd {d : ℕ} (P : CoordinateProj d) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : PSD A) : PSD (projectMatrix P A) :=
  finiteDim_psd ((finiteDim_posSemidef hA).submatrix P)

theorem pressure_plane_minor_lower {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj 2) (H τ : ℝ) (b : Frame) (m : Finset (Fin n))
    (hm : m.Nonempty) :
    let A := projectMatrix P (cubeVel a H τ m)
    let S := projectMatrix P (cubeForce p a H τ m)
    A 0 0*S 1 1+S 0 0*A 1 1-A 0 1*S 1 0-S 0 1*A 1 0 ≤
      (cubeMatrix p a P H τ b m).det := by
  dsimp only
  let A := projectMatrix P (cubeVel a H τ m)
  let S := projectMatrix P (cubeForce p a H τ m)
  have hA := pressure_projectMatrix_psd P _ (pressure_cubeVel_PSD a H τ m)
  have hS := pressure_projectMatrix_psd P _ (pressure_cubeForce_PSD p a hp H τ m)
  have hdA : 0 ≤ A.det := pressure_PSD_det_nonneg hA
  have hdS : 0 ≤ S.det := pressure_PSD_det_nonneg hS
  have hm0 : (0:ℝ)<m.card := by exact_mod_cast Finset.card_pos.mpr hm
  rw [(pressure_cube_det_of_input (@cube_det_identity_proof) p a P H τ b m).1 hm]
  change _ ≤ (m.card:ℝ)*(((m.card:ℝ)⁻¹ • A+S).det)
  rw [Matrix.det_fin_two] at hdA hdS
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have he : (m.card:ℝ) *
      (((m.card:ℝ)⁻¹*A 0 0+S 0 0)*((m.card:ℝ)⁻¹*A 1 1+S 1 1) -
        ((m.card:ℝ)⁻¹*A 0 1+S 0 1)*((m.card:ℝ)⁻¹*A 1 0+S 1 0)) =
      (m.card:ℝ)⁻¹*(A 0 0*A 1 1-A 0 1*A 1 0) +
        (A 0 0*S 1 1+S 0 0*A 1 1-A 0 1*S 1 0-S 0 1*A 1 0) +
        (m.card:ℝ)*(S 0 0*S 1 1-S 0 1*S 1 0) := by field_simp; ring
  rw [he]
  linarith [mul_nonneg (inv_nonneg.mpr hm0.le) hdA,mul_nonneg hm0.le hdS]

theorem pressure_three_planes_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    Real.sqrt (mixedTrace (cubeVel a H τ m) (cubeForce p a H τ m)) ≤
      ∑ k : Fin 3, ((cubeMatrix p a (pressurePlane k) H τ b m).det)^(1/(2:ℝ)) := by
  by_cases hm : m.Nonempty
  · let A := cubeVel a H τ m
    let S := cubeForce p a H τ m
    have h0 := pressure_plane_minor_lower p a hp (pressurePlane 0) H τ b m hm
    have h1 := pressure_plane_minor_lower p a hp (pressurePlane 1) H τ b m hm
    have h2 := pressure_plane_minor_lower p a hp (pressurePlane 2) H τ b m hm
    dsimp only at h0 h1 h2
    change _ ≤ ∑ k : Fin 3, ((cubeMatrix p a (pressurePlane k) H τ b m).det)^(1/(2:ℝ))
    have he0 : pressurePlane 0 0 = 1 := by decide
    have he1 : pressurePlane 0 1 = 2 := by decide
    have he2 : pressurePlane 1 0 = 0 := by decide
    have he3 : pressurePlane 1 1 = 2 := by decide
    have he4 : pressurePlane 2 0 = 0 := by decide
    have he5 : pressurePlane 2 1 = 1 := by decide
    simp only [projectMatrix,he0,he1,he2,he3,he4,he5] at h0 h1 h2
    have hmix := mixed_plane_minors_proof A S (pressure_cubeVel_PSD a H τ m)
      (pressure_cubeForce_PSD p a hp H τ m)
    have hi0 : Finset.Ioi (0 : Fin 3) = {1,2} := by decide
    have hi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have hi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    simp only [Fin.sum_univ_three,hi0,hi1,hi2,Finset.sum_empty,Finset.sum_singleton,
      Finset.sum_insert (by decide : (1:Fin 3) ∉ ({2}:Finset (Fin 3)))] at hmix
    have hle : mixedTrace A S ≤ ∑ k : Fin 3, (cubeMatrix p a (pressurePlane k) H τ b m).det := by
      unfold mixedTrace
      simp only [Fin.sum_univ_three]
      rw [← hmix]

      dsimp [A,S] at *
      linarith
    apply (Real.sqrt_le_sqrt hle).trans
    simp_rw [Real.sqrt_eq_rpow]
    simp only [Fin.sum_univ_three]
    have hn (k : Fin 3) : 0 ≤ (cubeMatrix p a (pressurePlane k) H τ b m).det :=
      pressure_PSD_det_nonneg (pressure_cubeMatrix_PSD p a hp _ H τ b m)
    exact (Real.rpow_add_le_add_rpow (p:=1/2) (add_nonneg (hn 0) (hn 1)) (hn 2) (by norm_num) (by norm_num)).trans
      (add_le_add (Real.rpow_add_le_add_rpow (p:=1/2) (hn 0) (hn 1) (by norm_num) (by norm_num)) le_rfl)
  · have he : m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hm
    subst m
    simp [mixedTrace,cubeVel,cubeForce,cubeMatrix,pairTrace]

theorem pressure_plane_bound_of_input
    (hCube : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
      speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ H s R offset, speedScale p H → s ∈ Icc 0 p.T →
    0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal (Real.sqrt (mixedTrace
        (cubeVel a H τ (cubeLabels a H τ R offset b Q))
        (cubeForce p a H τ (cubeLabels a H τ R offset b Q))))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ)) := by
  obtain ⟨C,hC,hCube⟩ := hCube
  refine ⟨3*C,by positivity,?_⟩
  intro n p a ha H s R offset hH hs hR hJ
  let f (k : Fin 3) (τ : ℝ) (b Q : Frame) :=
    ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))
  have hmeas (k : Fin 3) : AEMeasurable (fun τ => ∑' b : Frame, ∑' Q : Frame, f k τ b Q)
      (volume.restrict (Icc 0 (H*s))) :=
    AEMeasurable.tsum fun b => AEMeasurable.tsum fun Q =>
      pressure_cube_det_aemeasurable p a ha (pressurePlane k) H s R hH hs offset b Q
  have hpoint (τ : ℝ) (b Q : Frame) : ENNReal.ofReal (Real.sqrt (mixedTrace
        (cubeVel a H τ (cubeLabels a H τ R offset b Q))
        (cubeForce p a H τ (cubeLabels a H τ R offset b Q)))) ≤
      ∑ k : Fin 3, f k τ b Q := by
    have h := ENNReal.ofReal_le_ofReal (pressure_three_planes_pointwise p a ha.valid H τ b
      (cubeLabels a H τ R offset b Q))
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg
      (pressure_PSD_det_nonneg (pressure_cubeMatrix_PSD p a ha.valid _ H τ b _)) _)] at h
    exact h
  have hsum (τ : ℝ) :
      (∑' b : Frame, ∑' Q : Frame, ∑ k : Fin 3, f k τ b Q) =
      ∑ k : Fin 3, ∑' b : Frame, ∑' Q : Frame, f k τ b Q := by
    simp only [Fin.sum_univ_three, ENNReal.tsum_add]
  calc
    _ ≤ ∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame, ∑ k : Fin 3, f k τ b Q :=
      lintegral_mono fun τ => ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum (hpoint τ b)
    _ = ∑ k : Fin 3, ∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame, f k τ b Q := by
      simp_rw [hsum]
      exact lintegral_finsetSum' _ (fun k _ => hmeas k)
    _ ≤ ∑ k : Fin 3, ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have h := hCube p a ha (pressurePlane k) H s R offset (Or.inr rfl) hH hs hR hJ
      norm_num at h
      exact h
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end RepulsiveChaos
