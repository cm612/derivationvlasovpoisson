module
public import RepulsiveChaos.Stress.Pressure.PhysicalLine

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_force_shell_lower (p : StressParams) (hp : p.Valid)
    (u r : ℝ) (hu : 0 < u) (hr : u/2 < r) (hru : r ≤ u) :
    u*dimForce p u/(4*ProfileFamily.Cg^2) ≤ dimStress p r := by
  have hr0 : 0 < r := by linarith
  have hexp : 0 ≤ 1-p.sigma := by linarith [hp.2.2.2.2.2.2.1]
  have hsig : 0 < p.sigma := hp.2.2.2.2.2.1
  have hs1 : p.sigma < 1 := by linarith [hp.2.2.2.2.2.2.1]
  have hlam : 0 < p.lam := hp.2.2.2.2.2.2.2.1
  have hCg := ProfileFamily.one_le
  have h₁ : u^(1-p.sigma) ≤ 2*r^(1-p.sigma) := by
    calc
      _ ≤ (2*r)^(1-p.sigma) := Real.rpow_le_rpow hu.le (by linarith) hexp
      _ = (2:ℝ)^(1-p.sigma)*r^(1-p.sigma) := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        calc
          (2:ℝ)^(1-p.sigma) ≤ 2^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one _) (by positivity)
  have h₂ : u^(-2:ℝ) ≤ 2*r^(-2:ℝ) :=
    (Real.rpow_le_rpow_of_nonpos hr0 hru (by norm_num)).trans (by
      have h : 0 ≤ r^(-2:ℝ) := by positivity
      linarith)
  have hmin : min (u^(1-p.sigma)) (u^(-2:ℝ)) ≤ 2*min (r^(1-p.sigma)) (r^(-2:ℝ)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min ((min_le_left _ _).trans h₁) ((min_le_right _ _).trans h₂)
  have hf : dimForce p u ≤ 2*ProfileFamily.Cg^2*dimForce p r := by
    have a1 := dimForce_le_env hsig hs1 hlam.le hu
    have a2 := env_le_dimForce hsig hs1 hlam.le hr0
    have hC : 0 < ProfileFamily.Cg := by linarith
    have a3 := mul_le_mul_of_nonneg_left hmin hlam.le
    have a5 : p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)) ≤ ProfileFamily.Cg * dimForce p r := by
      have := mul_le_mul_of_nonneg_left a2 hC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
    have a6 := mul_le_mul_of_nonneg_left (a3.trans (by linarith [a5] : p.lam * (2 * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ))) ≤ 2 * (ProfileFamily.Cg * dimForce p r))) hC.le
    nlinarith [a1, a6]
  have hF : 0 ≤ dimForce p r := dimForce_nonneg hlam.le hr0.le
  have hC2 : 0 < ProfileFamily.Cg^2 := by positivity
  unfold dimStress
  have k1 := mul_le_mul_of_nonneg_left hf hu.le
  have k2 := mul_le_mul_of_nonneg_right (show u ≤ 2*r by linarith) (mul_nonneg hC2.le hF)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [k1, k2]

theorem pressure_relR_symm {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    relR a t i j = relR a t j i := by
  unfold relR relX
  exact norm_sub_rev _ _

theorem pressure_scaledStress_symm {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) :
    scaledStress p a H τ i j = scaledStress p a H τ j i := by
  unfold scaledStress scaledForce scaledR
  rw [pressure_relR_symm a (τ/H) i j]

theorem pressure_scaledN_unit {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ : ℝ) (ht : τ/H ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) :
    ‖scaledN a H τ i j‖ = 1 := by
  have hr := ha.distinct (τ/H) ht i j hij
  unfold scaledN relN
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  change (relR a (τ/H) i j)⁻¹ * relR a (τ/H) i j = 1
  exact inv_mul_cancel₀ hr.ne'

theorem pressure_trace_force {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ : ℝ) (ht : τ/H ∈ Icc 0 p.T) (m : Finset (Fin n)) :
    (∑ k : Fin 3, cubeForce p a H τ m k k) =
      ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), scaledStress p a H τ i j := by
  unfold cubeForce
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  have hn := pressure_scaledN_unit p a ha H τ ht i j (Finset.mem_filter.mp hj).2.ne
  have he := EuclideanSpace.norm_sq_eq (scaledN a H τ i j)
  rw [hn] at he
  simp only [one_pow,Real.norm_eq_abs,sq_abs] at he
  simp_rw [← pow_two]
  rw [← he,mul_one]

theorem pressure_ordered_pair_sum {n : ℕ} (m : Finset (Fin n)) (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, w i j = w j i) :
    (∑ i ∈ m, ∑ j ∈ m, if i ≠ j then w i j else 0) =
      2*(∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), w i j) := by
  have he (i j : Fin n) : (if i ≠ j then w i j else 0) =
      (if i < j then w i j else 0)+(if j < i then w i j else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · subst j; simp
    · simp [h,h.ne',not_lt_of_ge h.le]
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=m) (t:=m) (f:=fun i j => if j < i then w i j else 0)]
  simp_rw [hw]
  -- orient both sums with the same strict order
  simp_rw [← Finset.sum_filter]
  ring

/-- Sum over all choices of the third label, including repetition of the
second label. The two orientations of the force edge cost exactly two. -/
theorem pressure_triple_cube_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ : ℝ) (ht : τ/H ∈ Icc 0 p.T) (b : Frame)
    (m : Finset (Fin n)) (w : Fin n → Fin n → Fin n → ℝ)
    (hw0 : ∀ i j l, 0 ≤ w i j l)
    (hw : ∀ i j l, w i j l ≤ if i ≠ j then scaledStress p a H τ i j else 0) :
    (∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, w i j l) ≤
      2*(∑ k : Fin 3, (cubeMatrix p a (pressureAxis k) H τ b m).det) := by
  calc
    _ ≤ ∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, if i ≠ j then scaledStress p a H τ i j else 0 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hw i j l
    _ = (m.card:ℝ)*(∑ i ∈ m, ∑ j ∈ m, if i ≠ j then scaledStress p a H τ i j else 0) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ = 2*((m.card:ℝ)*(∑ k : Fin 3, cubeForce p a H τ m k k)) := by
      rw [pressure_ordered_pair_sum m _ (pressure_scaledStress_symm p a H τ),pressure_trace_force p a ha H τ ht m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pressure_line_cube_lower_force p a H τ b m) (by norm_num)

theorem pressureRound_triple_labels {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (i j l : Fin n) (offset : Pos)
    (hW : ‖scaledW a H τ i j‖ ≤ 1 ∧ ‖scaledW a H τ i l‖ ≤ 1)
    (hQ : cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) j) ∧
      cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) l)) :
    let b := pressureRound (scaledV a H τ i)
    let Q := cubeIndex R offset (a.x (τ/H) i)
    i ∈ cubeLabels a H τ R offset b Q ∧ j ∈ cubeLabels a H τ R offset b Q ∧
      l ∈ cubeLabels a H τ R offset b Q := by
  obtain ⟨hi,hj⟩ := pressureRound_pair_labels a H τ R i j offset hW.1 hQ.1
  obtain ⟨_,hl⟩ := pressureRound_pair_labels a H τ R i l offset hW.2 hQ.2
  exact ⟨hi,hj,hl⟩

theorem pressure_triple_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ R : ℝ) (ht : τ/H ∈ Icc 0 p.T) (offset : Pos)
    (w : Fin n → Fin n → Fin n → ℝ) (hw0 : ∀ i j l, 0 ≤ w i j l)
    (hw : ∀ i j l, w i j l ≤ if i ≠ j then scaledStress p a H τ i j else 0)
    (hW : ∀ i j l, 0 < w i j l →
      ‖scaledW a H τ i j‖ ≤ 1 ∧ ‖scaledW a H τ i l‖ ≤ 1) :
    (∑ i, ∑ j, ∑ l, ENNReal.ofReal
      (if cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) j) ∧
        cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) l) then w i j l else 0)) ≤
    2*(∑ k : Fin 3, ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal
      ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det)) := by
  let F (bQ : Frame × Frame) (ijl : Fin n × Fin n × Fin n) :=
    if ijl.1 ∈ cubeLabels a H τ R offset bQ.1 bQ.2 ∧
      ijl.2.1 ∈ cubeLabels a H τ R offset bQ.1 bQ.2 ∧
      ijl.2.2 ∈ cubeLabels a H τ R offset bQ.1 bQ.2 then ENNReal.ofReal (w ijl.1 ijl.2.1 ijl.2.2) else 0
  let W (ijl : Fin n × Fin n × Fin n) :=
    ENNReal.ofReal (if cubeIndex R offset (a.x (τ/H) ijl.1)=cubeIndex R offset (a.x (τ/H) ijl.2.1) ∧
      cubeIndex R offset (a.x (τ/H) ijl.1)=cubeIndex R offset (a.x (τ/H) ijl.2.2)
      then w ijl.1 ijl.2.1 ijl.2.2 else 0)
  have hsel (ijl : Fin n × Fin n × Fin n) : ∃ bQ, W ijl ≤ F bQ ijl := by
    by_cases h : cubeIndex R offset (a.x (τ/H) ijl.1)=cubeIndex R offset (a.x (τ/H) ijl.2.1) ∧
      cubeIndex R offset (a.x (τ/H) ijl.1)=cubeIndex R offset (a.x (τ/H) ijl.2.2)
    · by_cases hpos : 0 < w ijl.1 ijl.2.1 ijl.2.2
      · let b := pressureRound (scaledV a H τ ijl.1)
        let Q := cubeIndex R offset (a.x (τ/H) ijl.1)
        have hmem := pressureRound_triple_labels a H τ R ijl.1 ijl.2.1 ijl.2.2 offset (hW _ _ _ hpos) h
        refine ⟨(b,Q),?_⟩
        dsimp [W,F]
        rw [if_pos h,if_pos hmem]
      · refine ⟨(0,0),?_⟩
        have he : W ijl = 0 := by dsimp [W]; rw [if_pos h,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos)]
        rw [he]; exact bot_le
    · exact ⟨(0,0),by simp [W,h]⟩
  have hsum := pressure_select_sum W F hsel
  simp only [Fintype.sum_prod_type,W] at hsum
  refine hsum.trans ?_
  have hbin (b Q : Frame) : (∑ ijl : Fin n × Fin n × Fin n, F (b,Q) ijl) ≤
      2*(∑ k : Fin 3, ENNReal.ofReal
      ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det)) := by
    let m := cubeLabels a H τ R offset b Q
    have he : (∑ ijl : Fin n × Fin n × Fin n, F (b,Q) ijl) =
        ∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, ENNReal.ofReal (w i j l) := by
      rw [Fintype.sum_prod_type,pressure_sum_mem m]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ m
      · rw [if_pos hi,Fintype.sum_prod_type,pressure_sum_mem m]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ m
        · rw [if_pos hj,pressure_sum_mem m]
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : l ∈ m <;> simp [F,m,hi,hj,hl]
        · simp [F,m,hi,hj]
      · simp [F,m,hi]
    rw [he]
    have h₁ (i j : Fin n) : (∑ l ∈ m, ENNReal.ofReal (w i j l)) =
        ENNReal.ofReal (∑ l ∈ m, w i j l) :=
      (ENNReal.ofReal_sum_of_nonneg fun l _ => hw0 i j l).symm
    have h₂ (i : Fin n) : (∑ j ∈ m, ENNReal.ofReal (∑ l ∈ m, w i j l)) =
        ENNReal.ofReal (∑ j ∈ m, ∑ l ∈ m, w i j l) :=
      (ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun l _ => hw0 i j l).symm
    simp_rw [h₁,h₂]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hw0 i j l)]
    have hdet (k : Fin 3) : 0 ≤ (cubeMatrix p a (pressureAxis k) H τ b m).det :=
      (pressure_line_cube_lower_vel p a ha.valid H τ b m k).trans' (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hdet k),
      show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (pressure_triple_cube_bound p a ha H τ ht b m w hw0 hw)
  rw [ENNReal.tsum_prod (f:=fun b Q => ∑ i, ∑ j, ∑ l, F (b,Q) (i,j,l))]
  calc
    _ ≤ ∑' b : Frame, ∑' Q : Frame, 2*(∑ k : Fin 3, ENNReal.ofReal
      ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det)) :=
      ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun Q => by
        simpa only [Fintype.sum_prod_type] using hbin b Q
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      let D (k : Fin 3) (b Q : Frame) := ENNReal.ofReal
        ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det)
      change (∑' b, ∑' Q, ∑ k, D k b Q) = ∑ k, ∑' b, ∑' Q, D k b Q
      calc
        _ = ∑' b, ∑' Q, ∑' k, D k b Q := by
          congr 1
          funext b
          congr 1
          funext Q
          exact (tsum_fintype (fun k => D k b Q)).symm
        _ = ∑' b, ∑' k, ∑' Q, D k b Q := by
          congr 1
          funext b
          rw [ENNReal.tsum_comm]
        _ = ∑' k, ∑' b, ∑' Q, D k b Q := ENNReal.tsum_comm
        _ = _ := tsum_fintype _

end RepulsiveChaos
