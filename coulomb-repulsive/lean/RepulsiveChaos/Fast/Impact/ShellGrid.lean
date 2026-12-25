module
public import RepulsiveChaos.Stress.Pressure.MixGrid
public import RepulsiveChaos.Stress.Pressure.Plane

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

/-- Active good excursions need velocity radius two, not one. -/
theorem fast_round_pair_labels {n : ℕ} (a : StressPaths n) (H τ R : ℝ) (i j : Fin n)
    (offset : Pos) (hW : ‖scaledW a H τ i j‖ ≤ 2)
    (hQ : cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) j)) :
    let b := pressureRound (scaledV a H τ i)
    let Q := cubeIndex R offset (a.x (τ/H) i)
    i ∈ cubeLabels a H τ R offset b Q ∧ j ∈ cubeLabels a H τ R offset b Q := by
  dsimp only
  constructor
  · simp only [cubeLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (pressureRound_dist _).trans (by norm_num)
  · simp only [cubeLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨hQ.symm,?_⟩
    have h := norm_sub_le (scaledV a H τ i-frameVec (pressureRound (scaledV a H τ i))) (scaledW a H τ i j)
    have he : scaledV a H τ i-frameVec (pressureRound (scaledV a H τ i))-scaledW a H τ i j =
      scaledV a H τ j-frameVec (pressureRound (scaledV a H τ i)) := by unfold scaledW; abel
    rw [he] at h
    linarith [pressureRound_dist (scaledV a H τ i)]

theorem fast_round_triple_labels {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (i j l : Fin n) (offset : Pos)
    (hW : ‖scaledW a H τ i j‖ ≤ 2 ∧ ‖scaledW a H τ i l‖ ≤ 2)
    (hQ : cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) j) ∧
      cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) l)) :
    let b := pressureRound (scaledV a H τ i)
    let Q := cubeIndex R offset (a.x (τ/H) i)
    i ∈ cubeLabels a H τ R offset b Q ∧ j ∈ cubeLabels a H τ R offset b Q ∧
      l ∈ cubeLabels a H τ R offset b Q := by
  obtain ⟨hi,hj⟩ := fast_round_pair_labels a H τ R i j offset hW.1 hQ.1
  obtain ⟨_,hl⟩ := fast_round_pair_labels a H τ R i l offset hW.2 hQ.2
  exact ⟨hi,hj,hl⟩

theorem fast_triple_grid_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ R : ℝ) (ht : τ/H ∈ Icc 0 p.T) (offset : Pos)
    (w : Fin n → Fin n → Fin n → ℝ) (hw0 : ∀ i j l, 0 ≤ w i j l)
    (L : ℝ≥0∞)
    (hbin_input : ∀ b Q : Frame,
      let m := cubeLabels a H τ R offset b Q
      (∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, ENNReal.ofReal (w i j l)) ≤
        L*(∑ k : Fin 3, ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b m).det^(1/2:ℝ))))
    (hW : ∀ i j l, 0 < w i j l →
      ‖scaledW a H τ i j‖ ≤ 2 ∧ ‖scaledW a H τ i l‖ ≤ 2) :
    (∑ i, ∑ j, ∑ l, ENNReal.ofReal
      (if cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) j) ∧
        cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) l) then w i j l else 0)) ≤
    L*(∑ k : Fin 3, ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal
      ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/2:ℝ))) := by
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
        have hmem := fast_round_triple_labels a H τ R ijl.1 ijl.2.1 ijl.2.2 offset (hW _ _ _ hpos) h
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
      L*(∑ k : Fin 3, ENNReal.ofReal
      ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/2:ℝ))) := by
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
    exact hbin_input b Q
  rw [ENNReal.tsum_prod (f:=fun b Q => ∑ i, ∑ j, ∑ l, F (b,Q) (i,j,l))]
  calc
    _ ≤ ∑' b : Frame, ∑' Q : Frame, L*(∑ k : Fin 3, ENNReal.ofReal
      ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/2:ℝ))) :=
      ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun Q => by
        simpa only [Fintype.sum_prod_type] using hbin b Q
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      let D (k : Fin 3) (b Q : Frame) := ENNReal.ofReal
        ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/2:ℝ))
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
