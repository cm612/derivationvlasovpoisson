module
public import RepulsiveChaos.Fast.Impact.ShellUniform
public import RepulsiveChaos.Fast.Impact.ForceRotation
public import RepulsiveChaos.Fast.Count.Exterior

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem fastDirection_swap {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    fastDirection a H τ j i = -fastDirection a H τ i j := by
  have he : scaledW a H τ j i = -scaledW a H τ i j := by unfold scaledW; abel
  unfold fastDirection
  rw [he,norm_neg,smul_neg]

theorem crossNorm_neg_left (u v : Pos) : crossNorm (-u) v = crossNorm u v := by
  unfold crossNorm
  simp [norm_neg,inner_neg_left]

noncomputable def forceDirAnchor {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => l ≠ i),
    scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)

theorem forceDirAnchor_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid) (H τ : ℝ) (i j : Fin n) :
    0 ≤ forceDirAnchor p a H τ i j := by
  unfold forceDirAnchor
  apply Finset.sum_nonneg
  intro l _
  exact mul_nonneg (div_nonneg (dimForce_nonneg hp.2.2.2.2.2.2.2.1.le (norm_nonneg _)) (sq_nonneg _)) (crossNorm_nonneg _ _)

theorem forceDir_eq_anchors {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    forceDir p a H τ i j = forceDirAnchor p a H τ i j+forceDirAnchor p a H τ j i := by
  unfold forceDir forceDirAnchor
  rw [fastDirection_swap a H τ i j]
  simp only [crossNorm_neg_left]

theorem activeGood_diag {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i : Fin n) :
    activeGoodDurationENN p a H s rho c τ i i=0 := by
  exact le_antisymm ((activeGood_le p a H s rho c τ i i).trans_eq (activeFastDuration_diag p a H s rho c τ i)) zero_le

theorem activeGood_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    activeGoodDurationENN p a H s rho c τ i j = activeGoodDurationENN p a H s rho c τ j i := by
  rw [← goodDuration_ofReal,goodDuration_symm p a H s rho c τ i j,goodDuration_ofReal]

theorem forceDirPart_eq_pairs {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c τ : ℝ) :
    forceDirPart p a H s rho c (fun _ _ _ => True) τ =
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,
        activeGoodDurationENN p a H s rho c τ i j*ENNReal.ofReal (forceDir p a H τ i j)) := by
  classical
  let B (i j : Fin n) := activeGoodDurationENN p a H s rho c τ i j*ENNReal.ofReal (forceDirAnchor p a H τ i j)
  have hb (i : Fin n) : B i i=0 := by simp [B,activeGood_diag]
  have he (i j : Fin n) : activeGoodDurationENN p a H s rho c τ i j * ENNReal.ofReal (forceDir p a H τ i j) = B i j+B j i := by
    rw [forceDir_eq_anchors,ENNReal.ofReal_add (forceDirAnchor_nonneg p a ha.valid H τ i j) (forceDirAnchor_nonneg p a ha.valid H τ j i),mul_add]
    unfold B
    rw [activeGood_symm p a H s rho c τ j i]
  unfold forceDirPart
  simp only [and_true]
  have hinner (i j : Fin n) : (∑ l ∈ Finset.univ.filter (fun l => l ≠ i),ENNReal.ofReal
      (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l))) =
      ENNReal.ofReal (forceDirAnchor p a H τ i j) := by
    unfold forceDirAnchor
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro l _
    exact mul_nonneg (div_nonneg (dimForce_nonneg ha.valid.2.2.2.2.2.2.2.1.le (norm_nonneg _)) (sq_nonneg _)) (crossNorm_nonneg _ _)
  simp_rw [hinner,he]
  change ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.univ.filter (fun j => j ≠ i),B i j) =
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,(B i j+B j i))
  congr 1
  have hh (i : Fin n) : (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),B i j) = ∑ j,B i j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j=i
    · subst j; simp [hb]
    · simp [hij]
  simp_rw [hh]
  have hsplit (i j : Fin n) : B i j = (if i < j then B i j else 0)+(if j < i then B i j else 0) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt_of_ge h.le]
    · subst j; simp [hb]
    · simp [h,not_lt_of_ge h.le]
  calc
    _ = (∑ i,∑ j,if i < j then B i j else 0)+(∑ i,∑ j,if j < i then B i j else 0) := by
      simp_rw [← Finset.sum_add_distrib,← hsplit]
    _ = _ := by
      rw [Finset.sum_comm (f:=fun i j => if j < i then B i j else 0)]
      have hfilter (i : Fin n) : Finset.univ.filter (fun j => i < j) = Finset.Ioi i := by ext j; simp
      simp_rw [← Finset.sum_filter,hfilter,← Finset.sum_add_distrib]


theorem impact_excursion_bound_at {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (H s rho c K : ℝ) (hK : 1 ≤ K) (hgeom : FastGeometryAt c K)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j) (he : retainedExcursion a H s rho i j e)
    (hf : fastPassage p a H c i j e) (hg : fastExteriorGood a H c i j e) :
    impactParameter a H i j e + excursionDirection a H i j e ≤
      12*K*∫ τ in Icc e.1 e.2, (crossNorm (relX a (τ/H) i j) (scaledW a H τ i j) +
        ‖deriv (fun u => fastDirection a H u i j) τ‖) := by
  obtain ⟨t,ht,hrt,hI⟩ := impact_geometry_checked a H (StressChord.speedScale_pos hH) s rho K hK hrho
    p ha hs i j e hij he (fun τ hτ => (hgeom p a ha hσ H s rho hH hs hrho i j e hij he hf hg τ hτ).1)
  exact hI

set_option maxHeartbeats 400000 in
theorem forceDir_clamp_measurable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    Measurable (fun τ => forceDir p a H (pressureClamp H s τ) i j) := by
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  let cl := pressureClamp H s
  have hcl : Continuous cl := pressureClamp_cont H s
  have hmem : ∀ τ, cl τ ∈ Icc 0 (H*s) := pressureClamp_mem hHs
  have hv (i : Fin n) := (pressure_scaledV_cont p a ha H s hH hs i).comp_continuous hcl hmem
  have hw (i j : Fin n) : Continuous (fun τ => scaledW a H (cl τ) i j) := (hv i).sub (hv j)
  have hd (i j : Fin n) : Measurable (fun τ => fastDirection a H (cl τ) i j) :=
    (hw i j).norm.measurable.inv.smul (hw i j).measurable
  have hf (i l : Fin n) (hil : l ≠ i) : Continuous (fun τ => scaledForce p a H (cl τ) i l) := by
    unfold scaledForce
    apply Continuous.div_const
    exact (dimForce_continuousOn p).comp_continuous
      ((pressure_scaledR_cont p a ha H s hH hs i l).comp_continuous hcl hmem)
      (fun τ => ha.distinct _ (pressure_scaled_time_mem p H s hH hs (hmem τ)) i l hil.symm)
  have hN (i l : Fin n) (hil : l ≠ i) : Continuous (fun τ => scaledN a H (cl τ) i l) := (pressure_scaledN_cont p a ha H s hH hs i l hil.symm).comp_continuous hcl hmem
  have ht (i j l : Fin n) (hil : l ≠ i) : Measurable (fun τ => scaledForce p a H (cl τ) i l*crossNorm (fastDirection a H (cl τ) i j) (scaledN a H (cl τ) i l)) := by
    have hprod : Measurable (fun τ => (fastDirection a H (cl τ) i j, scaledN a H (cl τ) i l)) :=
      (hd i j).prodMk (hN i l hil).measurable
    have hcross := crossNorm_continuous.measurable.comp hprod
    change Measurable (fun τ => crossNorm (fastDirection a H (cl τ) i j) (scaledN a H (cl τ) i l)) at hcross
    exact (hf i l hil).measurable.mul hcross
  have hA (i j : Fin n) : Measurable (fun τ => forceDirAnchor p a H (cl τ) i j) := by
    unfold forceDirAnchor
    exact Finset.measurable_sum (Finset.univ.filter (fun l : Fin n => l ≠ i))
      (fun l hl => ht i j l (Finset.mem_filter.mp hl).2)
  convert (hA i j).add (hA j i) using 1
  funext τ
  exact forceDir_eq_anchors p a H (cl τ) i j

end RepulsiveChaos
