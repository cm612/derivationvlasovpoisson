module
public import RepulsiveChaos.Fast.Impact.ShellWeights
public import RepulsiveChaos.Fast.Impact.Oscillation
public import RepulsiveChaos.Fast.Impact.SpeedGeometry

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def shellQ {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) : ℝ :=
  ell p H*(goodDuration p a H s rho c τ i j)^2

noncomputable def shellTriple {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (pred : ℝ → Fin n → Fin n → Prop) (i j l : Fin n) : ℝ := by
  classical
  exact if i ≠ j ∧ l ≠ i ∧ pred τ i l then shellQ p a H s rho c τ i j *
      crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l) else 0

theorem shellQ_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid)
    (H s rho c τ : ℝ) (i j : Fin n) : 0 ≤ shellQ p a H s rho c τ i j := by
  unfold shellQ ell
  have hlam := hp.2.2.2.2.2.2.2.1
  positivity

theorem shellQ_symm {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : shellQ p a H s rho c τ i j = shellQ p a H s rho c τ j i := by
  unfold shellQ
  rw [goodDuration_symm p a H s rho c τ i j]

theorem shellTriple_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid)
    (H s rho c τ : ℝ) (pred : ℝ → Fin n → Fin n → Prop) (i j l : Fin n) :
    0 ≤ shellTriple p a H s rho c τ pred i j l := by
  unfold shellTriple
  split
  · exact mul_nonneg (shellQ_nonneg p a hp _ _ _ _ _ _ _) (crossNorm_nonneg _ _)
  · exact le_rfl

theorem shellTriple_le {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid)
    (H s rho c τ : ℝ) (pred : ℝ → Fin n → Fin n → Prop) (i j l : Fin n) :
    shellTriple p a H s rho c τ pred i j l ≤ shellQ p a H s rho c τ i j *
      crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l) := by
  unfold shellTriple
  split
  · rfl
  · exact mul_nonneg (shellQ_nonneg p a hp _ _ _ _ _ _ _) (crossNorm_nonneg _ _)

theorem shellTriple_pos {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (pred : ℝ → Fin n → Fin n → Prop) (i j l : Fin n)
    (h : 0 < shellTriple p a H s rho c τ pred i j l) :
    i ≠ j ∧ l ≠ i ∧ pred τ i l ∧ 0 < goodDuration p a H s rho c τ i j := by
  unfold shellTriple at h
  split at h
  · rename_i hp
    refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
    by_contra! hn
    have hz := le_antisymm hn (goodDuration_nonneg p a H s rho c τ i j)
    simp [shellQ,hz] at h
  · linarith

/-- Triple-shell weights are bounded by a single uniform plane input, before
multiplying by the radius-dependent force factor. -/
theorem shellTriple_grid_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c R L C : ℝ) (hR : 1 ≤ R) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (hrow : ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n, (∑ j,shellQ p a H s rho c τ i j) ≤ L)
    (hgeom : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < goodDuration p a H s rho c τ i j →
      ‖scaledW a H τ i j‖ ≤ 2)
    (pred : ℝ → Fin n → Fin n → Prop)
    (hpred : ∀ τ ∈ Icc 0 (H*s), ∀ i l, pred τ i l →
      scaledR a H τ i l ≤ 2*R ∧ ‖scaledW a H τ i l‖ ≤ 1)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ (16*R) offset b Q)).det^(1/2:ℝ))) ≤
      ENNReal.ofReal (C*(16*R)*(stressJReal p a s)^(3/2:ℝ))) :
    (∫⁻ τ in Icc 0 (H*s), ∑ i,∑ j,∑ l, ENNReal.ofReal (shellTriple p a H s rho c τ pred i j l)) ≤
      ENNReal.ofReal (2304*L*C*R*(stressJReal p a s)^(3/2:ℝ)) := by
  let w := fun τ => shellTriple p a H s rho c τ pred
  have hb := fast_triple_grid_time p a ha H s (16*R) (by linarith) hH hs C (12*L) hC (by positivity) hCube w
  have hnn : ∀ τ ∈ Icc 0 (H*s), ∀ i j l, 0 ≤ w τ i j l :=
    fun τ _ i j l => shellTriple_nonneg p a ha.valid H s rho c τ pred i j l
  refine le_trans (hb hnn ?_ ?_ ?_) ?_
  · intro τ hτ offset b Q
    let m := cubeLabels a H τ (16*R) offset b Q
    have hr (i : Fin n) (_ : i ∈ m) : (∑ j ∈ m,shellQ p a H s rho c τ i j) ≤ L :=
      (Finset.sum_le_univ_sum_of_nonneg (fun j => shellQ_nonneg p a ha.valid H s rho c τ i j)).trans (hrow τ hτ i)
    have hc (j : Fin n) (_ : j ∈ m) : (∑ i ∈ m,shellQ p a H s rho c τ i j) ≤ L := by
      simp_rw [shellQ_symm p a H s rho c τ _ j]
      exact (Finset.sum_le_univ_sum_of_nonneg (fun i => shellQ_nonneg p a ha.valid H s rho c τ j i)).trans (hrow τ hτ j)
    exact fast_shell_bin_bound p a ha H τ L hL b m _ (shellQ_nonneg p a ha.valid H s rho c τ) hr hc _ (hnn τ hτ) (shellTriple_le p a ha.valid H s rho c τ pred)
  · intro τ hτ i j l hw
    have hp := shellTriple_pos p a H s rho c τ pred i j l hw
    exact ⟨hgeom τ hτ i j hp.2.2.2,(hpred τ hτ i l hp.2.2.1).2.trans (by norm_num)⟩
  · intro τ hτ i j l hw
    have hp := shellTriple_pos p a H s rho c τ pred i j l hw
    obtain ⟨e,he,hgood,hval⟩ := goodDuration_active p a H s rho c τ i j hp.2.2.2
    have hrad := (retained_radius_le he.2.1 τ (Ioo_subset_Icc_self he.2.2.2)).trans hrho.2
    exact ⟨hrad.trans (by linarith),(hpred τ hτ i l hp.2.2.1).1.trans (by ring_nf; rfl)⟩
  · ring_nf; exact le_rfl

end RepulsiveChaos
