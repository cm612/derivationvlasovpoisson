module
public import RepulsiveChaos.Stress.Rest.Removable.GatedDefs
public import RepulsiveChaos.Stress.Rest.Growing.Bounds
public import RepulsiveChaos.Stress.Rest.Growing.BudgetForm
public import RepulsiveChaos.Stress.Rest.Budgets

/-!
# Part III of the R3 split (nominal form): pieces A, C, D at one time, for `LocalScore` functions

RS13 `local_spatial_term` (G4), RS14 `local_fast_part` (G5), RS15 `local_pieceC` (`pieceC_bound`),
RS16 `local_pieceD` (`pieceD_bound`).  A `LocalScore p A g` function agrees at each time `t` with a `StressScore p A G_t`
function, so the pointwise bounds of the library apply to `G_t`; the integrals are then bounded as in the library, without
integrability of the left-hand side (integrable majorants or constant majorants only).
-/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical

/-- The pointwise bound of `pieceA` for a `LocalScore` function, at a time `t ∈ [0,T]`. -/
theorem pieceA_local_bound {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {A : ℝ}
    {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |pieceA p a g t i j| ≤ A * ProfileFamily.Cg * p.lam / (1 + p.T) := by
  obtain ⟨G, hG, hvg, -⟩ := hl t ht
  have e : pieceA p a g t i j = pieceA p a G t i j := by
    unfold pieceA
    simp only [hvg]
  rw [e]
  unfold pieceA
  exact growing_pair_bound a ha G hG ht i j

/-- The pointwise bound of `pieceC` for a `LocalScore` function. -/
theorem pieceC_local_bound {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {A : ℝ}
    {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |pieceC p a g t i j| ≤ A * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
  obtain ⟨G, hG, -, hvh⟩ := hl t ht
  have e : pieceC p a g t i j = pieceC p a G t i j := by
    unfold pieceC
    simp only [hvh]
  rw [e]
  unfold pieceC
  exact XC_abs_le a ha hG ht i j

/-- `‖∫ u, D_v²g(t, chord u)(relV)‖ ≤ A ‖relV‖` for a `StressScore p A` witness at time `t`. -/
theorem velHess_integral_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {A : ℝ}
    {G : ℝ × Phase → ℝ} (hG : StressScore p A G) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    ‖∫ u in Icc (0 : ℝ) 1, velHess G t (chordPt a t i j u) (relV a t i j)‖ ≤ A * ‖relV a t i j‖ := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖velHess G t (chordPt a t i j u) (relV a t i j)‖ ≤ A * ‖relV a t i j‖ := by
    intro u _
    calc ‖velHess G t (chordPt a t i j u) (relV a t i j)‖
        ≤ ‖velHess G t (chordPt a t i j u)‖ * ‖relV a t i j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ A * ‖relV a t i j‖ :=
        mul_le_mul_of_nonneg_right (velHess_norm_le hT hG ht _) (norm_nonneg _)
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp) hb
  have hvol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
  rw [hvol, mul_one] at hI
  exact hI

/-- (RS13) G4 for `LocalScore`: `|∫ ∑_{i<j ∈ m(t)} pieceA| ≤ A λ k²`. -/
theorem local_spatial_term {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (M : ℝ → Finset (Fin n)) (hM : GrowingList p M) {A : ℝ} {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceA p a g t i j| ≤
      A * ProfileFamily.Cg * p.lam * (p.k : ℝ) ^ 2 := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hk : (n : ℝ) ≤ p.k := Nat.cast_le.2 ha.count
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hCs : 0 ≤ A := by
    obtain ⟨G0, hG0, -, -⟩ := hl 0 ⟨le_rfl, hT⟩
    exact le_trans (norm_nonneg _) (velHess_norm_le hT hG0 ⟨le_rfl, hT⟩ 0)
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have hc0 : 0 ≤ A * ProfileFamily.Cg * p.lam / (1 + p.T) := div_nonneg (mul_nonneg (mul_nonneg hCs hCg0) hlam) (by linarith)
  have hbound : ∀ t ∈ Icc 0 p.T, ‖∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceA p a g t i j‖ ≤
      (p.k : ℝ) * ((p.k : ℝ) * (A * ProfileFamily.Cg * p.lam / (1 + p.T))) := by
    intro t ht
    rw [Real.norm_eq_abs]
    calc |∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceA p a g t i j|
        ≤ ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), |pieceA p a g t i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), A * ProfileFamily.Cg * p.lam / (1 + p.T) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact pieceA_local_bound a ha hl ht i j
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, A * ProfileFamily.Cg * p.lam / (1 + p.T) := by
          refine (Finset.sum_le_sum fun i _ => Finset.sum_le_univ_sum_of_nonneg fun j => hc0).trans ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hc0
      _ = (n : ℝ) * ((n : ℝ) * (A * ProfileFamily.Cg * p.lam / (1 + p.T))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (p.k : ℝ) * ((p.k : ℝ) * (A * ProfileFamily.Cg * p.lam / (1 + p.T))) :=
          mul_le_mul hk (mul_le_mul_of_nonneg_right hk hc0) (mul_nonneg hn0 hc0) (by linarith)
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 p.T) (by simp) hbound
  rw [Real.volume_real_Icc_of_le hT, sub_zero, Real.norm_eq_abs] at hI
  have hcT : (A * ProfileFamily.Cg * p.lam / (1 + p.T)) * p.T ≤ A * ProfileFamily.Cg * p.lam := by
    have hq : p.T / (1 + p.T) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    calc (A * ProfileFamily.Cg * p.lam / (1 + p.T)) * p.T = (A * ProfileFamily.Cg * p.lam) * (p.T / (1 + p.T)) := by ring
      _ ≤ (A * ProfileFamily.Cg * p.lam) * 1 := mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg hCs hCg0) hlam)
      _ = A * ProfileFamily.Cg * p.lam := mul_one _
  calc _ ≤ (p.k : ℝ) * ((p.k : ℝ) * (A * ProfileFamily.Cg * p.lam / (1 + p.T))) * p.T := hI
    _ = (p.k : ℝ) ^ 2 * ((A * ProfileFamily.Cg * p.lam / (1 + p.T)) * p.T) := by ring
    _ ≤ (p.k : ℝ) ^ 2 * (A * ProfileFamily.Cg * p.lam) := mul_le_mul_of_nonneg_left hcT (by positivity)
    _ = A * ProfileFamily.Cg * p.lam * (p.k : ℝ) ^ 2 := by ring

/-- (RS14) G5 for `LocalScore`: `∫ ∑_{i<j} D(1-ψ) ‖∫ D_v²g(relV)‖ ≤ A budgetW`. -/
theorem local_fast_part {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {A : ℝ}
    {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤ A * budgetW p a p.T := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ A := by
    obtain ⟨G0, hG0, -, -⟩ := hl 0 ⟨le_rfl, hT⟩
    exact le_trans (norm_nonneg _) (velHess_norm_le hT hG0 ⟨le_rfl, hT⟩ 0)
  obtain ⟨hWi, -, -⟩ := StressRest.budget_integrable p a ha
  have hpt : ∀ t ∈ Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤
      A * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ := by
    intro t ht
    obtain ⟨G, hG, -, hvh⟩ := hl t ht
    have e : ∀ i j : Fin n, ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ =
        ‖∫ u in Icc (0 : ℝ) 1, velHess G t (chordPt a t i j u) (relV a t i j)‖ := by
      intro i j
      simp only [hvh]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [e i j]
    exact fast_pointwise _ A (dimForce_nonneg hlam (norm_nonneg _)) hCs _ _
      (velHess_integral_le a ha hG ht i j)
  have hnonneg : ∀ t ∈ Icc 0 p.T, 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ := by
    intro t _
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
      (dimForce_nonneg hlam (norm_nonneg _)) ?_) (norm_nonneg _)
    linarith [(StressChord.stressPsi_facts.2.1 (relV a t i j)).2]
  have hmaj : IntegrableOn (fun t => A * ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖) (Icc 0 p.T) :=
    hWi.const_mul A
  have h1 := integral_mono_of_nonneg (μ := volume.restrict (Icc 0 p.T))
    ((ae_restrict_mem measurableSet_Icc).mono hnonneg) hmaj
    ((ae_restrict_mem measurableSet_Icc).mono hpt)
  rw [integral_const_mul] at h1
  have hB : ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ = budgetW p a p.T := rfl
  rw [hB] at h1
  exact h1

/-- (RS15) `pieceC_bound` for `LocalScore`: `|∫ ∑ pieceC| ≤ A (budgetT + budgetW)`. -/
theorem local_pieceC {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (M : ℝ → Finset (Fin n)) (hM : GrowingList p M) {A : ℝ} {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceC p a g t i j| ≤
      A * (budgetT p a p.T + budgetW p a p.T) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ A := by
    obtain ⟨G0, hG0, -, -⟩ := hl 0 ⟨le_rfl, hT⟩
    exact le_trans (norm_nonneg _) (velHess_norm_le hT hG0 ⟨le_rfl, hT⟩ 0)
  have hG : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
      pair_trans_integrableOn a ha (Finset.mem_Ioi.1 hj).ne))
  have hpt : ∀ t ∈ Icc 0 p.T, ‖∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceC p a g t i j‖ ≤
      A * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ := by
    intro t ht
    have hsum : A * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ =
        ∑ i, ∑ j ∈ Finset.Ioi i, A * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
      simp only [Finset.mul_sum]
    rw [hsum, Real.norm_eq_abs]
    exact memSum_abs_le (M t) (fun i j => pieceC p a g t i j)
      (fun i j => A * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖))
      (fun i j _ => pieceC_local_bound a ha hl ht i j)
      (fun i j => mul_nonneg hCs (mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _))
        ((StressChord.stressPsi_facts.2.1 _).1)) (norm_nonneg _)))
  have hmaj : IntegrableOn (fun t => A * ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) (Icc 0 p.T) :=
    hG.const_mul A
  have h1 := norm_integral_le_of_norm_le hmaj ((ae_restrict_mem measurableSet_Icc).mono hpt)
  rw [integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (transverse_budget p a ha) hCs
  rw [Real.norm_eq_abs] at h1
  linarith

/-- (RS16) `pieceD_bound` for `LocalScore`: `|∫ ∑ pieceD| ≤ A budgetW`. -/
theorem local_pieceD {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (M : ℝ → Finset (Fin n)) (hM : GrowingList p M) {A : ℝ} {g : ℝ × Phase → ℝ} (hl : LocalScore p A g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceD p a g t i j| ≤
      A * budgetW p a p.T := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ A := by
    obtain ⟨G0, hG0, -, -⟩ := hl 0 ⟨le_rfl, hT⟩
    exact le_trans (norm_nonneg _) (velHess_norm_le hT hG0 ⟨le_rfl, hT⟩ 0)
  obtain ⟨hWi, -, -⟩ := StressRest.budget_integrable p a ha
  have hpt : ∀ t ∈ Icc 0 p.T, ‖∑ i ∈ M t, ∑ j ∈ (M t).filter (fun j => i < j), pieceD p a g t i j‖ ≤
      A * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ := by
    intro t ht
    have hy : ∀ i j : Fin n, |pieceD p a g t i j| ≤
        A * (dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖) := by
      intro i j
      obtain ⟨G, hG, -, hvh⟩ := hl t ht
      have e : pieceD p a g t i j = pieceD p a G t i j := by
        unfold pieceD
        simp only [hvh]
      rw [e]
      unfold pieceD
      have hF : 0 ≤ dimForce p (relR a t i j) := dimForce_nonneg hlam (norm_nonneg _)
      have hs : stressPsi (relV a t i j) ≤ 1 := (StressChord.stressPsi_facts.2.1 _).2
      have habs := abs_XD_le (dimForce p (relR a t i j)) (stressPsi (relV a t i j)) hF hs
        (relN a t i j) (∫ u in Icc (0 : ℝ) 1, velHess G t (chordPt a t i j u) (relV a t i j))
        (relN_norm_le_one a t i j)
      refine habs.trans ?_
      exact fast_pointwise _ A hF hCs _ _ (velHess_integral_le a ha hG ht i j)
    rw [Real.norm_eq_abs]
    have hsum : A * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ =
        ∑ i, ∑ j ∈ Finset.Ioi i, A * (dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖) := by
      simp only [Finset.mul_sum]
    rw [hsum]
    exact memSum_abs_le (M t) (fun i j => pieceD p a g t i j)
      (fun i j => A * (dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖))
      (fun i j _ => hy i j)
      (fun i j => mul_nonneg hCs (mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _))
        (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))))
  have hmaj : IntegrableOn (fun t => A * ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖) (Icc 0 p.T) :=
    hWi.const_mul A
  have h1 := norm_integral_le_of_norm_le hmaj ((ae_restrict_mem measurableSet_Icc).mono hpt)
  rw [integral_const_mul] at h1
  have hB : ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ = budgetW p a p.T := rfl
  rw [hB, Real.norm_eq_abs] at h1
  exact h1

end RepulsiveChaos.StressRest
end
