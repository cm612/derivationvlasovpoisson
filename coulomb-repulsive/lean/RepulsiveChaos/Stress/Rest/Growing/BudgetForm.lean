module
public import RepulsiveChaos.Stress.Rest.Growing.MemberSplit
public import RepulsiveChaos.Stress.Rest.Growing.KDerivInt
public import RepulsiveChaos.Stress.Rest.Growing.Remainder
public import RepulsiveChaos.Stress.Rest.Growing.Bounds
public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Stress.Rest.Budgets

/-! # Growing work: the budget form of the signed growing work (blueprint G11).

The signed work `signedGrowingWork` splits pointwise (`pair_split_pointwise`) into four membership sums:
A (spatial, bounded by `growing_spatial_term`), K (scalar `dimForce * inner(relN,relV) * K`, bounded by the per-pair
transfer of `radial_ibp` and the hypothesis `G9`), C (transverse `ψ` part, bounded by `transverse_budget`) and
D (`(1-ψ)` part, bounded by `growing_fast_part`). `growing_work_budget_form_of` takes the conclusion of `G9`
as a hypothesis. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- The norm of the unit direction is at most one (it vanishes when `relR = 0`). -/
theorem norm_relN_le_one {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : ‖relN a t i j‖ ≤ 1 := by
  by_cases h : relR a t i j = 0
  · simp [relN, h]
  · exact (norm_relN_eq_one a t i j h).le

/-- Finite sums of a pair function over a membership set, bounded termwise. -/
theorem memSum_abs_le {n : ℕ} (M : Finset (Fin n)) (x y : Fin n → Fin n → ℝ)
    (hxy : ∀ i j, i < j → |x i j| ≤ y i j) (hy : ∀ i j, 0 ≤ y i j) :
    |∑ i ∈ M, ∑ j ∈ M.filter (fun j => i < j), x i j| ≤ ∑ i, ∑ j ∈ Finset.Ioi i, y i j := by
  rw [memSum_eq M x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hij : i < j := Finset.mem_Ioi.1 hj
  by_cases h : i ∈ M ∧ j ∈ M
  · simp [h, hxy i j hij]
  · simp [h, hy i j]

/-- A double sum over `Ioi` of a constant-bounded family is at most `n * (n * c)`. -/
theorem pairsum_const_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, i < j → |f i j| ≤ c) :
    |∑ i, ∑ j ∈ Finset.Ioi i, f i j| ≤ (n : ℝ) * ((n : ℝ) * c) := by
  have hinner : ∀ i : Fin n, |∑ j ∈ Finset.Ioi i, f i j| ≤ (n : ℝ) * c := by
    intro i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.Ioi i, |f i j| ≤ ∑ _j ∈ Finset.Ioi i, c :=
          Finset.sum_le_sum fun j hj => hf i j (Finset.mem_Ioi.1 hj)
      _ ≤ ∑ _j : Fin n, c :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hc)
      _ = (n : ℝ) * c := by simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j ∈ Finset.Ioi i, f i j| ≤ ∑ _i : Fin n, ((n : ℝ) * c) :=
        Finset.sum_le_sum fun i _ => hinner i
    _ = (n : ℝ) * ((n : ℝ) * c) := by simp

/-- Membership sums of pair functions integrate to the sum over pairs of the indicator integrals. -/
theorem memSum_integral_eq {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (x : Fin n → Fin n → ℝ → ℝ) (hx : ∀ i j, i < j → IntegrableOn (x i j) (Icc 0 p.T)) :
    ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), x i j t =
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator (x i j) t := by
  have hI : ∀ i j, i < j → IntegrableOn (fun t => (growingPairSet m p.T i j).indicator (x i j) t) (Icc 0 p.T) :=
    fun i j hij => (hx i j hij).indicator (growingPairSet_measurable hm i j)
  rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => memSum_eq_indicator x ht)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hI i j (Finset.mem_Ioi.1 hj)))]
  exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j hj => hI i j (Finset.mem_Ioi.1 hj)))

/-- The absolute value of a sum of indicator integrals is bounded by the integral of the sum of absolute values. -/
theorem pairsum_indicator_abs_le {n : ℕ} {T : ℝ} (S : Fin n → Fin n → Set ℝ) (hS : ∀ i j, MeasurableSet (S i j))
    (h : Fin n → Fin n → ℝ → ℝ) (hh : ∀ i j, i < j → IntegrableOn (h i j) (Icc 0 T)) :
    |∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 T, (S i j).indicator (h i j) t| ≤
      ∫ t in Icc 0 T, ∑ i, ∑ j ∈ Finset.Ioi i, |h i j t| := by
  have hI : ∀ i j, i < j → IntegrableOn (fun t => (S i j).indicator (h i j) t) (Icc 0 T) :=
    fun i j hij => (hh i j hij).indicator (hS i j)
  have hIa : ∀ i j, i < j → IntegrableOn (fun t => |(S i j).indicator (h i j) t|) (Icc 0 T) := by
    intro i j hij
    exact (hI i j hij).norm
  have hNa : ∀ i j, i < j → IntegrableOn (fun t => |h i j t|) (Icc 0 T) := by
    intro i j hij
    exact (hh i j hij).norm
  have h1 : |∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 T, (S i j).indicator (h i j) t| ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 T, |(S i j).indicator (h i j) t| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have := norm_integral_le_integral_norm ((S i j).indicator (h i j))
      (μ := volume.restrict (Icc 0 T))
    simpa [Real.norm_eq_abs] using this
  have h2 : ∑ i, ∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 T, |(S i j).indicator (h i j) t| =
      ∫ t in Icc 0 T, ∑ i, ∑ j ∈ Finset.Ioi i, |(S i j).indicator (h i j) t| := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
      hIa i j (Finset.mem_Ioi.1 hj)))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j hj =>
      hIa i j (Finset.mem_Ioi.1 hj))).symm)
  have hL : Integrable (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, |(S i j).indicator (h i j) t|) (volume.restrict (Icc 0 T)) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hIa i j (Finset.mem_Ioi.1 hj)))
  have hR : Integrable (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, |h i j t|) (volume.restrict (Icc 0 T)) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hNa i j (Finset.mem_Ioi.1 hj)))
  have h3 : ∫ t in Icc 0 T, ∑ i, ∑ j ∈ Finset.Ioi i, |(S i j).indicator (h i j) t| ≤
      ∫ t in Icc 0 T, ∑ i, ∑ j ∈ Finset.Ioi i, |h i j t| := by
    refine integral_mono hL hR (fun t => ?_)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases ht : t ∈ S i j
    · simp [ht]
    · simp [ht]
  exact h1.trans (h2.le.trans h3)

/-- Continuity of the pair integrand `dimForce * inner(relN,relV) * K` on `[0,T]`. -/
theorem XK_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK g a t i j) (Icc 0 p.T) := by
  have hF := (StressRest.budget_pair_cont p a ha i j hij).1
  have hV := (StressRest.budget_pair_cont p a ha i j hij).2.2.1
  have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x j)
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  exact (hF.mul (hN.inner hV)).mul (scalarK_continuousOn a ha g hg hij)

/-- Continuity of the pair integrand `θ'(relR) * inner(relN,relV) * K` on `[0,T]`. -/
theorem Y3_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) *
      scalarK g a t i j) (Icc 0 p.T) := by
  have hV := (StressRest.budget_pair_cont p a ha i j hij).2.2.1
  have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x j)
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  exact ((theta_pair_continuousOn a ha hij).mul (hN.inner hV)).mul (scalarK_continuousOn a ha g hg hij)

/-- Continuity of `ψ(relV)` on `[0,T]`. -/
theorem psi_relV_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {i j : Fin n}
    (hij : i ≠ j) : ContinuousOn (fun t => stressPsi (relV a t i j)) (Icc 0 p.T) :=
  StressChord.stressPsi_facts.1.continuous.comp_continuousOn (StressRest.budget_pair_cont p a ha i j hij).2.2.1

/-- Continuity of the transverse pair integrand `dimForce * ψ * ∫ inner(relN, velHess perpV)` on `[0,T]`. -/
theorem XC_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j) * stressPsi (relV a t i j) *
      (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))))
      (Icc 0 p.T) :=
  ((StressRest.budget_pair_cont p a ha i j hij).1.mul (psi_relV_continuousOn a ha hij)).mul
    (pair_perp_continuousOn a ha hH hij)

/-- Continuity of the tangential pair integrand `dimForce * (1-ψ) * inner(relN, ∫ velHess relV)` on `[0,T]`. -/
theorem XD_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)))
      (Icc 0 p.T) := by
  have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x j)
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  have hψ := psi_relV_continuousOn a ha hij
  exact ((StressRest.budget_pair_cont p a ha i j hij).1.mul (ContinuousOn.sub continuousOn_const hψ)).mul
    (hN.inner (pair_vel_continuousOn a ha hH i j))

/-- Continuity of the majorant `dimForce * (1-ψ) * ‖∫ velHess relV‖` on `[0,T]`. -/
theorem YD_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a)
    {g : ℝ × Phase → ℝ} (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖) (Icc 0 p.T) :=
  ((StressRest.budget_pair_cont p a ha i j hij).1.mul (ContinuousOn.sub continuousOn_const
    (psi_relV_continuousOn a ha hij))).mul (pair_vel_continuousOn a ha hH i j).norm

/-- Pointwise bound `‖inner(N, velHess z w)‖ ≤ Cs ‖w‖` for a unit `N`, at a time in `[0,T]`. -/
theorem norm_inner_velHess_le {p : StressParams} (hT : 0 ≤ p.T) {Cs : ℝ} {g : ℝ × Phase → ℝ}
    (hg : StressScore p Cs g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (N : Pos) (hN : ‖N‖ ≤ 1) (z : Phase) (w : Pos) :
    ‖inner ℝ N (velHess g t z w)‖ ≤ Cs * ‖w‖ := by
  calc ‖inner ℝ N (velHess g t z w)‖ ≤ ‖N‖ * ‖velHess g t z w‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖velHess g t z w‖ := mul_le_mul_of_nonneg_right hN (norm_nonneg _)
    _ ≤ 1 * (‖velHess g t z‖ * ‖w‖) := mul_le_mul_of_nonneg_left ((velHess g t z).le_opNorm w) zero_le_one
    _ ≤ Cs * ‖w‖ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (velHess_norm_le hT hg ht z) (norm_nonneg w)

/-- Transverse pair bound: `|dimForce * ψ * ∫_u inner(relN, velHess perpV)| ≤ Cs * (dimForce * ψ * ‖perpV‖)`. -/
theorem XC_abs_le {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |dimForce p (relR a t i j) * stressPsi (relV a t i j) *
      (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))| ≤
      Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hF : 0 ≤ dimForce p (relR a t i j) :=
    dimForce_nonneg (ha.valid.2.2.2.2.2.2.2.1).le (norm_nonneg _)
  have hψ0 : 0 ≤ stressPsi (relV a t i j) := (StressChord.stressPsi_facts.2.1 _).1
  have hN : ‖relN a t i j‖ ≤ 1 := norm_relN_le_one a t i j
  have hI : ‖∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))‖ ≤
      Cs * ‖perpV a t i j‖ := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0:ℝ) 1)
      (f := fun u => inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))
      (C := Cs * ‖perpV a t i j‖) measure_Icc_lt_top
      (fun u _ => norm_inner_velHess_le hT hg ht _ hN _ _)
    have h1 : volume.real (Icc (0:ℝ) 1) = 1 := by simp
    rw [h1, mul_one] at h
    exact h
  rw [Real.norm_eq_abs] at hI
  rw [abs_mul, abs_of_nonneg (mul_nonneg hF hψ0)]
  calc dimForce p (relR a t i j) * stressPsi (relV a t i j) * |∫ u in Icc (0:ℝ) 1,
          inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))|
      ≤ dimForce p (relR a t i j) * stressPsi (relV a t i j) * (Cs * ‖perpV a t i j‖) :=
        mul_le_mul_of_nonneg_left hI (mul_nonneg hF hψ0)
    _ = Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by ring

/-- Tangential pair bound: `|F * (1-s) * inner N Y| ≤ F * (1-s) * ‖Y‖` for a unit `N`. -/
theorem abs_XD_le (F s : ℝ) (hF : 0 ≤ F) (hs : s ≤ 1) (N Y : Pos) (hN : ‖N‖ ≤ 1) :
    |F * (1 - s) * inner ℝ N Y| ≤ F * (1 - s) * ‖Y‖ := by
  have h1 : 0 ≤ F * (1 - s) := mul_nonneg hF (by linarith)
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm N Y).trans (mul_le_of_le_one_left (norm_nonneg _) hN)) h1

/-- Per-pair transfer, for all pairs (`E = 0` on the diagonal, where the statement is vacuous). -/
theorem pair_transfer_all {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (i j : Fin n) :
    ∃ E : ℝ, |E| ≤ 24 * ProfileFamily.Cg * p.lam * Cs ∧ (i ≠ j →
      ∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) t =
        E + (∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) t) +
        (corrC0 p) * p.lam * (∫ t in Icc 0 p.T, (growingPairSet m p.T i j).indicator
          (fun t => deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) t)) := by
  by_cases hij : i = j
  · refine ⟨0, ?_, fun h => absurd hij h⟩
    rw [abs_zero]
    have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
    have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le ha.valid.2.2.1 hg ⟨le_rfl, ha.valid.2.2.1⟩ 0)
    have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hlam) hCs
  · obtain ⟨E, hE, hEq⟩ := pair_transfer a ha hg hm hij
    exact ⟨E, hE, fun _ => hEq⟩

/-- Integral of a four-term decomposition. -/
theorem integral_four_congr {F f g h k : ℝ → ℝ} {s : Set ℝ} (hF : ∀ t, F t = f t + g t + h t + k t)
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hh : IntegrableOn h s) (hk : IntegrableOn k s) :
    ∫ t in s, F t = (∫ t in s, f t) + (∫ t in s, g t) + (∫ t in s, h t) + (∫ t in s, k t) := by
  have e : ∫ t in s, F t = ∫ t in s, (f t + g t + h t + k t) := by
    congr 1
    funext t
    exact hF t
  calc ∫ t in s, F t = ∫ t in s, (f t + g t + h t + k t) := e
    _ = (∫ t in s, (f t + g t + h t)) + (∫ t in s, k t) :=
        integral_add (Integrable.add (Integrable.add hf hg) hh) hk
    _ = ((∫ t in s, (f t + g t)) + (∫ t in s, h t)) + (∫ t in s, k t) := by
        congr 1
        exact integral_add (Integrable.add hf hg) hh
    _ = ((∫ t in s, f t) + (∫ t in s, g t) + (∫ t in s, h t)) + (∫ t in s, k t) := by
        congr 2
        exact integral_add hf hg

/-- Final arithmetic of the four pieces. -/
theorem final_arith (a b c d Cs X C8 C9 Cg : ℝ) (hCs : 0 ≤ Cs) (hX : 0 ≤ X) (hC8 : 0 ≤ C8) (hC9 : 0 ≤ C9)
    (hCg : 1 ≤ Cg)
    (ha : |a| ≤ Cg * (Cs * X)) (hb : |b| ≤ 24 * Cg * (Cs * X) + C8 * (Cs * X) + C9 * (Cs * X))
    (hc : |c| ≤ Cs * X) (hd : |d| ≤ Cs * X) :
    |a + b + c + d| ≤ Cg * (27 + C8 + C9) * (1 + Cs) * X := by
  have h1 := abs_add_three a b c
  have h2 := abs_add_le (a + b + c) d
  have e : Cg * (27 + C8 + C9) * (1 + Cs) * X =
      Cg * (27 * X + 27 * (Cs * X) + C8 * X + C8 * (Cs * X) + C9 * X + C9 * (Cs * X)) := by ring
  rw [e]
  have n1 : 0 ≤ C8 * X := mul_nonneg hC8 hX
  have n2 : 0 ≤ C9 * X := mul_nonneg hC9 hX
  have n3 : 0 ≤ Cs * X := mul_nonneg hCs hX
  have n4 : 0 ≤ C8 * (Cs * X) := mul_nonneg hC8 n3
  have n5 : 0 ≤ C9 * (Cs * X) := mul_nonneg hC9 n3
  have g := sub_nonneg.2 hCg
  nlinarith [mul_nonneg g hX, mul_nonneg g n1, mul_nonneg g n2, mul_nonneg g n3, mul_nonneg g n4,
    mul_nonneg g n5]

/-- Transverse piece of the signed work: `|∫ C| ≤ Cs (budgetT + budgetW)`. -/
theorem pieceC_bound {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) :
    |∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        dimForce p (relR a t i j) * stressPsi (relV a t i j) *
          (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))| ≤
      Cs * (budgetT p a p.T + budgetW p a p.T) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl, hT⟩ 0)
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hG : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
      pair_trans_integrableOn a ha (Finset.mem_Ioi.1 hj).ne))
  have hi : IntegrableOn (fun t => ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
      dimForce p (relR a t i j) * stressPsi (relV a t i j) *
        (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))))
      (Icc 0 p.T) :=
    memSum_integrableOn hm (fun i j t => dimForce p (relR a t i j) * stressPsi (relV a t i j) *
        (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))))
      (fun i j hij => XC_continuousOn a ha hg.2.2.1 hij.ne)
  have hpt : ∀ t ∈ Icc 0 p.T, ‖∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        dimForce p (relR a t i j) * stressPsi (relV a t i j) *
          (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))‖ ≤
      Cs * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ := by
    intro t ht
    have hsum : Cs * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ =
        ∑ i, ∑ j ∈ Finset.Ioi i, Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖) := by
      simp only [Finset.mul_sum]
    rw [hsum, Real.norm_eq_abs]
    exact memSum_abs_le (m t) (fun i j => dimForce p (relR a t i j) * stressPsi (relV a t i j) *
        (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))))
      (fun i j => Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖))
      (fun i j _ => XC_abs_le a ha hg ht i j)
      (fun i j => mul_nonneg hCs (mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _))
        ((StressChord.stressPsi_facts.2.1 _).1)) (norm_nonneg _)))
  have h1 := setIntegral_mono_on hi.norm (hG.const_mul Cs) measurableSet_Icc (fun t ht => hpt t ht)
  have h2 := norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 p.T))
    (fun t => ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        dimForce p (relR a t i j) * stressPsi (relV a t i j) *
          (∫ u in Icc (0:ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))))
  have h3 := integral_const_mul (μ := volume.restrict (Icc 0 p.T)) Cs
    (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)
  have h4 := mul_le_mul_of_nonneg_left (transverse_budget p a ha) hCs
  rw [Real.norm_eq_abs] at h2
  linarith

/-- Tangential piece of the signed work: `|∫ D| ≤ Cs budgetW`. -/
theorem pieceD_bound {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) :
    |∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
          inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j))| ≤
      Cs * budgetW p a p.T := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl, hT⟩ 0)
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hYD : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i,
      dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        ‖∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
      (YD_continuousOn a ha hg.2.2.1 (Finset.mem_Ioi.1 hj).ne).integrableOn_compact isCompact_Icc))
  have hi : IntegrableOn (fun t => ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
      dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)))
      (Icc 0 p.T) :=
    memSum_integrableOn hm (fun i j t => dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)))
      (fun i j hij => XD_continuousOn a ha hg.2.2.1 hij.ne)
  have hpt : ∀ t, ‖∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
          inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j))‖ ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        ‖∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ := by
    intro t
    rw [Real.norm_eq_abs]
    exact memSum_abs_le (m t) (fun i j => dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)))
      (fun i j => dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        ‖∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖)
      (fun i j _ => abs_XD_le (dimForce p (relR a t i j)) (stressPsi (relV a t i j))
        (dimForce_nonneg hlam (norm_nonneg _)) ((StressChord.stressPsi_facts.2.1 _).2)
        (relN a t i j) _ (norm_relN_le_one a t i j))
      (fun i j => mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _))
        (sub_nonneg.2 ((StressChord.stressPsi_facts.2.1 _).2))) (norm_nonneg _))
  have h1 := setIntegral_mono_on hi.norm hYD measurableSet_Icc (fun t _ => hpt t)
  have h2 := norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 p.T))
    (fun t => ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
          inner ℝ (relN a t i j) (∫ u in Icc (0:ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)))
  have h4 := growing_fast_part p a ha g hg
  rw [Real.norm_eq_abs] at h2
  linarith

/-- `c(r) K'` is integrable on `[0,T]` for a pair `i ≠ j` (the signed integrand, not only its absolute value). -/
theorem cKd_integrableOn' {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j) (Icc 0 p.T) := by
  have hcC : ContDiffOn ℝ 1 (correctionC p 1) (Ioi 0) := (correction_primitive_facts p 1 ha.valid one_pos).1
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) :=
    ((ha.continuous_x i).sub (ha.continuous_x j)).norm
  have hc : ContinuousOn (fun t => correctionC p 1 (relR a t i j)) (Icc 0 p.T) :=
    hcC.continuousOn.comp hR (fun t ht => ha.distinct t ht i j hij)
  have hmeas : AEStronglyMeasurable (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j)
      (volume.restrict (Icc 0 p.T)) :=
    (hc.aestronglyMeasurable measurableSet_Icc).mul (scalarKDeriv_aesm a ha g hg i j hij)
  exact (cKd_integrableOn a ha hg hij).mono' hmeas
    (Filter.Eventually.of_forall fun t => by simp [Real.norm_eq_abs])

/-- Splitting a pair sum along a per-pair identity `P1 = E + P2 + κ P3`. -/
theorem pairsum_split {n : ℕ} (E P2 P3 P1 : Fin n → Fin n → ℝ) (κ : ℝ)
    (h : ∀ i j, i ≠ j → P1 i j = E i j + P2 i j + κ * P3 i j) :
    ∑ i, ∑ j ∈ Finset.Ioi i, P1 i j = (∑ i, ∑ j ∈ Finset.Ioi i, E i j) + (∑ i, ∑ j ∈ Finset.Ioi i, P2 i j) +
      κ * ∑ i, ∑ j ∈ Finset.Ioi i, P3 i j := by
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => h i j (Finset.mem_Ioi.1 hj).ne))]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- (G11) Budget form of the signed growing work, with the conclusion of G9 as hypothesis `hG9`. -/
theorem growing_work_budget_form_of (sigma B : ℝ) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hG9 : ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ),
      StressScore p Cs g →
      |(corrC0 p) * p.lam * ∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j),
        deriv stressTheta (relR a t i j) * inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j| ≤
      C * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
        p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.extBound = B →
      StressData p a → ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ {Cs : ℝ} (g : ℝ × Phase → ℝ),
      StressScore p Cs g →
      |signedGrowingWork p a m g| ≤
        C * (1 + Cs) * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
          p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) := by
  obtain ⟨C9, hC9, hG9'⟩ := hG9
  obtain ⟨C8, hC8, hG8'⟩ := radial_remainder_budget sigma B hsigma hsigma' hB
  refine ⟨ProfileFamily.Cg * (27 + C8 + C9), mul_pos (by linarith [ProfileFamily.one_le]) (by linarith), ?_⟩
  intro n p a hσ hBx ha m hm Cs g hg
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl, hT⟩ 0)
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hnk : (n:ℝ) ≤ p.k := Nat.cast_le.2 ha.count
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a ha
  obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T ⟨hT, le_rfl⟩
  have hexc : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
  have hlk : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  have hlB : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
    mul_nonneg hlam (add_nonneg hBn (mul_nonneg hk0 hEn))
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; linarith
  have hX8 : p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) ≤ X := by rw [hX]; linarith
  have hbTW : budgetT p a p.T + budgetW p a p.T ≤ X := by rw [hX]; linarith
  have hbW : budgetW p a p.T ≤ X := by rw [hX]; linarith
  have hlkX : p.lam * (p.k : ℝ) ^ 2 ≤ X := by rw [hX]; linarith
  have hG8X : C8 * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T)) ≤ C8 * (Cs * X) :=
    calc _ ≤ C8 * Cs * X := mul_le_mul_of_nonneg_left hX8 (mul_nonneg hC8.le hCs)
      _ = C8 * (Cs * X) := by ring
  have hG9X : C9 * Cs * (p.lam * (p.k : ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal) ≤ C9 * (Cs * X) := by
    rw [hX]
    apply le_of_eq
    ring
  rw [← hX]
  have hgC : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2) := hg.2.1
  have hHC : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) := hg.2.2.1
  choose E hE hEq using fun i j => pair_transfer_all a ha hg hm i j
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have hc0 : 0 ≤ 24 * ProfileFamily.Cg * p.lam * Cs := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCg0) hlam) hCs
  have hEX : (n:ℝ) * ((n:ℝ) * (24 * ProfileFamily.Cg * p.lam * Cs)) ≤ 24 * ProfileFamily.Cg * (Cs * X) := by
    have hnn2 : (n:ℝ) * n ≤ (p.k:ℝ) * p.k := mul_le_mul hnk hnk hn0 hk0
    calc (n:ℝ) * ((n:ℝ) * (24 * ProfileFamily.Cg * p.lam * Cs)) = ((n:ℝ) * n) * (24 * ProfileFamily.Cg * p.lam * Cs) := by ring
      _ ≤ ((p.k:ℝ) * p.k) * (24 * ProfileFamily.Cg * p.lam * Cs) := mul_le_mul_of_nonneg_right hnn2 hc0
      _ = 24 * ProfileFamily.Cg * (Cs * (p.lam * (p.k:ℝ) ^ 2)) := by ring
      _ ≤ 24 * ProfileFamily.Cg * (Cs * X) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlkX hCs) (by positivity)
  have hfun : ∀ t : ℝ, (∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
      inner ℝ (relN a t i j) (velGrad g t (a.x t i, a.v t i) - velGrad g t (a.x t j, a.v t j))) =
      (∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
        inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ
          (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j)) (relX a t i j))) +
      (∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
        inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) +
      (∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) * stressPsi (relV a t i j) *
        (∫ u in Icc (0 : ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j)))) +
      (∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j))) := by
    intro t
    simp only [pair_split_pointwise p a hgC hHC t, Finset.sum_add_distrib]
  have iA := memSum_integrableOn hm (fun i j t => dimForce p (relR a t i j) *
      inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ
        (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j)) (relX a t i j)))
    (fun i j hij => pair_spatial_continuousOn a ha hgC hij.ne)
  have iK := memSum_integrableOn hm (fun i j t => dimForce p (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j)
    (fun i j hij => XK_continuousOn a ha hg hij.ne)
  have iC := memSum_integrableOn hm (fun i j t => dimForce p (relR a t i j) * stressPsi (relV a t i j) *
      (∫ u in Icc (0 : ℝ) 1, inner ℝ (relN a t i j) (velHess g t (chordPt a t i j u) (perpV a t i j))))
    (fun i j hij => XC_continuousOn a ha hHC hij.ne)
  have iD := memSum_integrableOn hm (fun i j t => dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)))
    (fun i j hij => XD_continuousOn a ha hHC hij.ne)
  have hXKc : ∀ i j : Fin n, i < j → IntegrableOn (fun t => dimForce p (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc 0 p.T) :=
    fun i j hij => (XK_continuousOn a ha hg hij.ne).integrableOn_compact isCompact_Icc
  have hY3c : ∀ i j : Fin n, i < j → IntegrableOn (fun t => deriv stressTheta (relR a t i j) *
      inner ℝ (relN a t i j) (relV a t i j) * scalarK g a t i j) (Icc 0 p.T) :=
    fun i j hij => (Y3_continuousOn a ha hg hij.ne).integrableOn_compact isCompact_Icc
  unfold signedGrowingWork
  rw [integral_four_congr hfun iA iK iC iD]
  refine final_arith _ _ _ _ Cs X C8 C9 ProfileFamily.Cg hCs hX0 hC8.le hC9.le ProfileFamily.one_le ?_ ?_ ?_ ?_
  · refine (growing_spatial_term p a ha m hm g hg).trans ?_
    calc Cs * ProfileFamily.Cg * p.lam * (p.k : ℝ) ^ 2 = ProfileFamily.Cg * (Cs * (p.lam * (p.k : ℝ) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlkX hCs) (zero_le_one.trans ProfileFamily.one_le)
  · rw [memSum_integral_eq hm _ hXKc]
    rw [pairsum_split _ _ _ _ _ (fun i j hij => hEq i j hij)]
    refine (abs_add_three _ _ _).trans ?_
    have hEb := (pairsum_const_le hc0 E (fun i j _ => hE i j)).trans hEX
    have hP2b := (pairsum_indicator_abs_le (fun i j => growingPairSet m p.T i j)
      (fun i j => growingPairSet_measurable hm i j)
      (fun i j t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j)
      (fun i j hij => cKd_integrableOn' a ha hg hij.ne)).trans ((hG8' p a hσ hBx ha g hg).trans hG8X)
    have hY3b := hG9' p a hσ hBx ha m hm g hg
    rw [memSum_integral_eq hm _ hY3c] at hY3b
    have hY3b' := hY3b.trans hG9X
    linarith [hEb, hP2b, hY3b']
  · refine (pieceC_bound a ha hg hm).trans ?_
    exact mul_le_mul_of_nonneg_left hbTW hCs
  · refine (pieceD_bound a ha hg hm).trans ?_
    exact mul_le_mul_of_nonneg_left hbW hCs

end RepulsiveChaos
