module

public import VPFPChaos.Infra.Dynkin.Remainder
public import VPFPChaos.Infra.Wiener.MaxBound

/-!
# The straddling step (D8e)

Blueprint `harness/blueprint/DYNKIN.md`, section D8e.

On the step that contains the stopping time `ζ`, the one-step remainder `stepRem` is bounded
pathwise by `c₁ h + c₂ ε + c₃ ε²`, where `ε` is a modulus of continuity of the noise on the
step.  At most one step straddles `ζ`, and the modulus tends to `0`, so the straddle contributions
tend to `0` pathwise.  Dominated convergence, with the dominator built from the oscillation
moments of the Wiener measure, gives `sum_strad_tendsto`.

Main declarations: `integrable_osc_path`, `pos_increment`, `vel_increment`, `stepRem_strad_le`,
`sum_strad_le_one`, `sum_strad_tendsto`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U]

/-- Under `Pr`, the law of the `j`-th path is the Wiener measure `W`, so an integrable function
of a path transfers to an integrable function on the product space. -/
theorem integrable_eval_path {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    {f : C(ℝ≥0, Pos) → ℝ} (hf : Measurable f) (hfI : Integrable f W) (j : Fin N) :
    Integrable (fun p : Samp U N => f (p.2 j)) (Pr ν W) := by
  have hmp : MeasurePreserving (fun p : Samp U N => p.2 j) (Pr ν W) W :=
    (measurePreserving_eval (fun _ : Fin N => W) j).comp measurePreserving_snd
  exact (hmp.integrable_comp hf.aestronglyMeasurable).2 hfI

/-- The oscillation of the `j`-th path has all moments under `Pr`: `oscSup^2` is integrable. -/
theorem integrable_osc_sq {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (a h : ℝ≥0) (j : Fin N) :
    Integrable (fun p : Samp U N => oscSup a h (p.2 j) ^ 2) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  obtain ⟨_, _, hI⟩ := wiener_osc_moment hW 2 (by norm_num)
  have h2 := (hI a h).1
  simp only [Real.rpow_two] at h2
  exact integrable_eval_path (f := fun w => oscSup a h w ^ 2) ((measurable_oscSup a h).pow_const 2)
    h2 j

/-- The oscillation of the `j`-th path is integrable under `Pr`. -/
theorem integrable_osc_path {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (a h : ℝ≥0) (j : Fin N) :
    Integrable (fun p : Samp U N => oscSup a h (p.2 j)) (Pr ν W) := by
  have := hW.isProbabilityMeasure
  obtain ⟨_, _, hI⟩ := wiener_osc_moment hW 1 le_rfl
  have h1 := (hI a h).1
  simp only [Real.rpow_one] at h1
  exact integrable_eval_path (f := fun w => oscSup a h w) (measurable_oscSup a h) h1 j

/-- Measurability of the live set `{u | live ζ u}` in the real time variable. -/
theorem measurableSet_live (ζ : ℝ≥0∞) : MeasurableSet {u : ℝ | live ζ u} :=
  measurableSet_lt (Measurable.coe_nnreal_ennreal measurable_real_toNNReal) measurable_const

open Classical in
/-- Position increment over `[t0, t1]`: the live integrand is bounded by `M`. -/
theorem pos_increment {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (p : Samp U N) (i : Fin k)
    (hp : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).1 = (Z 0 p j).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p j).2 else 0))
    {t0 t1 : ℝ≥0} (h01 : t0 ≤ t1) :
    ‖(Z t1 p i).1 - (Z t0 p i).1‖ ≤ M * ((t1 : ℝ) - t0) := by
  have hmeas : Measurable (fun u : ℝ => if live (ζ p) u then (Z u.toNNReal p i).2 else 0) :=
    Measurable.ite (measurableSet_live (ζ p))
      ((meas_vel hS p i)) measurable_const
  have hint : ∀ t : ℝ≥0, IntervalIntegrable
      (fun u : ℝ => if live (ζ p) u then (Z u.toNNReal p i).2 else 0) volume 0 (t : ℝ) :=
    fun t => intervalIntegrable_of_bdd hmeas (NNReal.coe_nonneg t) (fun u _ => by
      split_ifs with hl
      · exact hS.v_bdd p _ i hl
      · simp [hS.M_nonneg])
  have hf : ∀ u : ℝ, ‖(if live (ζ p) u then (Z u.toNNReal p i).2 else 0)‖ ≤ M := by
    intro u
    split_ifs with hl
    · exact hS.v_bdd p _ i hl
    · simp [hS.M_nonneg]
  rw [hp t1 i, hp t0 i, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hint t1) (hint t0)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t0 : ℝ)) (b := (t1 : ℝ))
    (C := M) (f := fun u : ℝ => (if live (ζ p) u then (Z u.toNNReal p i).2 else 0))
    (fun u _ => hf u)
  rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h01))] at h
  exact h

open Classical in
/-- Velocity increment over `[t0, t1]`: the drift part and the noise between the stopped times. -/
theorem vel_increment {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (p : Samp U N) (i : Fin k)
    (hp : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).2 = (Z 0 p j).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p j else 0)) +
      Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk j) (stopT (ζ p) t) - p.2 (Fin.castLE hk j) 0))
    {t0 t1 : ℝ≥0} :
    (Z t1 p i).2 - (Z t0 p i).2 =
      (∫ u in (t0 : ℝ)..(t1 : ℝ), (if live (ζ p) u then b u.toNNReal p i else 0)) +
        Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (stopT (ζ p) t1)
          - p.2 (Fin.castLE hk i) (stopT (ζ p) t0)) := by
  have hmeas : Measurable (fun u : ℝ => if live (ζ p) u then b u.toNNReal p i else 0) :=
    Measurable.ite (measurableSet_live (ζ p)) (meas_drift hS p i) measurable_const
  have hint : ∀ t : ℝ≥0, IntervalIntegrable
      (fun u : ℝ => if live (ζ p) u then b u.toNNReal p i else 0) volume 0 (t : ℝ) :=
    fun t => intervalIntegrable_of_bdd hmeas (NNReal.coe_nonneg t) (fun u _ => by
      split_ifs with hl
      · exact hS.b_bdd p _ i hl
      · simp [hS.C_nonneg])
  have hI := intervalIntegral.integral_interval_sub_left (hint t1) (hint t0)
  rw [hp t1 i, hp t0 i, ← hI]
  simp only [smul_sub]
  abel

/-- Bound of the step polynomial in terms of the drift, the step length and the noise. -/
theorem stepPoly_le {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (hK : 0 ≤ K)
    (z : Fin k → Phase) (β : Fin k → Pos) {h M C : ℝ} (Wn : Fin k → Pos) (hh : 0 ≤ h)
    (hz : ∀ i, ‖(z i).2‖ ≤ M) (hβ : ∀ i, ‖β i‖ ≤ C) :
    |stepPoly ψ z β h Wn| ≤
      K * ((k : ℝ) * h * (M + C) + ∑ i, ‖Wn i‖) + K / 2 * (∑ i, ‖Wn i‖) ^ 2 := by
  have hN0 : 0 ≤ ∑ i, ‖Wn i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have h1 : |fderiv ℝ ψ z (liftPV (fun i => h • (z i).2) (fun i => h • β i + Wn i))|
      ≤ K * ((k : ℝ) * h * (M + C) + ∑ i, ‖Wn i‖) := by
    refine (abs_fderiv_le hψ _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    refine (norm_liftPV_le_sum _ _).trans ?_
    have hterm : ∀ i, ‖h • (z i).2‖ + ‖h • β i + Wn i‖ ≤ h * (M + C) + ‖Wn i‖ := by
      intro i
      rw [norm_smul, Real.norm_of_nonneg hh]
      have e1 : h * ‖(z i).2‖ ≤ h * M := mul_le_mul_of_nonneg_left (hz i) hh
      have e2 : ‖h • β i + Wn i‖ ≤ h * C + ‖Wn i‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hh]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hβ i) hh) _
      nlinarith
    calc ∑ i, (‖h • (z i).2‖ + ‖h • β i + Wn i‖)
        ≤ ∑ i, (h * (M + C) + ‖Wn i‖) := Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ) * h * (M + C) + ∑ i, ‖Wn i‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hx : ‖liftPV (0 : Fin k → Pos) Wn‖ ≤ ∑ i, ‖Wn i‖ := by
    refine (norm_liftPV_le_sum _ _).trans (le_of_eq ?_)
    simp
  have h2 : |(1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ z ![liftPV 0 Wn, liftPV 0 Wn]|
      ≤ K / 2 * (∑ i, ‖Wn i‖) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hi := abs_iter2_le hψ z (liftPV 0 Wn) (liftPV 0 Wn)
    have hxx : ‖liftPV (0 : Fin k → Pos) Wn‖ * ‖liftPV (0 : Fin k → Pos) Wn‖
        ≤ (∑ i, ‖Wn i‖) * (∑ i, ‖Wn i‖) :=
      mul_le_mul hx hx (norm_nonneg _) hN0
    have hK2 : K * ‖liftPV (0 : Fin k → Pos) Wn‖ * ‖liftPV (0 : Fin k → Pos) Wn‖
        ≤ K * ((∑ i, ‖Wn i‖) * (∑ i, ‖Wn i‖)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hxx hK
    calc 1 / 2 * |iteratedFDeriv ℝ 2 ψ z ![liftPV 0 Wn, liftPV 0 Wn]|
        ≤ 1 / 2 * (K * ‖liftPV (0 : Fin k → Pos) Wn‖ * ‖liftPV (0 : Fin k → Pos) Wn‖) :=
          mul_le_mul_of_nonneg_left hi (by norm_num)
      _ ≤ 1 / 2 * (K * ((∑ i, ‖Wn i‖) * (∑ i, ‖Wn i‖))) :=
          mul_le_mul_of_nonneg_left hK2 (by norm_num)
      _ = K / 2 * (∑ i, ‖Wn i‖) ^ 2 := by ring
  unfold stepPoly
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `ψ` is Lipschitz with constant `K`. -/
theorem psi_lip {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (x y : Fin k → Phase) :
    ‖ψ y - ψ x‖ ≤ K * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hψ.contDiff.differentiable (by norm_num)).differentiableAt)
    (fun z _ => hψ.bound1 z) convex_univ (Set.mem_univ x) (Set.mem_univ y)

open Classical in
/-- The one-step remainder on a straddling step is bounded pathwise by `c₁ h + c₂ ε + c₃ ε²`, where
`ε` bounds the oscillation of each path over the pairs of points of `[s, t]` at distance `≤ h`. -/
theorem stepRem_strad_le {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (p : Samp U N)
    (hp1 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).1 = (Z 0 p j).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p j).2 else 0))
    (hp2 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).2 = (Z 0 p j).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p j else 0)) +
      Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk j) (stopT (ζ p) t) - p.2 (Fin.castLE hk j) 0))
    {s t : ℝ≥0} (hst : s ≤ t) {n m : ℕ} (hn : 0 < n) (hm : m < n)
    (hstr : stradStep ζ s t n m p) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (j : Fin k) (u v : ℝ≥0), s ≤ u → u ≤ t → s ≤ v → v ≤ t →
      u ≤ v + (t - s) / n → v ≤ u + (t - s) / n →
      ‖p.2 (Fin.castLE hk j) u - p.2 (Fin.castLE hk j) v‖ ≤ ε) :
    |stepRem hk σ ζ Z b (ψ := ψ) s t n m p|
      ≤ K * (1 + k) * (M + C) * (((t - s) / n : ℝ≥0) : ℝ)
        + K * (1 + k) * Real.sqrt (2 * σ) * ε
        + K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * ε ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hM := hS.M_nonneg
  have hC := hS.C_nonneg
  have hs2 : 0 ≤ Real.sqrt (2 * σ) := Real.sqrt_nonneg _
  have hh0 : (0 : ℝ) ≤ (((t - s) / n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hmb0 := mesh_bounds hst hn (m := m) hm.le
  have hmb1 := mesh_bounds hst hn (m := m + 1) hm
  have hmesh : mesh s t n (m + 1) = mesh s t n m + (t - s) / n := mesh_succ_gen s t n m
  have hmesh_le : mesh s t n m ≤ mesh s t n (m + 1) := by rw [hmesh]; exact le_self_add
  have hd : ((mesh s t n (m + 1) : ℝ≥0) : ℝ) - ((mesh s t n m : ℝ≥0) : ℝ)
      = (((t - s) / n : ℝ≥0) : ℝ) := by
    rw [hmesh, NNReal.coe_add, add_sub_cancel_left]
  obtain ⟨hgate, hζ1⟩ := hstr
  have hfin : ζ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hζ1
  have hζe : (((ζ p).toNNReal : ℝ≥0) : ℝ≥0∞) = ζ p := ENNReal.coe_toNNReal hfin
  have hz1 : mesh s t n m ≤ (ζ p).toNNReal := by
    have : ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < (((ζ p).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [hζe]; exact hgate
    exact (ENNReal.coe_lt_coe.1 this).le
  have hz2 : (ζ p).toNNReal ≤ mesh s t n (m + 1) := by
    have : (((ζ p).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) := by
      rw [hζe]; exact hζ1
    exact ENNReal.coe_le_coe.1 this
  have hstop1 : stopT (ζ p) (mesh s t n (m + 1)) = (ζ p).toNNReal := by
    unfold stopT
    rw [min_eq_right hζ1]
  have hstop0 : stopT (ζ p) (mesh s t n m) = mesh s t n m := by
    unfold stopT
    rw [min_eq_left hgate.le, ENNReal.toNNReal_coe]
  -- the noise on the step
  have hWn : ∀ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖
      ≤ Real.sqrt (2 * σ) * ε := by
    intro j
    unfold noiseVec incr
    rw [norm_smul, Real.norm_of_nonneg hs2, ← hmesh]
    refine mul_le_mul_of_nonneg_left (hε j _ _ hmb1.1 hmb1.2 hmb0.1 hmb0.2 ?_ ?_) hs2
    · exact hmesh.le
    · rw [hmesh]
      exact le_self_add.trans le_self_add
  -- the velocity on the step
  have hvel : ∀ j : Fin k, ‖(Z (mesh s t n (m + 1)) p j).2 - (Z (mesh s t n m) p j).2‖
      ≤ C * (((t - s) / n : ℝ≥0) : ℝ) + Real.sqrt (2 * σ) * ε := by
    intro j
    rw [vel_increment hS p j hp2, hstop1, hstop0]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (mesh s t n m : ℝ))
        (b := (mesh s t n (m + 1) : ℝ)) (C := C)
        (f := fun u : ℝ => if live (ζ p) u then b u.toNNReal p j else 0)
        (fun u _ => by
          split_ifs with hl
          · exact hS.b_bdd p _ j hl
          · simp [hS.C_nonneg])
      rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hmesh_le)), hd] at hI
      exact hI
    · rw [norm_smul, Real.norm_of_nonneg hs2]
      refine mul_le_mul_of_nonneg_left (hε j _ _ ((hmb0.1).trans hz1) (hz2.trans hmb1.2)
        hmb0.1 hmb0.2 ?_ ?_) hs2
      · exact hz2.trans hmesh.le
      · exact hz1.trans le_self_add
  have hpos : ∀ j : Fin k, ‖(Z (mesh s t n (m + 1)) p j).1 - (Z (mesh s t n m) p j).1‖
      ≤ M * (((t - s) / n : ℝ≥0) : ℝ) := by
    intro j
    have := pos_increment hS p j hp1 hmesh_le
    rw [hd] at this
    exact this
  have hΔ : ‖Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p‖
      ≤ (M + C) * (((t - s) / n : ℝ≥0) : ℝ) + Real.sqrt (2 * σ) * ε := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (add_nonneg hM hC) hh0)
      (mul_nonneg hs2 hε0))).2 fun j => ?_
    rw [Pi.sub_apply, Prod.norm_def]
    refine max_le ?_ ?_
    · exact (hpos j).trans (by nlinarith [mul_nonneg hC hh0, mul_nonneg hs2 hε0])
    · exact (hvel j).trans (by nlinarith [mul_nonneg hM hh0])
  have hψd : |ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p)|
      ≤ K * ((M + C) * (((t - s) / n : ℝ≥0) : ℝ) + Real.sqrt (2 * σ) * ε) := by
    rw [← Real.norm_eq_abs]
    exact (psi_lip hψ _ _).trans (mul_le_mul_of_nonneg_left hΔ hK)
  have hz : ∀ j : Fin k, ‖(Z (mesh s t n m) p j).2‖ ≤ M := fun j => hS.v_bdd p _ j hgate
  have hβ : ∀ j : Fin k, ‖b (mesh s t n m) p j‖ ≤ C := fun j => hS.b_bdd p _ j hgate
  have hSP := stepPoly_le hψ hK (Z (mesh s t n m) p) (b (mesh s t n m) p)
    (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) hh0 hz hβ
  have hN0 : 0 ≤ ∑ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hN : ∑ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖
      ≤ (k : ℝ) * (Real.sqrt (2 * σ) * ε) := by
    calc ∑ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖
        ≤ ∑ _j : Fin k, Real.sqrt (2 * σ) * ε := Finset.sum_le_sum fun j _ => hWn j
      _ = (k : ℝ) * (Real.sqrt (2 * σ) * ε) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN2 : (∑ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖) ^ 2
      ≤ ((k : ℝ) * (Real.sqrt (2 * σ) * ε)) ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hN hN hN0 (le_trans hN0 hN)
  have hstep : stepRem hk σ ζ Z b (ψ := ψ) s t n m p
      = (ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p))
        - stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
          (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) := by
    unfold stepRem
    simp only [hgate, ↓reduceIte]
  rw [hstep]
  have hSP' : K * ((k : ℝ) * (((t - s) / n : ℝ≥0) : ℝ) * (M + C)
      + ∑ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖)
      ≤ K * ((k : ℝ) * (((t - s) / n : ℝ≥0) : ℝ) * (M + C) + (k : ℝ) * (Real.sqrt (2 * σ) * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith [hN]) hK
  have hSP'' : K / 2 * (∑ j : Fin k, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p j‖) ^ 2
      ≤ K / 2 * ((k : ℝ) * (Real.sqrt (2 * σ) * ε)) ^ 2 :=
    mul_le_mul_of_nonneg_left hN2 (by positivity)
  refine (abs_sub _ _).trans ?_
  have hsum := add_le_add hψd hSP
  nlinarith [hsum, hSP', hSP'']

/-- The mesh points are monotone in the index when `s ≤ t`. -/
theorem mesh_mono {s t : ℝ≥0} (hst : s ≤ t) {n m m' : ℕ} (h : m ≤ m') :
    mesh s t n m ≤ mesh s t n m' := by
  rw [← NNReal.coe_le_coe, coe_mesh s t hst, coe_mesh s t hst]
  have hd : 0 ≤ ((t : ℝ) - s) / n :=
    div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (Nat.cast_nonneg _)
  have hm : (m : ℝ) ≤ m' := Nat.cast_le.2 h
  have := mul_le_mul_of_nonneg_left hm hd
  linarith

omit [MeasurableSpace U] in
/-- Two different steps cannot both straddle the stopping time. -/
theorem strad_unique {N : ℕ} {ζ : Samp U N → ℝ≥0∞} {s t : ℝ≥0} (hst : s ≤ t) {n a b : ℕ}
    {p : Samp U N} (hab : a < b) (ha : stradStep ζ s t n a p) (hb : stradStep ζ s t n b p) :
    False := by
  have h1 : ((mesh s t n (a + 1) : ℝ≥0) : ℝ≥0∞) ≤ ((mesh s t n b : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (mesh_mono hst (Nat.succ_le_of_lt hab))
  exact absurd (lt_of_le_of_lt (ha.2.trans h1) hb.1) (lt_irrefl _)

open Classical in
/-- On the straddling steps, the sum of the remainders is at most one bound. -/
theorem sum_strad_le_one {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (_hS : StoppedSys hk σ ν W ζ Z b C M) {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (p : Samp U N)
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ m < n, stradStep ζ s t n m p →
      |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| ≤ B) :
    ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
      |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) ≤ B := by
  have hle : ∀ m ∈ Finset.range n, (if stradStep ζ s t n m p then
      |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)
      ≤ (if stradStep ζ s t n m p then B else 0) := by
    intro m hm
    by_cases h : stradStep ζ s t n m p
    · simp only [h, ↓reduceIte]
      exact hF m (Finset.mem_range.1 hm) h
    · simp only [h, ↓reduceIte]
      exact le_rfl
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.filter (fun m => stradStep ζ s t n m p) (Finset.range n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact (strad_unique hst h ha.2 hb.2).elim
    · exact h
    · exact (strad_unique hst h hb.2 ha.2).elim
  have hc : ((Finset.filter (fun m => stradStep ζ s t n m p) (Finset.range n)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  exact mul_le_of_le_one_left hB hc

omit [MeasurableSpace U] in
/-- If `t ≤ s` all mesh points equal `s`, so no step straddles. -/
theorem not_stradStep_of_le {N : ℕ} {ζ : Samp U N → ℝ≥0∞} {s t : ℝ≥0} (hts : t ≤ s) (n m : ℕ)
    (p : Samp U N) : ¬ stradStep ζ s t n m p := by
  rintro ⟨h1, h2⟩
  have e : mesh s t n m = s := by
    simp [mesh, tsub_eq_zero_of_le hts]
  have e' : mesh s t n (m + 1) = s := by
    simp [mesh, tsub_eq_zero_of_le hts]
  rw [e] at h1
  rw [e'] at h2
  exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)

/-- The drift-times-step map is continuous in the arguments of the step polynomial. -/
theorem continuous_stepPoly_args {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (h : ℝ) : Continuous (fun q : (Fin k → Phase) × (Fin k → Pos) × (Fin k → Pos) =>
      stepPoly ψ q.1 q.2.1 h q.2.2) := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hcD : Continuous (fderiv ℝ ψ) := hψ2.continuous_fderiv (by norm_num)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ.contDiff.fderiv_right (by norm_num)
  have hcD2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := hd1.continuous_fderiv (by norm_num)
  have hL : Continuous (fun q : (Fin k → Phase) × (Fin k → Pos) × (Fin k → Pos) =>
      liftPV (fun i => h • (q.1 i).2) (fun i => h • q.2.1 i + q.2.2 i)) := by
    unfold liftPV
    fun_prop
  have hX : Continuous (fun q : (Fin k → Phase) × (Fin k → Pos) × (Fin k → Pos) =>
      liftPV (0 : Fin k → Pos) q.2.2) := by
    unfold liftPV
    fun_prop
  unfold stepPoly
  simp only [iteratedFDeriv_two_pair]
  exact ((hcD.comp continuous_fst).clm_apply hL).add
    (continuous_const.mul (((hcD2.comp continuous_fst).clm_apply hX).clm_apply hX))

/-- Distance of two points of `ℝ≥0` at most `h` apart is `< δ` when `h < δ`. -/
theorem dist_lt_of_le_add {δ : ℝ} (u v h : ℝ≥0) (hlt : (h : ℝ) < δ) (hu : u ≤ v + h)
    (hv : v ≤ u + h) : dist u v < δ := by
  rw [NNReal.dist_eq]
  have h1 : (u : ℝ) ≤ (v : ℝ) + h := by
    have := NNReal.coe_le_coe.2 hu
    simpa [NNReal.coe_add] using this
  have h2 : (v : ℝ) ≤ (u : ℝ) + h := by
    have := NNReal.coe_le_coe.2 hv
    simpa [NNReal.coe_add] using this
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- The coercion of the mesh step is the real quotient. -/
theorem coe_step {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) :
    (((t - s) / n : ℝ≥0) : ℝ) = ((t : ℝ) - s) / n := by
  rw [NNReal.coe_div, NNReal.coe_sub hst, NNReal.coe_natCast]

/-- Oscillation of a path over `[s, t]` controls its increments there. -/
theorem path_diff_le_osc {s t : ℝ≥0} (hst : s ≤ t) (w : C(ℝ≥0, Pos)) {u v : ℝ≥0}
    (hu1 : s ≤ u) (hu2 : u ≤ t) (hv1 : s ≤ v) (hv2 : v ≤ t) :
    ‖w u - w v‖ ≤ 2 * oscSup s (t - s) w := by
  have hmu : u ∈ Set.Icc s (s + (t - s)) := by
    rw [add_tsub_cancel_of_le hst]; exact ⟨hu1, hu2⟩
  have hmv : v ∈ Set.Icc s (s + (t - s)) := by
    rw [add_tsub_cancel_of_le hst]; exact ⟨hv1, hv2⟩
  have e : w u - w v = (w u - w s) - (w v - w s) := by abel
  have := norm_sub_le (w u - w s) (w v - w s)
  rw [e]
  linarith [le_oscSup (w := w) hmu, le_oscSup (w := w) hmv]

omit [MeasurableSpace U] in
/-- Uniform continuity of the path vector on `[s, t]`. -/
theorem modulus_of_path {k N : ℕ} {hk : k ≤ N} (p : Samp U N) {s t : ℝ≥0}
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (j : Fin k) (u v : ℝ≥0), s ≤ u → u ≤ t → s ≤ v → v ≤ t →
      dist u v < δ → ‖p.2 (Fin.castLE hk j) u - p.2 (Fin.castLE hk j) v‖ < ε := by
  let g : ℝ≥0 → (Fin k → Pos) := fun u j => p.2 (Fin.castLE hk j) u
  have hg : Continuous g := continuous_pi fun j => (p.2 (Fin.castLE hk j)).continuous
  have hU := (isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1 hU ε hε
  refine ⟨δ, hδ, fun j u v hu1 hu2 hv1 hv2 huv => ?_⟩
  have hlt := hmod u ⟨hu1, hu2⟩ v ⟨hv1, hv2⟩ huv
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist (g u) (g v) j).trans_lt hlt

/-- Abstract `ε`-argument: a sequence bounded by `c₁ h_n + c₂ ε + c₃ ε²` with `h_n → 0` and
`ε` arbitrarily small tends to `0`. -/
theorem tendsto_zero_of_bound {u hn : ℕ → ℝ} {c₁ c₂ c₃ : ℝ} (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hu0 : ∀ n, 0 ≤ u n) (hh : Tendsto hn atTop (𝓝 0))
    (hmod : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ > 0, ∀ n, 1 ≤ n → hn n < δ →
      u n ≤ c₁ * hn n + c₂ * ε + c₃ * ε ^ 2) :
    Tendsto u atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hu0 n),
    fun a ha => ?_⟩
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ a / (2 * (c₂ + c₃ + 1)) :=
    ⟨min 1 (a / (2 * (c₂ + c₃ + 1))), lt_min one_pos (div_pos ha (by linarith)),
      min_le_left _ _, min_le_right _ _⟩
  have hbε : c₂ * ε + c₃ * ε ^ 2 ≤ a / 2 := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h1 hc₃
    have h2 : c₂ * ε + c₃ * ε ^ 2 ≤ (c₂ + c₃ + 1) * ε := by nlinarith
    have h3 : (c₂ + c₃ + 1) * ε ≤ (c₂ + c₃ + 1) * (a / (2 * (c₂ + c₃ + 1))) :=
      mul_le_mul_of_nonneg_left hε2 (by linarith)
    have hne : c₂ + c₃ + 1 ≠ 0 := ne_of_gt (by linarith)
    have h4 : (c₂ + c₃ + 1) * (a / (2 * (c₂ + c₃ + 1))) = a / 2 := by
      field_simp
    linarith
  obtain ⟨δ, hδ, hmd⟩ := hmod ε hε0 hε1
  have hc := hh.const_mul c₁
  rw [mul_zero] at hc
  filter_upwards [hh.eventually (Iio_mem_nhds hδ), hc.eventually (Iio_mem_nhds (half_pos ha)),
    Filter.eventually_ge_atTop 1] with n h1 h2 h3
  have := hmd n h3 (Set.mem_Iio.1 h1)
  have h2' := Set.mem_Iio.1 h2
  show u n < a
  linarith

open Classical in
/-- The pathwise sum of the straddling remainders is bounded by the three-term estimate. -/
theorem sum_strad_pathwise {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (p : Samp U N)
    (hp1 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).1 = (Z 0 p j).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p j).2 else 0))
    (hp2 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).2 = (Z 0 p j).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p j else 0)) +
      Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk j) (stopT (ζ p) t) - p.2 (Fin.castLE hk j) 0))
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (j : Fin k) (u v : ℝ≥0), s ≤ u → u ≤ t → s ≤ v → v ≤ t →
      u ≤ v + (t - s) / n → v ≤ u + (t - s) / n →
      ‖p.2 (Fin.castLE hk j) u - p.2 (Fin.castLE hk j) v‖ ≤ ε) :
    ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
        |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)
      ≤ K * (1 + k) * (M + C) * (((t - s) / n : ℝ≥0) : ℝ)
        + K * (1 + k) * Real.sqrt (2 * σ) * ε
        + K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * ε ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hs2 : 0 ≤ Real.sqrt (2 * σ) := Real.sqrt_nonneg _
  have hh0 : (0 : ℝ) ≤ (((t - s) / n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have h1 : 0 ≤ K * (1 + (k : ℝ)) := mul_nonneg hK (by positivity)
  have h2 : 0 ≤ K / 2 := div_nonneg hK (by norm_num)
  have hB : 0 ≤ K * (1 + (k : ℝ)) * (M + C) * (((t - s) / n : ℝ≥0) : ℝ)
        + K * (1 + (k : ℝ)) * Real.sqrt (2 * σ) * ε
        + K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * ε ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg h1 (add_nonneg hS.M_nonneg hS.C_nonneg)) hh0)
      (mul_nonneg (mul_nonneg h1 hs2) hε0))
      (mul_nonneg (mul_nonneg (mul_nonneg h2 (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
  exact sum_strad_le_one hS hst p hB
    (fun m hm hstr => stepRem_strad_le hS hψ p hp1 hp2 hst hn hm hstr hε0 hε)

open Classical in
/-- Measurability of the one-step remainder in the path. -/
theorem measurable_stepRem {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) :
    Measurable (fun p : Samp U N => stepRem hk σ ζ Z b (ψ := ψ) s t n m p) := by
  have hψm : Measurable ψ := hψ.contDiff.continuous.measurable
  have hZm : ∀ r, Measurable (Z r) := fun r => (hS.adapted r).mono (filt_le r) le_rfl
  have hbm : ∀ r, Measurable (b r) := fun r => (hS.b_adapted r).mono (filt_le r) le_rfl
  have hNm : ∀ (r : ℝ≥0) (h : ℝ≥0), Measurable (fun p : Samp U N => noiseVec hk σ r h p) :=
    fun r h => by
    refine measurable_pi_iff.2 fun i => ?_
    exact ((measurable_pi_apply (Fin.castLE hk i)).comp
      (measurable_incr (U := U) (N := N) r h)).const_smul (Real.sqrt (2 * σ))
  have hSPm : Measurable (fun p : Samp U N => stepPoly ψ (Z (mesh s t n m) p)
      (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
      (noiseVec hk σ (mesh s t n m) ((t - s) / n) p)) :=
    (continuous_stepPoly_args hψ _).measurable.comp
      ((hZm _).prodMk ((hbm _).prodMk (hNm _ _)))
  have hgate : MeasurableSet {p : Samp U N | ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p} :=
    filt_le _ _ (measurableSet_gate hS _)
  have hite : Measurable (fun p : Samp U N => if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
      stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ)
        (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0) :=
    Measurable.ite hgate hSPm measurable_const
  unfold stepRem
  exact ((hψm.comp (hZm _)).sub (hψm.comp (hZm _))).sub hite

open Classical in
/-- Measurability of a straddling term. -/
theorem measurable_strad_term {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) :
    Measurable (fun p : Samp U N => if stradStep ζ s t n m p then
      |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) := by
  have hA : MeasurableSet {p : Samp U N | ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p} :=
    filt_le _ _ (measurableSet_gate hS _)
  have hB : MeasurableSet {p : Samp U N | ζ p ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞)} :=
    filt_le _ _ (hS.stop _)
  have hset : MeasurableSet {p : Samp U N | stradStep ζ s t n m p} := hA.inter hB
  exact Measurable.ite hset (continuous_abs.measurable.comp (measurable_stepRem hS hψ s t n m))
    measurable_const

open Classical in
/-- The pathwise straddling sum is bounded by the oscillation majorant `Φ`. -/
theorem sum_strad_dom {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (p : Samp U N)
    (hp1 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).1 = (Z 0 p j).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p j).2 else 0))
    (hp2 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).2 = (Z 0 p j).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p j else 0)) +
      Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk j) (stopT (ζ p) t) - p.2 (Fin.castLE hk j) 0))
    {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : 0 < n) (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hosc : ∀ j : Fin k, oscSup s (t - s) (p.2 (Fin.castLE hk j)) ≤ Φ) :
    ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
        |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)
      ≤ K * (1 + k) * (M + C) * ((t : ℝ) - s)
        + K * (1 + k) * Real.sqrt (2 * σ) * (2 * Φ)
        + K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * (2 * Φ) ^ 2 := by
  have hh : (((t - s) / n : ℝ≥0) : ℝ) ≤ (t : ℝ) - s := by
    rw [coe_step hst]
    exact div_le_self (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (Nat.one_le_cast.2 hn)
  have hc1 : 0 ≤ K * (1 + (k : ℝ)) * (M + C) := by
    have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
    exact mul_nonneg (mul_nonneg hK (by positivity)) (add_nonneg hS.M_nonneg hS.C_nonneg)
  have hsum := sum_strad_pathwise hS hψ p hp1 hp2 hst hn (ε := 2 * Φ) (by linarith)
    (fun j u v h1 h2 h3 h4 _ _ => (path_diff_le_osc hst (p.2 (Fin.castLE hk j)) h1 h2 h3 h4).trans
      (by linarith [hosc j]))
  have := mul_le_mul_of_nonneg_left hh hc1
  linarith

open Classical in
/-- For a fixed path satisfying the integral equations, the straddling sums tend to `0`. -/
theorem tendsto_sum_strad_path {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (p : Samp U N)
    (hp1 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).1 = (Z 0 p j).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p j).2 else 0))
    (hp2 : ∀ (t : ℝ≥0) (j : Fin k), (Z t p j).2 = (Z 0 p j).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p j else 0)) +
      Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk j) (stopT (ζ p) t) - p.2 (Fin.castLE hk j) 0))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
        |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)) atTop (𝓝 0) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hc2 : 0 ≤ K * (1 + (k : ℝ)) * Real.sqrt (2 * σ) :=
    mul_nonneg (mul_nonneg hK (by positivity)) (Real.sqrt_nonneg _)
  have hc3 : 0 ≤ K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hK (by norm_num)) (sq_nonneg _)) (sq_nonneg _)
  have hh : Tendsto (fun n : ℕ => (((t - s) / n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have e : (fun n : ℕ => (((t - s) / n : ℝ≥0) : ℝ)) = fun n : ℕ => ((t : ℝ) - s) / n :=
      funext fun n => coe_step hst n
    rw [e]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  refine tendsto_zero_of_bound (c₁ := K * (1 + (k : ℝ)) * (M + C)) hc2 hc3
    (fun n => Finset.sum_nonneg fun m _ => by
      split_ifs
      exacts [abs_nonneg _, le_rfl]) hh ?_
  intro ε hε0 _hε1
  obtain ⟨δ, hδ, hmod⟩ := modulus_of_path (hk := hk) (s := s) (t := t) p hε0
  refine ⟨δ, hδ, fun n hn hlt => ?_⟩
  exact sum_strad_pathwise hS hψ p hp1 hp2 hst hn hε0.le
    (fun j u v h1 h2 h3 h4 h5 h6 => (hmod j u v h1 h2 h3 h4 (dist_lt_of_le_add _ _ _ hlt h5 h6)).le)

open Classical in
/-- **D8e (straddling steps).** The sum over the at most one step that straddles the stopping
time of the one-step remainders tends to `0` in mean. -/
theorem sum_strad_tendsto {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ p, ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
        |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) ∂(Pr ν W)) atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  rcases le_total t s with hts | hst
  · have hzero : ∀ n (p : Samp U N), ∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
        |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) = 0 := fun n p =>
      Finset.sum_eq_zero fun m _ => by simp only [not_stradStep_of_le hts n m p, ↓reduceIte]
    simp only [hzero, integral_zero]
    exact tendsto_const_nhds
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hM := hS.M_nonneg
  have hC := hS.C_nonneg
  have hs2 : 0 ≤ Real.sqrt (2 * σ) := Real.sqrt_nonneg _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Samp U N → ℝ, ∀ p, Φ p = ∑ j : Fin k,
      oscSup s (t - s) (p.2 (Fin.castLE hk j)) := ⟨_, fun p => rfl⟩
  have hosc : ∀ p (j : Fin k), oscSup s (t - s) (p.2 (Fin.castLE hk j)) ≤ Φ p := by
    intro p j
    rw [hΦ p]
    exact Finset.single_le_sum (f := fun j : Fin k => oscSup s (t - s) (p.2 (Fin.castLE hk j)))
      (fun i _ => oscSup_nonneg _ _ _) (Finset.mem_univ j)
  have hΦ0 : ∀ p, 0 ≤ Φ p := fun p => by
    rw [hΦ p]
    exact Finset.sum_nonneg fun j _ => oscSup_nonneg _ _ _
  have hΦi : Integrable Φ (Pr ν W) := by
    have e : Φ = fun p => ∑ j : Fin k, oscSup s (t - s) (p.2 (Fin.castLE hk j)) := funext hΦ
    rw [e]
    exact integrable_finsetSum _ fun j _ => integrable_osc_path hW s (t - s) (Fin.castLE hk j)
  have hΦ2 : Integrable (fun p => Φ p ^ 2) (Pr ν W) := by
    refine Integrable.mono' (g := fun p => (k : ℝ) *
      ∑ j : Fin k, oscSup s (t - s) (p.2 (Fin.castLE hk j)) ^ 2) ?_ (hΦi.1.pow 2) ?_
    · exact (integrable_finsetSum _ fun j _ =>
        integrable_osc_sq hW s (t - s) (Fin.castLE hk j)).const_mul _
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), hΦ p]
      exact (sq_sum_le_card_mul_sum_sq).trans_eq (by simp)
  obtain ⟨D, hD⟩ : ∃ D : Samp U N → ℝ, ∀ p, D p = K * (1 + (k : ℝ)) * (M + C) * ((t : ℝ) - s)
      + (K * (1 + (k : ℝ)) * Real.sqrt (2 * σ) * 2) * Φ p
      + (K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * 4) * Φ p ^ 2 := ⟨_, fun p => rfl⟩
  have hc1 : 0 ≤ K * (1 + (k : ℝ)) * (M + C) :=
    mul_nonneg (mul_nonneg hK (by positivity)) (add_nonneg hM hC)
  have hc2 : 0 ≤ K * (1 + (k : ℝ)) * Real.sqrt (2 * σ) * 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hK (by positivity)) hs2) (by norm_num)
  have hc3 : 0 ≤ K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hK (by norm_num)) (sq_nonneg _))
      (sq_nonneg _)) (by norm_num)
  have hDi : Integrable D (Pr ν W) := by
    have e : D = fun p => K * (1 + (k : ℝ)) * (M + C) * ((t : ℝ) - s)
        + (K * (1 + (k : ℝ)) * Real.sqrt (2 * σ) * 2) * Φ p
        + (K / 2 * (k : ℝ) ^ 2 * (Real.sqrt (2 * σ)) ^ 2 * 4) * Φ p ^ 2 := funext hD
    rw [e]
    exact ((integrable_const _).add (hΦi.const_mul _)).add (hΦ2.const_mul _)
  have hD0 : ∀ p, 0 ≤ D p := by
    intro p
    rw [hD p]
    have ht : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
    exact add_nonneg (add_nonneg (mul_nonneg hc1 ht) (mul_nonneg hc2 (hΦ0 p)))
      (mul_nonneg hc3 (sq_nonneg _))
  have hmeas : ∀ n, AEStronglyMeasurable (fun p : Samp U N => ∑ m ∈ Finset.range n,
      (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)) (Pr ν W) :=
    fun n => (Finset.measurable_sum _ fun m _ =>
      measurable_strad_term hS hψ s t n m).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ p ∂(Pr ν W), ‖∑ m ∈ Finset.range n, (if stradStep ζ s t n m p then
      |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0)‖ ≤ D p := by
    intro n
    filter_upwards [hS.position, hS.velocity] with p hp1 hp2
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => by
      split_ifs
      exacts [abs_nonneg _, le_rfl])]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hD0 p
    · have hsum := sum_strad_dom hS hψ p hp1 hp2 hst hn (Φ p) (hΦ0 p) (hosc p)
      rw [hD p]
      linarith
  have hlim : ∀ᵐ p ∂(Pr ν W), Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
      (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0))
      atTop (𝓝 ((fun _ : Samp U N => (0 : ℝ)) p)) := by
    filter_upwards [hS.position, hS.velocity] with p hp1 hp2
    exact tendsto_sum_strad_path hS hψ p hp1 hp2 hst
  have hDC := tendsto_integral_of_dominated_convergence (f := fun _ : Samp U N => (0 : ℝ))
    D hmeas hDi hbound hlim
  simpa only [integral_zero] using hDC

end VPFPChaos.Dynkin
