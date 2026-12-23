module

public import VPFPChaos.Infra.Dynkin.Step
public import VPFPChaos.Infra.Dynkin.Moments
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Remainders of the mesh Dynkin formula (D8c, D8d)

Blueprint `harness/blueprint/DYNKIN.md`, sections D8c and D8d.

* The increments `hvel`, `hpos` of `stepRem_eq_of_full` hold almost surely on every full step,
  by subtracting the position and velocity equations at the two mesh points.
* `sum_remTQ_le` (D8c): the Taylor and quadratic remainders of the full steps have total
  `L¹` size `O(h^{1/2})`, by pathwise bounds in terms of the step length and the noise norms,
  and the moments of the increments.
* `sum_riemann1_tendsto` (D8d): the first-order Riemann defects tend to `0` pathwise, by
  dominated convergence for one integral over `[s,t]`.

Main declarations: `intervalIntegrable_of_bdd`, `integral_live_eq`, `full_increments`,
`ae_full_increments`, `remTQ_pathwise`, `sum_remTQ_le`, `sum_riemann1_tendsto`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U]

/-! ### Elementary facts about interval integrals and the live integrand -/

/-- A measurable function bounded on `[x, y]` is interval integrable there. -/
theorem intervalIntegrable_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Measurable f) {B : ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hB : ∀ u ∈ Set.Icc x y, ‖f u‖ ≤ B) : IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hxy]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hB u ⟨hu.1.le, hu.2⟩

open Classical in
/-- Before a time `c` which is strictly before `ζ`, the live integrand is the plain integrand. -/
theorem integral_live_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ζ' : ℝ≥0∞) (F : ℝ≥0 → E) {c x : ℝ≥0} (hxc : x ≤ c) (hc : (c : ℝ≥0∞) < ζ') :
    ∫ u in (0 : ℝ)..(x : ℝ), (if live ζ' u then F u.toNNReal else 0)
      = ∫ u in (0 : ℝ)..(x : ℝ), F u.toNNReal := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (NNReal.coe_nonneg x)] at hu
  have hl : live ζ' u :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hxc)) hc
  simp only [hl, ↓reduceIte]

/-- The stopped time equals the time when the time is strictly before the stopping time. -/
theorem stopT_of_lt {ζ' : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) < ζ') : stopT ζ' t = t := by
  unfold stopT
  rw [min_eq_left h.le, ENNReal.toNNReal_coe]

open Classical in
/-- The increments of the position and velocity over `[a, a+h]` of one particle, from the
position and velocity equations, when `a + h` is strictly before `ζ`. -/
theorem incr_of_eqs {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    (p : Samp U N) (a h : ℝ≥0) (hc : ((a + h : ℝ≥0) : ℝ≥0∞) < ζ p)
    (hP : ∀ (u : ℝ≥0) (i : Fin k), (Z u p i).1 = (Z 0 p i).1 +
      ∫ v in (0 : ℝ)..(u : ℝ), (if live (ζ p) v then (Z v.toNNReal p i).2 else 0))
    (hV : ∀ (u : ℝ≥0) (i : Fin k), (Z u p i).2 = (Z 0 p i).2 +
      (∫ v in (0 : ℝ)..(u : ℝ), (if live (ζ p) v then b v.toNNReal p i else 0)) +
        Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (stopT (ζ p) u) - p.2 (Fin.castLE hk i) 0))
    (i : Fin k) :
    (Z (a + h) p i).1 = (Z a p i).1 +
        ∫ u in (a : ℝ)..((a + h : ℝ≥0) : ℝ), (Z u.toNNReal p i).2 ∧
    (Z (a + h) p i).2 = (Z a p i).2 +
        (∫ u in (a : ℝ)..((a + h : ℝ≥0) : ℝ), b u.toNNReal p i) +
          Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (a + h) - p.2 (Fin.castLE hk i) a) := by
  have hac : a ≤ a + h := le_self_add
  have ha : (a : ℝ≥0∞) < ζ p := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hac) hc
  have hcont : Continuous fun u : ℝ => (Z u.toNNReal p i).2 :=
    continuous_snd.comp ((continuous_apply i).comp ((hS.cont p).comp continuous_real_toNNReal))
  have hbm : Measurable fun u : ℝ => b u.toNNReal p i :=
    (measurable_pi_apply i).comp (hS.b_meas.comp (measurable_real_toNNReal.prodMk measurable_const))
  have hbI : ∀ x : ℝ≥0, x ≤ a + h →
      IntervalIntegrable (fun u : ℝ => b u.toNNReal p i) volume 0 (x : ℝ) := by
    intro x hx
    refine intervalIntegrable_of_bdd (B := C) hbm (NNReal.coe_nonneg x) fun u hu => ?_
    have hl : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2))
        (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hx) hc)
    exact hS.b_bdd p _ i hl
  have hbI2 : IntervalIntegrable (fun u : ℝ => b u.toNNReal p i) volume (a : ℝ)
      ((a + h : ℝ≥0) : ℝ) := by
    refine intervalIntegrable_of_bdd (B := C) hbm (NNReal.coe_le_coe.2 hac) fun u hu => ?_
    have hl : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) hc
    exact hS.b_bdd p _ i hl
  have hI0a : (∫ u in (0 : ℝ)..(a : ℝ), (Z u.toNNReal p i).2) + ∫ u in (a : ℝ)..((a + h : ℝ≥0) : ℝ),
      (Z u.toNNReal p i).2 = ∫ u in (0 : ℝ)..((a + h : ℝ≥0) : ℝ), (Z u.toNNReal p i).2 :=
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
  have hbsplit : ∫ u in (0 : ℝ)..((a + h : ℝ≥0) : ℝ), b u.toNNReal p i
      = (∫ u in (0 : ℝ)..(a : ℝ), b u.toNNReal p i) + ∫ u in (a : ℝ)..((a + h : ℝ≥0) : ℝ),
          b u.toNNReal p i :=
    (intervalIntegral.integral_add_adjacent_intervals (hbI a hac) hbI2).symm
  have hPe := hP (a + h) i
  have hPa := hP a i
  have hVe := hV (a + h) i
  have hVa := hV a i
  rw [integral_live_eq (ζ p) (fun v => (Z v p i).2) le_rfl hc] at hPe
  rw [integral_live_eq (ζ p) (fun v => (Z v p i).2) hac hc] at hPa
  rw [integral_live_eq (ζ p) (fun v => b v p i) le_rfl hc] at hVe
  rw [integral_live_eq (ζ p) (fun v => b v p i) hac hc] at hVa
  rw [stopT_of_lt hc] at hVe
  rw [stopT_of_lt ha] at hVa
  beta_reduce at hPe hPa hVe hVa hI0a
  constructor
  · rw [hPe, hPa, ← hI0a]
    abel
  · rw [hVe, hVa, hbsplit]
    simp only [smul_sub]
    abel

open Classical in
/-- The increments of the position and velocity on a full step, almost surely and for all
mesh data: this is the hypothesis `hvel`, `hpos` of `stepRem_eq_of_full`. -/
theorem full_increments {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    (s t : ℝ≥0) (n m : ℕ) (p : Samp U N)
    (hP : ∀ (u : ℝ≥0) (i : Fin k), (Z u p i).1 = (Z 0 p i).1 +
      ∫ v in (0 : ℝ)..(u : ℝ), (if live (ζ p) v then (Z v.toNNReal p i).2 else 0))
    (hV : ∀ (u : ℝ≥0) (i : Fin k), (Z u p i).2 = (Z 0 p i).2 +
      (∫ v in (0 : ℝ)..(u : ℝ), (if live (ζ p) v then b v.toNNReal p i else 0)) +
        Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (stopT (ζ p) u) - p.2 (Fin.castLE hk i) 0))
    (hfull : fullStep ζ s t n m p) :
    (∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
      (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
        noiseVec hk σ (mesh s t n m) ((t - s) / n) p i) ∧
    (∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
      ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) := by
  have hδ : mesh s t n (m + 1) = mesh s t n m + (t - s) / n := mesh_succ_gen s t n m
  have hc : ((mesh s t n m + (t - s) / n : ℝ≥0) : ℝ≥0∞) < ζ p := by
    rw [← hδ]; exact hfull
  have key : ∀ i, _ := fun i => incr_of_eqs hS p (mesh s t n m) ((t - s) / n) hc hP hV i
  constructor
  · intro i
    have h2 := (key i).2
    rw [hδ]
    exact h2
  · intro i
    have h1 := (key i).1
    rw [hδ]
    exact h1

/-- Almost surely, the increments hold on every full step of every mesh. -/
theorem ae_full_increments {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M) :
    ∀ᵐ p ∂(Pr ν W), ∀ (s t : ℝ≥0) (n m : ℕ), fullStep ζ s t n m p →
      (∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
        (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
          noiseVec hk σ (mesh s t n m) ((t - s) / n) p i) ∧
      (∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
        ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) := by
  filter_upwards [hS.position, hS.velocity] with p hP hV s t n m hfull
  exact full_increments hS s t n m p hP hV hfull

/-! ### D8c: pathwise bounds of the Taylor and quadratic remainders -/

/-- The norm of a lifted pair is at most the sum of the norms of its entries. -/
theorem norm_liftPV_le_sum {k : ℕ} (v β : Fin k → Pos) :
    ‖liftPV v β‖ ≤ ∑ i, (‖v i‖ + ‖β i‖) := by
  have hsum : ∀ j, ‖v j‖ + ‖β j‖ ≤ ∑ i, (‖v i‖ + ‖β i‖) := fun j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ + ‖β i‖)
      (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ =>
    add_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun j => ?_
  rw [show liftPV v β j = (v j, β j) from rfl, Prod.norm_def]
  exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans (hsum j))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hsum j))

/-- The second derivative as a bilinear form, with the arguments in the `![·,·]` form. -/
theorem iteratedFDeriv_two_pair {k : ℕ} (ψ : (Fin k → Phase) → ℝ) (z x y : Fin k → Phase) :
    iteratedFDeriv ℝ 2 ψ z ![x, y] = fderiv ℝ (fderiv ℝ ψ) z x y := by
  rw [iteratedFDeriv_two_apply]
  rfl

/-- Bound on the second derivative in the `![·,·]` form. -/
theorem abs_iter2_le {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z x y : Fin k → Phase) :
    |iteratedFDeriv ℝ 2 ψ z ![x, y]| ≤ K * ‖x‖ * ‖y‖ := by
  rw [iteratedFDeriv_two_pair]
  exact abs_fderiv2_le hψ z x y

/-- Polarisation: the difference of the diagonal forms is a sum of two mixed forms. -/
theorem iter2_sub_diag {k : ℕ} (ψ : (Fin k → Phase) → ℝ) (z x y : Fin k → Phase) :
    iteratedFDeriv ℝ 2 ψ z ![x, x] - iteratedFDeriv ℝ 2 ψ z ![y, y]
      = iteratedFDeriv ℝ 2 ψ z ![x - y, x] + iteratedFDeriv ℝ 2 ψ z ![y, x - y] := by
  simp [iteratedFDeriv_two_pair, map_sub]

/-- Generic one-step bound: the Taylor remainder and the quadratic mismatch for an increment
`z1 - z0 = liftPV A (Bv + Nz)` with `‖A_i‖ ≤ M h` and `‖Bv_i‖ ≤ C h`. -/
theorem taylor_remainder_bound {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z0 z1 : Fin k → Phase) (A Bv Nz : Fin k → Pos) {M C h : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hΔ : z1 - z0 = liftPV A (fun i => Bv i + Nz i))
    (hA : ∀ i, ‖A i‖ ≤ M * h) (hB : ∀ i, ‖Bv i‖ ≤ C * h) :
    |ψ (z0 + (z1 - z0)) - ψ z0 - fderiv ℝ ψ z0 (z1 - z0)
        - (1 / 2) * iteratedFDeriv ℝ 2 ψ z0 ![z1 - z0, z1 - z0]|
      + |(1 / 2) * (iteratedFDeriv ℝ 2 ψ z0 ![z1 - z0, z1 - z0]
          - iteratedFDeriv ℝ 2 ψ z0 ![liftPV 0 Nz, liftPV 0 Nz])|
      ≤ K / 6 * (((M + C) * h + ∑ i, ‖Nz i‖) ^ 3)
        + K / 2 * ((M + C) * h) * ((M + C) * h + 2 * ∑ i, ‖Nz i‖) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hNn0 : 0 ≤ ∑ i, ‖Nz i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hNz : ∀ i, ‖Nz i‖ ≤ ∑ i, ‖Nz i‖ := fun i =>
    Finset.single_le_sum (f := fun j => ‖Nz j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hL0 : 0 ≤ (M + C) * h := mul_nonneg (add_nonneg hM hC) hh
  have hMh : ∀ i, ‖A i‖ ≤ (M + C) * h := fun i =>
    (hA i).trans (mul_le_mul_of_nonneg_right (by linarith) hh)
  have hCh : ∀ i, ‖Bv i‖ ≤ (M + C) * h := fun i =>
    (hB i).trans (mul_le_mul_of_nonneg_right (by linarith) hh)
  have hR : ‖z1 - z0‖ ≤ (M + C) * h + ∑ i, ‖Nz i‖ := by
    rw [hΔ]
    refine norm_liftPV_le _ _ (add_nonneg hL0 hNn0) (fun i => (hMh i).trans (le_add_of_nonneg_right hNn0))
      (fun i => (norm_add_le _ _).trans (add_le_add (hCh i) (hNz i)))
  have hD : ‖(z1 - z0) - liftPV 0 Nz‖ ≤ (M + C) * h := by
    have e : (z1 - z0) - liftPV 0 Nz = liftPV A Bv := by
      rw [hΔ]
      funext i
      refine Prod.ext ?_ ?_
      · simp [liftPV]
      · simp [liftPV]
    rw [e]
    exact norm_liftPV_le _ _ hL0 hMh hCh
  have hY : ‖liftPV (0 : Fin k → Pos) Nz‖ ≤ ∑ i, ‖Nz i‖ :=
    norm_liftPV_le _ _ hNn0 (fun i => by simp [hNn0]) hNz
  have hT := taylor2 hψ z0 (z1 - z0)
  have hT2 : ‖z1 - z0‖ ^ 3 ≤ ((M + C) * h + ∑ i, ‖Nz i‖) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hR 3
  have hT3 : K / 6 * ‖z1 - z0‖ ^ 3 ≤ K / 6 * (((M + C) * h + ∑ i, ‖Nz i‖) ^ 3) :=
    mul_le_mul_of_nonneg_left hT2 (by positivity)
  have hX : |iteratedFDeriv ℝ 2 ψ z0 ![(z1 - z0) - liftPV 0 Nz, z1 - z0]|
      ≤ K * ((M + C) * h) * ((M + C) * h + ∑ i, ‖Nz i‖) :=
    (abs_iter2_le hψ _ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hD hK) hR (norm_nonneg _) (mul_nonneg hK hL0))
  have hY2 : |iteratedFDeriv ℝ 2 ψ z0 ![liftPV 0 Nz, (z1 - z0) - liftPV 0 Nz]|
      ≤ K * (∑ i, ‖Nz i‖) * ((M + C) * h) :=
    (abs_iter2_le hψ _ _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hY hK) hD (norm_nonneg _) (mul_nonneg hK hNn0))
  have hQ : |(1 / 2) * (iteratedFDeriv ℝ 2 ψ z0 ![z1 - z0, z1 - z0]
          - iteratedFDeriv ℝ 2 ψ z0 ![liftPV 0 Nz, liftPV 0 Nz])|
      ≤ K / 2 * ((M + C) * h) * ((M + C) * h + 2 * ∑ i, ‖Nz i‖) := by
    rw [iter2_sub_diag, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri := abs_add_le (iteratedFDeriv ℝ 2 ψ z0 ![(z1 - z0) - liftPV 0 Nz, z1 - z0])
      (iteratedFDeriv ℝ 2 ψ z0 ![liftPV 0 Nz, (z1 - z0) - liftPV 0 Nz])
    have := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hX hY2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith [this]
  have hTT : |ψ (z0 + (z1 - z0)) - ψ z0 - fderiv ℝ ψ z0 (z1 - z0)
        - (1 / 2) * iteratedFDeriv ℝ 2 ψ z0 ![z1 - z0, z1 - z0]| ≤ K / 6 * (((M + C) * h + ∑ i, ‖Nz i‖) ^ 3) :=
    hT.trans (by simpa using hT3)
  linarith [hTT, hQ]

/-- Polynomial comparison used for the pathwise bound of one step. -/
theorem poly_remainder_bound {K L h y : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    K / 6 * ((L * h + y) ^ 3) + K / 2 * (L * h) * (L * h + 2 * y)
      ≤ K * (1 + L) ^ 3 * (h ^ 3 + h ^ 2 + h * y + y ^ 3) := by
  have hx : 0 ≤ L * h := mul_nonneg hL hh
  have hc1 : L ^ 3 ≤ (1 + L) ^ 3 := by nlinarith
  have hc2 : L ^ 2 ≤ (1 + L) ^ 3 := by nlinarith
  have hc3 : L ≤ (1 + L) ^ 3 := by nlinarith
  have hc4 : (1 : ℝ) ≤ (1 + L) ^ 3 := by nlinarith
  have h4 : (L * h + y) ^ 3 ≤ 4 * ((L * h) ^ 3 + y ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (L * h - y))]
  have e1 : (L * h) ^ 3 ≤ (1 + L) ^ 3 * h ^ 3 := by
    have : (L * h) ^ 3 = L ^ 3 * h ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hc1 (pow_nonneg hh 3)
  have e2 : (L * h) ^ 2 ≤ (1 + L) ^ 3 * h ^ 2 := by
    have : (L * h) ^ 2 = L ^ 2 * h ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hc2 (pow_nonneg hh 2)
  have e3 : L * h * y ≤ (1 + L) ^ 3 * (h * y) := by
    have : L * h * y = L * (h * y) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hc3 (mul_nonneg hh hy)
  have e4 : y ^ 3 ≤ (1 + L) ^ 3 * y ^ 3 := le_mul_of_one_le_left (pow_nonneg hy 3) hc4
  have hK6 : K / 6 * ((L * h + y) ^ 3) ≤ K / 6 * (4 * ((L * h) ^ 3 + y ^ 3)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have hK2 : K / 2 * (L * h) * (L * h + 2 * y) = K / 2 * (L * h) ^ 2 + K * (L * h * y) := by ring
  have hKc : 0 ≤ K * (1 + L) ^ 3 := mul_nonneg hK (by positivity)
  have e1' := mul_le_mul_of_nonneg_left e1 hK
  have e2' := mul_le_mul_of_nonneg_left e2 hK
  have e3' := mul_le_mul_of_nonneg_left e3 hK
  have e4' := mul_le_mul_of_nonneg_left e4 hK
  have hK2' : K / 2 * (L * h) ^ 2 ≤ K / 2 * ((1 + L) ^ 3 * h ^ 2) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have hK1' : K / 6 * (4 * ((L * h) ^ 3 + y ^ 3)) ≤ K * (1 + L) ^ 3 * (h ^ 3 + y ^ 3) := by
    have p1 : 0 ≤ K * (1 + L) ^ 3 * h ^ 3 := mul_nonneg hKc (pow_nonneg hh 3)
    have p2 : 0 ≤ K * (1 + L) ^ 3 * y ^ 3 := mul_nonneg hKc (pow_nonneg hy 3)
    have p3 : 0 ≤ K * (L * h) ^ 3 := mul_nonneg hK (pow_nonneg hx 3)
    have p4 : 0 ≤ K * y ^ 3 := mul_nonneg hK (pow_nonneg hy 3)
    linarith [e1', e4']
  have p5 : 0 ≤ K * (1 + L) ^ 3 * h ^ 2 := mul_nonneg hKc (sq_nonneg h)
  linarith [hK6, hK1', hK2, hK2', e3', p5]

open Classical in
/-- The Taylor and quadratic remainders of a full step, pathwise, in terms of the step length
and the noise norms. -/
theorem remTQ_pathwise {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) (hfull : fullStep ζ s t n m p)
    (hvel : ∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
      (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
        noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
    (hpos : ∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
      ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) :
    |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p|
      ≤ K / 6 * ((M + C) * (((t - s) / n : ℝ≥0) : ℝ)
            + ∑ i, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p i‖) ^ 3
        + K / 2 * ((M + C) * (((t - s) / n : ℝ≥0) : ℝ))
          * ((M + C) * (((t - s) / n : ℝ≥0) : ℝ)
            + 2 * ∑ i, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p i‖) := by
  have hδ : mesh s t n (m + 1) = mesh s t n m + (t - s) / n := mesh_succ_gen s t n m
  have hac : mesh s t n m ≤ mesh s t n (m + 1) := by
    rw [hδ]
    exact le_self_add
  have hlen : ((mesh s t n (m + 1) : ℝ≥0) : ℝ) - ((mesh s t n m : ℝ≥0) : ℝ)
      = (((t - s) / n : ℝ≥0) : ℝ) := by
    rw [hδ, NNReal.coe_add, add_sub_cancel_left]
  have hab : (mesh s t n m : ℝ) ≤ (mesh s t n (m + 1) : ℝ) := NNReal.coe_le_coe.2 hac
  have hMh : ∀ i, ‖∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2‖
      ≤ M * (((t - s) / n : ℝ≥0) : ℝ) := by
    intro i
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (mesh s t n m : ℝ))
      (b := (mesh s t n (m + 1) : ℝ)) (C := M) (f := fun u : ℝ => (Z u.toNNReal p i).2) ?_
    · rw [abs_of_nonneg (sub_nonneg.2 hab), hlen] at hb
      exact hb
    · intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hl : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) hfull
      exact hS.v_bdd p _ i hl
  have hBb : ∀ i, ‖∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i‖
      ≤ C * (((t - s) / n : ℝ≥0) : ℝ) := by
    intro i
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (mesh s t n m : ℝ))
      (b := (mesh s t n (m + 1) : ℝ)) (C := C) (f := fun u : ℝ => b u.toNNReal p i) ?_
    · rw [abs_of_nonneg (sub_nonneg.2 hab), hlen] at hb
      exact hb
    · intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hl : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hu.2)) hfull
      exact hS.b_bdd p _ i hl
  have hΔ : Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p
      = liftPV (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2)
          (fun i => (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i)
            + noiseVec hk σ (mesh s t n m) ((t - s) / n) p i) := by
    funext i
    refine Prod.ext ?_ ?_
    · simp only [Pi.sub_apply, Prod.fst_sub, liftPV]
      rw [hpos i]
      abel
    · simp only [Pi.sub_apply, Prod.snd_sub, liftPV]
      rw [hvel i]
      abel
  have G := taylor_remainder_bound hψ (Z (mesh s t n m) p) (Z (mesh s t n (m + 1)) p)
    (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2)
    (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i)
    (fun i => noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
    hS.M_nonneg hS.C_nonneg (NNReal.coe_nonneg _) hΔ hMh hBb
  unfold remT remQ
  exact G

/-! ### D8c: moments of the noise sums -/

/-- The sum of the norms of the increments of the first `k` particles over `[r, r+h]`. -/
noncomputable def noiseAbs {k N : ℕ} (hk : k ≤ N) (r h : ℝ≥0) {U : Type*} (p : Samp U N) : ℝ :=
  ∑ i : Fin k, ‖incr r h p (Fin.castLE hk i)‖

/-- The sum of the cubes of the norms of the increments of the first `k` particles. -/
noncomputable def noiseCube {k N : ℕ} (hk : k ≤ N) (r h : ℝ≥0) {U : Type*} (p : Samp U N) : ℝ :=
  ∑ i : Fin k, ‖incr r h p (Fin.castLE hk i)‖ ^ (3 : ℝ)

/-- The total norm of the Gaussian noise vector of a step is `√(2σ)` times `noiseAbs`. -/
theorem sum_norm_noiseVec {k N : ℕ} {U : Type*} (hk : k ≤ N) (σ : ℝ) (r h : ℝ≥0)
    (p : Samp U N) :
    ∑ i, ‖noiseVec hk σ r h p i‖ = Real.sqrt (2 * σ) * noiseAbs hk r h p := by
  unfold noiseAbs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [noiseVec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The cube of a sum of `k` nonnegative numbers is at most `k²` times the sum of cubes. -/
theorem sum_cube_le {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i) ^ 3 ≤ (k : ℝ) ^ 2 * ∑ i, a i ^ 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := a) (fun i _ => ha i) 2
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hk2] at h
  have h' : (∑ i, a i) ^ 3 ≤ (∑ i, a i ^ 3) * (k : ℝ) ^ 2 := h
  rw [mul_comm]
  exact h'

theorem noiseCube_eq {k N : ℕ} {U : Type*} (hk : k ≤ N) (r h : ℝ≥0) (p : Samp U N) :
    noiseCube hk r h p = ∑ i : Fin k, ‖incr r h p (Fin.castLE hk i)‖ ^ 3 := by
  unfold noiseCube
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem noiseAbs_nonneg {k N : ℕ} {U : Type*} (hk : k ≤ N) (r h : ℝ≥0) (p : Samp U N) :
    0 ≤ noiseAbs hk r h p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem noiseCube_nonneg {k N : ℕ} {U : Type*} (hk : k ≤ N) (r h : ℝ≥0) (p : Samp U N) :
    0 ≤ noiseCube hk r h p :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem integrable_noiseAbs {k N : ℕ} {U : Type*} [MeasurableSpace U] {ν : Measure U}
    [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (hk : k ≤ N)
    (r h : ℝ≥0) : Integrable (noiseAbs hk r h) (Pr ν W) := by
  have hi : ∀ i : Fin k, Integrable (fun p : Samp U N => ‖incr r h p (Fin.castLE hk i)‖) (Pr ν W) := by
    intro i
    have := integrable_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) (q := 1) zero_le_one
    simpa only [Real.rpow_one] using this
  exact integrable_finsetSum _ fun i _ => hi i

theorem integrable_noiseCube {k N : ℕ} {U : Type*} [MeasurableSpace U] {ν : Measure U}
    [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (hk : k ≤ N)
    (r h : ℝ≥0) : Integrable (noiseCube hk r h) (Pr ν W) :=
  integrable_finsetSum _ fun i _ =>
    integrable_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) (q := 3) (by norm_num)

/-- `h^{3/2} = h √h`. -/
theorem rpow_three_half (h : ℝ) (hh : 0 ≤ h) : h ^ ((3 : ℝ) / 2) = h * Real.sqrt h := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hh (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem integral_noiseAbs {k N : ℕ} {U : Type*} [MeasurableSpace U] {ν : Measure U}
    [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (hk : k ≤ N)
    (r h : ℝ≥0) :
    ∫ p, noiseAbs hk r h p ∂(Pr ν W)
      = (k : ℝ) * (Real.sqrt h * ∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos)) := by
  have := hW.isProbabilityMeasure
  unfold noiseAbs
  have hint : ∀ i : Fin k, Integrable (fun p : Samp U N => ‖incr r h p (Fin.castLE hk i)‖) (Pr ν W) :=
    fun i => by
      have := integrable_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) (q := 1) zero_le_one
      simpa only [Real.rpow_one] using this
  rw [integral_finsetSum _ (fun i _ => hint i)]
  have hterm : ∀ i : Fin k, ∫ p, ‖incr r h p (Fin.castLE hk i)‖ ∂(Pr ν W)
      = Real.sqrt h * ∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos) := by
    intro i
    have := integral_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) 1 zero_le_one
    simp only [Real.rpow_one] at this ⊢
    rw [this, show ((1 : ℝ) / 2) = 1 / (2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem integral_noiseCube {k N : ℕ} {U : Type*} [MeasurableSpace U] {ν : Measure U}
    [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (hk : k ≤ N)
    (r h : ℝ≥0) :
    ∫ p, noiseCube hk r h p ∂(Pr ν W)
      = (k : ℝ) * ((h : ℝ) * Real.sqrt h * ∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos)) := by
  have := hW.isProbabilityMeasure
  unfold noiseCube
  rw [integral_finsetSum _ (fun i _ =>
    integrable_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) (q := 3) (by norm_num))]
  have hterm : ∀ i : Fin k, ∫ p, ‖incr r h p (Fin.castLE hk i)‖ ^ (3 : ℝ) ∂(Pr ν W)
      = (h : ℝ) * Real.sqrt h * ∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos) := by
    intro i
    rw [integral_norm_incr_rpow (ν := ν) hW r h (Fin.castLE hk i) 3 (by norm_num),
      rpow_three_half _ (NNReal.coe_nonneg h)]
  simp only [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The pathwise bound of one full-step remainder in terms of the noise sums. -/
noncomputable def stepBound (K L : ℝ) (k : ℕ) (σ h A B : ℝ) : ℝ :=
  K * (1 + L) ^ 3 * (h ^ 3 + h ^ 2) + (K * (1 + L) ^ 3 * h * Real.sqrt (2 * σ)) * A
    + (K * (1 + L) ^ 3 * Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 2) * B

theorem stepBound_nonneg {K L : ℝ} {k : ℕ} {σ h A B : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ stepBound K L k σ h A B := by
  unfold stepBound
  have hc : 0 ≤ K * (1 + L) ^ 3 := mul_nonneg hK (pow_nonneg (by linarith) 3)
  have hs := Real.sqrt_nonneg (2 * σ)
  refine add_nonneg (add_nonneg (mul_nonneg hc (add_nonneg (pow_nonneg hh 3) (pow_nonneg hh 2)))
    (mul_nonneg (mul_nonneg (mul_nonneg hc hh) hs) hA)) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg hs 3)) (sq_nonneg _)) hB

open Classical in
/-- The pathwise bound of one full-step remainder `|remT| + |remQ|` by the noise sums. -/
theorem remTQ_bound_noise {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) (hfull : fullStep ζ s t n m p)
    (hvel : ∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
      (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
        noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
    (hpos : ∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
      ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) :
    |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p|
      ≤ stepBound K (M + C) k σ (((t - s) / n : ℝ≥0) : ℝ)
          (noiseAbs hk (mesh s t n m) ((t - s) / n) p)
          (noiseCube hk (mesh s t n m) ((t - s) / n) p) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hL : 0 ≤ M + C := add_nonneg hS.M_nonneg hS.C_nonneg
  have hh : (0 : ℝ) ≤ (((t - s) / n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have H := remTQ_pathwise hS hψ s t n m p hfull hvel hpos
  have hNn := sum_norm_noiseVec hk σ (mesh s t n m) ((t - s) / n) p
  have hNn0 : 0 ≤ ∑ i, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcube : (∑ i, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p i‖) ^ 3
      ≤ Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 2 * noiseCube hk (mesh s t n m) ((t - s) / n) p := by
    rw [hNn, mul_pow, noiseCube_eq]
    have hc := sum_cube_le (fun i => ‖incr (mesh s t n m) ((t - s) / n) p (Fin.castLE hk i)‖)
      (fun i => norm_nonneg _)
    unfold noiseAbs
    have h2 : 0 ≤ Real.sqrt (2 * σ) ^ 3 := pow_nonneg (Real.sqrt_nonneg _) 3
    calc Real.sqrt (2 * σ) ^ 3 * (∑ i : Fin k, ‖incr (mesh s t n m) ((t - s) / n) p (Fin.castLE hk i)‖) ^ 3
        ≤ Real.sqrt (2 * σ) ^ 3 * ((k : ℝ) ^ 2 * ∑ i : Fin k,
            ‖incr (mesh s t n m) ((t - s) / n) p (Fin.castLE hk i)‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hc h2
      _ = Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 2 * ∑ i : Fin k,
            ‖incr (mesh s t n m) ((t - s) / n) p (Fin.castLE hk i)‖ ^ 3 := by ring
  have P := poly_remainder_bound (K := K) (L := M + C) (h := (((t - s) / n : ℝ≥0) : ℝ))
    (y := ∑ i, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p i‖) hK hL hh hNn0
  have H' := H.trans P
  set y := ∑ i, ‖noiseVec hk σ (mesh s t n m) ((t - s) / n) p i‖ with hy
  set hh' := (((t - s) / n : ℝ≥0) : ℝ) with hhh
  set A := noiseAbs hk (mesh s t n m) ((t - s) / n) p with hA
  set B := noiseCube hk (mesh s t n m) ((t - s) / n) p with hB
  have hc : 0 ≤ K * (1 + (M + C)) ^ 3 := mul_nonneg hK (pow_nonneg (by linarith) 3)
  have E1 : K * (1 + (M + C)) ^ 3 * (hh' ^ 3 + hh' ^ 2 + hh' * y + y ^ 3)
      = K * (1 + (M + C)) ^ 3 * (hh' ^ 3 + hh' ^ 2) + (K * (1 + (M + C)) ^ 3 * hh' * Real.sqrt (2 * σ)) * A
        + K * (1 + (M + C)) ^ 3 * y ^ 3 := by
    rw [hNn]
    ring
  have E2 : K * (1 + (M + C)) ^ 3 * y ^ 3 ≤ (K * (1 + (M + C)) ^ 3 * Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 2) * B := by
    calc K * (1 + (M + C)) ^ 3 * y ^ 3 ≤ K * (1 + (M + C)) ^ 3 * (Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 2 * B) :=
          mul_le_mul_of_nonneg_left hcube hc
      _ = (K * (1 + (M + C)) ^ 3 * Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 2) * B := by ring
  unfold stepBound
  linarith [H', E1, E2]

/-- The integral of the step bound over the probability space. -/
theorem integral_stepBound {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (K L : ℝ) (r h : ℝ≥0) :
    ∫ p, stepBound K L k σ (h : ℝ) (noiseAbs hk r h p) (noiseCube hk r h p) ∂(Pr ν W)
      = stepBound K L k σ h ((k : ℝ) * (Real.sqrt h * ∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos)))
          ((k : ℝ) * ((h : ℝ) * Real.sqrt h * ∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos))) := by
  have := hW.isProbabilityMeasure
  unfold stepBound
  have iA := integrable_noiseAbs (ν := ν) hW hk r h
  have iB := integrable_noiseCube (ν := ν) hW hk r h
  rw [integral_add, integral_add, integral_const, integral_const_mul, integral_const_mul,
    integral_noiseAbs hW hk r h, integral_noiseCube hW hk r h]
  all_goals first
    | exact integrable_const _
    | exact iA.const_mul _
    | exact iB.const_mul _
    | exact (integrable_const _).add (iA.const_mul _)
    | simp

/-- The real-arithmetic core of D8c: the sum over the `n` steps of the integrated step bound. -/
theorem sum_stepBound_le (c₀ kk s2 γ₁ γ₃ h T Tm n : ℝ) (hc₀ : 0 ≤ c₀) (_hγ₁ : 0 ≤ γ₁)
    (_hγ₃ : 0 ≤ γ₃) (_hs2 : 0 ≤ s2) (_hkk : 0 ≤ kk) (hh : 0 ≤ h) (hT : 0 ≤ T) (hhT : h ≤ T)
    (hTTm : T ≤ Tm) (hTm0 : 0 ≤ Tm) (hnh : n * h = T) :
    n * (c₀ * (h ^ 3 + h ^ 2) + (c₀ * h * s2) * (kk * (Real.sqrt h * γ₁))
        + (c₀ * s2 ^ 3 * kk ^ 2) * (kk * (h * Real.sqrt h * γ₃)))
      ≤ T * Real.sqrt h * (c₀ * (Tm * Real.sqrt Tm + Real.sqrt Tm)
          + c₀ * (s2 * kk * γ₁ + s2 ^ 3 * kk ^ 3 * γ₃)) := by
  have hsr : Real.sqrt h ≤ Real.sqrt Tm := Real.sqrt_le_sqrt (hhT.trans hTTm)
  have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh
  have hsq : h ≤ Real.sqrt Tm * Real.sqrt h := by
    calc h = Real.sqrt h * Real.sqrt h := hsqh.symm
      _ ≤ Real.sqrt Tm * Real.sqrt h := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)
  have hsq2 : h ^ 2 ≤ Tm * Real.sqrt Tm * Real.sqrt h := by
    have h1 : h ^ 2 ≤ Tm * h := by nlinarith
    have h2 : Tm * h ≤ Tm * (Real.sqrt Tm * Real.sqrt h) := mul_le_mul_of_nonneg_left hsq hTm0
    calc h ^ 2 ≤ Tm * h := h1
      _ ≤ Tm * (Real.sqrt Tm * Real.sqrt h) := h2
      _ = Tm * Real.sqrt Tm * Real.sqrt h := by ring
  have key1 : c₀ * (T * h ^ 2 + T * h) ≤ c₀ * T * Real.sqrt h * (Tm * Real.sqrt Tm + Real.sqrt Tm) := by
    have e1 : T * h ^ 2 ≤ T * (Tm * Real.sqrt Tm * Real.sqrt h) := mul_le_mul_of_nonneg_left hsq2 hT
    have e2 : T * h ≤ T * (Real.sqrt Tm * Real.sqrt h) := mul_le_mul_of_nonneg_left hsq hT
    have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hc₀
    calc c₀ * (T * h ^ 2 + T * h) ≤ c₀ * (T * (Tm * Real.sqrt Tm * Real.sqrt h)
          + T * (Real.sqrt Tm * Real.sqrt h)) := e3
      _ = c₀ * T * Real.sqrt h * (Tm * Real.sqrt Tm + Real.sqrt Tm) := by ring
  have fin : n * (c₀ * (h ^ 3 + h ^ 2) + (c₀ * h * s2) * (kk * (Real.sqrt h * γ₁))
        + (c₀ * s2 ^ 3 * kk ^ 2) * (kk * (h * Real.sqrt h * γ₃)))
      = c₀ * (T * h ^ 2 + T * h) + (c₀ * (s2 * kk * γ₁ + s2 ^ 3 * kk ^ 3 * γ₃)) * T * Real.sqrt h := by
    linear_combination (c₀ * h ^ 2 + c₀ * h + (c₀ * (s2 * kk * γ₁ + s2 ^ 3 * kk ^ 3 * γ₃)) * Real.sqrt h) * hnh
  rw [fin]
  nlinarith [key1]

open Classical in
/-- **D8c (probabilistic remainders).** On full steps the Taylor and quadratic remainders have
expectation `O(h^{1/2})` in total, with a constant depending on `K, C, M, σ, k` and `Tm`. -/
theorem sum_remTQ_le {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (Tm : ℝ≥0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (s t : ℝ≥0) (n : ℕ), 0 < n → s ≤ t → t ≤ Tm →
      ∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
          |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) ∂(Pr ν W)
        ≤ C₁ * ((t - s : ℝ≥0) : ℝ) * Real.sqrt (((t - s) / n : ℝ≥0) : ℝ) := by
  have := hW.isProbabilityMeasure
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hL : 0 ≤ M + C := add_nonneg hS.M_nonneg hS.C_nonneg
  have hγ₁0 : 0 ≤ ∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos) :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hγ₃0 : 0 ≤ ∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos) :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hc₀ : 0 ≤ K * (1 + (M + C)) ^ 3 := mul_nonneg hK (pow_nonneg (by linarith) 3)
  refine ⟨max 0 ((K * (1 + (M + C)) ^ 3) * ((Tm : ℝ) * Real.sqrt (Tm : ℝ) + Real.sqrt (Tm : ℝ))
    + (K * (1 + (M + C)) ^ 3) * (Real.sqrt (2 * σ) * (k : ℝ) * (∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos))
      + Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 3 * (∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos)))),
    le_max_left _ _, fun s t n hn hst htTm => ?_⟩
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hnh : (n : ℝ) * (((t - s) / n : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) := by
    have h1 : (n : ℝ≥0) * ((t - s) / n) = t - s := by field_simp
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
    simpa using h2
  have hT0 : (0 : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hh0 : (0 : ℝ) ≤ (((t - s) / n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhT : (((t - s) / n : ℝ≥0) : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := by
    rw [← hnh]
    nlinarith
  have hTTm : ((t - s : ℝ≥0) : ℝ) ≤ (Tm : ℝ) :=
    NNReal.coe_le_coe.2 (tsub_le_self.trans htTm)
  have hTm0 : (0 : ℝ) ≤ (Tm : ℝ) := NNReal.coe_nonneg _
  have hpath : ∀ᵐ p ∂(Pr ν W), ∀ m ∈ Finset.range n, (if fullStep ζ s t n m p then
      |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0)
        ≤ stepBound K (M + C) k σ (((t - s) / n : ℝ≥0) : ℝ)
          (noiseAbs hk (mesh s t n m) ((t - s) / n) p)
          (noiseCube hk (mesh s t n m) ((t - s) / n) p) := by
    filter_upwards [ae_full_increments hS] with p hp
    intro m _
    split_ifs with hf
    · obtain ⟨hv, hpo⟩ := hp s t n m hf
      exact remTQ_bound_noise hS hψ s t n m p hf hv hpo
    · exact stepBound_nonneg hK hL (NNReal.coe_nonneg _) (noiseAbs_nonneg _ _ _ _)
        (noiseCube_nonneg _ _ _ _)
  have hint : ∀ m : ℕ, Integrable (fun p : Samp U N => stepBound K (M + C) k σ
      (((t - s) / n : ℝ≥0) : ℝ) (noiseAbs hk (mesh s t n m) ((t - s) / n) p)
        (noiseCube hk (mesh s t n m) ((t - s) / n) p)) (Pr ν W) := by
    intro m
    unfold stepBound
    exact ((integrable_const _).add ((integrable_noiseAbs hW hk _ _).const_mul _)).add
      ((integrable_noiseCube hW hk _ _).const_mul _)
  have hsumint := integrable_finsetSum (Finset.range n) fun m _ => hint m
  have hnonneg : 0 ≤ᵐ[Pr ν W] fun p => ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
      |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) := by
    refine ae_of_all _ fun p => Finset.sum_nonneg fun m _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  have hle : (fun p => ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
      |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0))
        ≤ᵐ[Pr ν W] fun p => ∑ m ∈ Finset.range n, stepBound K (M + C) k σ
          (((t - s) / n : ℝ≥0) : ℝ) (noiseAbs hk (mesh s t n m) ((t - s) / n) p)
          (noiseCube hk (mesh s t n m) ((t - s) / n) p) := by
    filter_upwards [hpath] with p hp
    exact Finset.sum_le_sum hp
  have step1 := integral_mono_of_nonneg hnonneg hsumint hle
  rw [integral_finsetSum _ (fun m _ => hint m)] at step1
  have hV : ∀ m : ℕ, ∫ p, stepBound K (M + C) k σ (((t - s) / n : ℝ≥0) : ℝ)
      (noiseAbs hk (mesh s t n m) ((t - s) / n) p) (noiseCube hk (mesh s t n m) ((t - s) / n) p)
        ∂(Pr ν W)
      = stepBound K (M + C) k σ (((t - s) / n : ℝ≥0) : ℝ)
          ((k : ℝ) * (Real.sqrt (((t - s) / n : ℝ≥0) : ℝ) * ∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos)))
          ((k : ℝ) * ((((t - s) / n : ℝ≥0) : ℝ) * Real.sqrt (((t - s) / n : ℝ≥0) : ℝ)
            * ∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos))) := fun m =>
    integral_stepBound hW K (M + C) (mesh s t n m) ((t - s) / n)
  simp only [hV, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at step1
  have step2 := sum_stepBound_le (K * (1 + (M + C)) ^ 3) (k : ℝ) (Real.sqrt (2 * σ))
    (∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos)) (∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos))
    (((t - s) / n : ℝ≥0) : ℝ) ((t - s : ℝ≥0) : ℝ) (Tm : ℝ) (n : ℝ) hc₀ hγ₁0 hγ₃0
    (Real.sqrt_nonneg _) (Nat.cast_nonneg _) hh0 hT0 hhT hTTm hTm0 hnh
  have hpos : 0 ≤ ((t - s : ℝ≥0) : ℝ) * Real.sqrt (((t - s) / n : ℝ≥0) : ℝ) :=
    mul_nonneg hT0 (Real.sqrt_nonneg _)
  have hmax := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ)
    ((K * (1 + (M + C)) ^ 3) * ((Tm : ℝ) * Real.sqrt (Tm : ℝ) + Real.sqrt (Tm : ℝ))
    + (K * (1 + (M + C)) ^ 3) * (Real.sqrt (2 * σ) * (k : ℝ) * (∫ x, ‖x‖ ^ (1 : ℝ) ∂(stdGaussian Pos))
      + Real.sqrt (2 * σ) ^ 3 * (k : ℝ) ^ 3 * (∫ x, ‖x‖ ^ (3 : ℝ) ∂(stdGaussian Pos))))) hpos
  unfold stepBound at step1 step2
  nlinarith [step1, step2, hmax]

/-! ### D8d: pathwise first-order Riemann defects -/

/-- Mesh points lie in `[s, t]`. -/
theorem mesh_bounds {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : m ≤ n) :
    s ≤ mesh s t n m ∧ mesh s t n m ≤ t := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm' : (m : ℝ) ≤ n := Nat.cast_le.2 hm
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hd : 0 ≤ ((t : ℝ) - s) / n := div_nonneg hts hn'.le
  have h1 : ((t : ℝ) - s) / n * m ≤ ((t : ℝ) - s) / n * n := mul_le_mul_of_nonneg_left hm' hd
  have h2 : ((t : ℝ) - s) / n * n = (t : ℝ) - s := div_mul_cancel₀ _ hn'.ne'
  have h3 : (0 : ℝ) ≤ ((t : ℝ) - s) / n * m := mul_nonneg hd (Nat.cast_nonneg _)
  constructor
  · rw [← NNReal.coe_le_coe, coe_mesh s t hst n m]
    linarith
  · rw [← NNReal.coe_le_coe, coe_mesh s t hst n m]
    linarith

/-- Every point of `(s, t]` lies in a cell `(mesh m, mesh (m+1)]` with `m < n`. -/
theorem exists_cell {s t : ℝ≥0} (hst : s < t) {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : u ∈ Set.Ioc (s : ℝ) (t : ℝ)) :
    ∃ m < n, u ∈ Set.Ioc ((mesh s t n m : ℝ≥0) : ℝ) ((mesh s t n (m + 1) : ℝ≥0) : ℝ) := by
  obtain ⟨hu1, hu2⟩ := hu
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hts : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
  have hh : 0 < ((t : ℝ) - s) / n := div_pos (by linarith) hn'
  have hnh : (n : ℝ) * (((t : ℝ) - s) / n) = (t : ℝ) - s := mul_div_cancel₀ _ hn'.ne'
  have hx0 : 0 < (u - s) / (((t : ℝ) - s) / n) := div_pos (by linarith) hh
  have hxn : (u - s) / (((t : ℝ) - s) / n) ≤ n := by
    rw [div_le_iff₀ hh]
    linarith
  have hj1 : 1 ≤ ⌈(u - s) / (((t : ℝ) - s) / n)⌉₊ := Nat.ceil_pos.2 hx0
  have hjn : ⌈(u - s) / (((t : ℝ) - s) / n)⌉₊ ≤ n := Nat.ceil_le.2 hxn
  set x : ℝ := (u - s) / (((t : ℝ) - s) / n) with hx_def
  set j : ℕ := ⌈x⌉₊ with hj_def
  have hlt : ((j - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 (by omega)
  have hle : x ≤ (j : ℝ) := Nat.le_ceil x
  have hx : (((t : ℝ) - s) / n) * x = u - s := by
    rw [hx_def]
    exact mul_div_cancel₀ _ hh.ne'
  have e : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hj1
  refine ⟨j - 1, by omega, ?_⟩
  rw [coe_mesh s t hst.le, coe_mesh s t hst.le]
  constructor
  · have := mul_lt_mul_of_pos_left hlt hh
    linarith
  · rw [e]
    have := mul_le_mul_of_nonneg_left hle hh.le
    linarith

/-- The cell integrand: summed velocity and drift differences from the left mesh point `mesh m`. -/
noncomputable def cellFun {k N : ℕ} (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) (u : ℝ) : ℝ :=
  ∑ i : Fin k, (‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖
    + ‖b u.toNNReal p i - b (mesh s t n m) p i‖)

open Classical in
/-- The Riemann integrand over `(s, t]`: on a full cell it is `K` times `cellFun` at the left
grid point `riemannPt`, and it is `0` otherwise. -/
noncomputable def riemannBound {k N : ℕ} (K : ℝ) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (b : ℝ≥0 → Samp U N → Fin k → Pos) (s t : ℝ≥0)
    (n : ℕ) (p : Samp U N) (u : ℝ) : ℝ :=
  if ENNReal.ofReal (riemannPt (s : ℝ) (t : ℝ) n u + ((t : ℝ) - s) / n) < ζ p then
    K * ∑ i : Fin k, (‖(Z u.toNNReal p i).2 - (Z (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i).2‖
      + ‖b u.toNNReal p i - b (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i‖)
  else 0

/-- Left mesh points and step lengths of a cell. -/
theorem mesh_le_succ (s t : ℝ≥0) (n m : ℕ) : mesh s t n m ≤ mesh s t n (m + 1) := by
  rw [mesh_succ_gen]
  exact le_self_add

/-- Velocity and drift differences on a full cell, bounded by `2M` and `2C`. -/
theorem cell_term_bdd {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) {s t : ℝ≥0} {n m : ℕ} {p : Samp U N}
    (hfull : fullStep ζ s t n m p) {u : ℝ} (hu : u ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ))
    (i : Fin k) :
    ‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖ ≤ 2 * M ∧
      ‖b u.toNNReal p i - b (mesh s t n m) p i‖ ≤ 2 * C := by
  have hgate : ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (mesh_le_succ s t n m)) hfull
  have hu' : u.toNNReal ≤ mesh s t n (m + 1) := Real.toNNReal_le_iff_le_coe.2 hu
  have hlt1 : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu') hfull
  constructor
  · calc ‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖
        ≤ ‖(Z u.toNNReal p i).2‖ + ‖(Z (mesh s t n m) p i).2‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hS.v_bdd p _ i hlt1) (hS.v_bdd p _ i hgate)
      _ = 2 * M := by ring
  · calc ‖b u.toNNReal p i - b (mesh s t n m) p i‖
        ≤ ‖b u.toNNReal p i‖ + ‖b (mesh s t n m) p i‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hS.b_bdd p _ i hlt1) (hS.b_bdd p _ i hgate)
      _ = 2 * C := by ring

/-- Time-measurability of the velocity of particle `i`. -/
theorem meas_vel {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (p : Samp U N) (i : Fin k) :
    Measurable fun u : ℝ => (Z u.toNNReal p i).2 :=
  (continuous_snd.comp ((continuous_apply i).comp (hS.cont p))).measurable.comp
    measurable_real_toNNReal

/-- Measurability of the drift of particle `i` in the real time variable. -/
theorem meas_drift {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (p : Samp U N) (i : Fin k) :
    Measurable fun u : ℝ => b u.toNNReal p i :=
  (measurable_pi_apply i).comp (hS.b_meas.comp (measurable_real_toNNReal.prodMk measurable_const))

/-- The cell integrand is measurable. -/
theorem measurable_cellFun {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) :
    Measurable (cellFun Z b s t n m p) := by
  unfold cellFun
  exact Finset.measurable_sum _ fun i _ =>
    (((meas_vel hS p i).sub measurable_const).norm).add
      (((meas_drift hS p i).sub measurable_const).norm)

/-- A measurable function bounded on `(x, y]` is interval integrable. -/
theorem intervalIntegrable_of_ae_bdd {f : ℝ → ℝ} (hf : Measurable f) {x y B : ℝ} (hxy : x ≤ y)
    (hB : ∀ u ∈ Set.Ioc x y, ‖f u‖ ≤ B) : IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le hxy]
  refine Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne
    hf.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => hB u hu)

/-- One full step of the Riemann defect is bounded by the integral of `K * cellFun` over the cell. -/
theorem riemann1_le_cell {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N)
    (hfull : fullStep ζ s t n m p) :
    |riemann1 (ψ := ψ) Z b s t n m p|
      ≤ K * ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), cellFun Z b s t n m p u := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hac : (mesh s t n m : ℝ) ≤ (mesh s t n (m + 1) : ℝ) := NNReal.coe_le_coe.2 (mesh_le_succ s t n m)
  have hP : ∀ i : Fin k, IntervalIntegrable
      (fun u : ℝ => ‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖) volume
      (mesh s t n m : ℝ) (mesh s t n (m + 1) : ℝ) := fun i =>
    intervalIntegrable_of_bdd (((meas_vel hS p i).sub measurable_const).norm) hac
      (fun u hu => by rw [norm_norm]; exact (cell_term_bdd hS hfull hu.2 i).1)
  have hQ : ∀ i : Fin k, IntervalIntegrable
      (fun u : ℝ => ‖b u.toNNReal p i - b (mesh s t n m) p i‖) volume
      (mesh s t n m : ℝ) (mesh s t n (m + 1) : ℝ) := fun i =>
    intervalIntegrable_of_bdd (((meas_drift hS p i).sub measurable_const).norm) hac
      (fun u hu => by rw [norm_norm]; exact (cell_term_bdd hS hfull hu.2 i).2)
  have hint : ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), cellFun Z b s t n m p u
      = ∑ i : Fin k, ((∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
          ‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖)
        + ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
          ‖b u.toNNReal p i - b (mesh s t n m) p i‖) := by
    unfold cellFun
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hP i).add (hQ i))]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_add (hP i) (hQ i)
  unfold riemann1
  refine (abs_fderiv_le hψ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_liftPV_le_sum _ _) hK).trans ?_
  rw [hint]
  apply mul_le_mul_of_nonneg_left _ hK
  refine Finset.sum_le_sum fun i _ => ?_
  exact add_le_add (intervalIntegral.norm_integral_le_integral_norm hac)
    (intervalIntegral.norm_integral_le_integral_norm hac)

open Classical in
omit [MeasurableSpace U] in
/-- On the cell `(mesh m, mesh (m+1)]` the Riemann integrand is the full-step value. -/
theorem riemannBound_cell {k N : ℕ} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {K : ℝ} {s t : ℝ≥0} (hst : s < t) {n m : ℕ} (hn : 0 < n)
    (p : Samp U N) {u : ℝ}
    (hu : u ∈ Set.Ioc ((mesh s t n m : ℝ≥0) : ℝ) ((mesh s t n (m + 1) : ℝ≥0) : ℝ)) :
    riemannBound K ζ Z b s t n p u
      = if fullStep ζ s t n m p then K * cellFun Z b s t n m p u else 0 := by
  have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
  have hh : (0 : ℝ) < ((t : ℝ) - s) / n := div_pos (by linarith) (Nat.cast_pos.2 hn)
  have hu' := hu
  rw [coe_mesh s t hst.le, coe_mesh s t hst.le] at hu'
  have hr : riemannPt (s : ℝ) (t : ℝ) n u = ((mesh s t n m : ℝ≥0) : ℝ) := by
    rw [coe_mesh s t hst.le]
    exact riemannPt_eq_of_mem hh m hu'
  have hsum : ((mesh s t n m : ℝ≥0) : ℝ) + ((t : ℝ) - s) / n = ((mesh s t n (m + 1) : ℝ≥0) : ℝ) := by
    rw [coe_mesh s t hst.le, coe_mesh s t hst.le]
    push_cast
    ring
  have hcond : ENNReal.ofReal (riemannPt (s : ℝ) (t : ℝ) n u + ((t : ℝ) - s) / n)
      = ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) := by
    rw [hr, hsum, ENNReal.ofReal_coe_nnreal]
  unfold riemannBound cellFun fullStep
  rw [hr, Real.toNNReal_coe, hsum, ENNReal.ofReal_coe_nnreal]
  split_ifs <;> rfl

omit [MeasurableSpace U] in
open Classical in
/-- The integral of the Riemann integrand over a cell. -/
theorem integral_riemannBound_cell {k N : ℕ} (K : ℝ) {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {s t : ℝ≥0}
    (hst : s < t) {n m : ℕ} (hn : 0 < n) (p : Samp U N) :
    ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), riemannBound K ζ Z b s t n p u
      = if fullStep ζ s t n m p then
          K * ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), cellFun Z b s t n m p u
        else 0 := by
  have hac : (mesh s t n m : ℝ) ≤ (mesh s t n (m + 1) : ℝ) := NNReal.coe_le_coe.2 (mesh_le_succ s t n m)
  by_cases hf : fullStep ζ s t n m p
  · simp only [hf, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae (g := fun u => K * cellFun Z b s t n m p u)]
    · exact intervalIntegral.integral_const_mul _ _
    · refine ae_of_all _ fun u hu => ?_
      rw [Set.uIoc_of_le hac] at hu
      rw [riemannBound_cell hst hn p hu]
      simp only [hf, ↓reduceIte]
  · simp only [hf, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0)]
    · simp
    · refine ae_of_all _ fun u hu => ?_
      rw [Set.uIoc_of_le hac] at hu
      rw [riemannBound_cell hst hn p hu]
      simp only [hf, ↓reduceIte]

open Classical in
/-- The Riemann integrand is bounded by `K k (2M + 2C)` on `(s, t]`. -/
theorem riemannBound_bdd {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hK : 0 ≤ K) {s t : ℝ≥0} (hst : s < t) {n : ℕ}
    (hn : 0 < n) (p : Samp U N) {u : ℝ} (hu : u ∈ Set.Ioc (s : ℝ) (t : ℝ)) :
    |riemannBound K ζ Z b s t n p u| ≤ K * ((k : ℝ) * (2 * M + 2 * C)) := by
  obtain ⟨m, _, hcell⟩ := exists_cell hst hn hu
  rw [riemannBound_cell hst hn p hcell]
  have hM := hS.M_nonneg
  have hC := hS.C_nonneg
  have hB : 0 ≤ K * ((k : ℝ) * (2 * M + 2 * C)) :=
    mul_nonneg hK (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  split_ifs with hf
  · have hcf : 0 ≤ cellFun Z b s t n m p u := by
      unfold cellFun
      exact Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsum : cellFun Z b s t n m p u ≤ (k : ℝ) * (2 * M + 2 * C) := by
      unfold cellFun
      calc ∑ i : Fin k, (‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖
              + ‖b u.toNNReal p i - b (mesh s t n m) p i‖)
          ≤ ∑ _i : Fin k, (2 * M + 2 * C) := Finset.sum_le_sum fun i _ => by
            obtain ⟨h1, h2⟩ := cell_term_bdd hS hf hcell.2 i
            linarith
        _ = (k : ℝ) * (2 * M + 2 * C) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg hK hcf)]
    exact mul_le_mul_of_nonneg_left hsum hK
  · rw [abs_zero]
    exact hB

open Classical in
/-- Measurability of the Riemann integrand in the time variable. -/
theorem measurable_riemannBound {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (K : ℝ) (s t : ℝ≥0) (n : ℕ) (p : Samp U N) :
    Measurable (fun u : ℝ => riemannBound K ζ Z b s t n p u) := by
  unfold riemannBound
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt
      (Measurable.ennreal_ofReal ((measurable_riemannPt _ _ _).add_const _)) measurable_const
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    exact Measurable.add
      ((((meas_vel hS p i).sub ((meas_vel hS p i).comp (measurable_riemannPt _ _ _))).norm))
      ((((meas_drift hS p i).sub ((meas_drift hS p i).comp (measurable_riemannPt _ _ _))).norm))

omit [MeasurableSpace U] in
open Classical in
/-- Past the stopping time the Riemann integrand vanishes. -/
theorem riemannBound_eq_zero_of_ge {k N : ℕ} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {K : ℝ}
    {s t : ℝ≥0} (hst : s < t) {n : ℕ} (hn : 0 < n) (p : Samp U N) {u : ℝ}
    (hu : u ∈ Set.Ioc (s : ℝ) (t : ℝ)) (hζ : ζ p ≤ ENNReal.ofReal u) :
    riemannBound K ζ Z b s t n p u = 0 := by
  obtain ⟨m, _, hcell⟩ := exists_cell hst hn hu
  rw [riemannBound_cell hst hn p hcell]
  have hf : ¬ fullStep ζ s t n m p := by
    intro hf
    have hle : ENNReal.ofReal u ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hcell.2)
    exact absurd (lt_of_le_of_lt (hζ.trans hle) hf) (lt_irrefl _)
  simp only [hf, ↓reduceIte]

open Classical in
/-- The sum of the Riemann defects over the full steps is at most the integral of the bound. -/
theorem sum_riemann1_le_integral {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s < t) {n : ℕ}
    (hn : 0 < n) (p : Samp U N) :
    ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
      ≤ ∫ u in (s : ℝ)..(t : ℝ), riemannBound K ζ Z b s t n p u := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hint : ∀ m < n, IntervalIntegrable (riemannBound K ζ Z b s t n p) volume
      ((mesh s t n m : ℝ≥0) : ℝ) ((mesh s t n (m + 1) : ℝ≥0) : ℝ) := by
    intro m hm
    have hb1 := mesh_bounds hst.le hn (m := m) hm.le
    have hb2 := mesh_bounds hst.le hn (m := m + 1) hm
    refine intervalIntegrable_of_ae_bdd (B := K * ((k : ℝ) * (2 * M + 2 * C)))
      (measurable_riemannBound hS K s t n p)
      (NNReal.coe_le_coe.2 (mesh_le_succ s t n m)) ?_
    intro u hu
    rw [Real.norm_eq_abs]
    exact riemannBound_bdd hS hK hst hn p
      (Set.Ioc_subset_Ioc (NNReal.coe_le_coe.2 hb1.1) (NNReal.coe_le_coe.2 hb2.2) hu)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := riemannBound K ζ Z b s t n p)
    (a := fun m : ℕ => ((mesh s t n m : ℝ≥0) : ℝ)) (n := n) hint
  simp only [mesh_zero, mesh_last s t hn hst.le] at hsum
  rw [← hsum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [integral_riemannBound_cell K hst hn p]
  split_ifs with hf
  · exact riemann1_le_cell hS hψ s t n m p hf
  · exact le_rfl

open Classical in
/-- Pointwise convergence of the Riemann integrand to `0` on `(s, t]`. -/
theorem tendsto_riemannBound {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) {s t : ℝ≥0} (hst : s < t) (p : Samp U N) {u : ℝ}
    (hu : u ∈ Set.Ioc (s : ℝ) (t : ℝ)) :
    Tendsto (fun n : ℕ => riemannBound K ζ Z b s t n p u) atTop (𝓝 0) := by
  by_cases hζ : ζ p ≤ ENNReal.ofReal u
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (riemannBound_eq_zero_of_ge hst (by omega) p hu hζ).symm
  · have hζ' : ENNReal.ofReal u < ζ p := not_le.1 hζ
    obtain ⟨r, _, hur, hrζ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hζ'
    have hur' : u < r := (ENNReal.ofReal_lt_ofReal_iff'.1 hur).1
    have hsu : (s : ℝ) < u := hu.1
    have hL1 : Tendsto (fun n : ℕ => riemannPt (s : ℝ) (t : ℝ) n u) atTop (𝓝 u) :=
      tendsto_riemannPt (NNReal.coe_lt_coe.2 hst) hsu
    have hL2 : Tendsto (fun n : ℕ => riemannPt (s : ℝ) (t : ℝ) n u + ((t : ℝ) - s) / n) atTop
        (𝓝 u) := by
      have h2 : Tendsto (fun n : ℕ => ((t : ℝ) - s) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using hL1.add h2
    have hev : ∀ᶠ n : ℕ in atTop, riemannPt (s : ℝ) (t : ℝ) n u + ((t : ℝ) - s) / n < r :=
      hL2.eventually (Iio_mem_nhds hur')
    have hLnn : Tendsto (fun n : ℕ => (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal) atTop
        (𝓝 u.toNNReal) :=
      (continuous_real_toNNReal.tendsto u).comp hL1
    have hbT : Tendsto (fun n : ℕ => b (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p) atTop
        (𝓝 (b u.toNNReal p)) :=
      (hS.b_cont p u.toNNReal hζ').tendsto.comp hLnn
    have hterm : ∀ i : Fin k, Tendsto (fun n : ℕ =>
        ‖(Z u.toNNReal p i).2 - (Z (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i).2‖
          + ‖b u.toNNReal p i - b (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i‖) atTop (𝓝 0) := by
      intro i
      have hc : Continuous (fun τ : ℝ≥0 => (Z τ p i).2) :=
        continuous_snd.comp ((continuous_apply i).comp (hS.cont p))
      have hv : Tendsto (fun n : ℕ => (Z (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i).2) atTop
          (𝓝 (Z u.toNNReal p i).2) := (hc.tendsto _).comp hLnn
      have h1 : Tendsto (fun n : ℕ => ‖(Z u.toNNReal p i).2
          - (Z (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i).2‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hv).congr fun n => norm_sub_rev _ _
      have h2 : Tendsto (fun n : ℕ => ‖b u.toNNReal p i
          - b (riemannPt (s : ℝ) (t : ℝ) n u).toNNReal p i‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1 hbT i)).congr
          fun n => norm_sub_rev _ _
      have h3 := h1.add h2
      rw [add_zero] at h3
      exact h3
    have hcont := (tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun i _ => hterm i)).const_mul K
    rw [Finset.sum_const_zero, mul_zero] at hcont
    refine hcont.congr' ?_
    filter_upwards [hev, eventually_ge_atTop 1] with n hnr hn
    have hcond : ENNReal.ofReal (riemannPt (s : ℝ) (t : ℝ) n u + ((t : ℝ) - s) / n) < ζ p :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Set.mem_Iio.1 hnr).le) hrζ
    unfold riemannBound
    simp only [hcond, ↓reduceIte]

open Classical in
/-- Dominated convergence for the Riemann integrand over `[s, t]`. -/
theorem tendsto_integral_riemannBound {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hK : 0 ≤ K) {s t : ℝ≥0} (hst : s < t) (p : Samp U N) :
    Tendsto (fun n : ℕ => ∫ u in (s : ℝ)..(t : ℝ), riemannBound K ζ Z b s t n p u) atTop (𝓝 0) := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst.le
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun u : ℝ => riemannBound K ζ Z b s t n p u) (volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))) :=
    Filter.Eventually.of_forall fun n => (measurable_riemannBound hS K s t n p).aestronglyMeasurable
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (s : ℝ) (t : ℝ) →
      ‖riemannBound K ζ Z b s t n p u‖ ≤ K * ((k : ℝ) * (2 * M + 2 * C)) := by
    refine Filter.eventually_atTop.2 ⟨1, fun n hn => ae_of_all _ fun u hu => ?_⟩
    rw [Set.uIoc_of_le hst'] at hu
    rw [Real.norm_eq_abs]
    exact riemannBound_bdd hS hK hst (by omega) p hu
  have hlim : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (s : ℝ) (t : ℝ) →
      Tendsto (fun n : ℕ => riemannBound K ζ Z b s t n p u) atTop (𝓝 ((fun _ => (0 : ℝ)) u)) :=
    ae_of_all _ fun u hu => by
      rw [Set.uIoc_of_le hst'] at hu
      exact tendsto_riemannBound hS hst p hu
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := atTop) (a := (s : ℝ)) (b := (t : ℝ)) (f := fun _ => (0 : ℝ))
    (F := fun n u => riemannBound K ζ Z b s t n p u)
    (fun _ => K * ((k : ℝ) * (2 * M + 2 * C))) hmeas hbound intervalIntegrable_const hlim
  simpa using key

open Classical in
/-- **D8d (first-order Riemann defects, pathwise).** For every path the Riemann defects over the
full steps tend to `0`, by dominated convergence in the time variable. -/
theorem sum_riemann1_tendsto {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0) (p : Samp U N) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0))
      atTop (𝓝 0) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hnn : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range n,
      (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0) := fun n =>
    Finset.sum_nonneg fun m _ => by split_ifs <;> simp
  rcases lt_or_ge s t with hst | hts
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_integral_riemannBound hS hK hst p) (Filter.Eventually.of_forall hnn) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact sum_riemann1_le_integral hS hψ hst (by omega) p
  · have hz : ∀ n : ℕ, ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0) ≤ 0 :=
      fun n => by simpa [tsub_eq_zero_of_le hts] using sum_riemann1_le hS hψ s t n p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_const_nhds hnn hz

end VPFPChaos.Dynkin
