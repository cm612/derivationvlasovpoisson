module

public import VPFPChaos.Infra.Dynkin.Moments
public import VPFPChaos.Infra.Dynkin.System
public import VPFPChaos.Infra.Dynkin.StepAlg
public import VPFPChaos.Infra.Dynkin.Mesh

/-!
# One-step estimates (D8)

Blueprint `harness/blueprint/DYNKIN.md`, section D8: the step definitions, the bounds used in
the one-step estimates, and `integral_stepPoly` (D8a).

Correction: `integral_stepPoly` (D8a) takes the hypothesis `0 ≤ σ`. For `σ < 0` the noise
vanishes (`√(2σ) = 0`) while `genK` keeps the term `σ Δ`, so the identity is false there. The
setting `Interaction` has `σ > 0`.
-/

@[expose] public section

namespace VPFPChaos.Dynkin

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U]

/-- Sum of the norms of the slice maps: a bound on the basis slices. -/
theorem norm_sliceCLM_eB_le {k : ℕ} (i : Fin k) (a : Fin 3) :
    ‖sliceCLM i (eB a)‖ ≤ ∑ j : Fin k, ‖sliceCLM (k := k) j‖ := by
  have h1 : ‖sliceCLM i (eB a)‖ ≤ ‖sliceCLM i‖ * ‖eB a‖ := ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖eB a‖ = 1 := eB.norm_eq_one a
  have h3 : ‖sliceCLM i‖ ≤ ∑ j : Fin k, ‖sliceCLM (k := k) j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  rw [h2, mul_one] at h1
  linarith

/-- The first derivative of `ψ` is bounded on vectors. -/
theorem abs_fderiv_le {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z : Fin k → Phase) (w : Fin k → Phase) : |fderiv ℝ ψ z w| ≤ K * ‖w‖ := by
  have h := ContinuousLinearMap.le_opNorm (fderiv ℝ ψ z) w
  rw [Real.norm_eq_abs] at h
  calc |fderiv ℝ ψ z w| ≤ ‖fderiv ℝ ψ z‖ * ‖w‖ := h
    _ ≤ K * ‖w‖ := mul_le_mul_of_nonneg_right (hψ.bound1 z) (norm_nonneg _)

/-- The second derivative of `ψ` is bounded on pairs of vectors. -/
theorem abs_fderiv2_le {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z : Fin k → Phase) (x y : Fin k → Phase) :
    |fderiv ℝ (fderiv ℝ ψ) z x y| ≤ K * ‖x‖ * ‖y‖ := by
  have h := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 ψ z) ![x, y]
  rw [Fin.prod_univ_two] at h
  have e : iteratedFDeriv ℝ 2 ψ z ![x, y] = fderiv ℝ (fderiv ℝ ψ) z x y := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [e] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ ψ) z x y‖ ≤ ‖iteratedFDeriv ℝ 2 ψ z‖ * (‖x‖ * ‖y‖) := h
    _ ≤ K * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_right (hψ.bound2 z) (by positivity)
    _ = K * ‖x‖ * ‖y‖ := by ring

/-- The lifted velocity-position vector is bounded by `R` when its entries are. -/
theorem norm_liftPV_le {k : ℕ} (v β : Fin k → Pos) {R : ℝ} (hR : 0 ≤ R)
    (hv : ∀ i, ‖v i‖ ≤ R) (hb : ∀ i, ‖β i‖ ≤ R) : ‖liftPV v β‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro j
  rw [Prod.norm_def]
  exact max_le (hv j) (hb j)

/-- Continuity of the drift and the Taylor data in the configuration. -/
theorem continuous_fderiv_liftPV {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous fun q : (Fin k → Phase) × (Fin k → Pos) =>
      fderiv ℝ ψ q.1 (liftPV (fun i => (q.1 i).2) q.2) := by
  have hc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hl : Continuous fun q : (Fin k → Phase) × (Fin k → Pos) =>
      liftPV (fun i => (q.1 i).2) q.2 := by
    unfold liftPV
    refine continuous_pi fun i => ?_
    exact (continuous_snd.comp ((continuous_apply i).comp continuous_fst)).prodMk
      ((continuous_apply i).comp continuous_snd)
  exact (hc.comp continuous_fst).clm_apply hl


section step

variable {k N : ℕ} (hk : k ≤ N) (σ : ℝ) {ψ : (Fin k → Phase) → ℝ}
  (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
  (b : ℝ≥0 → Samp U N → Fin k → Pos)

/-- The Gaussian noise vector of the step `[r, r+h]` for the first `k` particles. -/
noncomputable def noiseVec (r h : ℝ≥0) (p : Samp U N) : Fin k → Pos :=
  fun i => Real.sqrt (2 * σ) • incr r h p (Fin.castLE hk i)

/-- The one-step remainder `ρ_m`: increment of `ψ(Z)` minus the step polynomial on `{t_m < ζ}`. -/
noncomputable def stepRem (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p)
    - (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s : ℝ≥0) / n : ℝ≥0) : ℝ)
          (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)

/-- Full step: the stopping time is after the end of the step. -/
def fullStep (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : Prop :=
  ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) < ζ p

/-- Straddling step: the stopping time is inside the step. -/
def stradStep (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : Prop :=
  ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p ∧ ζ p ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞)

/-- First-order Riemann defect on a full step: `Dψ(Z_m)[(∫(V_u-V_m), ∫(b_u-b_m))]`. -/
noncomputable def riemann1 (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  fderiv ℝ ψ (Z (mesh s t n m) p)
    (liftPV (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2))
          (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              (b u.toNNReal p i - b (mesh s t n m) p i)))

/-- Taylor remainder on a step. -/
noncomputable def remT (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  ψ (Z (mesh s t n m) p + (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)) - ψ (Z (mesh s t n m) p)
    - fderiv ℝ ψ (Z (mesh s t n m) p) (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)
    - (1 / 2) * iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p,
          Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p]

/-- Quadratic mismatch on a step: the true increment against the pure noise increment. -/
noncomputable def remQ (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  (1 / 2) * (iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p,
          Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p]
    - iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![liftPV 0 (noiseVec hk σ (mesh s t n m) ((t - s) / n) p),
          liftPV 0 (noiseVec hk σ (mesh s t n m) ((t - s) / n) p)])

end step

/-- The noise coordinate `⟨e_a, ΔW_i⟩` of the step `[r, r+h]`. -/
noncomputable def noiseCoord {k N : ℕ} (hk : k ≤ N) (r h : ℝ≥0) (i : Fin k) (a : Fin 3)
    (p : Samp U N) : ℝ :=
  inner ℝ (eB a) (incr r h p (Fin.castLE hk i))

/-- The gate `{r < ζ}` is `filt r`-measurable, since `ζ` is a stopping time. -/
theorem measurableSet_gate {k N : ℕ} {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {C M : ℝ}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {hk : k ≤ N} {σ : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (r : ℝ≥0) :
    MeasurableSet[filt (U := U) (N := N) r] {p : Samp U N | (r : ℝ≥0∞) < ζ p} := by
  have h : {p : Samp U N | (r : ℝ≥0∞) < ζ p} = {p : Samp U N | ζ p ≤ (r : ℝ≥0∞)}ᶜ := by
    ext p
    simp [not_le]
  rw [h]
  exact (hS.stop r).compl


/-- A product of a bounded factor with a factor bounded on the gate is bounded. -/
theorem abs_mul_le_of_gate {Ω : Type*} {g F : Ω → ℝ} {on : Ω → Prop} {B c : ℝ}
    (hB0 : 0 ≤ B) (hc : 0 ≤ c) (hg : ∀ p, |g p| ≤ B) (hg0 : ∀ p, ¬ on p → g p = 0)
    (hF : ∀ p, on p → |F p| ≤ c) (p : Ω) : |g p * F p| ≤ B * c := by
  by_cases hp : on p
  · rw [abs_mul]
    exact mul_le_mul (hg p) (hF p hp) (abs_nonneg _) hB0
  · rw [hg0 p hp, zero_mul, abs_zero]
    exact mul_nonneg hB0 hc

/-- A bounded measurable real function is integrable for a probability measure. -/
theorem integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ p, |f p| ≤ c) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hc p)

/-- The Kronecker collapse of the quadratic noise terms (orthonormal basis). -/
theorem sum_collapse {k : ℕ} (c h σ : ℝ) (hc : 1 / 2 * (c * c) = σ)
    (I : Fin k → Fin 3 → Fin k → Fin 3 → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b : Fin 3,
        c * c * (h * (if i = j then (if a = b then (1 : ℝ) else 0) else 0) * I j b i a)
      = h * ∑ i : Fin k, ∑ a : Fin 3, σ * I i a i a := by
  have hinner : ∀ (i : Fin k) (a : Fin 3), ∑ j : Fin k, ∑ b : Fin 3,
      c * c * (h * (if i = j then (if a = b then (1 : ℝ) else 0) else 0) * I j b i a)
        = c * c * (h * I i a i a) := by
    intro i a
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ]
  simp only [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [← hc]
  ring

/-- Core one-step identity for a bounded gate factor `g` (vanishing off `{r < ζ}`): the
expectation of `g · stepPoly` is `h` times the expectation of `g · genK` (D8a). -/
theorem integral_gated_stepPoly {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hW : IsWienerMeasure W) (hσ : 0 ≤ σ) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (r h : ℝ≥0) {g : Samp U N → ℝ} (hg : Measurable[filt r] g) {B : ℝ}
    (hgB : ∀ p, |g p| ≤ B) (hg0 : ∀ p, ¬ ((r : ℝ≥0∞) < ζ p) → g p = 0) :
    ∫ p, g p * stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) ∂(Pr ν W)
      = (h : ℝ) * ∫ p, g p * genK σ ψ (Z r p) (b r p) ∂(Pr ν W) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  obtain ⟨Bc, hBc0, hBc⟩ : ∃ Bc : ℝ, 0 ≤ Bc ∧ ∀ p, |g p| ≤ Bc :=
    ⟨max B 0, le_max_right _ _, fun p => (hgB p).trans (le_max_left _ _)⟩
  have hZm : Measurable (Z r) := (hS.adapted r).mono (filt_le r) le_rfl
  have hbm : Measurable (b r) := (hS.b_adapted r).mono (filt_le r) le_rfl
  have hgm : Measurable g := hg.mono (filt_le r) le_rfl
  have hψ2 : ContDiff ℝ 2 ψ := hψ.contDiff.of_le (by norm_num)
  have hd1 : ContDiff ℝ 2 (fderiv ℝ ψ) := hψ.contDiff.fderiv_right (by norm_num)
  have hcD : Continuous (fderiv ℝ ψ) := hψ2.continuous_fderiv (by norm_num)
  have hcD2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := hd1.continuous_fderiv (by norm_num)
  have hCs : 0 ≤ ∑ j : Fin k, ‖sliceCLM (k := k) j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hR : 0 ≤ max M C := le_max_of_le_left hS.M_nonneg
  -- measurability of the drift, the slice derivatives and the second derivatives
  have mDL : Measurable (fun p => fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p))) :=
    (continuous_fderiv_liftPV hψ2).measurable.comp (hZm.prodMk hbm)
  have mDi : ∀ (i : Fin k) (a : Fin 3),
      Measurable[filt (U := U) (N := N) r] (fun p => fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) :=
    fun i a => ((hcD.clm_apply continuous_const).measurable).comp (hS.adapted r)
  have mD2 : ∀ (i j : Fin k) (a b' : Fin 3),
      Measurable[filt (U := U) (N := N) r]
        (fun p => fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a))) :=
    fun i j a b' => (((hcD2.clm_apply continuous_const).clm_apply continuous_const).measurable).comp
      (hS.adapted r)
  -- the noise coordinates are integrable
  have intX : ∀ (i : Fin k) (a : Fin 3),
      Integrable (fun p => noiseCoord hk r h i a p) (Pr ν W) := by
    intro i a
    have hF : Measurable (fun x : Fin N → Pos => inner ℝ (eB a) (x (Fin.castLE hk i))) :=
      (continuous_const.inner (continuous_apply _)).measurable
    have h1 : Integrable (fun x : Fin N → Pos => inner ℝ (eB a) (x (Fin.castLE hk i)))
        (Measure.pi fun _ : Fin N => gaussPos h) :=
      (integrable_eval_pi h (f := fun y : Pos => inner ℝ (eB a) y)
        (continuous_const.inner continuous_id).measurable (Fin.castLE hk i)).2
        (integrable_inner_gaussPos _ h)
    exact (integrable_incr_iff hW r h hF).2 h1
  have intXX : ∀ (i j : Fin k) (a b' : Fin 3),
      Integrable (fun p => noiseCoord hk r h i a p * noiseCoord hk r h j b' p) (Pr ν W) := by
    intro i j a b'
    have hF : Measurable (fun x : Fin N → Pos =>
        inner ℝ (eB a) (x (Fin.castLE hk i)) * inner ℝ (eB b') (x (Fin.castLE hk j))) :=
      ((continuous_const.inner (continuous_apply _)).mul
        (continuous_const.inner (continuous_apply _))).measurable
    exact (integrable_incr_iff hW r h hF).2 (integrable_inner_mul_pi h _ _ _ _)
  -- pointwise bounds
  have bDi : ∀ (i : Fin k) (a : Fin 3) (p : Samp U N),
      |fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))| ≤ max K 0 * ∑ l : Fin k, ‖sliceCLM (k := k) l‖ :=
    fun i a p => (abs_fderiv_le hψ (Z r p) _).trans
      (mul_le_mul (le_max_left K 0) (norm_sliceCLM_eB_le i a) (norm_nonneg _) (le_max_right _ _))
  have bD2 : ∀ (i j : Fin k) (a b' : Fin 3) (p : Samp U N),
      |fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a))|
        ≤ max K 0 * (∑ l : Fin k, ‖sliceCLM (k := k) l‖) * (∑ l : Fin k, ‖sliceCLM (k := k) l‖) :=
    fun i j a b' p => (abs_fderiv2_le hψ _ _ _).trans
      (mul_le_mul (mul_le_mul (le_max_left K 0) (norm_sliceCLM_eB_le j b') (norm_nonneg _)
        (le_max_right _ _)) (norm_sliceCLM_eB_le i a) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) hCs))
  have bgDL : ∀ p, |g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p))|
      ≤ Bc * (max K 0 * max M C) :=
    fun p => abs_mul_le_of_gate hBc0 (mul_nonneg (le_max_right _ _) hR) hBc hg0
      (fun q hq => (abs_fderiv_le hψ _ _).trans (mul_le_mul (le_max_left K 0)
        (norm_liftPV_le _ _ hR (fun i => (hS.v_bdd q r i hq).trans (le_max_left _ _))
          (fun i => (hS.b_bdd q r i hq).trans (le_max_right _ _)))
        (norm_nonneg _) (le_max_right _ _))) p
  have bgDi : ∀ (i : Fin k) (a : Fin 3) (p : Samp U N),
      |g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))|
        ≤ Bc * (max K 0 * ∑ l : Fin k, ‖sliceCLM (k := k) l‖) :=
    fun i a p => abs_mul_le_of_gate hBc0 (mul_nonneg (le_max_right _ _) hCs) hBc hg0
      (fun q _ => bDi i a q) p
  have bgD2 : ∀ (i j : Fin k) (a b' : Fin 3) (p : Samp U N),
      |g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a))|
        ≤ Bc * (max K 0 * (∑ l : Fin k, ‖sliceCLM (k := k) l‖) * (∑ l : Fin k, ‖sliceCLM (k := k) l‖)) :=
    fun i j a b' p => abs_mul_le_of_gate hBc0
      (mul_nonneg (mul_nonneg (le_max_right _ _) hCs) hCs) hBc hg0 (fun q _ => bD2 i j a b' q) p
  -- integrability of the terms
  have iDL : Integrable (fun p => g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p)))
      (Pr ν W) := integrable_of_abs_le (hgm.mul mDL) bgDL
  have mgDi : ∀ (i : Fin k) (a : Fin 3),
      Measurable (fun p => g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) :=
    fun i a => hgm.mul ((mDi i a).mono (filt_le r) le_rfl)
  have mgD2 : ∀ (i j : Fin k) (a b' : Fin 3),
      Measurable (fun p => g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a))) :=
    fun i j a b' => hgm.mul ((mD2 i j a b').mono (filt_le r) le_rfl)
  have iD2 : ∀ (i j : Fin k) (a b' : Fin 3),
      Integrable (fun p => g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
        (Pr ν W) := fun i j a b' => integrable_of_abs_le (mgD2 i j a b') (bgD2 i j a b')
  have iXD : ∀ (i : Fin k) (a : Fin 3),
      Integrable (fun p => (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) * noiseCoord hk r h i a p)
        (Pr ν W) := fun i a =>
    (intX i a).bdd_mul (mgDi i a).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact bgDi i a p)
  have iXXD : ∀ (i j : Fin k) (a b' : Fin 3),
      Integrable (fun p => (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
        * (noiseCoord hk r h i a p * noiseCoord hk r h j b' p)) (Pr ν W) := fun i j a b' =>
    (intXX i j a b').bdd_mul (mgD2 i j a b').aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact bgD2 i j a b' p)
  -- pointwise decomposition of `g · stepPoly`
  have hWn : ∀ (i : Fin k) (a : Fin 3) (p : Samp U N),
      inner ℝ (eB a) (noiseVec hk σ r h p i) = Real.sqrt (2 * σ) * noiseCoord hk r h i a p := by
    intro i a p
    simp only [noiseVec, noiseCoord, real_inner_smul_right]
  have hdec : ∀ p, g p * stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p)
      = (h : ℝ) * (g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p)))
        + ∑ i : Fin k, ∑ a : Fin 3,
            (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p)
        + (1 / 2) * ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b' : Fin 3,
            (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
              * ((Real.sqrt (2 * σ) * noiseCoord hk r h i a p) * (Real.sqrt (2 * σ) * noiseCoord hk r h j b' p)) := by
    intro p
    rw [stepPoly_decomp]
    simp only [hWn, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · ring
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring
  -- integrals of the linear noise terms vanish
  have hzero : ∀ (i : Fin k) (a : Fin 3),
      ∫ p, (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) * noiseCoord hk r h i a p ∂(Pr ν W) = 0 :=
    fun i a => integral_mul_incr_inner hW r h (Fin.castLE hk i) (eB a)
      (hg.mul (mDi i a)) (bgDi i a)
  have hzero' : ∀ (i : Fin k) (a : Fin 3),
      ∫ p, (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p)
        ∂(Pr ν W) = 0 := by
    intro i a
    have e : (fun p => (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a)))
        * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p))
        = fun p => Real.sqrt (2 * σ) * ((g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a)))
          * noiseCoord hk r h i a p) := funext fun p => by ring
    rw [e, integral_const_mul, hzero i a, mul_zero]
  -- integrals of the quadratic noise terms
  have hquad : ∀ (i j : Fin k) (a b' : Fin 3),
      ∫ p, (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
          * ((Real.sqrt (2 * σ) * noiseCoord hk r h i a p) * (Real.sqrt (2 * σ) * noiseCoord hk r h j b' p))
          ∂(Pr ν W)
        = Real.sqrt (2 * σ) * Real.sqrt (2 * σ) *
          ((h : ℝ) * (if Fin.castLE hk i = Fin.castLE hk j then inner ℝ (eB a) (eB b') else 0)
            * ∫ p, g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a))
              ∂(Pr ν W)) := by
    intro i j a b'
    have e : (fun p => (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
        * ((Real.sqrt (2 * σ) * noiseCoord hk r h i a p) * (Real.sqrt (2 * σ) * noiseCoord hk r h j b' p)))
        = fun p => (Real.sqrt (2 * σ) * Real.sqrt (2 * σ)) *
          ((g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
            * (noiseCoord hk r h i a p * noiseCoord hk r h j b' p)) := funext fun p => by ring
    rw [e, integral_const_mul]
    congr 1
    exact integral_mul_incr_inner_mul hW r h (Fin.castLE hk i) (Fin.castLE hk j) (eB a) (eB b')
      (hg.mul (mD2 i j a b')) (bgD2 i j a b')
  -- integrability of the three pieces of the decomposition
  have iSI : ∀ (i : Fin k) (a : Fin 3),
      Integrable (fun p => (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a)))
        * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p)) (Pr ν W) := fun i a =>
    ((iXD i a).const_mul (Real.sqrt (2 * σ))).congr (ae_of_all _ fun p => by ring)
  have iSQ : ∀ (i j : Fin k) (a b' : Fin 3),
      Integrable (fun p => (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
        * ((Real.sqrt (2 * σ) * noiseCoord hk r h i a p) * (Real.sqrt (2 * σ) * noiseCoord hk r h j b' p)))
        (Pr ν W) := fun i j a b' =>
    ((iXXD i j a b').const_mul (Real.sqrt (2 * σ) * Real.sqrt (2 * σ))).congr
      (ae_of_all _ fun p => by ring)
  have hS2 : Integrable (fun p => ∑ i : Fin k, ∑ a : Fin 3,
      (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a))) * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p))
      (Pr ν W) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => iSI i a
  have hS3 : Integrable (fun p => ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b' : Fin 3,
      (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
        * ((Real.sqrt (2 * σ) * noiseCoord hk r h i a p) * (Real.sqrt (2 * σ) * noiseCoord hk r h j b' p)))
      (Pr ν W) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b' _ => iSQ i j a b'
  have hAint : Integrable (fun p => (h : ℝ) * (g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p))))
      (Pr ν W) := iDL.const_mul _
  -- assemble the left side
  have hA2 : Integrable (fun p => (h : ℝ) * (g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p)))
      + ∑ i : Fin k, ∑ a : Fin 3, (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a)))
          * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p)) (Pr ν W) := hAint.add hS2
  have hS2val : ∫ p, ∑ i : Fin k, ∑ a : Fin 3, (g p * fderiv ℝ ψ (Z r p) (sliceCLM i (eB a)))
      * (Real.sqrt (2 * σ) * noiseCoord hk r h i a p) ∂(Pr ν W) = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => iSI i a]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun a _ => iSI i a]
    exact Finset.sum_eq_zero fun a _ => hzero' i a
  have hS3val : ∫ p, ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b' : Fin 3,
      (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)))
        * ((Real.sqrt (2 * σ) * noiseCoord hk r h i a p) * (Real.sqrt (2 * σ) * noiseCoord hk r h j b' p))
      ∂(Pr ν W)
      = ∑ i : Fin k, ∑ a : Fin 3, ∑ j : Fin k, ∑ b' : Fin 3,
          Real.sqrt (2 * σ) * Real.sqrt (2 * σ) *
          ((h : ℝ) * (if Fin.castLE hk i = Fin.castLE hk j then inner ℝ (eB a) (eB b') else 0)
            * ∫ p, g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a))
              ∂(Pr ν W)) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b' _ => iSQ i j a b']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun b' _ => iSQ i j a b']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b' _ => iSQ i j a b']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun b' _ => iSQ i j a b']
    exact Finset.sum_congr rfl fun b' _ => hquad i j a b'
  rw [integral_congr_ae (ae_of_all _ hdec), integral_add hA2 (hS3.const_mul _),
    integral_add hAint hS2, integral_const_mul, hS2val, integral_const_mul, hS3val]
  have hgenK : ∀ p, g p * genK σ ψ (Z r p) (b r p) = g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p))
      + ∑ i : Fin k, ∑ a : Fin 3, σ * (g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM i (eB a)) (sliceCLM i (eB a))) := by
    intro p
    rw [genK_eq_quadratic hψ2]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have hgenKint : ∫ p, g p * genK σ ψ (Z r p) (b r p) ∂(Pr ν W)
      = ∫ p, g p * fderiv ℝ ψ (Z r p) (liftPV (fun i => (Z r p i).2) (b r p)) ∂(Pr ν W)
        + ∑ i : Fin k, ∑ a : Fin 3, σ * ∫ p, g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM i (eB a)) (sliceCLM i (eB a)) ∂(Pr ν W) := by
    rw [integral_congr_ae (ae_of_all _ hgenK), integral_add iDL
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => (iD2 i i a a).const_mul σ)]
    congr 1
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => (iD2 i i a a).const_mul σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun a _ => (iD2 i i a a).const_mul σ]
    exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  have hc : (1 / 2 : ℝ) * (Real.sqrt (2 * σ) * Real.sqrt (2 * σ)) = σ := by
    rw [Real.mul_self_sqrt (by linarith)]
    ring
  have key := sum_collapse (Real.sqrt (2 * σ)) (h : ℝ) σ hc
    (fun j b' i a => ∫ p, g p * fderiv ℝ (fderiv ℝ ψ) (Z r p) (sliceCLM j (eB b')) (sliceCLM i (eB a)) ∂(Pr ν W))
  simp only [Fin.castLE_inj, OrthonormalBasis.inner_eq_ite]
  rw [hgenKint, mul_add, add_zero, key]



/-- D8a (exact): the expectation of the step polynomial on `{r < ζ}` is `h` times the generator
there. The hypothesis `0 ≤ σ` is the correction noted in the module documentation. -/
theorem integral_stepPoly {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hW : IsWienerMeasure W) (hσ : 0 ≤ σ) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (r h : ℝ≥0) {G : Samp U N → ℝ} (hG : Measurable[filt r] G) {B : ℝ}
    (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (if (r : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) else 0) ∂(Pr ν W)
      = (h : ℝ) * ∫ p, G p * (if (r : ℝ≥0∞) < ζ p then genK σ ψ (Z r p) (b r p) else 0)
        ∂(Pr ν W) := by
  have hgate := measurableSet_gate hS r
  have hgm : Measurable[filt r] (fun p => G p * (if (r : ℝ≥0∞) < ζ p then (1 : ℝ) else 0)) :=
    hG.mul (Measurable.ite hgate measurable_const measurable_const)
  have hgB : ∀ p, |G p * (if (r : ℝ≥0∞) < ζ p then (1 : ℝ) else 0)| ≤ max B 0 := by
    intro p
    split_ifs
    · rw [mul_one]
      exact (hB p).trans (le_max_left _ _)
    · rw [mul_zero, abs_zero]
      exact le_max_right _ _
  have hg0 : ∀ p, ¬ ((r : ℝ≥0∞) < ζ p) →
      G p * (if (r : ℝ≥0∞) < ζ p then (1 : ℝ) else 0) = 0 := by
    intro p hp
    rw [if_neg hp, mul_zero]
  have key := integral_gated_stepPoly hW hσ hS hψ r h hgm hgB hg0
  have e1 : ∀ p, G p * (if (r : ℝ≥0∞) < ζ p then
      stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) else 0)
      = G p * (if (r : ℝ≥0∞) < ζ p then (1 : ℝ) else 0)
        * stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) := by
    intro p
    split_ifs <;> ring
  have e2 : ∀ p, G p * (if (r : ℝ≥0∞) < ζ p then genK σ ψ (Z r p) (b r p) else 0)
      = G p * (if (r : ℝ≥0∞) < ζ p then (1 : ℝ) else 0) * genK σ ψ (Z r p) (b r p) := by
    intro p
    split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ e1), integral_congr_ae (ae_of_all _ e2)]
  exact key


/-- The mesh increment, for all `n` and `s, t` (degenerate cases included). -/
theorem mesh_succ_gen (s t : ℝ≥0) (n m : ℕ) : mesh s t n (m + 1) = mesh s t n m + (t - s) / n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [mesh]
  · rcases le_total s t with hst | hst
    · exact mesh_step s t hn hst m
    · have h0 : t - s = 0 := tsub_eq_zero_of_le hst
      simp [mesh, h0]

/-- Pure algebra of one step: the Taylor remainder, the quadratic mismatch and the Riemann
defect add up to the step remainder once the increment is split into drift and noise. -/
theorem stepRem_alg {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (z0 z1 : Fin k → Phase) (β : Fin k → Pos)
    (h : ℝ) (Wn R1 R2 : Fin k → Pos)
    (hΔ : z1 - z0 = liftPV (fun i => h • (z0 i).2) (fun i => h • β i + Wn i) + liftPV R1 R2) :
    ψ z1 - ψ z0 - stepPoly ψ z0 β h Wn
      = (ψ (z0 + (z1 - z0)) - ψ z0 - fderiv ℝ ψ z0 (z1 - z0)
          - (1 / 2) * iteratedFDeriv ℝ 2 ψ z0 ![z1 - z0, z1 - z0])
        + (1 / 2) * (iteratedFDeriv ℝ 2 ψ z0 ![z1 - z0, z1 - z0]
          - iteratedFDeriv ℝ 2 ψ z0 ![liftPV 0 Wn, liftPV 0 Wn])
        + fderiv ℝ ψ z0 (liftPV R1 R2) := by
  have hz : z0 + (z1 - z0) = z1 := by abel
  rw [hz]
  unfold stepPoly
  simp only [iteratedFDeriv_two_diag]
  rw [hΔ, map_add]
  ring


/-- D8b (pathwise algebra): on a full step, the step remainder is the sum of the Taylor
remainder, the quadratic mismatch and the first-order Riemann defect. -/
theorem stepRem_eq_of_full {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N)
    (hfull : fullStep ζ s t n m p)
    (hvel : ∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
      (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
        noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
    (hpos : ∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
      ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) :
    stepRem hk σ ζ Z b (ψ := ψ) s t n m p =
      remT (ψ := ψ) Z s t n m p + remQ hk σ (ψ := ψ) Z s t n m p
        + riemann1 (ψ := ψ) Z b s t n m p := by
  have hle : mesh s t n m ≤ mesh s t n (m + 1) := by
    rw [mesh_succ_gen]
    exact le_self_add
  have hgate : ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) hfull
  have hd : ((mesh s t n (m + 1) : ℝ≥0) : ℝ) - ((mesh s t n m : ℝ≥0) : ℝ)
      = (((t - s) / n : ℝ≥0) : ℝ) := by
    rw [mesh_succ_gen, NNReal.coe_add, add_sub_cancel_left]
  have hac : (mesh s t n m : ℝ) ≤ (mesh s t n (m + 1) : ℝ) := NNReal.coe_le_coe.2 hle
  have hIV : ∀ i, IntervalIntegrable (fun u : ℝ => (Z u.toNNReal p i).2) volume
      (mesh s t n m : ℝ) (mesh s t n (m + 1) : ℝ) := by
    intro i
    have hc : Continuous fun u : ℝ => (Z u.toNNReal p i).2 :=
      continuous_snd.comp ((continuous_apply i).comp ((hS.cont p).comp continuous_real_toNNReal))
    exact hc.intervalIntegrable _ _
  have hIB : ∀ i, IntervalIntegrable (fun u : ℝ => b u.toNNReal p i) volume
      (mesh s t n m : ℝ) (mesh s t n (m + 1) : ℝ) := by
    intro i
    rw [intervalIntegrable_iff, Set.uIoc_of_le hac]
    refine Measure.integrableOn_of_bounded (M := C) (by simp) ?_ ?_
    · exact ((measurable_pi_apply i).comp
        (hS.b_meas.comp (measurable_real_toNNReal.prodMk measurable_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu' : u.toNNReal ≤ mesh s t n (m + 1) := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hlt : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu') hfull
      exact hS.b_bdd p _ i hlt
  have hΔ : (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)
      = liftPV (fun i => (((t - s) / n : ℝ≥0) : ℝ) • (Z (mesh s t n m) p i).2)
          (fun i => (((t - s) / n : ℝ≥0) : ℝ) • b (mesh s t n m) p i + noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
        + liftPV (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2))
          (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              (b u.toNNReal p i - b (mesh s t n m) p i)) := by
    funext i
    refine Prod.ext ?_ ?_
    · simp only [Pi.sub_apply, Prod.fst_sub, Pi.add_apply, Prod.fst_add, liftPV]
      rw [hpos i, intervalIntegral.integral_sub (hIV i) intervalIntegrable_const,
        intervalIntegral.integral_const, hd]
      abel
    · simp only [Pi.sub_apply, Prod.snd_sub, Pi.add_apply, Prod.snd_add, liftPV]
      rw [hvel i, intervalIntegral.integral_sub (hIB i) intervalIntegrable_const,
        intervalIntegral.integral_const, hd]
      abel
  have hT := stepRem_alg (ψ := ψ) (Z (mesh s t n m) p) (Z (mesh s t n (m + 1)) p)
    (b (mesh s t n m) p) (((t - s) / n : ℝ≥0) : ℝ) (noiseVec hk σ (mesh s t n m) ((t - s) / n) p)
    _ _ hΔ
  simp only [stepRem, if_pos hgate]
  unfold remT remQ riemann1
  exact hT

/-- The Riemann defect on a full step is at most `K (2M + 2C) h`. -/
theorem riemann1_abs_le {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K) (s t : ℝ≥0) (n m : ℕ) (p : Samp U N)
    (hfull : fullStep ζ s t n m p) :
    |riemann1 (ψ := ψ) Z b s t n m p| ≤ K * (2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ) := by
  have hle : mesh s t n m ≤ mesh s t n (m + 1) := by
    rw [mesh_succ_gen]
    exact le_self_add
  have hgate : ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) hfull
  have hd : ((mesh s t n (m + 1) : ℝ≥0) : ℝ) - ((mesh s t n m : ℝ≥0) : ℝ)
      = (((t - s) / n : ℝ≥0) : ℝ) := by
    rw [mesh_succ_gen, NNReal.coe_add, add_sub_cancel_left]
  have hac : (mesh s t n m : ℝ) ≤ (mesh s t n (m + 1) : ℝ) := NNReal.coe_le_coe.2 hle
  have hM := hS.M_nonneg
  have hC := hS.C_nonneg
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hh : 0 ≤ (((t - s) / n : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hlen : |(mesh s t n (m + 1) : ℝ) - (mesh s t n m : ℝ)| = (((t - s) / n : ℝ≥0) : ℝ) := by
    rw [hd, abs_of_nonneg hh]
  have hV : ∀ i, ‖∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
      ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2)‖
        ≤ 2 * M * (((t - s) / n : ℝ≥0) : ℝ) := by
    intro i
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M)
      (f := fun u : ℝ => (Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2) (a := (mesh s t n m : ℝ))
      (b := (mesh s t n (m + 1) : ℝ)) ?_
    · rw [hlen] at h1
      exact h1
    · intro u hu
      rw [Set.uIoc_of_le hac] at hu
      have hu' : u.toNNReal ≤ mesh s t n (m + 1) := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hlt1 : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu') hfull
      calc ‖(Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2‖
          ≤ ‖(Z u.toNNReal p i).2‖ + ‖(Z (mesh s t n m) p i).2‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hS.v_bdd p _ i hlt1) (hS.v_bdd p _ i hgate)
        _ = 2 * M := by ring
  have hB : ∀ i, ‖∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
      (b u.toNNReal p i - b (mesh s t n m) p i)‖
        ≤ 2 * C * (((t - s) / n : ℝ≥0) : ℝ) := by
    intro i
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * C)
      (f := fun u : ℝ => b u.toNNReal p i - b (mesh s t n m) p i) (a := (mesh s t n m : ℝ))
      (b := (mesh s t n (m + 1) : ℝ)) ?_
    · rw [hlen] at h1
      exact h1
    · intro u hu
      rw [Set.uIoc_of_le hac] at hu
      have hu' : u.toNNReal ≤ mesh s t n (m + 1) := Real.toNNReal_le_iff_le_coe.2 hu.2
      have hlt1 : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ p :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu') hfull
      calc ‖b u.toNNReal p i - b (mesh s t n m) p i‖
          ≤ ‖b u.toNNReal p i‖ + ‖b (mesh s t n m) p i‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hS.b_bdd p _ i hlt1) (hS.b_bdd p _ i hgate)
        _ = 2 * C := by ring
  have hR : ‖liftPV (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2))
          (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              (b u.toNNReal p i - b (mesh s t n m) p i))‖
        ≤ (2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ) := by
    refine norm_liftPV_le _ _ (mul_nonneg (by linarith) hh) (fun i => (hV i).trans ?_)
      (fun i => (hB i).trans ?_)
    · nlinarith [mul_nonneg hC hh]
    · nlinarith [mul_nonneg hM hh]
  unfold riemann1
  calc |fderiv ℝ ψ (Z (mesh s t n m) p) _| ≤ K * _ := abs_fderiv_le hψ _ _
    _ ≤ K * ((2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ)) := mul_le_mul_of_nonneg_left hR hK
    _ = K * (2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ) := by ring

open scoped Classical in
/-- D8d (uniform bound): the Riemann defects over the full steps sum to at most
`K (t - s) (2M + 2C)`. -/
theorem sum_riemann1_le {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M K : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) (n : ℕ) (p : Samp U N) :
    ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
      ≤ K * ((t - s : ℝ≥0) : ℝ) * (2 * M + 2 * C) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  have hM := hS.M_nonneg
  have hC := hS.C_nonneg
  have hterm : ∀ m ∈ Finset.range n,
      (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
        ≤ K * (2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ) := by
    intro m _
    split_ifs with hf
    · exact riemann1_abs_le hS hψ s t n m p hf
    · exact mul_nonneg (mul_nonneg hK (by linarith)) (NNReal.coe_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hK (NNReal.coe_nonneg _)) (by linarith)
  · have hnh : (n : ℝ) * (((t - s) / n : ℝ≥0) : ℝ) = ((t - s : ℝ≥0) : ℝ) := by
      have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
      have h1 : (n : ℝ≥0) * ((t - s) / n) = t - s := by field_simp
      have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
      simpa using h2
    calc ∑ m ∈ Finset.range n,
          (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
        ≤ ∑ m ∈ Finset.range n, K * (2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (K * (2 * M + 2 * C) * (((t - s) / n : ℝ≥0) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = K * (2 * M + 2 * C) * ((n : ℝ) * (((t - s) / n : ℝ≥0) : ℝ)) := by ring
      _ = K * ((t - s : ℝ≥0) : ℝ) * (2 * M + 2 * C) := by rw [hnh]; ring

end VPFPChaos.Dynkin
