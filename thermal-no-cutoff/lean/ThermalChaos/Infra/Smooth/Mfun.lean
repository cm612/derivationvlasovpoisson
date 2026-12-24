module

public import ThermalChaos.Infra.Torus.Unfold
public import ThermalChaos.Infra.Torus.Bounds
public import ThermalChaos.Infra.Torus.Green
public import ThermalChaos.Infra.Torus.Mollifier
public import ThermalChaos.Setting.Equilibrium.Gaussian
public import ThermalChaos.Infra.GreenDefs
public import ThermalChaos.Setting.EquilibriumDefs
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# GF task 1: the smoothed signed density `Mfun` and its properties

Definitions `periodised`, `Mfun`, `formIntegral` are verbatim from `harness/blueprint/lean/GreenProofs.lean`.
Parametric smoothness of averages `x ↦ ∫ w v * k (x - f v) dν v` (`gfp_contDiff_wavg`, differentiation under the
integral of every order via Mathlib's `hasFTaylorSeriesUpToOn_integral_of_le_bound`, template
`RepulsiveChaos/Final/Example/Parametric.lean`), periodic functions have bounded derivatives, `per (eta a)` is
locally a finite sum of translates of `eta a`.
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal ContDiff

/-- The periodisation of the blueprint: `per f` on the torus, `f` for the trap. -/
noncomputable def periodised (g : Geometry) (f : Pos → ℝ) (x : Pos) : ℝ :=
  match g with
  | .torus => per f x
  | .trap _ => f x

noncomputable def Mfun (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ} (X : Fin N → Position g)
    (x : Pos) : ℝ :=
  (∑ i, periodised g (eta a) (x - (X i).val)) -
    (N : ℝ) * ∫ y, periodised g (eta a) (x - y.val) ∂mu g ρ

/-- The quadratic form of a kernel against `M` on the integration domain: `cell × cell` on the torus,
`ℝ³ × ℝ³` for the trap. -/
noncomputable def formIntegral (g : Geometry) (K : Pos → ℝ) (M : Pos → ℝ) : ℝ :=
  match g with
  | .torus => ∫ x in cell, ∫ y in cell, K (x - y) * (M x * M y)
  | .trap _ => ∫ x, ∫ y, K (x - y) * (M x * M y)

/-- Copy of `ftaylor_eq_iteratedFDeriv` of the repulsive project. -/
theorem gfp_ftaylor_eq {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set P} (hU : IsOpen U) (f : P → G) {x : P}
    (hx : x ∈ U) (i : ℕ) :
    ftaylorSeriesWithin ℝ f U x i = iteratedFDeriv ℝ i f x :=
  iteratedFDerivWithin_of_isOpen i hU hx

/-- Differentiation under the integral sign of every order, over an arbitrary measure `ν`. -/
theorem gfp_contDiffOn_integral {α P G : Type*} [MeasurableSpace α] [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (ν : Measure α)
    {U : Set P} (hU : IsOpen U) {n : ℕ} {F : P → α → G}
    (hF : ∀ᵐ v ∂ν, ContDiffOn ℝ n (fun p => F p v) U)
    (hmeas : ∀ j ≤ n, ∀ p ∈ U, AEStronglyMeasurable (fun v => iteratedFDeriv ℝ j (fun q => F q v) p) ν)
    (hbd : ∀ j ≤ n, ∃ g : α → ℝ, Integrable g ν ∧
      ∀ᵐ v ∂ν, ∀ p ∈ U, ‖iteratedFDeriv ℝ j (fun q => F q v) p‖ ≤ g v) :
    ContDiffOn ℝ n (fun p => ∫ v, F p v ∂ν) U := by
  choose! g hgi hgb using hbd
  have hall : ∀ᵐ v ∂ν, ∀ i, i ≤ n → ∀ x ∈ U,
      ‖ftaylorSeriesWithin ℝ (fun q => F q v) U x i‖ ≤ g i v := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ≤ n
    · filter_upwards [hgb i hi] with v hv
      intro _ x hx
      rw [gfp_ftaylor_eq hU _ hx i]
      exact hv x hx
    · exact ae_of_all _ fun v h => absurd h hi
  have hT : HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) (fun p => ∫ v, F p v ∂ν)
      (fun p i => ∫ v, ftaylorSeriesWithin ℝ (fun q => F q v) U p i ∂ν) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := g) hU
    · intro x hx i hi
      have hi' : i ≤ n := by exact_mod_cast hi
      refine (hmeas i hi' x hx).congr (ae_of_all _ fun v => ?_)
      exact (gfp_ftaylor_eq hU _ hx i).symm
    · filter_upwards [hall] with v hv using fun x hx i hi => hv i (by exact_mod_cast hi) x hx
    · intro i hi
      exact hgi i (by exact_mod_cast hi)
    · filter_upwards [hF] with v hv using hv.ftaylorSeriesWithin hU.uniqueDiffOn
  exact hT.contDiffOn

/-- Smoothness of a weighted translation average `x ↦ ∫ w v * k (x - f v) dν v`, where `k` is smooth with
bounded iterated derivatives and `w` is integrable. -/
theorem gfp_contDiff_wavg {α : Type*} [MeasurableSpace α] (ν : Measure α) (w : α → ℝ)
    (hw : Integrable w ν) (hwm : AEStronglyMeasurable w ν) (f : α → Pos) (hfm : Measurable f)
    (k : Pos → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hb : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j k x‖ ≤ C) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ v, w v * k (x - f v) ∂ν) := by
  rw [contDiff_infty]
  intro n
  have hkn : ∀ m : ℕ, ContDiff ℝ (m : WithTop ℕ∞) k := fun m => hk.of_le (by exact_mod_cast le_top)
  -- formula for the derivatives of the integrand
  have key : ∀ j : ℕ, ∀ p v, iteratedFDeriv ℝ j (fun q => w v * k (q - f v)) p
      = w v • iteratedFDeriv ℝ j k (p - f v) := by
    intro j p v
    have e1 : (fun q => w v * k (q - f v)) = w v • (fun z => k (z + (-f v))) := by
      funext q
      simp [sub_eq_add_neg]
    have hsm : ContDiffAt ℝ (j : WithTop ℕ∞) (fun z => k (z + (-f v))) p :=
      ((hkn j).comp (contDiff_id.add contDiff_const)).contDiffAt
    rw [e1, iteratedFDeriv_const_smul_apply hsm]
    congr 1
    rw [iteratedFDeriv_comp_add_right]
    simp [sub_eq_add_neg]
  have hcont : ∀ j : ℕ, Continuous fun x => iteratedFDeriv ℝ j k x := fun j =>
    (hkn j).continuous_iteratedFDeriv (m := j) le_rfl
  have h := gfp_contDiffOn_integral ν (U := univ) isOpen_univ (n := n)
    (F := fun p v => w v * k (p - f v)) ?_ ?_ ?_
  · exact contDiffOn_univ.mp h
  · exact ae_of_all _ fun v =>
      (contDiff_const.mul ((hkn n).comp (contDiff_id.sub contDiff_const))).contDiffOn
  · intro j _ p _
    have hm : AEStronglyMeasurable (fun v => iteratedFDeriv ℝ j k (p - f v)) ν :=
      (hcont j).comp_aestronglyMeasurable (measurable_const.sub hfm).aestronglyMeasurable
    have e2 : (fun v => iteratedFDeriv ℝ j (fun q => w v * k (q - f v)) p)
        = fun v => w v • iteratedFDeriv ℝ j k (p - f v) := funext fun v => key j p v
    rw [e2]
    exact hwm.smul hm
  · intro j _
    obtain ⟨C, hC⟩ := hb j
    refine ⟨fun v => C * ‖w v‖, hw.norm.const_mul C, ae_of_all _ fun v p _ => ?_⟩
    have := hC (p - f v)
    rw [key j p v, norm_smul]
    show ‖w v‖ * _ ≤ C * ‖w v‖
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

/-- A smooth periodic function has bounded iterated derivatives. -/
theorem gfp_iter_bdd_periodic {k : Pos → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hp : Periodic k) (j : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ j k x‖ ≤ C := by
  have hc : Continuous fun x => iteratedFDeriv ℝ j k x :=
    hk.continuous_iteratedFDeriv (m := j) (by simp)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  set y := wrapVec x with hy_def
  have hy : y ∈ cell := wrapVec_mem_cell x
  have hlat : x - y ∈ lattice := by
    intro i
    refine ⟨⌊x i⌋, ?_⟩
    simp [hy_def, wrapVec]
  have hper : ∀ z, k (z + (x - y)) = k z := fun z => hp z (x - y) hlat
  have hfun : (fun z => k (z + (x - y))) = k := funext hper
  have hxy : iteratedFDeriv ℝ j k x = iteratedFDeriv ℝ j k y := by
    have h1 : iteratedFDeriv ℝ j (fun z => k (z + (x - y))) y
        = iteratedFDeriv ℝ j k (y + (x - y)) := iteratedFDeriv_comp_add_right j (x - y) y
    rw [hfun, show y + (x - y) = x by abel] at h1
    exact h1.symm
  rw [hxy]
  have hyb : ‖y‖ ≤ 2 := by
    have h3 : ∀ i, 0 ≤ y i ∧ y i < 1 := fun i => hy i
    have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have := h3 0; have := h3 1; have := h3 2
    nlinarith [norm_nonneg y]
  exact hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using hyb)

theorem gfp_intVec_sub (a b : Fin 3 → ℤ) : intVec (a - b) = intVec a - intVec b := by
  ext i
  simp [intVec]

/-- The periodisation is periodic (reindexing the `tsum` over `ℤ³`). -/
theorem gfp_per_periodic (f : Pos → ℝ) : Periodic (per f) := by
  intro x k hk
  have hk' : ∀ i, ∃ n : ℤ, k i = n := hk
  choose m hm using hk'
  have hkv : k = intVec m := by
    ext i
    simp [intVec, hm i]
  subst hkv
  unfold per
  have h1 : ∀ j : Fin 3 → ℤ, f (x + intVec m - intVec j) = f (x - intVec (j - m)) := by
    intro j
    congr 1
    rw [gfp_intVec_sub]
    abel
  simp only [h1]
  exact (Equiv.subRight m).tsum_eq (fun i => f (x - intVec i))

/-- `per (eta a)` is smooth: near each point it is a finite sum of translates of `eta a`. -/
theorem gfp_per_contDiff {a : ℝ} (ha : 0 < a) (ha' : a < 1/16) :
    ContDiff ℝ (⊤ : ℕ∞) (per (eta a)) := by
  have hη : ContDiff ℝ (⊤ : ℕ∞) (eta a) := (gd_eta_facts a ha).1
  have hz : ∀ x, a ≤ ‖x‖ → eta a x = 0 := (gd_eta_facts a ha).2.2.2.1
  rw [contDiff_iff_contDiffAt]
  intro x0
  set S : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset (fun i => Finset.Icc (⌊x0 i⌋ - 1) (⌊x0 i⌋ + 2)) with hS
  have hloc : ∀ x ∈ Metric.ball x0 (1/2), per (eta a) x = ∑ k ∈ S, eta a (x - intVec k) := by
    intro x hx
    unfold per
    apply tsum_eq_sum
    intro k hk
    apply hz
    have hxd : ‖x - x0‖ < 1/2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hx
    have hcoord : ∃ i, k i < ⌊x0 i⌋ - 1 ∨ ⌊x0 i⌋ + 2 < k i := by
      by_contra hcon
      push_neg at hcon
      apply hk
      rw [hS, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      exact ⟨(hcon i).1, (hcon i).2⟩
    obtain ⟨i, hi⟩ := hcoord
    have hfl := Int.floor_le (x0 i)
    have hfl2 := Int.lt_floor_add_one (x0 i)
    have hd : |x i - x0 i| < 1/2 := by
      have := PiLp.norm_apply_le (x - x0) i
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
      linarith
    obtain ⟨h1, h2⟩ := abs_lt.1 hd
    have hc : ‖(x - intVec k) i‖ ≤ ‖x - intVec k‖ := PiLp.norm_apply_le _ i
    have hc2 : ‖(x - intVec k) i‖ = |x i - (k i : ℝ)| := by
      simp [intVec, Real.norm_eq_abs]
    have h3 : (3/2 : ℝ) ≤ |x i - (k i : ℝ)| := by
      rcases hi with hi | hi
      · have : (k i : ℝ) ≤ (⌊x0 i⌋ : ℝ) - 2 := by
          exact_mod_cast (by omega : k i ≤ ⌊x0 i⌋ - 2)
        exact le_abs.2 (Or.inl (by linarith))
      · have : (⌊x0 i⌋ : ℝ) + 3 ≤ (k i : ℝ) := by
          exact_mod_cast (by omega : ⌊x0 i⌋ + 3 ≤ k i)
        exact le_abs.2 (Or.inr (by linarith))
    rw [hc2] at hc
    linarith
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ k ∈ S, eta a (x - intVec k)) :=
    ContDiff.sum (fun k _ => hη.comp (contDiff_id.sub contDiff_const))
  exact hsum.contDiffAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x0 (by norm_num)) fun x hx => hloc x hx)

/-- Points of the cell have norm at most `2`. -/
theorem gfp_cell_norm_le {y : Pos} (hy : y ∈ cell) : ‖y‖ ≤ 2 := by
  have h3 : ∀ i, 0 ≤ y i ∧ y i < 1 := fun i => hy i
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have := h3 0; have := h3 1; have := h3 2
  nlinarith [norm_nonneg y, sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

theorem gfp_cell_finite : volume cell ≠ ⊤ := by
  have hsub : cell ⊆ Metric.closedBall (0 : Pos) 2 := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact gfp_cell_norm_le hy
  have hfin : volume (Metric.closedBall (0 : Pos) 2) ≠ ⊤ := measure_closedBall_lt_top.ne
  exact ne_top_of_le_ne_top hfin (measure_mono hsub)

theorem gfp_integrableOn_cell {k : Pos → ℝ} (hc : Continuous k) (hb : ∃ C, ∀ x, ‖k x‖ ≤ C) :
    IntegrableOn k cell := by
  obtain ⟨C, hC⟩ := hb
  exact Measure.integrableOn_of_bounded gfp_cell_finite hc.aestronglyMeasurable
    (M := C) (ae_of_all _ fun x => hC x)

/-- `∫_cell per(eta a)(x - c) dx = 1` for every shift `c`. -/
theorem gfp_cell_per_eta {a : ℝ} (ha : 0 < a) (ha' : a < 1/16) (c : Pos) :
    ∫ x in cell, per (eta a) (x - c) = 1 := by
  have hf : ∀ y, 1/4 < ‖y‖ → eta a y = 0 := fun y hy =>
    (gd_eta_facts a ha).2.2.2.1 y (by linarith)
  have hfi : Integrable (eta a) :=
    (gd_eta_facts a ha).1.continuous.integrable_of_hasCompactSupport (gd_eta_facts a ha).2.2.2.2.1
  have hper := gfp_per_periodic (eta a)
  have h1 : ∫ x in cell, per (eta a) (x - c) = ∫ x in cell, per (eta a) (-c + x) := by
    have e : ∀ x : Pos, per (eta a) (x - c) = per (eta a) (-c + x) := fun x => by
      congr 1; abel
    simp only [e]
  rw [h1, gc_cell_add (gfp_per_periodic (eta a)) (-c)]
  have h2 := gb_per_unfold (φ := fun _ => (1:ℝ)) hf hfi (fun _ _ _ => rfl) continuous_const
  simp only [mul_one] at h2
  rw [h2, (gd_eta_facts a ha).2.2.2.2.2]

theorem gfp_per_bdd {a : ℝ} (ha : 0 < a) (ha' : a < 1/16) : ∃ C, ∀ x, ‖per (eta a) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := gfp_iter_bdd_periodic (gfp_per_contDiff ha ha') (gfp_per_periodic _) 0
  exact ⟨C, fun x => by simpa [norm_iteratedFDeriv_zero] using hC x⟩

/-- The `μ`-average of the periodised kernel, on the torus. -/
noncomputable def gfpA (a : ℝ) (ρ : Position .torus → ℝ) (x : Pos) : ℝ :=
  ∫ y, per (eta a) (x - y.val) ∂(mu .torus ρ)

theorem gfp_A_smooth {a : ℝ} (ha : 0 < a) (ha' : a < 1/16) (ρ : Position .torus → ℝ)
    [IsFiniteMeasure (mu .torus ρ)] : ContDiff ℝ (⊤ : ℕ∞) (gfpA a ρ) := by
  have e : gfpA a ρ = fun x => ∫ v, (fun _ : Position .torus => (1:ℝ)) v *
      per (eta a) (x - (fun y : Position .torus => y.val) v) ∂(mu .torus ρ) := by
    funext x
    simp only [one_mul]
    rfl
  rw [e]
  exact gfp_contDiff_wavg _ _ (integrable_const _) aestronglyMeasurable_const _
    measurable_subtypeVal _ (gfp_per_contDiff ha ha') (gfp_iter_bdd_periodic (gfp_per_contDiff ha ha') (gfp_per_periodic _))

theorem gfp_A_periodic {a : ℝ} (ρ : Position .torus → ℝ) : Periodic (gfpA a ρ) := by
  intro x k hk
  have h1 : ∀ z : Pos, per (eta a) (x + k - z) = per (eta a) (x - z) := fun z => by
    have := gfp_per_periodic (eta a) (x - z) k hk
    rwa [show x - z + k = x + k - z by abel] at this
  show ∫ y, per (eta a) (x + k - y.val) ∂(mu .torus ρ) = ∫ y, per (eta a) (x - y.val) ∂(mu .torus ρ)
  simp only [h1]

/-- Fubini: the cell integral of the `μ`-average is `1`. -/
theorem gfp_cell_A_integral {a : ℝ} (ha : 0 < a) (ha' : a < 1/16) (ρ : Position .torus → ℝ)
    [IsProbabilityMeasure (mu .torus ρ)] : ∫ x in cell, gfpA a ρ x = 1 := by
  have : IsFiniteMeasure (volume.restrict cell) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 gfp_cell_finite⟩
  obtain ⟨C, hC⟩ := gfp_per_bdd ha ha'
  have hcont : Continuous fun p : Pos × Position .torus => per (eta a) (p.1 - p.2.val) :=
    (gfp_per_contDiff ha ha').continuous.comp
      (continuous_fst.sub (continuous_subtypeVal.comp continuous_snd))
  have hint : Integrable (fun p : Pos × Position .torus => per (eta a) (p.1 - p.2.val))
      ((volume.restrict cell).prod (mu .torus ρ)) :=
    Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have hswap := integral_integral_swap (μ := volume.restrict cell) (ν := mu .torus ρ)
    (f := fun x (y : Position .torus) => per (eta a) (x - y.val)) hint
  have hA : ∫ x in cell, gfpA a ρ x = ∫ x, ∫ y, per (eta a) (x - y.val) ∂(mu .torus ρ)
      ∂(volume.restrict cell) := rfl
  rw [hA, hswap]
  have hin : ∀ y : Position .torus, ∫ x in cell, per (eta a) (x - y.val) = 1 :=
    fun y => gfp_cell_per_eta ha ha' y.val
  simp only [hin]
  simp

/-- GF3c. Properties of `Mfun` needed by GF2 (torus): smooth, periodic, and mass zero on the CELL (`∫_cell`; it is not
integrable on `ℝ³`).  Smoothness: `per η` is a locally finite sum of smooth translates (support radius
`a < 1/16`), the `ρ`-average is smooth by differentiation under the integral (bounded derivatives of `eta`, probability
measure).  Periodicity: `per f (x+k) = per f x` by reindexing the tsum (summable by the support bound).  Mass:
`∫_cell per η(x - y) dx = ∫ η = 1` by GB4 with `φ = 1`.  `N = 0`: `Mfun = 0`.  90 lines. -/
theorem gf_Mfun_torus (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position .torus → ℝ)
    (hρ : probabilityDensity .torus Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ)
    (X : Fin N → Position .torus) :
    ContDiff ℝ (⊤ : ℕ∞) (Mfun .torus a ρ X) ∧ Periodic (Mfun .torus a ρ X) ∧
      ∫ x in cell, Mfun .torus a ρ X x = 0 := by
  have : IsProbabilityMeasure (mu .torus ρ) := EquilibriumProofs.mu_probability_proof .torus Cρ ρ hρ
  have hk := gfp_per_contDiff ha ha'
  have hMe : ∀ x, Mfun .torus a ρ X x
      = (∑ i, per (eta a) (x - (X i).val)) - (N : ℝ) * gfpA a ρ x := fun x => rfl
  have hA := gfp_A_smooth ha ha' ρ
  refine ⟨?_, ?_, ?_⟩
  · have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ i, per (eta a) (x - (X i).val)) :=
      ContDiff.sum (fun i _ => hk.comp (contDiff_id.sub contDiff_const))
    have : Mfun .torus a ρ X = fun x => (∑ i, per (eta a) (x - (X i).val)) - (N : ℝ) * gfpA a ρ x :=
      funext hMe
    rw [this]
    exact hs.sub (contDiff_const.mul hA)
  · intro x k hk'
    have h1 : ∀ z : Pos, per (eta a) (x + k - z) = per (eta a) (x - z) := fun z => by
      have := gfp_per_periodic (eta a) (x - z) k hk'
      rwa [show x - z + k = x + k - z by abel] at this
    have h2 : gfpA a ρ (x + k) = gfpA a ρ x := gfp_A_periodic ρ x k hk'
    show Mfun .torus a ρ X (x + k) = Mfun .torus a ρ X x
    rw [hMe, hMe, h2]
    simp only [h1]
  · have hcont : ∀ c : Pos, Continuous fun x => per (eta a) (x - c) := fun c =>
      hk.continuous.comp (continuous_id.sub continuous_const)
    have hint1 : ∀ c : Pos, IntegrableOn (fun x => per (eta a) (x - c)) cell := by
      intro c
      obtain ⟨C, hC'⟩ := gfp_per_bdd ha ha'
      exact gfp_integrableOn_cell (hcont c) ⟨C, fun x => hC' _⟩
    obtain ⟨CA, hCA⟩ := gfp_iter_bdd_periodic hA (gfp_A_periodic ρ) 0
    have hAint : IntegrableOn (gfpA a ρ) cell :=
      gfp_integrableOn_cell hA.continuous ⟨CA, fun x => by simpa [norm_iteratedFDeriv_zero] using hCA x⟩
    simp only [hMe]
    rw [integral_sub, integral_finsetSum _ (fun i _ => hint1 (X i).val), integral_const_mul,
      gfp_cell_A_integral ha ha' ρ]
    · simp only [gfp_cell_per_eta ha ha' _]
      simp
    · exact integrable_finsetSum _ (fun i _ => hint1 (X i).val)
    · exact hAint.const_mul _

/-- A smooth compactly supported function has bounded iterated derivatives. -/
theorem gfp_bdd_compact {k : Pos → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hcs : HasCompactSupport k) (j : ℕ) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ j k x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hcs.iteratedFDeriv j).exists_bound_of_continuous
    (hk.continuous_iteratedFDeriv (m := j) (by simp))
  exact ⟨C, hC⟩

/-- Integrability of `(x, y) ↦ f (x - g y)` against `volume × ν` for a finite measure `ν`. -/
theorem gfp_prod_integrable {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsFiniteMeasure ν]
    (f : Pos → ℝ) (hf : Integrable f) (hc : Continuous f) (g : β → Pos) (hg : Measurable g) :
    Integrable (fun p : Pos × β => f (p.1 - g p.2)) (volume.prod ν) := by
  have hmeas : Measurable (fun p : Pos × β => f (p.1 - g p.2)) :=
    hc.measurable.comp (measurable_fst.sub (hg.comp measurable_snd))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  show ∫⁻ p, ‖f (p.1 - g p.2)‖ₑ ∂(volume.prod ν) < ⊤
  have hm2 : Measurable (fun p : Pos × β => ‖f (p.1 - g p.2)‖ₑ) := hmeas.eNorm
  rw [lintegral_prod_symm _ hm2.aemeasurable]
  have hin : ∀ y : β, ∫⁻ x, ‖f (x - g y)‖ₑ = ∫⁻ x, ‖f x‖ₑ :=
    fun y => lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) (g y)
  simp only [hin]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hf.2 (measure_lt_top _ _)

/-- Trap: the smoothed signed density is measurable, bounded, integrable, of mass zero. -/
theorem gf_Mfun_trap (om : ℝ) (hom : 0 < om) (Cρ : ℝ) (hC : 0 < Cρ)
    (ρ : Position (.trap om) → ℝ) (hρ : probabilityDensity (.trap om) Cρ ρ) (a : ℝ) (ha : 0 < a)
    (ha' : a < 1/16) (N : ℕ) (X : Fin N → Position (.trap om)) :
    Measurable (Mfun (.trap om) a ρ X) ∧ (∃ B, ∀ x, |Mfun (.trap om) a ρ X x| ≤ B) ∧
      Integrable (Mfun (.trap om) a ρ X) ∧ ∫ x, Mfun (.trap om) a ρ X x = 0 := by
  have : IsProbabilityMeasure (mu (.trap om) ρ) := EquilibriumProofs.mu_probability_proof (.trap om) Cρ ρ hρ
  have hη : ContDiff ℝ (⊤ : ℕ∞) (eta a) := (gd_eta_facts a ha).1
  have hcs : HasCompactSupport (eta a) := (gd_eta_facts a ha).2.2.2.2.1
  have hfi : Integrable (eta a) := hη.continuous.integrable_of_hasCompactSupport hcs
  have hint1 : ∫ x, eta a x = 1 := (gd_eta_facts a ha).2.2.2.2.2
  obtain ⟨C0, hC0⟩ := gfp_bdd_compact hη hcs 0
  have hC0' : ∀ x, ‖eta a x‖ ≤ C0 := fun x => by simpa [norm_iteratedFDeriv_zero] using hC0 x
  have hMe : ∀ x, Mfun (.trap om) a ρ X x
      = (∑ i, eta a (x - (X i).val)) - (N : ℝ) * ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ) :=
    fun x => rfl
  -- the `μ`-average of the kernel
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)) := by
    have e : (fun x => ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)) = fun x =>
        ∫ v, (fun _ : Position (.trap om) => (1:ℝ)) v *
          eta a (x - (fun y : Position (.trap om) => y.val) v) ∂(mu (.trap om) ρ) := by
      funext x
      simp only [one_mul]
    rw [e]
    exact gfp_contDiff_wavg _ _ (integrable_const _) aestronglyMeasurable_const _
      measurable_subtypeVal _ hη (gfp_bdd_compact hη hcs)
  have hBint : Integrable (fun x => ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)) := by
    have hp := gfp_prod_integrable (mu (.trap om) ρ) (eta a) hfi hη.continuous
      (fun y : Position (.trap om) => y.val) measurable_subtypeVal
    exact hp.integral_prod_left
  have hsum_int : Integrable (fun x => ∑ i, eta a (x - (X i).val)) :=
    integrable_finsetSum _ (fun i _ => hfi.comp_sub_right _)
  have hMint : Integrable (Mfun (.trap om) a ρ X) := by
    have e : Mfun (.trap om) a ρ X = fun x => (∑ i, eta a (x - (X i).val)) -
        (N : ℝ) * ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ) := funext hMe
    rw [e]
    exact hsum_int.sub (hBint.const_mul _)
  refine ⟨?_, ⟨N * C0 + N * C0, fun x => ?_⟩, hMint, ?_⟩
  · have e : Mfun (.trap om) a ρ X = fun x => (∑ i, eta a (x - (X i).val)) -
        (N : ℝ) * ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ) := funext hMe
    rw [e]
    have hs : Continuous fun x => ∑ i, eta a (x - (X i).val) :=
      continuous_finsetSum _ fun i _ => hη.continuous.comp (continuous_id.sub continuous_const)
    exact (hs.sub (continuous_const.mul hB.continuous)).measurable
  · rw [hMe x]
    have h1 : |∑ i, eta a (x - (X i).val)| ≤ N * C0 := by
      calc |∑ i, eta a (x - (X i).val)| ≤ ∑ i, |eta a (x - (X i).val)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, C0 := Finset.sum_le_sum fun i _ => by
            simpa [Real.norm_eq_abs] using hC0' (x - (X i).val)
        _ = N * C0 := by simp
    have h2 : |∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)| ≤ C0 := by
      have := norm_integral_le_of_norm_le_const (μ := mu (.trap om) ρ) (f := fun y : Position (.trap om) => eta a (x - y.val))
        (C := C0) (ae_of_all _ fun y => hC0' _)
      simpa [Real.norm_eq_abs] using this
    have h3 : |(N : ℝ) * ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)| ≤ N * C0 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    calc |(∑ i, eta a (x - (X i).val)) - (N : ℝ) * ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)|
        ≤ |∑ i, eta a (x - (X i).val)| + |(N : ℝ) * ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ)| :=
          abs_sub _ _
      _ ≤ N * C0 + N * C0 := add_le_add h1 h3
  · simp only [hMe]
    rw [integral_sub hsum_int (hBint.const_mul _), integral_finsetSum _ (fun i _ => hfi.comp_sub_right _),
      integral_const_mul]
    have hsw := integral_integral_swap (μ := volume) (ν := mu (.trap om) ρ)
      (f := fun x (y : Position (.trap om)) => eta a (x - y.val))
      (gfp_prod_integrable (mu (.trap om) ρ) (eta a) hfi hη.continuous
        (fun y : Position (.trap om) => y.val) measurable_subtypeVal)
    have hBi : ∫ x, ∫ y, eta a (x - y.val) ∂(mu (.trap om) ρ) = 1 := by
      rw [hsw]
      simp only [integral_sub_right_eq_self (eta a) _, hint1]
      simp
    simp only [integral_sub_right_eq_self (eta a) _, hint1]
    rw [hBi]
    simp

end ThermalChaos.GreenProofs
