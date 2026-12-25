module

public import RepulsiveChaos.Infra.Convex
public import RepulsiveChaos.Infra.Coarea
public import RepulsiveChaos.Infra.Scales
public import RepulsiveChaos.Infra.Profile
public import RepulsiveChaos.Infra.ProfilePrimitive
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-! Dimensionless fixed final set, III:eq:data. All prefixes retain the same
labels and full accelerations. No bound on a common translation is imposed. -/

structure StressParams where
  N : ℕ
  k : ℕ
  T : ℝ
  D : ℝ
  delta : ℝ
  sigma : ℝ
  lam : ℝ
  extBound : ℝ

structure StressPaths (n : ℕ) where
  x : ℝ → Fin n → Pos
  v : ℝ → Fin n → Pos
  f : ℝ → Fin n → Pos

def StressParams.Valid (p : StressParams) : Prop :=
  2 ≤ p.N ∧ 1 ≤ p.k ∧ 0 ≤ p.T ∧ 0 < p.D ∧ 0 < p.delta ∧
  0 < p.sigma ∧ p.sigma < 1 ∧ 0 < p.lam ∧
  0 ≤ p.extBound ∧ (p.k : ℝ) + p.T ≤ (p.N:ℝ)^p.D ∧
  (p.k : ℝ)*p.lam ≤ (p.N:ℝ)^(-p.delta)

section Profile
variable [ProfileFamily]
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The dimensionless pair force `lam * g(r)`; `g` is the radial profile of the ambient `ProfileFamily`
(Part D: `min (r^(1-sigma)) (r^(-2))`, see `RepulsiveChaos.minFamily`). -/
noncomputable def dimForce (p : StressParams) (r : ℝ) : ℝ :=
  p.lam * ProfileFamily.g p.N p.sigma r

noncomputable def dimStress (p : StressParams) (r : ℝ) : ℝ := r * dimForce p r

noncomputable def relX {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : Pos :=
  a.x t i-a.x t j

noncomputable def relV {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : Pos :=
  a.v t i-a.v t j

noncomputable def relR {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : ℝ :=
  ‖relX a t i j‖

noncomputable def relN {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : Pos :=
  (relR a t i j)⁻¹ • relX a t i j

noncomputable def perpV {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : Pos :=
  relV a t i j - (inner ℝ (relV a t i j) (relN a t i j)) • relN a t i j

noncomputable def crossNorm (x y : Pos) : ℝ :=
  Real.sqrt (‖x‖^2 * ‖y‖^2 - (inner ℝ x y)^2)

noncomputable def dimAccel {n : ℕ} (p : StressParams) (a : StressPaths n)
    (t : ℝ) (i : Fin n) : Pos :=
  (∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
    dimForce p (relR a t i j) • relN a t i j) + a.f t i

structure StressData {n : ℕ} (p : StressParams) (a : StressPaths n) : Prop where
  valid : p.Valid
  count : n ≤ p.k
  continuous_x : ∀ i, ContinuousOn (fun t => a.x t i) (Icc 0 p.T)
  continuous_v : ∀ i, ContinuousOn (fun t => a.v t i) (Icc 0 p.T)
  distinct : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR a t i j
  pos_ode : ∀ i t, t ∈ Icc 0 p.T →
    HasDerivWithinAt (fun u => a.x u i) (a.v t i) (Icc 0 p.T) t
  ext_meas : ∀ i, Measurable (fun t => a.f t i)
  ext_int : ∀ i, IntegrableOn (fun t => a.f t i) (Icc 0 p.T) volume
  vel_ode : ∀ i t, t ∈ Icc 0 p.T →
    a.v t i = a.v 0 i + (∫ u in Icc 0 t, dimAccel p a u i)
  polyBound : ∀ t ∈ Icc 0 p.T, ∀ i j,
    (p.k:ℝ)+p.T+‖a.v t i‖+relR a t i j ≤ (p.N:ℝ)^p.D
  ext_sum : (∫ t in Icc 0 p.T, ∑ i, ‖a.f t i‖) ≤ p.extBound * p.k

noncomputable def smoothSwitch (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if 1 ≤ r then 1 else
    Real.exp (-r⁻¹) / (Real.exp (-r⁻¹)+Real.exp (-(1-r)⁻¹))

noncomputable def stressMu (r : ℝ) : ℝ :=
  (1+smoothSwitch (r-1)*(r-1))⁻¹

noncomputable def stressTheta (r : ℝ) : ℝ := smoothSwitch (2*r-1)

noncomputable def stressPsi (w : Pos) : ℝ := 1-smoothSwitch (‖w‖-10)

noncomputable def velocityWeight (w : Pos) : ℝ :=
  Real.exp (-Real.sqrt (1+‖w‖^2))

def speedScale (p : StressParams) (H : ℝ) : Prop :=
  ∃ j : ℕ, H=2^j ∧ 1 ≤ H ∧ H ≤ 8*(p.N:ℝ)^p.D

abbrev Frame := Fin 3 → ℤ
abbrev CoordinateProj (d : ℕ) := Fin d ↪ Fin 3

noncomputable def frameVec (b : Frame) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 => (b i:ℝ))

noncomputable def projection {d : ℕ} (P : CoordinateProj d) (z : Pos) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => z (P i))

noncomputable def scaledV {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) : Pos :=
  H⁻¹ • a.v (τ/H) i

noncomputable def scaledW {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  scaledV a H τ i-scaledV a H τ j

noncomputable def scaledR {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : ℝ :=
  relR a (τ/H) i j

noncomputable def scaledN {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  relN a (τ/H) i j

noncomputable def ell (p : StressParams) (H : ℝ) : ℝ := p.lam/H^2

noncomputable def scaledForce {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : ℝ :=
  dimForce p (scaledR a H τ i j)/H^2

noncomputable def scaledStress {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : ℝ :=
  scaledR a H τ i j * scaledForce p a H τ i j

noncomputable def frameZ {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (i : Fin n) : Space (d+1) :=
  spaceTimeVector τ (projection P (a.x (τ/H) i-τ • frameVec b))

noncomputable def frameH {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (i : Fin n) : Space (d+1) :=
  spaceTimeVector 1 (projection P (scaledV a H τ i-frameVec b))

noncomputable def frameP {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (i j : Fin n) : Space (d+1) :=
  spaceTimeVector 0 (projection P (scaledN a H τ i j))

noncomputable def frameChi {n : ℕ} (a : StressPaths n) (H τ : ℝ)
    (b : Frame) (i : Fin n) : ℝ := velocityWeight (scaledV a H τ i-frameVec b)

noncomputable def chord {d : ℕ} (u : ℝ) (z z' : Space d) : Space d := (1-u) • z'+u • z

noncomputable def quad {d : ℕ} (φ : Space d → ℝ) (z h : Space d) : ℝ :=
  inner ℝ (fderiv ℝ (gradient φ) z h) h

structure FrameTests (d : ℕ) where
  frames : Finset Frame
  test : Frame → Space (d+1) → ℝ

def FrameTests.Valid {d : ℕ} (c : FrameTests d) : Prop :=
  ∀ b ∈ c.frames, AdmissibleTest (c.test b)

noncomputable def kineticTerm {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (i : Fin n) : ℝ :=
  frameChi a H τ b i * quad φ (frameZ a P H τ b i) (frameH a P H τ b i)

noncomputable def pressureTerm {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d+1) → ℝ) (i j : Fin n) : ℝ :=
  stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
    (∫ u in Icc 0 1,
      velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
      quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
        (frameP a P H τ i j))

noncomputable def actionDensity {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) : ℝ :=
  (∑ i, kineticTerm a P H τ b φ i) +
    (∑ i, ∑ j ∈ Finset.Ioi i, pressureTerm p a P H τ b φ i j)

noncomputable def actionFrame {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Icc 0 (H*s), ENNReal.ofReal (actionDensity p a P H τ b φ)

noncomputable def actionFamily {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (c : FrameTests d) : ℝ≥0∞ :=
  ∑ b ∈ c.frames, actionFrame p a P H s b (c.test b)

/-- Extended supremum first; D6 proves finiteness before conversion to ℝ. -/
noncomputable def stressJ {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) : ℝ≥0∞ :=
  (p.k:ℝ≥0∞) + sSup {M | ∃ (d : ℕ) (_ : d=1 ∨ d=2) (P : CoordinateProj d)
    (H : ℝ) (c : FrameTests d), speedScale p H ∧ c.Valid ∧
      M=actionFamily p a P H s c}

noncomputable def stressJReal {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) : ℝ :=
  (stressJ p a s).toReal

def retainedExcursion {n : ℕ} (a : StressPaths n) (H s rho : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  DeepExcursion (fun τ => scaledR a H τ i j) (H*s) rho e ∧
    ‖scaledW a H e.1 i j‖ ≤ 1 ∧ ‖scaledW a H e.2 i j‖ ≤ 1

noncomputable def excursionDirection {n : ℕ} (a : StressPaths n) (H : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : ℝ :=
  crossNorm (scaledN a H e.1 i j) (scaledN a H e.2 i j)

noncomputable def excursionVector {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (i j : Fin n) (u : ℝ) : Pos :=
  (inner ℝ (frameP a P H τ i j)
    (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) •
      scaledN a H τ i j

noncomputable def excursionAffine {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (c : FrameTests d) (i j : Fin n) (e : ℝ × ℝ) : ℝ :=
  ∑ b ∈ c.frames, min (frameChi a H e.1 b i) (frameChi a H e.2 b i) *
    (∫ u in Icc 0 1, ‖excursionVector a P H e.2 b (c.test b) i j u-
                         excursionVector a P H e.1 b (c.test b) i j u‖)

/-- The level integrand including ell. Predicate selects a subfamily, e.g. fast/long.
The sum is extended and D2 proves measurability and finiteness for all retained. -/
noncomputable def levelBudget {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s rho : ℝ) (c : FrameTests d)
    (select : Fin n → Fin n → (ℝ × ℝ) → Prop) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (ell p H) *
    ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
      if retainedExcursion a H s rho i j e ∧ select i j e then
        ENNReal.ofReal (excursionDirection a H i j e + excursionAffine a P H c i j e)
      else 0

noncomputable def excursionBudget {n : ℕ} (p : StressParams) (a : StressPaths n)
    (s : ℝ) : ℝ≥0∞ :=
  sSup {M | ∃ (d : ℕ) (_ : d=1 ∨ d=2) (P : CoordinateProj d) (H : ℝ) (c : FrameTests d),
    speedScale p H ∧ c.Valid ∧
    M = ∫⁻ rho in Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True)}

noncomputable def budgetB {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) : ℝ :=
  ∫ t in Icc 0 s, ∑ i,
    (∑ j ∈ Finset.univ.filter (fun j => i ≠ j), stressMu (relR a t i j)) *
      (∑ l ∈ Finset.univ.filter (fun l => i ≠ l), dimForce p (relR a t i l))

noncomputable def budgetW {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) : ℝ :=
  ∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
    dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖

noncomputable def budgetT {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) : ℝ :=
  ∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
    if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0

noncomputable def budgetZ {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) : ℝ :=
  (p.k:ℝ)+budgetW p a s+budgetT p a s+p.lam*budgetB p a s+(excursionBudget p a s).toReal

/-- Gradient of a differentiable function is a differentiable map. -/
theorem gradient_differentiable_of_contDiff {m : ℕ} {φ : Space m → ℝ}
    (hC : ContDiff ℝ (⊤ : ℕ∞) φ) : Differentiable ℝ (gradient φ) := by
  have hFD : Differentiable ℝ (fderiv ℝ φ) :=
    (hC.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  exact ((InnerProductSpace.toDual ℝ (Space m)).symm.toContinuousLinearMap.differentiable).comp hFD

/-- Inner product with a direction and the gradient is the directional derivative. -/
theorem inner_gradient_eq {m : ℕ} (φ : Space m → ℝ) (x h : Space m) :
    inner ℝ h (gradient φ x) = fderiv ℝ φ x h := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Nonnegativity of the second-order form `quad` for a convex `C^∞` function. -/
theorem quad_nonneg_of_convex {m : ℕ} {φ : Space m → ℝ} (hconv : ConvexOn ℝ univ φ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) φ) (z h : Space m) : 0 ≤ quad φ z h := by
  set g : ℝ → ℝ := fun t => φ (z + t • h) with hg
  have hgconv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    have hle := hconv.2 (mem_univ (z + x • h)) (mem_univ (z + y • h)) ha hb hab
    have hpt : z + (a * x + (1 - a) * y) • h
        = a • (z + x • h) + (1 - a) • (z + y • h) := by module
    simp only [hg, smul_eq_mul]
    rw [hpt]
    simpa [smul_eq_mul] using hle
  have hFD : Differentiable ℝ (fderiv ℝ φ) :=
    (hC.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hφd : Differentiable ℝ φ := hC.differentiable (by simp)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • h) h t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const h).const_add z
  have hgd : ∀ t : ℝ, HasDerivAt g (fderiv ℝ φ (z + t • h) h) t := by
    intro t
    exact (hφd (z + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hk : deriv g = fun t : ℝ => inner ℝ h (gradient φ (z + t • h)) := by
    funext t
    rw [(hgd t).deriv, inner_gradient_eq]
  have hGd := gradient_differentiable_of_contDiff hC
  have hkd : HasDerivAt (fun t : ℝ => inner ℝ h (gradient φ (z + t • h)))
      (inner ℝ h (fderiv ℝ (gradient φ) z h)) 0 := by
    have h0 : z + (0 : ℝ) • h = z := by simp
    have hG : HasDerivAt (fun t : ℝ => gradient φ (z + t • h)) (fderiv ℝ (gradient φ) z h) 0 := by
      have := (hGd (z + (0 : ℝ) • h)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
      rw [h0] at this
      exact this
    have := ((innerSL ℝ h).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hG
    exact this
  have hmono : Monotone (fun t : ℝ => inner ℝ h (gradient φ (z + t • h))) := by
    intro s t hst
    have hm := hgconv.monotoneOn_deriv (fun x _ => (hgd x).differentiableAt)
    have := hm (mem_univ s) (mem_univ t) hst
    rw [hk] at this
    exact this
  have hnn := hmono.deriv_nonneg (x := (0 : ℝ))
  rw [hkd.deriv] at hnn
  rw [quad, real_inner_comm]
  exact hnn

/-- The project step function is Mathlib's smooth transition. -/
theorem smoothSwitch_eq_smoothTransition (r : ℝ) : smoothSwitch r = Real.smoothTransition r := by
  unfold smoothSwitch
  by_cases h0 : r ≤ 0
  · rw [if_pos h0, Real.smoothTransition.zero_of_nonpos h0]
  · rw [if_neg h0]
    by_cases h1 : 1 ≤ r
    · rw [if_pos h1, Real.smoothTransition.one_of_one_le h1]
    · rw [if_neg h1]
      have hr : 0 < r := lt_of_not_ge h0
      have h1r : 0 < 1 - r := by linarith [not_le.1 h1]
      unfold Real.smoothTransition expNegInvGlue
      rw [if_neg h0, if_neg (not_le.2 h1r)]

theorem smoothSwitch_continuous : Continuous smoothSwitch := by
  have h : smoothSwitch = Real.smoothTransition := funext smoothSwitch_eq_smoothTransition
  rw [h]
  exact Real.smoothTransition.continuous

theorem smoothSwitch_mem_Icc (r : ℝ) : 0 ≤ smoothSwitch r ∧ smoothSwitch r ≤ 1 := by
  rw [smoothSwitch_eq_smoothTransition]
  exact ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩

theorem stressPsi_nonneg (w : Pos) : 0 ≤ stressPsi w := by
  unfold stressPsi
  linarith [(smoothSwitch_mem_Icc (‖w‖ - 10)).2]

theorem stressPsi_continuous : Continuous stressPsi := by
  unfold stressPsi
  exact continuous_const.sub (smoothSwitch_continuous.comp (continuous_norm.sub continuous_const))

theorem velocityWeight_nonneg (w : Pos) : 0 ≤ velocityWeight w := by
  unfold velocityWeight
  exact (Real.exp_pos _).le

theorem velocityWeight_continuous : Continuous velocityWeight := by
  unfold velocityWeight
  fun_prop

theorem dimForce_nonneg {p : StressParams} (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ dimForce p r := by
  unfold dimForce
  exact mul_nonneg hlam (ProfileFamily.nonneg _ _ _ hr)

theorem dimForce_continuousOn (p : StressParams) : ContinuousOn (dimForce p) (Ioi 0) := by
  unfold dimForce
  exact continuousOn_const.mul (ProfileFamily.cont p.N p.sigma)

theorem dimForce_clamp_measurable (p : StressParams) : Measurable fun r : ℝ => dimForce p (max 0 r) := by
  refine measurable_of_continuousOn_compl_singleton (0 : ℝ) ?_
  intro r hr
  have hr' : r ≠ 0 := hr
  rcases lt_or_gt_of_ne hr' with h | h
  · have : (fun r : ℝ => dimForce p (max 0 r)) =ᶠ[nhds r] fun _ => dimForce p 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [max_eq_left (le_of_lt (show x < 0 from hx))]
    exact (continuousAt_const.congr this.symm).continuousWithinAt
  · have hc : ContinuousAt (dimForce p) (max 0 r) := by
      rw [max_eq_right h.le]
      exact (dimForce_continuousOn p).continuousAt (Ioi_mem_nhds h)
    exact (hc.comp (continuousAt_const.max continuousAt_id)).continuousWithinAt

/-- `G(r) = ∫_0^r g` for the profile of `p` (Part D: `r^(2-σ)/(2-σ)` for `r ≤ 1`). -/
noncomputable def corrG (p : StressParams) (r : ℝ) : ℝ := profPrim (ProfileFamily.g p.N p.sigma) r

/-- `c₀ = 1 + ∫_0^1 g` (Part D: `1 + 1/(2-σ)`). -/
noncomputable def corrC0 (p : StressParams) : ℝ := profC0 (ProfileFamily.g p.N p.sigma)

/-! ### Consequences of the profile contracts (used instead of the explicit `min`) -/

theorem dimForce_eq_of_le {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 3 / 4) : dimForce p r = p.lam * r ^ (1 - p.sigma) := by
  unfold dimForce
  rw [(ProfileFamily.spec p.N p.sigma hσ0 hσ1).inner r hr0 hr]

theorem dimForce_eq_of_one_le {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1) {r : ℝ}
    (hr : 1 ≤ r) : dimForce p r = p.lam * r ^ (-2 : ℝ) := by
  unfold dimForce
  rw [(ProfileFamily.spec p.N p.sigma hσ0 hσ1).outer r hr]

theorem dimForce_pos {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 < p.lam) {r : ℝ} (hr : 0 < r) : 0 < dimForce p r := by
  unfold dimForce
  exact mul_pos hlam ((ProfileFamily.spec p.N p.sigma hσ0 hσ1).pos r hr)

/-- Upper comparability with the envelope `min (r^(1-σ)) (r^(-2))`. -/
theorem dimForce_le_env {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 < r) :
    dimForce p r ≤ ProfileFamily.Cg * (p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ))) := by
  unfold dimForce
  have := (ProfileFamily.spec p.N p.sigma hσ0 hσ1).le_env r hr
  nlinarith [mul_le_mul_of_nonneg_left this hlam]

/-- Lower comparability with the envelope. -/
theorem env_le_dimForce {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 < r) :
    (ProfileFamily.Cg)⁻¹ * (p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ))) ≤ dimForce p r := by
  unfold dimForce
  have := (ProfileFamily.spec p.N p.sigma hσ0 hσ1).env_le r hr
  nlinarith [mul_le_mul_of_nonneg_left this hlam]

theorem dimForce_le_pow {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 < r) :
    dimForce p r ≤ ProfileFamily.Cg * (p.lam * r ^ (1 - p.sigma)) :=
  (dimForce_le_env hσ0 hσ1 hlam hr).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hlam)
      (zero_le_one.trans ProfileFamily.one_le))

theorem dimForce_le_inv_sq {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 < r) :
    dimForce p r ≤ ProfileFamily.Cg * (p.lam * r ^ (-2 : ℝ)) :=
  (dimForce_le_env hσ0 hσ1 hlam hr).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam)
      (zero_le_one.trans ProfileFamily.one_le))

theorem dimForce_le_Cg_lam {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 ≤ r) : dimForce p r ≤ ProfileFamily.Cg * p.lam := by
  rcases hr.eq_or_lt with h | h
  · subst h
    unfold dimForce
    rw [ProfileFamily.zero _ _ hσ1.ne]
    have := ProfileFamily.one_le
    nlinarith [mul_nonneg hlam (zero_le_one.trans this)]
  · refine (dimForce_le_env hσ0 hσ1 hlam h).trans ?_
    have hC := zero_le_one.trans ProfileFamily.one_le
    have hm : min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)) ≤ 1 := by
      by_cases h1 : r ≤ 1
      · exact (min_le_left _ _).trans (Real.rpow_le_one h.le h1 (by linarith))
      · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_left hm hlam, mul_nonneg hC hlam]

/-- `r * dimForce p r ≤ Cg * lam`: the stress is bounded. -/
theorem dimForce_mul_le_Cg {p : StressParams} (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {r : ℝ} (hr : 0 < r) :
    r * dimForce p r ≤ ProfileFamily.Cg * p.lam := by
  have hC : 0 ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  rcases le_total r 1 with h | h
  · have h1 := dimForce_le_pow hσ0 hσ1 hlam hr
    have h2 : r * r ^ (1 - p.sigma) ≤ 1 := by
      have : r ^ (1 - p.sigma) ≤ 1 := Real.rpow_le_one hr.le h (by linarith)
      nlinarith [Real.rpow_nonneg hr.le (1 - p.sigma)]
    calc r * dimForce p r ≤ r * (ProfileFamily.Cg * (p.lam * r ^ (1 - p.sigma))) :=
          mul_le_mul_of_nonneg_left h1 hr.le
      _ = ProfileFamily.Cg * p.lam * (r * r ^ (1 - p.sigma)) := by ring
      _ ≤ ProfileFamily.Cg * p.lam * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hlam)
      _ = ProfileFamily.Cg * p.lam := by ring
  · have h1 := dimForce_le_inv_sq hσ0 hσ1 hlam hr
    have h2 : r * r ^ (-2 : ℝ) ≤ 1 := by
      rw [show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hr, Real.rpow_neg_one]
      field_simp
      nlinarith
    calc r * dimForce p r ≤ r * (ProfileFamily.Cg * (p.lam * r ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hr.le
      _ = ProfileFamily.Cg * p.lam * (r * r ^ (-2 : ℝ)) := by ring
      _ ≤ ProfileFamily.Cg * p.lam * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hlam)
      _ = ProfileFamily.Cg * p.lam := by ring


theorem spaceTimeVector_continuous {d : ℕ} :
    Continuous (fun q : ℝ × Space d => spaceTimeVector q.1 q.2) := by
  unfold spaceTimeVector
  refine continuous_finsetSum _ (fun i _ => ?_)
  have hc : Continuous (fun q : ℝ × Space d => (Fin.cases q.1 (fun j => q.2 j) i : ℝ)) := by
    refine Fin.cases (motive := fun i => Continuous (fun q : ℝ × Space d =>
      (Fin.cases q.1 (fun j => q.2 j) i : ℝ))) ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · simp only [Fin.cases_succ]
      exact (EuclideanSpace.proj j).continuous.comp continuous_snd
  have hs : Continuous (fun c : ℝ => EuclideanSpace.single i c) := by
    unfold EuclideanSpace.single PiLp.single
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).comp (continuous_pi fun k => ?_)
    simp only [Pi.single_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const
  exact hs.comp hc

theorem projection_continuous {d : ℕ} (P : CoordinateProj d) :
    Continuous (fun z : Pos => projection P z) := by
  unfold projection
  fun_prop

theorem continuousOn_param_integral {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc a b ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun τ => ∫ u in Icc (0:ℝ) 1, F τ u) (Icc a b) := by
  have hf : Continuous (fun q : ℝ × ℝ =>
      (((projIcc a b hab q.1 : Icc a b) : ℝ), ((projIcc (0:ℝ) 1 zero_le_one q.2 : Icc (0:ℝ) 1) : ℝ))) :=
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
  have hmem : ∀ q : ℝ × ℝ,
      (((projIcc a b hab q.1 : Icc a b) : ℝ), ((projIcc (0:ℝ) 1 zero_le_one q.2 : Icc (0:ℝ) 1) : ℝ))
        ∈ Icc a b ×ˢ Icc (0:ℝ) 1 :=
    fun q => ⟨(projIcc a b hab q.1).2, (projIcc (0:ℝ) 1 zero_le_one q.2).2⟩
  have hG : Continuous (fun q : ℝ × ℝ => F (projIcc a b hab q.1 : ℝ) (projIcc (0:ℝ) 1 zero_le_one q.2 : ℝ)) :=
    hF.comp_continuous hf hmem
  have hint : Continuous (fun τ : ℝ => ∫ u in Icc (0:ℝ) 1,
      F (projIcc a b hab τ : ℝ) (projIcc (0:ℝ) 1 zero_le_one u : ℝ)) :=
    continuous_parametric_integral_of_continuous (μ := volume) hG isCompact_Icc
  refine ContinuousOn.congr hint.continuousOn ?_
  intro τ hτ
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp [projIcc_of_mem hab hτ, projIcc_of_mem zero_le_one hu]

theorem quad_continuous {m : ℕ} {φ : Space m → ℝ} (hC : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun q : Space m × Space m => quad φ q.1 q.2) := by
  have hG : ContDiff ℝ 1 (gradient φ) :=
    ((InnerProductSpace.toDual ℝ (Space m)).symm.toContinuousLinearMap.contDiff).comp
      (hC.fderiv_right (m := 1) (by simp))
  have hF : Continuous (fderiv ℝ (gradient φ)) := hG.continuous_fderiv (by simp)
  unfold quad
  exact (((hF.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd)

theorem map_time_mem {p : StressParams} {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) :
    MapsTo (fun τ : ℝ => τ / H) (Icc 0 (H * s)) (Icc 0 p.T) := by
  intro τ hτ
  have hHpos : 0 < H := by linarith
  refine ⟨div_nonneg hτ.1 hHpos.le, ?_⟩
  have hle : τ / H ≤ s := (div_le_iff₀ hHpos).2 (by linarith [hτ.2, mul_comm H s])
  linarith [hs.2]

theorem continuousOn_time {p : StressParams} {H s : ℝ} {X : Type*} [TopologicalSpace X]
    {G : ℝ → X} (hG : ContinuousOn G (Icc 0 p.T)) (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) :
    ContinuousOn (fun τ : ℝ => G (τ / H)) (Icc 0 (H * s)) :=
  hG.comp (continuousOn_id.div_const H) (map_time_mem hH1 hs)

/-- Continuity of the scaled positions and velocities and of the derived pair quantities. -/
theorem scaled_pieces {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n) :
    ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H * s)) ∧
    ContinuousOn (fun τ => frameZ a P H τ b i) (Icc 0 (H * s)) ∧
    ContinuousOn (fun τ => frameH a P H τ b i) (Icc 0 (H * s)) ∧
    ContinuousOn (fun τ => velocityWeight (scaledV a H τ i - frameVec b)) (Icc 0 (H * s)) := by
  have hx : ContinuousOn (fun τ => a.x (τ / H) i) (Icc 0 (H * s)) :=
    continuousOn_time (ha.continuous_x i) hH1 hs
  have hv : ContinuousOn (fun τ => a.v (τ / H) i) (Icc 0 (H * s)) :=
    continuousOn_time (ha.continuous_v i) hH1 hs
  have hc : ContinuousOn (fun _ : ℝ => H⁻¹) (Icc 0 (H * s)) := continuousOn_const
  have hV : ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H * s)) := by
    unfold scaledV
    exact hc.smul hv
  have hfv : ContinuousOn (fun τ : ℝ => τ • frameVec b) (Icc 0 (H * s)) :=
    continuousOn_id.smul continuousOn_const
  have hfb : ContinuousOn (fun _ : ℝ => frameVec b) (Icc 0 (H * s)) := continuousOn_const
  have hZ : ContinuousOn (fun τ : ℝ => a.x (τ / H) i - τ • frameVec b) (Icc 0 (H * s)) :=
    hx.sub hfv
  have hW : ContinuousOn (fun τ : ℝ => scaledV a H τ i - frameVec b) (Icc 0 (H * s)) :=
    hV.sub hfb
  have hT0 : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 (H * s)) := continuousOn_const
  have hT1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 (H * s)) := continuousOn_const
  have hPZ : ContinuousOn (fun τ : ℝ => projection P (a.x (τ / H) i - τ • frameVec b))
      (Icc 0 (H * s)) := (projection_continuous P).comp_continuousOn hZ
  have hPW : ContinuousOn (fun τ : ℝ => projection P (scaledV a H τ i - frameVec b))
      (Icc 0 (H * s)) := (projection_continuous P).comp_continuousOn hW
  have hpairZ : ContinuousOn (fun τ : ℝ => (τ, projection P (a.x (τ / H) i - τ • frameVec b)))
      (Icc 0 (H * s)) := ContinuousOn.prodMk continuousOn_id hPZ
  have hpairH : ContinuousOn (fun τ : ℝ => ((1 : ℝ), projection P (scaledV a H τ i - frameVec b)))
      (Icc 0 (H * s)) := ContinuousOn.prodMk hT1 hPW
  have hsTV := spaceTimeVector_continuous (d := d)
  refine ⟨hV, ?_, ?_, ?_⟩
  · have h := hsTV.comp_continuousOn hpairZ
    convert h using 1
    funext τ
    rfl
  · have h := hsTV.comp_continuousOn hpairH
    convert h using 1
    funext τ
    rfl
  · exact velocityWeight_continuous.comp_continuousOn hW

theorem scaledR_cont {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H * s)) := by
  have hxi := continuousOn_time (ha.continuous_x i) hH1 hs
  have hxj := continuousOn_time (ha.continuous_x j) hH1 hs
  unfold scaledR relR relX
  exact (hxi.sub hxj).norm

theorem scaledN_cont {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun τ => scaledN a H τ i j) (Icc 0 (H * s)) := by
  have hxi := continuousOn_time (ha.continuous_x i) hH1 hs
  have hxj := continuousOn_time (ha.continuous_x j) hH1 hs
  have hR : ContinuousOn (fun τ => relR a (τ / H) i j) (Icc 0 (H * s)) := by
    unfold relR relX
    exact (hxi.sub hxj).norm
  have hX : ContinuousOn (fun τ => relX a (τ / H) i j) (Icc 0 (H * s)) := by
    unfold relX
    exact hxi.sub hxj
  have hpos : ∀ τ ∈ Icc (0:ℝ) (H * s), relR a (τ / H) i j ≠ 0 := fun τ hτ =>
    (ha.distinct _ (map_time_mem hH1 hs hτ) i j hij).ne'
  unfold scaledN relN
  exact (hR.inv₀ hpos).smul hX

theorem frameP_cont {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun τ => frameP a P H τ i j) (Icc 0 (H * s)) := by
  have hN := scaledN_cont ha hH1 hs hij
  have hc : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 (H * s)) := continuousOn_const
  have hPN : ContinuousOn (fun τ : ℝ => projection P (scaledN a H τ i j)) (Icc 0 (H * s)) :=
    (projection_continuous P).comp_continuousOn hN
  have hpair : ContinuousOn (fun τ : ℝ => ((0 : ℝ), projection P (scaledN a H τ i j)))
      (Icc 0 (H * s)) := ContinuousOn.prodMk hc hPN
  have h := (spaceTimeVector_continuous (d := d)).comp_continuousOn hpair
  unfold frameP
  convert h using 1
  funext τ
  rfl

theorem scaledStress_cont {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun τ => scaledStress p a H τ i j) (Icc 0 (H * s)) := by
  have hR := scaledR_cont ha hH1 hs i j
  have hpos : ∀ τ ∈ Icc (0:ℝ) (H * s), scaledR a H τ i j ∈ Ioi (0:ℝ) := fun τ hτ =>
    Set.mem_Ioi.2 (ha.distinct _ (map_time_mem hH1 hs hτ) i j hij)
  have hF : ContinuousOn (fun τ => dimForce p (scaledR a H τ i j)) (Icc 0 (H * s)) :=
    (dimForce_continuousOn p).comp hR hpos
  have hG : ContinuousOn (fun τ => scaledForce p a H τ i j) (Icc 0 (H * s)) := by
    unfold scaledForce
    exact hF.div_const _
  unfold scaledStress
  exact hR.mul hG

theorem scaledStress_nonneg {n : ℕ} {p : StressParams} (hlam : 0 ≤ p.lam) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : 0 ≤ scaledStress p a H τ i j := by
  have hr : 0 ≤ scaledR a H τ i j := by
    unfold scaledR relR
    exact norm_nonneg _
  unfold scaledStress scaledForce
  exact mul_nonneg hr (div_nonneg (dimForce_nonneg hlam hr) (sq_nonneg _))

theorem joint_integrand_cont {d : ℕ} {φ : Space (d+1) → ℝ}
    (hquad : Continuous (fun q : Space (d+1) × Space (d+1) => quad φ q.1 q.2))
    {K : Set ℝ} {Vi Vj : ℝ → Pos} {Zi Zj Pv : ℝ → Space (d+1)} {w : Pos}
    (hVi : ContinuousOn Vi K) (hVj : ContinuousOn Vj K) (hZi : ContinuousOn Zi K)
    (hZj : ContinuousOn Zj K) (hPv : ContinuousOn Pv K) :
    ContinuousOn (fun q : ℝ × ℝ => velocityWeight (chord q.2 (Vi q.1) (Vj q.1) - w) *
      quad φ (chord q.2 (Zi q.1) (Zj q.1)) (Pv q.1)) (K ×ˢ Icc (0:ℝ) 1) := by
  have hfst : ContinuousOn (fun q : ℝ × ℝ => q.1) (K ×ˢ Icc (0:ℝ) 1) := continuousOn_fst
  have hsnd : ContinuousOn (fun q : ℝ × ℝ => q.2) (K ×ˢ Icc (0:ℝ) 1) := continuousOn_snd
  have hu : ContinuousOn (fun q : ℝ × ℝ => (1 - q.2)) (K ×ˢ Icc (0:ℝ) 1) :=
    (continuous_const.sub continuous_snd).continuousOn
  have hZjq : ContinuousOn (fun q : ℝ × ℝ => Zj q.1) (K ×ˢ Icc (0:ℝ) 1) :=
    hZj.comp hfst (fun q hq => hq.1)
  have hZiq : ContinuousOn (fun q : ℝ × ℝ => Zi q.1) (K ×ˢ Icc (0:ℝ) 1) :=
    hZi.comp hfst (fun q hq => hq.1)
  have hVjq : ContinuousOn (fun q : ℝ × ℝ => Vj q.1) (K ×ˢ Icc (0:ℝ) 1) :=
    hVj.comp hfst (fun q hq => hq.1)
  have hViq : ContinuousOn (fun q : ℝ × ℝ => Vi q.1) (K ×ˢ Icc (0:ℝ) 1) :=
    hVi.comp hfst (fun q hq => hq.1)
  have hPq : ContinuousOn (fun q : ℝ × ℝ => Pv q.1) (K ×ˢ Icc (0:ℝ) 1) :=
    hPv.comp hfst (fun q hq => hq.1)
  have hA : ContinuousOn (fun q : ℝ × ℝ => chord q.2 (Zi q.1) (Zj q.1)) (K ×ˢ Icc (0:ℝ) 1) := by
    unfold chord
    exact (hu.smul hZjq).add (hsnd.smul hZiq)
  have hB : ContinuousOn (fun q : ℝ × ℝ => chord q.2 (Vi q.1) (Vj q.1) - w) (K ×ˢ Icc (0:ℝ) 1) := by
    unfold chord
    exact ((hu.smul hVjq).add (hsnd.smul hViq)).sub continuousOn_const
  have hW : ContinuousOn (fun q : ℝ × ℝ => velocityWeight (chord q.2 (Vi q.1) (Vj q.1) - w))
      (K ×ˢ Icc (0:ℝ) 1) := velocityWeight_continuous.comp_continuousOn hB
  have hQ0 := hquad.comp_continuousOn (hA.prodMk hPq)
  have hQ : ContinuousOn (fun q : ℝ × ℝ => quad φ (chord q.2 (Zi q.1) (Zj q.1)) (Pv q.1))
      (K ×ˢ Icc (0:ℝ) 1) := by
    convert hQ0 using 1
    funext q
    rfl
  exact hW.mul hQ

theorem kinetic_cont {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    {φ : Space (d+1) → ℝ} (hC : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) :
    ContinuousOn (fun τ => kineticTerm a P H τ b φ i) (Icc 0 (H * s)) := by
  obtain ⟨-, hZ, hHh, hW⟩ := scaled_pieces ha P hH1 hs b i i
  have hpair : ContinuousOn (fun τ => (frameZ a P H τ b i, frameH a P H τ b i)) (Icc 0 (H * s)) :=
    ContinuousOn.prodMk hZ hHh
  have hQ0 := (quad_continuous hC).comp_continuousOn hpair
  have hQ : ContinuousOn (fun τ => quad φ (frameZ a P H τ b i) (frameH a P H τ b i))
      (Icc 0 (H * s)) := by
    convert hQ0 using 1
    funext τ
    rfl
  unfold kineticTerm frameChi
  exact hW.mul hQ

theorem pressure_cont {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    {φ : Space (d+1) → ℝ} (hC : ContDiff ℝ (⊤ : ℕ∞) φ) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun τ => pressureTerm p a P H τ b φ i j) (Icc 0 (H * s)) := by
  obtain ⟨hVi, hZi, -, -⟩ := scaled_pieces ha P hH1 hs b i j
  obtain ⟨hVj, hZj, -, -⟩ := scaled_pieces ha P hH1 hs b j j
  have hpsi : ContinuousOn (fun τ => stressPsi (scaledW a H τ i j)) (Icc 0 (H * s)) := by
    unfold scaledW
    exact stressPsi_continuous.comp_continuousOn (hVi.sub hVj)
  have hHs : 0 ≤ H * s := mul_nonneg (by linarith) hs.1
  have hJ : ContinuousOn (fun q : ℝ × ℝ =>
      velocityWeight (chord q.2 (scaledV a H q.1 i) (scaledV a H q.1 j) - frameVec b) *
      quad φ (chord q.2 (frameZ a P H q.1 b i) (frameZ a P H q.1 b j)) (frameP a P H q.1 i j))
      (Icc 0 (H * s) ×ˢ Icc (0:ℝ) 1) :=
    joint_integrand_cont (d := d) (φ := φ) (quad_continuous hC)
      (K := Icc 0 (H * s)) (Vi := fun τ => scaledV a H τ i) (Vj := fun τ => scaledV a H τ j)
      (Zi := fun τ => frameZ a P H τ b i) (Zj := fun τ => frameZ a P H τ b j)
      (Pv := fun τ => frameP a P H τ i j) (w := frameVec b)
      hVi hVj hZi hZj (frameP_cont ha P hH1 hs hij)
  have hint0 : ContinuousOn (fun τ => ∫ u in Icc (0:ℝ) 1,
      velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
      quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j))
      (Icc 0 (H * s)) :=
    continuousOn_param_integral (F := fun τ u =>
      velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
      quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j)) hHs hJ
  unfold pressureTerm
  exact (hpsi.mul (scaledStress_cont ha hH1 hs hij)).mul hint0

theorem kinetic_nonneg {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) {φ : Space (d+1) → ℝ} (hconv : ConvexOn ℝ univ φ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) : 0 ≤ kineticTerm a P H τ b φ i := by
  unfold kineticTerm frameChi
  exact mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex hconv hC _ _)

theorem pressure_nonneg {n d : ℕ} {p : StressParams} (hlam : 0 ≤ p.lam) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) {φ : Space (d+1) → ℝ} (hconv : ConvexOn ℝ univ φ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) φ) (i j : Fin n) : 0 ≤ pressureTerm p a P H τ b φ i j := by
  unfold pressureTerm
  refine mul_nonneg (mul_nonneg (stressPsi_nonneg _) (scaledStress_nonneg hlam a H τ i j)) ?_
  exact setIntegral_nonneg measurableSet_Icc (fun u _ =>
    mul_nonneg (velocityWeight_nonneg _) (quad_nonneg_of_convex hconv hC _ _))

theorem density_continuousOn {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH1 : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    {φ : Space (d+1) → ℝ} (hC : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContinuousOn (fun τ => actionDensity p a P H τ b φ) (Icc 0 (H * s)) := by
  have h1 : ContinuousOn (fun τ => ∑ i, kineticTerm a P H τ b φ i) (Icc 0 (H * s)) :=
    continuousOn_finsetSum _ (fun i _ => kinetic_cont ha P hH1 hs b hC i)
  have h2 : ContinuousOn (fun τ => ∑ i, ∑ j ∈ Finset.Ioi i, pressureTerm p a P H τ b φ i j)
      (Icc 0 (H * s)) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j hj =>
      pressure_cont ha P hH1 hs b hC (ne_of_lt (Finset.mem_Ioi.1 hj))))
  unfold actionDensity
  exact h1.add h2

theorem density_nonneg {n d : ℕ} {p : StressParams} (hlam : 0 ≤ p.lam) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) {φ : Space (d+1) → ℝ} (hconv : ConvexOn ℝ univ φ)
    (hC : ContDiff ℝ (⊤ : ℕ∞) φ) : 0 ≤ actionDensity p a P H τ b φ := by
  unfold actionDensity
  exact add_nonneg (Finset.sum_nonneg (fun i _ => kinetic_nonneg p a P H τ b hconv hC i))
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      pressure_nonneg hlam a P H τ b hconv hC i j)))

/-- D1: nonnegative finite family action, including genuine integrability. -/
theorem action_facts {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (c : FrameTests d) (hc : c.Valid) :
    (∀ b ∈ c.frames, IntegrableOn (fun τ => actionDensity p a P H τ b (c.test b)) (Icc 0 (H*s)) ∧
      ∀ τ ∈ Icc 0 (H*s), 0 ≤ actionDensity p a P H τ b (c.test b)) ∧
    actionFamily p a P H s c < ⊤ := by
  obtain ⟨-, -, hH1, -⟩ := hH
  have hlam : 0 ≤ p.lam := by
    obtain ⟨-, -, -, -, -, -, -, hl, -, -, -⟩ := ha.valid
    exact hl.le
  have hA : ∀ b ∈ c.frames, AdmissibleTest (c.test b) := fun b hb => hc b hb
  have hcont : ∀ b ∈ c.frames, ContinuousOn (fun τ => actionDensity p a P H τ b (c.test b))
      (Icc 0 (H*s)) := fun b hb =>
    density_continuousOn ha P hH1 hs b (hA b hb).2.1
  have hnn : ∀ b ∈ c.frames, ∀ τ, 0 ≤ actionDensity p a P H τ b (c.test b) := fun b hb τ =>
    density_nonneg hlam a P H τ b (hA b hb).1.1 (hA b hb).2.1
  refine ⟨fun b hb => ⟨(hcont b hb).integrableOn_Icc, fun τ hτ => hnn b hb τ⟩, ?_⟩
  unfold actionFamily actionFrame
  refine ENNReal.sum_lt_top.2 (fun b hb => ?_)
  have hint : IntegrableOn (fun τ => actionDensity p a P H τ b (c.test b)) (Icc 0 (H*s)) :=
    (hcont b hb).integrableOn_Icc
  have hnn' : 0 ≤ᵐ[volume.restrict (Icc 0 (H*s))] (fun τ => actionDensity p a P H τ b (c.test b)) :=
    ae_restrict_of_forall_mem measurableSet_Icc (fun τ hτ => hnn b hb τ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn']
  exact ENNReal.ofReal_lt_top

end Profile

end RepulsiveChaos
