module

public import RepulsiveChaos.Infra.Convex
public import RepulsiveChaos.Infra.Coarea
public import RepulsiveChaos.Infra.Scales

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

noncomputable def dimForce (p : StressParams) (r : ℝ) : ℝ :=
  p.lam * min (r^(1-p.sigma)) (r^(-2:ℝ))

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

/-- D1: nonnegative finite family action, including genuine integrability. -/
theorem action_facts {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (c : FrameTests d) (hc : c.Valid) :
    (∀ b ∈ c.frames, IntegrableOn (fun τ => actionDensity p a P H τ b (c.test b)) (Icc 0 (H*s)) ∧
      ∀ τ ∈ Icc 0 (H*s), 0 ≤ actionDensity p a P H τ b (c.test b)) ∧
    actionFamily p a P H s c < ⊤ := by
  sorry

/-- D2: V2/coarea yields actual finite level budgets and a continuous prefix excursion budget.
Constants absolute for modulus. -/
theorem excursion_budget_facts :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      (∀ s ∈ Icc 0 p.T, excursionBudget p a s < ⊤) ∧
      (∀ d : ℕ, d=1 ∨ d=2 → ∀ (P : CoordinateProj d) H s,
        speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d, c.Valid →
        AEMeasurable (fun rho => levelBudget p a P H s rho c (fun _ _ _ => True))
          (volume.restrict (Icc (1/2:ℝ) 1)) ∧
        ∀ rho ∈ Icc (1/2:ℝ) 1, levelBudget p a P H s rho c (fun _ _ _ => True) < ⊤) ∧
      (∀ s t, 0 ≤ s → s ≤ t → t ≤ p.T →
        excursionBudget p a s ≤ excursionBudget p a t ∧
        (excursionBudget p a t).toReal-(excursionBudget p a s).toReal ≤
          C*p.lam*(∫ u in Ioc s t, ∑ i, ∑ j ∈ Finset.Ioi i, ‖relV a u i j‖)) ∧
      ContinuousOn (budgetZ p a) (Icc 0 p.T) ∧ budgetZ p a 0 = p.k := by
  sorry

end RepulsiveChaos
