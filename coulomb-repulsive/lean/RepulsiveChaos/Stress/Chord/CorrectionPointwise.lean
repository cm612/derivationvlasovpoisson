module

public import RepulsiveChaos.Stress.Chord.CorrectionLocal
public import RepulsiveChaos.Stress.Chord.Primitive

/-! # Part F-II. Pointwise and integral identities for the pair term (F4–F7). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

section F4
variable {n d : ℕ}

theorem locSecond2_add_right {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x y z : Pos) (c : ℝ) :
    locSecond2 P b v x (c • y + z) = c • locSecond2 P b v x y + locSecond2 P b v x z := by
  unfold locSecond2
  rw [map_add, map_smul]

theorem locSecond2_split {d : ℕ} (P : CoordinateProj d) (b : Frame) (v x W : Pos) :
    locSecond2 P b v x W = inner ℝ x W • locSecond2 P b v x x +
      locSecond2 P b v x (W - inner ℝ x W • x) := by
  have h := locSecond2_add_right P b v x x (W - inner ℝ x W • x) (inner ℝ x W)
  have e : inner ℝ x W • x + (W - inner ℝ x W • x) = W := by abel
  rw [e] at h
  exact h

theorem stv0_proj_affine {d : ℕ} (P : CoordinateProj d) (α β : ℝ) (y x : Pos) :
    spaceTimeVector 0 (projection P (α • y + β • x)) =
      α • spaceTimeVector 0 (projection P y) + β • spaceTimeVector 0 (projection P x) := by
  have h : (stvL.comp (projL P)) (α • y + β • x) =
      α • (stvL.comp (projL P)) y + β • (stvL.comp (projL P)) x := by
    rw [map_add, map_smul, map_smul]
  exact h

theorem stv1_proj_affine {d : ℕ} (P : CoordinateProj d) (c : ℝ) (y x : Pos) :
    (1 - c) • spaceTimeVector 1 (projection P y) + c • spaceTimeVector 1 (projection P x) =
      spaceTimeVector 1 (projection P ((1 - c) • y + c • x)) := by
  rw [stv_split 1 (projection P y), stv_split 1 (projection P x),
    stv_split 1 (projection P ((1 - c) • y + c • x)), stv0_proj_affine]
  module

theorem Hu_chord_eq {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) (u : ℝ) :
    Hu a P H τ b i j u = spaceTimeVector 1 (projection P
      (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b)) := by
  have e := stv1_proj_affine P u (scaledV a H τ j - frameVec b) (scaledV a H τ i - frameVec b)
  unfold Hu frameH chord
  rw [e]
  congr 2
  module

theorem pair_pointwise {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (i j : Fin m) (u : ℝ) :
    inner ℝ (fderiv ℝ (locA P b) (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j))
        (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
          (frameP a P H τ i j)) =
      fderiv ℝ velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b)
          (scaledN a H τ i j) *
        inner ℝ (Hu a P H τ b i j u)
          (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
            (frameP a P H τ i j)) +
      velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
        quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j) := by
  rw [fderiv_locA_formula, Hu_chord_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  unfold quad frameP
  rw [real_inner_comm (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
    (spaceTimeVector 0 (projection P (scaledN a H τ i j))))
    (spaceTimeVector 0 (projection P (scaledN a H τ i j)))]

theorem cont_inner_locSecond2 {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin m) (x y : Pos) :
    Continuous (fun u : ℝ => inner ℝ
      (locSecond2 P b (chord u (scaledV a H τ i) (scaledV a H τ j)) x y)
      (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) :=
  ((locSecond2_cont P b x y).comp (continuous_chord (scaledV a H τ i) (scaledV a H τ j))).inner
    ((gradient_differentiable hφ).continuous.comp
      (continuous_chord (frameZ a P H τ b i) (frameZ a P H τ b j)))

theorem cont_fderiv_grad {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin m) (z : Space (d + 1)) :
    Continuous (fun u : ℝ => fderiv ℝ (gradient φ)
      (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) z) :=
  (((gradient_contDiff hφ).continuous_fderiv (by simp)).comp
    (continuous_chord (frameZ a P H τ b i) (frameZ a P H τ b j))).clm_apply continuous_const

theorem cont_fderiv_locA {d : ℕ} (a : StressPaths d) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) (i j : Fin d) (x : Pos) :
    Continuous (fun u : ℝ => fderiv ℝ (locA P b) (chord u (scaledV a H τ i) (scaledV a H τ j)) x) :=
  ((locA_fn_contDiff P b x).continuous).comp (continuous_chord (scaledV a H τ i) (scaledV a H τ j))

theorem cont_fderiv_vw {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) (x : Pos) :
    Continuous (fun u : ℝ => fderiv ℝ velocityWeight
      (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) x) :=
  (vw_cd1.continuous.comp
    ((continuous_chord (scaledV a H τ i) (scaledV a H τ j)).sub continuous_const)).clm_apply
    continuous_const

theorem cont_Hu {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) : Continuous (fun u : ℝ => Hu a P H τ b i j u) :=
  continuous_chord (frameH a P H τ b i) (frameH a P H τ b j)

theorem cont_vw_chord {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) :
    Continuous (fun u : ℝ => velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b)) :=
  velocityWeight_facts.1.continuous.comp
    ((continuous_chord (scaledV a H τ i) (scaledV a H τ j)).sub continuous_const)

theorem cont_quad_chord {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin m) :
    Continuous (fun u : ℝ => quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
      (frameP a P H τ i j)) := by
  have h : Continuous (fun u : ℝ => inner ℝ
      (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j))
      (frameP a P H τ i j)) :=
    (cont_fderiv_grad a P H τ b φ hφ i j (frameP a P H τ i j)).inner continuous_const
  exact h

theorem pointwise_split {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ)
    (b : Frame) (φ : Space (d + 1) → ℝ) (i j : Fin m) (u : ℝ) :
    inner ℝ (locSecond2 P b (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j)
        (scaledW a H τ i j))
        (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) +
      scaledR a H τ i j * inner ℝ
        (fderiv ℝ (locA P b) (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j))
        (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
          (frameP a P H τ i j)) =
      inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) *
        inner ℝ (locSecond P b (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j))
          (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) +
      inner ℝ (locSecond2 P b (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j)
          (scaledW a H τ i j - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j))
        (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) +
      scaledR a H τ i j * (
        fderiv ℝ velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b)
            (scaledN a H τ i j) *
          inner ℝ (Hu a P H τ b i j u)
            (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
              (frameP a P H τ i j)) +
        velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
          quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j)) := by
  rw [locSecond2_split P b _ (scaledN a H τ i j) (scaledW a H τ i j), inner_add_left,
    real_inner_smul_left, pair_pointwise]
  simp only [locSecond, locSecond2]

theorem F3_split {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) {i j : Fin m} (hr : 0 < scaledR a H τ i j) :
    inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
          (gradient φ (frameZ a P H τ b i)) -
        inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
          (gradient φ (frameZ a P H τ b j)) =
      inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) *
        (∫ u in Icc (0 : ℝ) 1, inner ℝ
          (locSecond P b (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j))
          (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) +
      (∫ u in Icc (0 : ℝ) 1, inner ℝ
          (locSecond2 P b (chord u (scaledV a H τ i) (scaledV a H τ j)) (scaledN a H τ i j)
            (scaledW a H τ i j - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j))
          (gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) +
      scaledR a H τ i j * ((∫ u in Icc (0 : ℝ) 1,
          fderiv ℝ velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b)
            (scaledN a H τ i j) *
          inner ℝ (Hu a P H τ b i j u)
            (fderiv ℝ (gradient φ) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
              (frameP a P H τ i j))) +
        ∫ u in Icc (0 : ℝ) 1,
          velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
            quad φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) (frameP a P H τ i j)) := by
  have hX := force_interpolation a P H τ b hφ hr
  simp only [Vu, Zu] at hX
  rw [hX]
  simp only [pointwise_split]
  have i1 := (cont_inner_locSecond2 a P H τ b φ hφ i j (scaledN a H τ i j)
    (scaledN a H τ i j)).integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have i2 := (cont_inner_locSecond2 a P H τ b φ hφ i j (scaledN a H τ i j)
    (scaledW a H τ i j - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) • scaledN a H τ i j)).integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have i3 := ((cont_fderiv_vw a P H τ b i j (scaledN a H τ i j)).mul
    ((cont_Hu a P H τ b i j).inner (cont_fderiv_grad a P H τ b φ hφ i j
      (frameP a P H τ i j)))).integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have i4 := ((cont_vw_chord a P H τ b i j).mul (cont_quad_chord a P H τ b φ hφ i j)).integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_add]
  all_goals first
    | exact ((i1.const_mul _).add i2)
    | exact ((i3.add i4).const_mul _)
    | exact (i1.const_mul _)
    | exact i2
    | exact (i3.add i4)
    | exact i3
    | exact i4

/-- (F4) Exact decomposition of the pair term of `Φ_b'` (for `i ≠ j`, `r > 0`, `1 ≤ H`, `p.Valid`):
`pairDeriv = transitionIntegrand + pressureTerm + E1 + E2 + E3 + E4` with the four error terms
below.  Proof: `force_interpolation` on the `ψ` part, bilinearity `D²A[n,W] = ⟨n,W⟩ D²A[n,n] + D²A[n,W^⊥]`,
radial cancellation `c' + F_H = (1+1/(2-σ)) ℓ θ'` (`correction_primitive_facts`), the formula for `DA[n]`
(F1) and `scaledStress = r scaledForce`, symmetry (F2), and `frameP = (0,P n)`, `chord u V_i V_j = Vu`. -/

theorem pair_decomp (p : StressParams) (hp : p.Valid) (a : StressPaths n) (P : CoordinateProj d)
    {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid) {b : Frame} (hb : b ∈ c.frames)
    {i j : Fin n} (hij : i ≠ j) (hr : 0 < scaledR a H τ i j) :
    pairDeriv p a P H τ c b i j =
      transitionIntegrand p a P H τ c b i j + pressureTerm p a P H τ b (c.test b) i j +
        -- E1: transverse part of the interpolated force
        stressPsi (scaledW a H τ i j) * scaledForce p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1, inner ℝ
            (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (perpW a H τ i j))
            (gradient (c.test b) (Zu a P H τ b i j u))) +
        -- E2: the `Dχ` part of `DA[n]` against `Q p`
        stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1,
            fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
              inner ℝ (Hu a P H τ b i j u)
                (fderiv ℝ (gradient (c.test b)) (Zu a P H τ b i j u) (frameP a P H τ i j))) +
        -- E3: the force term where `ψ < 1`
        (1 - stressPsi (scaledW a H τ i j)) * scaledForce p a H τ i j *
          (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b i)) -
            inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b j))) +
        -- E4: the derivative of the correction
        correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j := by
  have hφ : AdmissibleTest (c.test b) := hc b hb
  have hH0 : 0 < H := by linarith
  have hdc : deriv (correctionC p H) (scaledR a H τ i j) = -scaledForce p a H τ i j +
      (corrC0 p) * ell p H * deriv stressTheta (scaledR a H τ i j) := by
    rw [((correction_primitive_facts p H hp hH0).2 _ hr).2]
    unfold scaledForce
    ring
  have hX := F3_split a P H τ b hφ hr
  unfold pairDeriv transitionIntegrand pressureTerm correctionIntegrand scaledStress
  simp only [Vu, Zu, perpW]
  rw [hX, hdc, real_inner_comm (scaledN a H τ i j) (scaledW a H τ i j)]
  ring


theorem abs_psi_le_ind11 (w : Pos) :
    |stressPsi w| ≤ (if ‖w‖ ≤ 11 then (1:ℝ) else 0) := by
  unfold stressPsi
  by_cases h : ‖w‖ ≤ 11
  · rw [if_pos h]
    have hs := smoothSwitch_mem_Icc (‖w‖ - 10)
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  · rw [if_neg h]
    have h1 : smoothSwitch (‖w‖ - 10) = 1 := smoothSwitch_one (by linarith [not_le.1 h])
    rw [h1]; simp

theorem abs_one_sub_psi_le_ind10 (w : Pos) :
    |1 - stressPsi w| ≤ (if 10 ≤ ‖w‖ then (1:ℝ) else 0) := by
  unfold stressPsi
  by_cases h : 10 ≤ ‖w‖
  · rw [if_pos h, sub_sub_cancel, abs_le]
    have hs := smoothSwitch_mem_Icc (‖w‖ - 10)
    constructor <;> linarith [hs.1, hs.2]
  · rw [if_neg h]
    have h1 : smoothSwitch (‖w‖ - 10) = 0 := smoothSwitch_zero (by linarith [not_le.1 h])
    rw [h1]; simp

theorem scaledForce_nonneg {n : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : 0 ≤ scaledForce p a H τ i j := by
  unfold scaledForce
  exact div_nonneg (dimForce_nonneg hp.2.2.2.2.2.2.2.1.le
    (by unfold scaledR relR; exact norm_nonneg _)) (sq_nonneg _)

theorem cont_wt_chord {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin m) :
    Continuous (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) :=
  (cont_vw_chord a P H τ b i j).mul
    (continuous_const.add ((continuous_chord (scaledV a H τ i) (scaledV a H τ j)).sub
      continuous_const).norm)


theorem E1_E3_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hr : 0 < scaledR a H τ i j),
      |stressPsi (scaledW a H τ i j) * scaledForce p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1, inner ℝ
            (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (perpW a H τ i j))
            (gradient (c.test b) (Zu a P H τ b i j u)))| ≤ C * remC p a H τ b i j ∧
      |(1 - stressPsi (scaledW a H τ i j)) * scaledForce p a H τ i j *
          (inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b i)) -
            inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
              (gradient (c.test b) (frameZ a P H τ b j)))| ≤ C * remD p a H τ b i j := by
  obtain ⟨K, hK0, hK⟩ := vw_const
  refine ⟨4 * K + 4, by linarith, ?_⟩
  intro n d p hp a P H hH τ c hc b hb i j hr
  have hφ : AdmissibleTest (c.test b) := hc b hb
  have hF : 0 ≤ scaledForce p a H τ i j := scaledForce_nonneg p hp a H τ i j
  have hn : ‖scaledN a H τ i j‖ = 1 := norm_relN_eq_one a (τ/H) i j hr.ne'
  constructor
  · -- E1
    have hpt : ∀ u : ℝ, ‖inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j)
        (perpW a H τ i j)) (gradient (c.test b) (Zu a P H τ b i j u))‖ ≤
        ((4 * K + 4) * ‖perpW a H τ i j‖) *
          (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
      intro u
      have h1 : ‖inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j)
          (perpW a H τ i j)) (gradient (c.test b) (Zu a P H τ b i j u))‖ ≤
          ‖locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (perpW a H τ i j)‖ *
            ‖gradient (c.test b) (Zu a P H τ b i j u)‖ := by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
      have h2 := locSecond2_bound K hK0 hK P b (Vu a H τ i j u) (scaledN a H τ i j) (perpW a H τ i j)
      simp only [hn, mul_one] at h2
      have h3 := norm_gradient_le hφ (Zu a P H τ b i j u)
      have hv := (velocityWeight_facts.2.1 (Vu a H τ i j u - frameVec b)).1.le
      have hnn1 : 0 ≤ (4 * K + 4) * velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * ‖perpW a H τ i j‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hv) (by linarith [norm_nonneg (Vu a H τ i j u - frameVec b)]))
          (norm_nonneg _)
      have h4 := mul_le_mul h2 h3 (norm_nonneg _) hnn1
      have e : (4 * K + 4) * velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * ‖perpW a H τ i j‖ * 1 =
          ((4 * K + 4) * ‖perpW a H τ i j‖) *
          (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖)) := by ring
      exact h1.trans (h4.trans (le_of_eq e))
    have hg : IntegrableOn (fun u : ℝ => ((4 * K + 4) * ‖perpW a H τ i j‖) *
        (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖)))
        (Icc (0:ℝ) 1) :=
      ((cont_wt_chord a P H τ b i j).const_mul _).integrableOn_Icc (a := 0) (b := 1)
    have hI : ‖∫ u in Icc (0 : ℝ) 1, inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j)
        (perpW a H τ i j)) (gradient (c.test b) (Zu a P H τ b i j u))‖ ≤
        ((4 * K + 4) * ‖perpW a H τ i j‖) * thetaW a H b i j τ := by
      refine (norm_integral_le_of_norm_le (μ := volume.restrict (Icc (0:ℝ) 1)) hg
        (ae_of_all _ hpt)).trans (le_of_eq ?_)
      rw [integral_const_mul]
      rfl
    have hψ := abs_psi_le_ind11 (scaledW a H τ i j)
    have hind : 0 ≤ (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    have hψ' : |stressPsi (scaledW a H τ i j)| * scaledForce p a H τ i j ≤
        (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) * scaledForce p a H τ i j :=
      mul_le_mul_of_nonneg_right hψ hF
    have hI' : |∫ u in Icc (0 : ℝ) 1, inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j)
        (perpW a H τ i j)) (gradient (c.test b) (Zu a P H τ b i j u))| ≤
        ((4 * K + 4) * ‖perpW a H τ i j‖) * thetaW a H b i j τ := by
      rw [← Real.norm_eq_abs]; exact hI
    have key := mul_le_mul hψ' hI' (abs_nonneg _) (mul_nonneg hind hF)
    have e : ((if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) * scaledForce p a H τ i j) *
        (((4 * K + 4) * ‖perpW a H τ i j‖) * thetaW a H b i j τ) =
        (4 * K + 4) * remC p a H τ b i j := by
      unfold remC ind11; ring
    rw [abs_mul, abs_mul, abs_of_nonneg hF]
    exact key.trans (le_of_eq e)
  · -- E3
    have hA := locA_fderiv_bound K hK0 P b (scaledV a H τ i) (scaledN a H τ i j)
    have hB := locA_fderiv_bound K hK0 P b (scaledV a H τ j) (scaledN a H τ i j)
    simp only [hn, mul_one] at hA hB
    have hGi := norm_gradient_le hφ (frameZ a P H τ b i)
    have hGj := norm_gradient_le hφ (frameZ a P H τ b j)
    have hai : |inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
        (gradient (c.test b) (frameZ a P H τ b i))| ≤
        (4 * K + 4) * (velocityWeight (scaledV a H τ i - frameVec b) *
          (1 + ‖scaledV a H τ i - frameVec b‖)) := by
      have h1 := abs_real_inner_le_norm (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
        (gradient (c.test b) (frameZ a P H τ b i))
      have h2 : ‖fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j)‖ *
          ‖gradient (c.test b) (frameZ a P H τ b i)‖ ≤
          ‖fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hGi
      have e : (4 * K + 4) * velocityWeight (scaledV a H τ i - frameVec b) *
          (1 + ‖scaledV a H τ i - frameVec b‖) =
          (4 * K + 4) * (velocityWeight (scaledV a H τ i - frameVec b) *
          (1 + ‖scaledV a H τ i - frameVec b‖)) := by ring
      exact h1.trans (h2.trans (hA.trans (le_of_eq e)))
    have hbj : |inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
        (gradient (c.test b) (frameZ a P H τ b j))| ≤
        (4 * K + 4) * (velocityWeight (scaledV a H τ j - frameVec b) *
          (1 + ‖scaledV a H τ j - frameVec b‖)) := by
      have h1 := abs_real_inner_le_norm (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
        (gradient (c.test b) (frameZ a P H τ b j))
      have h2 : ‖fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j)‖ *
          ‖gradient (c.test b) (frameZ a P H τ b j)‖ ≤
          ‖fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hGj
      have e : (4 * K + 4) * velocityWeight (scaledV a H τ j - frameVec b) *
          (1 + ‖scaledV a H τ j - frameVec b‖) =
          (4 * K + 4) * (velocityWeight (scaledV a H τ j - frameVec b) *
          (1 + ‖scaledV a H τ j - frameVec b‖)) := by ring
      exact h1.trans (h2.trans (hB.trans (le_of_eq e)))
    have hdiff : |inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ i) (scaledN a H τ i j))
          (gradient (c.test b) (frameZ a P H τ b i)) -
        inner ℝ (fderiv ℝ (locA P b) (scaledV a H τ j) (scaledN a H τ i j))
          (gradient (c.test b) (frameZ a P H τ b j))| ≤
        (4 * K + 4) * (wtI a H b i τ + wtI a H b j τ) := by
      rw [abs_le] at hai hbj ⊢
      unfold wtI frameChi
      constructor <;> nlinarith [hai.1, hai.2, hbj.1, hbj.2]
    have hψ2 := abs_one_sub_psi_le_ind10 (scaledW a H τ i j)
    have hind : 0 ≤ (if 10 ≤ ‖scaledW a H τ i j‖ then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    have hS : 0 ≤ wtI a H b i τ + wtI a H b j τ := by
      unfold wtI frameChi
      have h1 := (velocityWeight_facts.2.1 (scaledV a H τ i - frameVec b)).1.le
      have h2 := (velocityWeight_facts.2.1 (scaledV a H τ j - frameVec b)).1.le
      have h3 : 0 ≤ 1 + ‖scaledV a H τ i - frameVec b‖ := by linarith [norm_nonneg (scaledV a H τ i - frameVec b)]
      have h4 : 0 ≤ 1 + ‖scaledV a H τ j - frameVec b‖ := by linarith [norm_nonneg (scaledV a H τ j - frameVec b)]
      exact add_nonneg (mul_nonneg h1 h3) (mul_nonneg h2 h4)
    have step1 := mul_le_mul (mul_le_mul_of_nonneg_right hψ2 hF) hdiff (abs_nonneg _)
      (mul_nonneg hind hF)
    have hkey : (if 10 ≤ ‖scaledW a H τ i j‖ then (1:ℝ) else 0) * scaledForce p a H τ i j *
        ((4 * K + 4) * (wtI a H b i τ + wtI a H b j τ)) ≤
        (4 * K + 4) * (scaledForce p a H τ i j * ‖scaledW a H τ i j‖ *
          (if 10 ≤ ‖scaledW a H τ i j‖ then (1:ℝ) else 0) *
          (wtI a H b i τ + wtI a H b j τ)) := by
      by_cases h : 10 ≤ ‖scaledW a H τ i j‖
      · rw [if_pos h]
        nlinarith [mul_nonneg (show (0:ℝ) ≤ 4 * K + 4 by linarith)
          (mul_nonneg (mul_nonneg hF hS) (show (0:ℝ) ≤ ‖scaledW a H τ i j‖ - 1 by linarith))]
      · rw [if_neg h]; simp
    rw [abs_mul, abs_mul, abs_of_nonneg hF]
    unfold remD
    exact step1.trans hkey


theorem sqrt_mul_le_amgm (x y ε : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) :
    √(x * y) ≤ ε / 2 * x + y / (2 * ε) := by
  have h0 : 0 ≤ ε / 2 * x + y / (2 * ε) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨h0, ?_⟩
  have e : ε / 2 * x * (y / (2 * ε)) = x * y / 4 := by field_simp; ring
  nlinarith [sq_nonneg (ε / 2 * x - y / (2 * ε))]

theorem chord_norm_le_sum {d : ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (x y : Space d) :
    ‖chord u x y‖ ≤ ‖x‖ + ‖y‖ := by
  unfold chord
  have h1 : 0 ≤ u := hu.1
  have h2 : u ≤ 1 := hu.2
  calc ‖(1 - u) • y + u • x‖ ≤ ‖(1 - u) • y‖ + ‖u • x‖ := norm_add_le _ _
    _ = |1 - u| * ‖y‖ + |u| * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖y‖ + ‖x‖ := by
        rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - u), abs_of_nonneg h1]
        nlinarith [mul_nonneg h1 (norm_nonneg y), mul_nonneg (sub_nonneg.2 h2) (norm_nonneg x)]
    _ = ‖x‖ + ‖y‖ := by ring

theorem stress_le_ell_mu {n : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n) (H τ : ℝ)
    (hH : 0 < H) (i j : Fin n) (hr : 0 < scaledR a H τ i j) :
    scaledStress p a H τ i j ≤ (2 * ProfileFamily.Cg) * (ell p H * stressMu (scaledR a H τ i j)) := by
  have hlam : 0 ≤ p.lam := hp.2.2.2.2.2.2.2.1.le
  have hr0 : 0 < scaledR a H τ i j := hr
  have hsig : p.sigma < 1 := hp.2.2.2.2.2.2.1
  have hsig0 : 0 < p.sigma := hp.2.2.2.2.2.1
  have hCg0 : 0 < ProfileFamily.Cg := lt_of_lt_of_le one_pos ProfileFamily.one_le
  have henv := dimForce_le_env hsig0 hsig hlam hr0
  unfold scaledStress scaledForce ell stressMu
  generalize scaledR a H τ i j = r at hr0 henv ⊢
  have hg0 : 0 < 1 + smoothSwitch (r - 1) * (r - 1) := by
    rcases le_or_gt r 1 with h | h
    · rw [smoothSwitch_zero (by linarith)]; norm_num
    · have hs := smoothSwitch_mem_Icc (r - 1)
      nlinarith [hs.1, mul_nonneg hs.1 (show (0:ℝ) ≤ r - 1 by linarith)]
  have claim : r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) * (1 + smoothSwitch (r - 1) * (r - 1)) ≤ 2 := by
    rcases le_or_gt r 1 with h | h
    · rw [smoothSwitch_zero (by linarith)]
      have hm1 : min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ 1 :=
        (min_le_left _ _).trans (Real.rpow_le_one hr0.le h (by linarith))
      have := mul_le_mul_of_nonneg_left hm1 hr0.le
      nlinarith
    · have hs := smoothSwitch_mem_Icc (r - 1)
      have hm : min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ r ^ (-2:ℝ) := min_le_right _ _
      have hpow : r * r ^ (-2:ℝ) = r⁻¹ := by
        rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_natCast]
        field_simp
      have hrm : r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ r⁻¹ := by
        calc r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ r * r ^ (-2:ℝ) :=
              mul_le_mul_of_nonneg_left hm hr0.le
          _ = r⁻¹ := hpow
      have hgr : 1 + smoothSwitch (r - 1) * (r - 1) ≤ r := by nlinarith [hs.1, hs.2]
      have hg0' : 0 ≤ 1 + smoothSwitch (r - 1) * (r - 1) := hg0.le
      calc r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) * (1 + smoothSwitch (r - 1) * (r - 1))
          ≤ r⁻¹ * (1 + smoothSwitch (r - 1) * (r - 1)) :=
            mul_le_mul_of_nonneg_right hrm hg0'
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hgr (inv_nonneg.2 hr0.le)
        _ = 1 := by field_simp
        _ ≤ 2 := by norm_num
  have key : r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) ≤ 2 * (1 + smoothSwitch (r - 1) * (r - 1))⁻¹ := by
    calc r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ))
        = (r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)) * (1 + smoothSwitch (r - 1) * (r - 1))) *
            (1 + smoothSwitch (r - 1) * (r - 1))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hg0.ne', mul_one]
      _ ≤ 2 * (1 + smoothSwitch (r - 1) * (r - 1))⁻¹ :=
          mul_le_mul_of_nonneg_right claim (inv_nonneg.2 hg0.le)
  have hF : dimForce p r / H ^ 2 ≤ ProfileFamily.Cg * (p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ))) / H ^ 2 :=
    div_le_div_of_nonneg_right henv (sq_nonneg _)
  calc r * (dimForce p r / H ^ 2)
      ≤ r * (ProfileFamily.Cg * (p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ))) / H ^ 2) :=
        mul_le_mul_of_nonneg_left hF hr0.le
    _ = ProfileFamily.Cg * (p.lam / H ^ 2 * (r * min (r ^ (1 - p.sigma)) (r ^ (-2:ℝ)))) := by ring
    _ ≤ ProfileFamily.Cg * (p.lam / H ^ 2 * (2 * (1 + smoothSwitch (r - 1) * (r - 1))⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key (div_nonneg hlam (sq_nonneg _))) hCg0.le
    _ = (2 * ProfileFamily.Cg) * (p.lam / H ^ 2 * (1 + smoothSwitch (r - 1) * (r - 1))⁻¹) := by ring

theorem c_le_stress {n : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n) (H τ : ℝ)
    (hH : 0 < H) (i j : Fin n) (hr : 0 < scaledR a H τ i j) :
    |correctionC p H (scaledR a H τ i j)| ≤ corrK * scaledStress p a H τ i j := by
  have h := ((correction_primitive_facts p H hp hH).2 _ hr).1
  have e : corrK * (dimStress p (scaledR a H τ i j) / H ^ 2) = corrK * scaledStress p a H τ i j := by
    unfold scaledStress scaledForce dimStress; ring
  rw [← e]; exact h

theorem psi_deriv_le : ∃ Cψ : ℝ, 0 ≤ Cψ ∧ ∀ w : Pos,
    ‖fderiv ℝ stressPsi w‖ ≤ Cψ * (if ‖w‖ ≤ 11 then (1:ℝ) else 0) := by
  obtain ⟨_, _, _, _, h5, C, hC0, hC⟩ := stressPsi_facts
  refine ⟨C, hC0, fun w => ?_⟩
  by_cases h : ‖w‖ ≤ 11
  · rw [if_pos h, mul_one]; exact hC w
  · rw [if_neg h, mul_zero, h5 w (le_of_lt (not_le.1 h))]; simp

theorem cont_chordK {m d : ℕ} (a : StressPaths m) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin m) :
    Continuous (fun u : ℝ => chordK a P H τ b φ i j u) := by
  unfold chordK quad
  have h1 : Continuous (fun u : ℝ => fderiv ℝ (gradient φ)
      (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) :=
    ((gradient_contDiff hφ).continuous_fderiv (by simp)).comp
      (continuous_chord _ _)
  exact (h1.clm_apply (continuous_chord _ _)).inner (continuous_chord _ _)

theorem pt_E2 {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) (u : ℝ) :
    |fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
      inner ℝ (Hu a P H τ b i j u) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))| ≤
    velocityWeight (Vu a H τ i j u - frameVec b) *
      √(quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) := by
  have hD : |fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)| ≤
      velocityWeight (Vu a H τ i j u - frameVec b) := by
    have := D1_apply_le (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)
    rw [hn, mul_one, Real.norm_eq_abs] at this
    exact this
  have hI : |inner ℝ (Hu a P H τ b i j u) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))| ≤
      √(quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) := by
    rw [real_inner_comm]; exact (hessian_cauchy hφ _ _ _).2
  rw [abs_mul]
  exact mul_le_mul hD hI (abs_nonneg _) (velocityWeight_facts.2.1 _).1.le

theorem loc2_inner_le {d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (P : CoordinateProj d) (b : Frame)
    (v x y : Pos) (z : Space (d + 1)) :
    |inner ℝ (locSecond2 P b v x y) z| ≤
      (4 * K + 4) * (velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖)) * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h1 := abs_real_inner_le_norm (locSecond2 P b v x y) z
  have h2 := locSecond2_bound K hK0 hK P b v x y
  have e : (4 * K + 4) * velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖) * ‖x‖ * ‖y‖ =
      (4 * K + 4) * (velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖)) * ‖x‖ * ‖y‖ := by ring
  rw [e] at h2
  calc |inner ℝ (locSecond2 P b v x y) z| ≤ ‖locSecond2 P b v x y‖ * ‖z‖ := h1
    _ ≤ ((4 * K + 4) * (velocityWeight (v - frameVec b) * (1 + ‖v - frameVec b‖)) * ‖x‖ * ‖y‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = _ := by ring

theorem ciInner_pt {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (φ : Space (d + 1) → ℝ)
    (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hn : ‖scaledN a H τ i j‖ = 1) (u : ℝ) :
    |ciInner a P H τ φ b i j u| ≤
      (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
  unfold ciInner locSecond
  have h := loc2_inner_le K hK0 hK hφ P b (Vu a H τ i j u) (scaledN a H τ i j) (scaledN a H τ i j)
    (gradient φ (Zu a P H τ b i j u))
  have hG := norm_gradient_le hφ (Zu a P H τ b i j u)
  have hA : 0 ≤ (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
    have := (velocityWeight_facts.2.1 (Vu a H τ i j u - frameVec b)).1.le
    have := norm_nonneg (Vu a H τ i j u - frameVec b)
    positivity
  rw [hn, mul_one, mul_one] at h
  exact h.trans (mul_le_of_le_one_right hA hG)

theorem i_pt {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (φ : Space (d + 1) → ℝ)
    (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hn : ‖scaledN a H τ i j‖ = 1) (u : ℝ)
    (hu : u ∈ Icc (0:ℝ) 1) (a' b' : Pos) :
    |inner ℝ (fderiv ℝ (fun v : Pos => locSecond P b v (scaledN a H τ i j)) (Vu a H τ i j u)
        (chord u a' b')) (gradient φ (Zu a P H τ b i j u))| ≤
      (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) * (‖a'‖ + ‖b'‖) := by
  have hX := locSecond2_fderiv_bound K hK0 hK P b (Vu a H τ i j u) (scaledN a H τ i j)
    (scaledN a H τ i j) (chord u a' b')
  have hX' : ‖fderiv ℝ (fun v : Pos => locSecond P b v (scaledN a H τ i j)) (Vu a H τ i j u)
      (chord u a' b')‖ ≤ (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) * (‖a'‖ + ‖b'‖) := by
    refine hX.trans ?_
    rw [hn, mul_one, mul_one]
    have hc := chord_norm_le_sum hu a' b'
    have hA : 0 ≤ (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
      have := (velocityWeight_facts.2.1 (Vu a H τ i j u - frameVec b)).1.le
      have := norm_nonneg (Vu a H τ i j u - frameVec b)
      positivity
    calc (4 * K + 4) * velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * ‖chord u a' b'‖
        = (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖)) * ‖chord u a' b'‖ := by ring
      _ ≤ (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖)) * (‖a'‖ + ‖b'‖) :=
          mul_le_mul_of_nonneg_left hc hA
  have hG := norm_gradient_le hφ (Zu a P H τ b i j u)
  have h1 := abs_real_inner_le_norm (fderiv ℝ (fun v : Pos => locSecond P b v (scaledN a H τ i j))
    (Vu a H τ i j u) (chord u a' b')) (gradient φ (Zu a P H τ b i j u))
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hG |>.trans hX'
    _ = _ := rfl

theorem pt_iii {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) (u : ℝ) (ε : ℝ) (hε : 0 < ε) :
    |inner ℝ (locSecond P b (Vu a H τ i j u) (scaledN a H τ i j))
        (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u))| ≤
      K * velocityWeight (Vu a H τ i j u - frameVec b) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) +
      velocityWeight (Vu a H τ i j u - frameVec b) *
        (ε * quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) +
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) / ε) := by
  have hHu' : spaceTimeVector 1 (projection P (Vu a H τ i j u - frameVec b)) =
      Hu a P H τ b i j u := (Hu_chord_eq a P H τ b i j u).symm
  have e1 : locSecond P b (Vu a H τ i j u) (scaledN a H τ i j) =
      locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (scaledN a H τ i j) := rfl
  have hL : locSecond P b (Vu a H τ i j u) (scaledN a H τ i j) =
      fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)
          (scaledN a H τ i j) • Hu a P H τ b i j u +
        (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) • frameP a P H τ i j +
          fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) • frameP a P H τ i j) := by
    rw [e1, locSecond2_formula, hHu', add_assoc]
    try rfl
  have hKq : 0 ≤ quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) :=
    (hessian_cauchy hφ (Zu a P H τ b i j u) (Hu a P H τ b i j u) (Hu a P H τ b i j u)).1
  have hPp : 0 ≤ quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) :=
    (hessian_cauchy hφ (Zu a P H τ b i j u) (frameP a P H τ i j) (Hu a P H τ b i j u)).1
  have ha : inner ℝ (Hu a P H τ b i j u)
      (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u)) =
      quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) := by
    unfold quad; exact real_inner_comm _ _
  have hPQ : |inner ℝ (frameP a P H τ i j)
      (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u))| ≤
      ε / 2 * quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) +
        quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) / (2 * ε) := by
    rw [real_inner_comm]
    have h := (hessian_cauchy hφ (Zu a P H τ b i j u) (Hu a P H τ b i j u)
      (frameP a P H τ i j)).2
    rw [mul_comm] at h
    exact h.trans (sqrt_mul_le_amgm _ _ ε hPp hKq hε)
  have hD2 : |fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)
      (scaledN a H τ i j)| ≤ K * velocityWeight (Vu a H τ i j u - frameVec b) := by
    have := (hK (Vu a H τ i j u - frameVec b)).1 (scaledN a H τ i j) (scaledN a H τ i j)
    rw [hn, mul_one, mul_one, Real.norm_eq_abs] at this
    exact this
  have hD1 : |fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)| ≤
      velocityWeight (Vu a H τ i j u - frameVec b) := by
    have := D1_apply_le (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)
    rw [hn, mul_one, Real.norm_eq_abs] at this
    exact this
  have hvw0 : 0 ≤ velocityWeight (Vu a H τ i j u - frameVec b) :=
    (velocityWeight_facts.2.1 _).1.le
  have hexp : inner ℝ (fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b)
        (scaledN a H τ i j) (scaledN a H τ i j) • Hu a P H τ b i j u +
      (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) • frameP a P H τ i j +
        fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) • frameP a P H τ i j))
      (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u)) =
      fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)
          (scaledN a H τ i j) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) +
        (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
          inner ℝ (frameP a P H τ i j) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u)) +
        fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
          inner ℝ (frameP a P H τ i j) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u))) := by
    simp only [inner_add_left, real_inner_smul_left]
    rw [ha]
  rw [hL, hexp]
  have hA1 : |fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b) (scaledN a H τ i j)
      (scaledN a H τ i j) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)| ≤
      K * velocityWeight (Vu a H τ i j u - frameVec b) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) := by
    rw [abs_mul, abs_of_nonneg hKq]
    exact mul_le_mul_of_nonneg_right hD2 hKq
  have hA2 : |fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
      inner ℝ (frameP a P H τ i j) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u))| ≤
      velocityWeight (Vu a H τ i j u - frameVec b) *
        (ε / 2 * quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) +
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) / (2 * ε)) := by
    rw [abs_mul]
    exact mul_le_mul hD1 hPQ (abs_nonneg _) hvw0
  have e2 : 2 * (velocityWeight (Vu a H τ i j u - frameVec b) *
        (ε / 2 * quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) +
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) / (2 * ε))) =
      velocityWeight (Vu a H τ i j u - frameVec b) *
        (ε * quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) +
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) / ε) := by
    field_simp
  have hsplit : ∀ x y : ℝ, |x + (y + y)| ≤ |x| + 2 * |y| := by
    intro x y
    have h1 := abs_add_le x (y + y)
    have h2 := abs_add_le y y
    linarith
  have hs := hsplit (fderiv ℝ (fderiv ℝ velocityWeight) (Vu a H τ i j u - frameVec b)
        (scaledN a H τ i j) (scaledN a H τ i j) * quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u))
      (fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
        inner ℝ (frameP a P H τ i j) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (Hu a P H τ b i j u)))
  linarith [hs, hA1, hA2, e2]

theorem pair_inner_le {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) (u : ℝ) :
    |inner ℝ (locSecond2 P b (Vu a H τ i j u) (nDot a H τ i j) (scaledN a H τ i j) +
        locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (nDot a H τ i j))
        (gradient φ (Zu a P H τ b i j u))| ≤
      2 * ((4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
        (1 + ‖Vu a H τ i j u - frameVec b‖))) * ‖nDot a H τ i j‖ := by
  have hG := norm_gradient_le hφ (Zu a P H τ b i j u)
  have hA := loc2_inner_le K hK0 hK hφ P b (Vu a H τ i j u) (nDot a H τ i j)
    (scaledN a H τ i j) (gradient φ (Zu a P H τ b i j u))
  have hB := loc2_inner_le K hK0 hK hφ P b (Vu a H τ i j u) (scaledN a H τ i j)
    (nDot a H τ i j) (gradient φ (Zu a P H τ b i j u))
  rw [hn] at hA hB
  have hB0 : 0 ≤ (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
    have := (velocityWeight_facts.2.1 (Vu a H τ i j u - frameVec b)).1.le
    have := norm_nonneg (Vu a H τ i j u - frameVec b)
    positivity
  have h1 := mul_le_mul_of_nonneg_left hG (show 0 ≤ (4 * K + 4) * (velocityWeight (Vu a H τ i j u - frameVec b) *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) * ‖nDot a H τ i j‖ * 1 from
    mul_nonneg (mul_nonneg hB0 (norm_nonneg _)) zero_le_one)
  have h2 := mul_le_mul_of_nonneg_left hG
    (mul_nonneg (mul_nonneg hB0 zero_le_one) (norm_nonneg (nDot a H τ i j)))
  rw [inner_add_left]
  calc _ ≤ |inner ℝ (locSecond2 P b (Vu a H τ i j u) (nDot a H τ i j) (scaledN a H τ i j))
          (gradient φ (Zu a P H τ b i j u))| +
        |inner ℝ (locSecond2 P b (Vu a H τ i j u) (scaledN a H τ i j) (nDot a H τ i j))
          (gradient φ (Zu a P H τ b i j u))| := abs_add_le _ _
    _ ≤ _ := add_le_add (hA.trans h1) (hB.trans h2)
    _ = _ := by ring

theorem ciInnerDeriv_pt {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) (ε : ℝ) (hε : 0 < ε) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |ciInnerDeriv p a P H τ φ b i j u| ≤
      ((4 * K + 4) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) +
          2 * (4 * K + 4) * ‖nDot a H τ i j‖) *
        (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖)) +
      ((K + 1 / ε) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) +
        ε * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (frameP a P H τ i j))) := by
  unfold ciInnerDeriv
  have hA := i_pt K hK0 hK a P H τ φ hφ b i j hn u hu (scaledAccel p a H τ i) (scaledAccel p a H τ j)
  have hB := pair_inner_le K hK0 hK a P H τ b φ hφ i j hn u
  have hC := pt_iii K hK0 hK a P H τ b φ hφ i j hn u ε hε
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC |>.trans (le_of_eq ?_))
  ring


theorem ciInner_int_bound {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) :
    |∫ u in Icc (0:ℝ) 1, ciInner a P H τ φ b i j u| ≤ (4 * K + 4) * thetaW a H b i j τ := by
  have hc : Continuous (fun u : ℝ => (4 * K + 4) *
      (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖))) :=
    (cont_wt_chord a P H τ b i j).const_mul _
  have hI : Integrable (fun u : ℝ => (4 * K + 4) *
      (velocityWeight (Vu a H τ i j u - frameVec b) * (1 + ‖Vu a H τ i j u - frameVec b‖)))
      (volume.restrict (Icc (0:ℝ) 1)) :=
    hc.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  refine (norm_integral_le_of_norm_le (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun u => ciInner a P H τ φ b i j u) hI
    (ae_of_all _ fun u => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]; exact ciInner_pt K hK0 hK a P H τ φ hφ b i j hn u
  · rw [integral_const_mul]; try rfl

theorem E2_int_bound {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    |∫ u in Icc (0:ℝ) 1, fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
        inner ℝ (Hu a P H τ b i j u) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))| ≤
      ε / 2 * (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)) +
        1 / (2 * ε) * (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) := by
  have hcA : Continuous (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)) :=
    (cont_vw_chord a P H τ b i j).mul (cont_quad_chord a P H τ b φ hφ i j)
  have hcB : Continuous (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) :=
    (cont_vw_chord a P H τ b i j).mul (cont_chordK a P H τ b φ hφ i j)
  have hIA : Integrable (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)) (volume.restrict (Icc (0:ℝ) 1)) :=
    hcA.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have hIB : Integrable (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) (volume.restrict (Icc (0:ℝ) 1)) :=
    hcB.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have hF : Integrable (fun u : ℝ => ε / 2 * (velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)) + 1 / (2 * ε) *
      (velocityWeight (Vu a H τ i j u - frameVec b) *
        quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u))) (volume.restrict (Icc (0:ℝ) 1)) :=
    ((hcA.const_mul _).add (hcB.const_mul _)).integrableOn_Icc (a := (0:ℝ)) (b := 1)
      (μ := MeasureTheory.volume)
  refine (norm_integral_le_of_norm_le (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun u => fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
        inner ℝ (Hu a P H τ b i j u) (fderiv ℝ (gradient φ) (Zu a P H τ b i j u) (frameP a P H τ i j))) hF
    (ae_of_all _ fun u => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]
    refine (pt_E2 a P H τ b φ hφ i j hn u).trans ?_
    have hQp : 0 ≤ quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) :=
      (hessian_cauchy hφ (Zu a P H τ b i j u) (frameP a P H τ i j) (Hu a P H τ b i j u)).1
    have hKq : 0 ≤ quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) :=
      (hessian_cauchy hφ (Zu a P H τ b i j u) (Hu a P H τ b i j u) (Hu a P H τ b i j u)).1
    have hs := sqrt_mul_le_amgm _ _ ε hQp hKq hε
    have hvw0 : 0 ≤ velocityWeight (Vu a H τ i j u - frameVec b) :=
      (velocityWeight_facts.2.1 _).1.le
    calc velocityWeight (Vu a H τ i j u - frameVec b) *
          √(quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) *
            quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u))
        ≤ velocityWeight (Vu a H τ i j u - frameVec b) *
          (ε / 2 * quad φ (Zu a P H τ b i j u) (frameP a P H τ i j) +
            quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u) / (2 * ε)) :=
          mul_le_mul_of_nonneg_left hs hvw0
      _ = _ := by ring
  · rw [integral_add (hIA.const_mul _) (hIB.const_mul _), integral_const_mul, integral_const_mul]

theorem ciInnerDeriv_int_bound {n d : ℕ} (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ w : Pos,
      (∀ y x : Pos, ‖fderiv ℝ (fderiv ℝ velocityWeight) w y x‖ ≤ K * velocityWeight w * ‖y‖ * ‖x‖) ∧
      (∀ z y x : Pos, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ velocityWeight)) w z y x‖ ≤
        K * velocityWeight w * ‖z‖ * ‖y‖ * ‖x‖))
    (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (φ : Space (d + 1) → ℝ) (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n)
    (hn : ‖scaledN a H τ i j‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    |∫ u in Icc (0:ℝ) 1, ciInnerDeriv p a P H τ φ b i j u| ≤
      ((4 * K + 4) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) +
          2 * (4 * K + 4) * ‖nDot a H τ i j‖) * thetaW a H b i j τ +
        ((K + 1 / ε) * (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
            quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) +
          ε * (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
            quad φ (Zu a P H τ b i j u) (frameP a P H τ i j))) := by
  have hcf : Continuous (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) := cont_wt_chord a P H τ b i j
  have hcg : Continuous (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) :=
    (cont_vw_chord a P H τ b i j).mul (cont_chordK a P H τ b φ hφ i j)
  have hch : Continuous (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)) :=
    (cont_vw_chord a P H τ b i j).mul (cont_quad_chord a P H τ b φ hφ i j)
  have hIf : Integrable (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) (volume.restrict (Icc (0:ℝ) 1)) :=
    hcf.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have hIg : Integrable (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) (volume.restrict (Icc (0:ℝ) 1)) :=
    hcg.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have hIh : Integrable (fun u : ℝ => velocityWeight (Vu a H τ i j u - frameVec b) *
      quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)) (volume.restrict (Icc (0:ℝ) 1)) :=
    hch.integrableOn_Icc (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  have hF : Integrable (fun u : ℝ =>
      ((4 * K + 4) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) +
          2 * (4 * K + 4) * ‖nDot a H τ i j‖) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖)) +
      ((K + 1 / ε) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) +
        ε * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (frameP a P H τ i j)))) (volume.restrict (Icc (0:ℝ) 1)) :=
    (((hcf.const_mul _)).add ((hcg.const_mul _).add (hch.const_mul _))).integrableOn_Icc
      (a := (0:ℝ)) (b := 1) (μ := MeasureTheory.volume)
  refine (norm_integral_le_of_norm_le (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun u => ciInnerDeriv p a P H τ φ b i j u) hF
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu => ?_)).trans (le_of_eq ?_)
  · rw [Real.norm_eq_abs]; exact ciInnerDeriv_pt K hK0 hK p a P H τ φ hφ b i j hn ε hε u hu
  · have I1 : Integrable (fun u : ℝ => ((4 * K + 4) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) +
          2 * (4 * K + 4) * ‖nDot a H τ i j‖) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          (1 + ‖Vu a H τ i j u - frameVec b‖))) (volume.restrict (Icc (0:ℝ) 1)) :=
      hIf.const_mul _
    have I2 : Integrable (fun u : ℝ => (K + 1 / ε) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u))) (volume.restrict (Icc (0:ℝ) 1)) :=
      hIg.const_mul _
    have I3 : Integrable (fun u : ℝ => ε * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (frameP a P H τ i j))) (volume.restrict (Icc (0:ℝ) 1)) :=
      hIh.const_mul _
    have I23 : Integrable (fun u : ℝ => (K + 1 / ε) * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (Hu a P H τ b i j u)) + ε * (velocityWeight (Vu a H τ i j u - frameVec b) *
          quad φ (Zu a P H τ b i j u) (frameP a P H τ i j))) (volume.restrict (Icc (0:ℝ) 1)) :=
      I2.add I3
    rw [integral_add I1 I23, integral_const_mul, integral_add I2 I3, integral_const_mul,
      integral_const_mul]
    try rfl


theorem arith_E4a (M2 c D I l ind s Θ Cψ K' : ℝ) (hM2 : 0 ≤ M2) (hc : |c| ≤ M2 * l)
    (hD : |D| ≤ Cψ * ind * s)
    (hI : |I| ≤ K' * Θ) (hl : 0 ≤ l) (hind : 0 ≤ ind) (hs : 0 ≤ s) (hΘ : 0 ≤ Θ) (hCψ : 0 ≤ Cψ)
    (hK' : 0 ≤ K') : |c * (D * I)| ≤ M2 * Cψ * K' * (l * ind * s * Θ) := by
  rw [abs_mul, abs_mul]
  calc |c| * (|D| * |I|) ≤ (M2 * l) * ((Cψ * ind * s) * (K' * Θ)) := by
        refine mul_le_mul hc (mul_le_mul hD hI (abs_nonneg _) (mul_nonneg (mul_nonneg hCψ hind) hs))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hM2 hl)
    _ = M2 * Cψ * K' * (l * ind * s * Θ) := by ring

theorem arith_E2 (T Ψ S J A B ℓ μ ε : ℝ) (hT : 0 ≤ T) (hΨ0 : 0 ≤ Ψ) (hS0 : 0 ≤ S) (hε : 0 < ε)
    (hB : 0 ≤ B)
    (hS2 : S ≤ T * (ℓ * μ)) (hJ : |J| ≤ ε / 2 * A + 1 / (2 * ε) * B) :
    |Ψ * S * J| ≤ ε / 2 * (Ψ * S * A) + T / (2 * ε) * (ℓ * (μ * Ψ * B)) := by
  have hΨS : 0 ≤ Ψ * S := mul_nonneg hΨ0 hS0
  rw [abs_mul, abs_of_nonneg hΨS]
  have h1 : Ψ * S * |J| ≤ Ψ * S * (ε / 2 * A + 1 / (2 * ε) * B) := mul_le_mul_of_nonneg_left hJ hΨS
  have h2 : Ψ * S * B ≤ T * (ℓ * (μ * Ψ * B)) := by
    have := mul_le_mul_of_nonneg_right hS2 (mul_nonneg hΨ0 hB)
    calc Ψ * S * B = S * (Ψ * B) := by ring
      _ ≤ T * (ℓ * μ) * (Ψ * B) := this
      _ = T * (ℓ * (μ * Ψ * B)) := by ring
  have h3 : 1 / (2 * ε) * (Ψ * S * B) ≤ T / (2 * ε) * (ℓ * (μ * Ψ * B)) := by
    calc 1 / (2 * ε) * (Ψ * S * B) ≤ 1 / (2 * ε) * (T * (ℓ * (μ * Ψ * B))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = T / (2 * ε) * (ℓ * (μ * Ψ * B)) := by ring
  calc Ψ * S * |J| ≤ Ψ * S * (ε / 2 * A + 1 / (2 * ε) * B) := h1
    _ = ε / 2 * (Ψ * S * A) + 1 / (2 * ε) * (Ψ * S * B) := by ring
    _ ≤ ε / 2 * (Ψ * S * A) + T / (2 * ε) * (ℓ * (μ * Ψ * B)) := add_le_add (le_refl _) h3

theorem arith_E4b (M1 M2 T c Ψ S l ind s Θ N Fw A B P RA RB RC K ε : ℝ) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hc12 : |c| ≤ M1 * S) (hc24 : |c| ≤ M2 * l) (hΨ0 : 0 ≤ Ψ) (hΨi : Ψ ≤ ind)
    (hind : 0 ≤ ind) (hS0 : 0 ≤ S) (hs : 0 ≤ s) (hΘ : 0 ≤ Θ) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hε : 0 < ε) (hK : 0 ≤ K) (hl : 0 ≤ l)
    (hSN : S * N = Fw) (hRB : RB = l * ind * s * Θ) (hRC : RC = Fw * ind * Θ)
    (hRA : Ψ * S * B ≤ T * RA) (hP : P = Ψ * S * A) :
    |c| * Ψ * (((4 * K + 4) * s + 2 * (4 * K + 4) * N) * Θ + ((K + 1 / ε) * B + ε * A)) ≤
      M2 * (4 * K + 4) * RB + 2 * M1 * (4 * K + 4) * RC + M1 * T * (K + 1 / ε) * RA + M1 * ε * P := by
  have h1 : |c| * Ψ ≤ M2 * l * ind := mul_le_mul hc24 hΨi hΨ0 (mul_nonneg hM2 hl)
  have h2 : |c| * Ψ ≤ M1 * S * ind := mul_le_mul hc12 hΨi hΨ0 (mul_nonneg hM1 hS0)
  have h3 : |c| * Ψ ≤ M1 * S * Ψ := mul_le_mul_of_nonneg_right hc12 hΨ0
  have hK4 : 0 ≤ 4 * K + 4 := by linarith
  have hKe : 0 ≤ K + 1 / ε := by have := one_div_pos.2 hε; linarith
  have hZ : 0 ≤ (4 * K + 4) * s * Θ := mul_nonneg (mul_nonneg hK4 hs) hΘ
  have hZ2 : 0 ≤ 2 * (4 * K + 4) * N * Θ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK4) hN) hΘ
  have e : |c| * Ψ * (((4 * K + 4) * s + 2 * (4 * K + 4) * N) * Θ + ((K + 1 / ε) * B + ε * A)) =
      (|c| * Ψ) * ((4 * K + 4) * s * Θ) + (|c| * Ψ) * (2 * (4 * K + 4) * N * Θ) +
        (|c| * Ψ) * (K + 1 / ε) * B + (|c| * Ψ) * ε * A := by ring
  rw [e]
  have t1 : (|c| * Ψ) * ((4 * K + 4) * s * Θ) ≤ M2 * (4 * K + 4) * RB := by
    calc (|c| * Ψ) * ((4 * K + 4) * s * Θ) ≤ (M2 * l * ind) * ((4 * K + 4) * s * Θ) :=
          mul_le_mul_of_nonneg_right h1 hZ
      _ = M2 * (4 * K + 4) * RB := by rw [hRB]; ring
  have t2 : (|c| * Ψ) * (2 * (4 * K + 4) * N * Θ) ≤ 2 * M1 * (4 * K + 4) * RC := by
    calc (|c| * Ψ) * (2 * (4 * K + 4) * N * Θ) ≤ (M1 * S * ind) * (2 * (4 * K + 4) * N * Θ) :=
          mul_le_mul_of_nonneg_right h2 hZ2
      _ = 2 * M1 * (4 * K + 4) * (S * N) * ind * Θ := by ring
      _ = 2 * M1 * (4 * K + 4) * RC := by rw [hSN, hRC]; ring
  have t3 : (|c| * Ψ) * (K + 1 / ε) * B ≤ M1 * T * (K + 1 / ε) * RA := by
    calc (|c| * Ψ) * (K + 1 / ε) * B ≤ (M1 * S * Ψ) * (K + 1 / ε) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hKe) hB
      _ = M1 * (K + 1 / ε) * (Ψ * S * B) := by ring
      _ ≤ M1 * (K + 1 / ε) * (T * RA) := mul_le_mul_of_nonneg_left hRA (mul_nonneg hM1 hKe)
      _ = M1 * T * (K + 1 / ε) * RA := by ring
  have t4 : (|c| * Ψ) * ε * A ≤ M1 * ε * P := by
    calc (|c| * Ψ) * ε * A = ε * ((|c| * Ψ) * A) := by ring
      _ ≤ ε * ((M1 * S * Ψ) * A) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hA) hε.le
      _ = M1 * ε * P := by rw [hP]; ring
  linarith [t1, t2, t3, t4]

theorem arith_comb (M1 M2 T α ε K Cψ P RA RB RC X1 X4a X4b : ℝ) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hα : 0 < α) (hε : ε = α / (M1 + 1))
    (hK : 0 ≤ K) (hCψ : 0 ≤ Cψ) (hP : 0 ≤ P) (hRA : 0 ≤ RA) (hRB : 0 ≤ RB) (hRC : 0 ≤ RC)
    (h1 : X1 ≤ ε / 2 * P + T / (2 * ε) * RA) (h4a : X4a ≤ M2 * Cψ * (4 * K + 4) * RB)
    (h4b : X4b ≤ M2 * (4 * K + 4) * RB + 2 * M1 * (4 * K + 4) * RC + M1 * T * (K + 1 / ε) * RA +
      M1 * ε * P) :
    X1 + (X4a + X4b) ≤ α * P + (T / (2 * ε) + M1 * T * (K + 1 / ε)) * RA +
      (M2 + 2 * M1) * (4 * K + 4) * (Cψ + 1) * (RB + RC) := by
  have hM : 0 < M1 + 1 := by linarith
  have hsmall : ε / 2 + M1 * ε ≤ α := by
    rw [hε]
    have : (α / (M1 + 1)) / 2 + M1 * (α / (M1 + 1)) = α * (M1 + 1 / 2) / (M1 + 1) := by
      field_simp; ring
    rw [this, div_le_iff₀ hM]
    nlinarith
  have e1 : (ε / 2 + M1 * ε) * P ≤ α * P := mul_le_mul_of_nonneg_right hsmall hP
  have hK4 : 0 ≤ 4 * K + 4 := by linarith
  have hRB' : M2 * Cψ * (4 * K + 4) * RB + M2 * (4 * K + 4) * RB ≤
      (M2 + 2 * M1) * (4 * K + 4) * (Cψ + 1) * RB := by
    have : 0 ≤ M1 * (4 * K + 4) * (Cψ + 1) * RB :=
      mul_nonneg (mul_nonneg (mul_nonneg hM1 hK4) (by linarith)) hRB
    nlinarith
  have hRC' : 2 * M1 * (4 * K + 4) * RC ≤ (M2 + 2 * M1) * (4 * K + 4) * (Cψ + 1) * RC := by
    have h0 : 0 ≤ M2 * (4 * K + 4) * (Cψ + 1) * RC :=
      mul_nonneg (mul_nonneg (mul_nonneg hM2 hK4) (by linarith)) hRC
    have h00 : 0 ≤ M1 * (4 * K + 4) * Cψ * RC :=
      mul_nonneg (mul_nonneg (mul_nonneg hM1 hK4) hCψ) hRC
    nlinarith
  have e4 : (M2 + 2 * M1) * (4 * K + 4) * (Cψ + 1) * (RB + RC) =
      (M2 + 2 * M1) * (4 * K + 4) * (Cψ + 1) * RB + (M2 + 2 * M1) * (4 * K + 4) * (Cψ + 1) * RC := by ring
  have e2 : (T / (2 * ε) + M1 * T * (K + 1 / ε)) * RA =
      T / (2 * ε) * RA + M1 * T * (K + 1 / ε) * RA := by ring
  have e1' : (ε / 2 + M1 * ε) * P = ε / 2 * P + M1 * ε * P := by ring
  linarith [h1, h4a, h4b, e1, e1', e2, e4, hRB', hRC']

theorem stressMu_pos' (r : ℝ) (hr : 0 < r) : 0 < stressMu r := by
  unfold stressMu
  apply inv_pos.2
  rcases le_or_gt r 1 with h | h
  · rw [smoothSwitch_zero (by linarith)]; norm_num
  · have hs := smoothSwitch_mem_Icc (r - 1)
    nlinarith [mul_nonneg hs.1 (show (0:ℝ) ≤ r - 1 by linarith)]

theorem arith_RA (T Ψ S B ℓ μ : ℝ) (hΨ0 : 0 ≤ Ψ) (hB : 0 ≤ B) (hS2 : S ≤ T * (ℓ * μ)) :
    Ψ * S * B ≤ T * (ℓ * (μ * Ψ * B)) := by
  have := mul_le_mul_of_nonneg_right hS2 (mul_nonneg hΨ0 hB)
  calc Ψ * S * B = S * (Ψ * B) := by ring
    _ ≤ T * (ℓ * μ) * (Ψ * B) := this
    _ = T * (ℓ * (μ * Ψ * B)) := by ring

theorem E2_E4_bound (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hr : 0 < scaledR a H τ i j),
      |stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
          (∫ u in Icc (0 : ℝ) 1,
            fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b) (scaledN a H τ i j) *
              inner ℝ (Hu a P H τ b i j u)
                (fderiv ℝ (gradient (c.test b)) (Zu a P H τ b i j u) (frameP a P H τ i j)))| +
        |correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j| ≤
      alpha * pressureTerm p a P H τ b (c.test b) i j + Ca * remA p a P H τ (c.test b) b i j +
        C * (remB p a H τ b i j + remC p a H τ b i j) := by
  obtain ⟨K, hK0, hK⟩ := vw_const
  obtain ⟨Cψ, hCψ0, hCψ⟩ := psi_deriv_le
  have hM1 : 0 ≤ corrK := corrK_pos.le
  have hCg0 : 0 < ProfileFamily.Cg := lt_of_lt_of_le one_pos ProfileFamily.one_le
  have hT : 0 ≤ 2 * ProfileFamily.Cg := by linarith
  have hM2 : 0 ≤ (2 * ProfileFamily.Cg) * corrK := mul_nonneg hT hM1
  have hε : 0 < alpha / (corrK + 1) := by have := corrK_pos; positivity
  refine ⟨(2 * ProfileFamily.Cg) / (2 * (alpha / (corrK + 1))) +
      corrK * (2 * ProfileFamily.Cg) * (K + 1 / (alpha / (corrK + 1))),
    ((2 * ProfileFamily.Cg) * corrK + 2 * corrK) * (4 * K + 4) * (Cψ + 1), ?_, ?_, ?_⟩
  · have h1 : 0 ≤ (2 * ProfileFamily.Cg) / (2 * (alpha / (corrK + 1))) := div_nonneg hT (by positivity)
    have h2 : 0 ≤ K + 1 / (alpha / (corrK + 1)) := by have := one_div_pos.2 hε; linarith
    have := mul_nonneg (mul_nonneg hM1 hT) h2
    linarith
  · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  intro n d p hp a P H hH τ c hc b hb i j hr
  have hH0 : 0 < H := by linarith
  have hφ : AdmissibleTest (c.test b) := hc b hb
  have hn : ‖scaledN a H τ i j‖ = 1 := norm_relN_eq_one a (τ / H) i j hr.ne'
  have hlam : 0 ≤ p.lam := hp.2.2.2.2.2.2.2.1.le
  have hΨ0 : 0 ≤ stressPsi (scaledW a H τ i j) := (stressPsi_facts.2.1 (scaledW a H τ i j)).1
  have hind : (0:ℝ) ≤ (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hΨi : stressPsi (scaledW a H τ i j) ≤ (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) :=
    (le_abs_self _).trans (abs_psi_le_ind11 _)
  have hS0 : 0 ≤ scaledStress p a H τ i j := by
    unfold scaledStress; exact mul_nonneg hr.le (scaledForce_nonneg p hp a H τ i j)
  have hS2 := stress_le_ell_mu p hp a H τ hH0 i j hr
  have hc12 := c_le_stress p hp a H τ hH0 i j hr
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos' _ hr).le
  have hℓ0 : 0 ≤ ell p H := by unfold ell; exact div_nonneg hlam (sq_nonneg _)
  have hl : 0 ≤ ell p H * stressMu (scaledR a H τ i j) := mul_nonneg hℓ0 hμ0
  have hc24 : |correctionC p H (scaledR a H τ i j)| ≤
      ((2 * ProfileFamily.Cg) * corrK) * (ell p H * stressMu (scaledR a H τ i j)) := by
    calc _ ≤ corrK * scaledStress p a H τ i j := hc12
      _ ≤ corrK * ((2 * ProfileFamily.Cg) * (ell p H * stressMu (scaledR a H τ i j))) :=
          mul_le_mul_of_nonneg_left hS2 hM1
      _ = _ := by ring
  have hΘ0 : 0 ≤ thetaW a H b i j τ := by
    unfold thetaW chiU
    exact integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le (by positivity)
  have hA0 : 0 ≤ ∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (frameP a P H τ i j) :=
    integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le
      (hessian_cauchy hφ (Zu a P H τ b i j u) (frameP a P H τ i j) (Hu a P H τ b i j u)).1
  have hB0 : 0 ≤ ∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (Hu a P H τ b i j u) :=
    integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le
      (hessian_cauchy hφ (Zu a P H τ b i j u) (Hu a P H τ b i j u) (Hu a P H τ b i j u)).1
  have hE2 := arith_E2 (2 * ProfileFamily.Cg) (stressPsi (scaledW a H τ i j)) (scaledStress p a H τ i j) _ _ _
    (ell p H) (stressMu (scaledR a H τ i j)) (alpha / (corrK + 1)) hT hΨ0 hS0 hε hB0 hS2
    (E2_int_bound a P H τ b (c.test b) hφ i j hn (alpha / (corrK + 1)) hε)
  have hDb : |fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)| ≤
      Cψ * (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0) *
        (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ stressPsi (scaledW a H τ i j)).le_opNorm _).trans ?_
    exact mul_le_mul (hCψ _) (norm_sub_le _ _) (norm_nonneg _) (mul_nonneg hCψ0 hind)
  have hE4a := arith_E4a ((2 * ProfileFamily.Cg) * corrK) (correctionC p H (scaledR a H τ i j))
    (fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))
    (∫ u in Icc (0:ℝ) 1, ciInner a P H τ (c.test b) b i j u)
    (ell p H * stressMu (scaledR a H τ i j)) (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0)
    (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) (thetaW a H b i j τ) Cψ (4 * K + 4)
    hM2 hc24 hDb (ciInner_int_bound K hK0 hK a P H τ b (c.test b) hφ i j hn) hl hind
    (by positivity) hΘ0 hCψ0 (by linarith)
  have hSN : scaledStress p a H τ i j * ‖nDot a H τ i j‖ =
      scaledForce p a H τ i j * ‖perpW a H τ i j‖ := by
    have hnd : nDot a H τ i j = (scaledR a H τ i j)⁻¹ • perpW a H τ i j := rfl
    unfold scaledStress
    rw [hnd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    calc scaledR a H τ i j * scaledForce p a H τ i j * ((scaledR a H τ i j)⁻¹ * ‖perpW a H τ i j‖)
        = (scaledR a H τ i j * (scaledR a H τ i j)⁻¹) *
            (scaledForce p a H τ i j * ‖perpW a H τ i j‖) := by ring
      _ = scaledForce p a H τ i j * ‖perpW a H τ i j‖ := by rw [mul_inv_cancel₀ hr.ne', one_mul]
  have hE4b := arith_E4b corrK ((2 * ProfileFamily.Cg) * corrK) (2 * ProfileFamily.Cg) (correctionC p H (scaledR a H τ i j)) (stressPsi (scaledW a H τ i j))
    (scaledStress p a H τ i j) (ell p H * stressMu (scaledR a H τ i j))
    (if ‖scaledW a H τ i j‖ ≤ 11 then (1:ℝ) else 0)
    (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) (thetaW a H b i j τ) ‖nDot a H τ i j‖
    (scaledForce p a H τ i j * ‖perpW a H τ i j‖)
    (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (frameP a P H τ i j))
    (∫ u in Icc (0:ℝ) 1, velocityWeight (Vu a H τ i j u - frameVec b) *
      quad (c.test b) (Zu a P H τ b i j u) (Hu a P H τ b i j u))
    (pressureTerm p a P H τ b (c.test b) i j) (remA p a P H τ (c.test b) b i j)
    (remB p a H τ b i j) (remC p a H τ b i j) K (alpha / (corrK + 1))
    hM1 hM2 hc12 hc24 hΨ0 hΨi hind hS0 (by positivity) hΘ0 (norm_nonneg _) hA0 hB0 hε hK0 hl hSN rfl rfl
    (arith_RA (2 * ProfileFamily.Cg) _ _ _ _ _ hΨ0 hB0 hS2) rfl
  have hE4b' : |correctionC p H (scaledR a H τ i j) *
      (stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, ciInnerDeriv p a P H τ (c.test b) b i j u)| ≤
      ((2 * ProfileFamily.Cg) * corrK) * (4 * K + 4) * remB p a H τ b i j +
        2 * corrK * (4 * K + 4) * remC p a H τ b i j +
        corrK * (2 * ProfileFamily.Cg) * (K + 1 / (alpha / (corrK + 1))) * remA p a P H τ (c.test b) b i j +
        corrK * (alpha / (corrK + 1)) * pressureTerm p a P H τ b (c.test b) i j := by
    have hCd := ciInnerDeriv_int_bound K hK0 hK p a P H τ (c.test b) hφ b i j hn (alpha / (corrK + 1)) hε
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCd hΨ0)
      (abs_nonneg (correctionC p H (scaledR a H τ i j)))
    rw [abs_mul, abs_mul, abs_of_nonneg hΨ0]
    exact le_trans hmul (le_trans (le_of_eq (by ring)) hE4b)
  have hX4 : |correctionC p H (scaledR a H τ i j) * ciDeriv p a P H τ (c.test b) b i j| ≤
      |correctionC p H (scaledR a H τ i j) * (fderiv ℝ stressPsi (scaledW a H τ i j)
          (scaledAccel p a H τ i - scaledAccel p a H τ j) *
        ∫ u in Icc (0 : ℝ) 1, ciInner a P H τ (c.test b) b i j u)| +
      |correctionC p H (scaledR a H τ i j) *
        (stressPsi (scaledW a H τ i j) * ∫ u in Icc (0 : ℝ) 1, ciInnerDeriv p a P H τ (c.test b) b i j u)| := by
    unfold ciDeriv
    rw [mul_add]
    exact abs_add_le _ _
  have hP0 : 0 ≤ pressureTerm p a P H τ b (c.test b) i j :=
    mul_nonneg (mul_nonneg hΨ0 hS0) hA0
  have hRA0 : 0 ≤ remA p a P H τ (c.test b) b i j :=
    mul_nonneg hℓ0 (mul_nonneg (mul_nonneg hμ0 hΨ0) hB0)
  have hRB0 : 0 ≤ remB p a H τ b i j :=
    mul_nonneg (mul_nonneg (mul_nonneg hl hind) (add_nonneg (norm_nonneg _) (norm_nonneg _))) hΘ0
  have hRC0 : 0 ≤ remC p a H τ b i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (scaledForce_nonneg p hp a H τ i j) (norm_nonneg _)) hind) hΘ0
  have hcomb := arith_comb corrK ((2 * ProfileFamily.Cg) * corrK) (2 * ProfileFamily.Cg) alpha (alpha / (corrK + 1)) K Cψ (pressureTerm p a P H τ b (c.test b) i j)
    (remA p a P H τ (c.test b) b i j) (remB p a H τ b i j) (remC p a H τ b i j)
    _ _ _ hM1 hM2 halpha rfl hK0 hCψ0 hP0 hRA0 hRB0 hRC0 hE2 hE4a hE4b'
  linarith [hcomb, hX4]


theorem thetaW_nonneg_F7 (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) :
    0 ≤ thetaW a H b i j τ := by
  unfold thetaW chiU
  exact integral_nonneg fun u => mul_nonneg (velocityWeight_facts.2.1 _).1.le (by positivity)

theorem remB_nonneg_F7 (p : StressParams) (hp : p.Valid) (a : StressPaths n) (H τ : ℝ) (b : Frame)
    (i j : Fin n) (hr : 0 < scaledR a H τ i j) : 0 ≤ remB p a H τ b i j := by
  have hlam : 0 ≤ p.lam := hp.2.2.2.2.2.2.2.1.le
  have hℓ0 : 0 ≤ ell p H := by unfold ell; exact div_nonneg hlam (sq_nonneg _)
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos' _ hr).le
  have hind : (0:ℝ) ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  unfold remB
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hℓ0 hμ0) hind)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))) (thetaW_nonneg_F7 a H b i j τ)

theorem remC_nonneg_F7 (p : StressParams) (hp : p.Valid) (a : StressPaths n) (H τ : ℝ) (b : Frame)
    (i j : Fin n) : 0 ≤ remC p a H τ b i j := by
  have hind : (0:ℝ) ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  unfold remC
  exact mul_nonneg (mul_nonneg (mul_nonneg (scaledForce_nonneg p hp a H τ i j) (norm_nonneg _)) hind)
    (thetaW_nonneg_F7 a H b i j τ)

theorem remD_nonneg_F7 (p : StressParams) (hp : p.Valid) (a : StressPaths n) (H τ : ℝ) (b : Frame)
    (i j : Fin n) : 0 ≤ remD p a H τ b i j := by
  have hF := scaledForce_nonneg p hp a H τ i j
  have hif : (0:ℝ) ≤ (if 10 ≤ ‖scaledW a H τ i j‖ then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hw : ∀ k : Fin n, 0 ≤ wtI a H b k τ := fun k => by
    unfold wtI frameChi
    exact mul_nonneg (velocityWeight_facts.2.1 _).1.le (by positivity)
  unfold remD
  exact mul_nonneg (mul_nonneg (mul_nonneg hF (norm_nonneg _)) hif) (add_nonneg (hw i) (hw j))

theorem pair_pressure_abstract {pd T Pr E1 E2 E3 E4 remA remB remC remD C1 C2 Ca α : ℝ}
    (hdec : pd = T + Pr + E1 + E2 + E3 + E4) (h1 : |E1| ≤ C1 * remC) (h3 : |E3| ≤ C1 * remD)
    (h24 : |E2| + |E4| ≤ α * Pr + Ca * remA + C2 * (remB + remC))
    (hB : 0 ≤ remB) (hC : 0 ≤ remC) (hD : 0 ≤ remD) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    Pr ≤ pd - T + α * Pr + Ca * remA + (C1 + C2) * (remB + remC + remD) := by
  rw [mul_add] at h24
  have n1 : -E1 ≤ |E1| := neg_le_abs E1
  have n2 : -E2 ≤ |E2| := neg_le_abs E2
  have n3 : -E3 ≤ |E3| := neg_le_abs E3
  have n4 : -E4 ≤ |E4| := neg_le_abs E4
  have k1 : 0 ≤ C1 * remB := mul_nonneg hC1 hB
  have k2 : 0 ≤ C2 * remD := mul_nonneg hC2 hD
  have e : (C1 + C2) * (remB + remC + remD) =
      C1 * remB + C2 * remD + (C2 * remB + C2 * remC + C1 * remC + C1 * remD) := by ring
  linarith [n1, n2, n3, n4, h1, h3, h24, hdec, k1, k2, e]

theorem pair_pressure_le (alpha : ℝ) (halpha : 0 < alpha) :
    ∃ Ca C : ℝ, 0 ≤ Ca ∧ 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (hp : p.Valid) (a : StressPaths n)
      (P : CoordinateProj d) {H : ℝ} (hH : 1 ≤ H) (τ : ℝ) (c : FrameTests d) (hc : c.Valid)
      {b : Frame} (hb : b ∈ c.frames) {i j : Fin n} (hij : i ≠ j) (hr : 0 < scaledR a H τ i j),
      pressureTerm p a P H τ b (c.test b) i j ≤
        pairDeriv p a P H τ c b i j - transitionIntegrand p a P H τ c b i j +
          alpha * pressureTerm p a P H τ b (c.test b) i j +
          Ca * remA p a P H τ (c.test b) b i j + C * (remB p a H τ b i j + remC p a H τ b i j +
            remD p a H τ b i j) := by
  obtain ⟨C1, hC1, hE13⟩ := E1_E3_bound
  obtain ⟨Ca, C2, hCa, hC2, hE24⟩ := E2_E4_bound alpha halpha
  refine ⟨Ca, C1 + C2, hCa, add_nonneg hC1 hC2, ?_⟩
  intro n d p hp a P H hH τ c hc b hb i j hij hr
  have hdec := pair_decomp p hp a P hH τ c hc hb hij hr
  obtain ⟨h1, h3⟩ := hE13 p hp a P hH τ c hc hb hr
  have h24 := hE24 p hp a P hH τ c hc hb hr
  exact pair_pressure_abstract hdec h1 h3 h24 (remB_nonneg_F7 p hp a H τ b i j hr)
    (remC_nonneg_F7 p hp a H τ b i j) (remD_nonneg_F7 p hp a H τ b i j) hC1 hC2

end F4

end RepulsiveChaos.StressChord
