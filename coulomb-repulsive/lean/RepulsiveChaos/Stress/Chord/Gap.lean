module

public import RepulsiveChaos.Stress.Chord.Paths

/-! # Part D. The chord gap and the pointwise Jensen inequality (blueprint items (3), (4)). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

/-- `x - (chord u x y)` is `(1-u)(x-y)`: a norm bound for the chord, left endpoint. -/
theorem chord_dist_left {m : ℕ} (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (x y : Space m) :
    ‖x - chord u x y‖ ≤ ‖x - y‖ := by
  have e : x - chord u x y = (1 - u) • (x - y) := by
    unfold chord
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by linarith [hu.2])]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])

/-- `y - (chord u x y)` is `u(y-x)`: a norm bound for the chord, right endpoint. -/
theorem chord_dist_right {m : ℕ} (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (x y : Space m) :
    ‖y - chord u x y‖ ≤ ‖x - y‖ := by
  have e : y - chord u x y = u • (y - x) := by
    unfold chord
    module
  rw [e, norm_smul, Real.norm_of_nonneg hu.1, norm_sub_rev]
  exact mul_le_of_le_one_left (norm_nonneg _) hu.2

/-- Projection commutes with differences. -/
theorem projection_sub' {d : ℕ} (P : CoordinateProj d) (y z : Pos) :
    projection P (y - z) = projection P y - projection P z := by
  ext k
  simp [projection]

/-- The time coordinate cancels in a difference of space-time vectors with equal time. -/
theorem spaceTimeVector_sub_same {d : ℕ} (t : ℝ) (y z : Space d) :
    spaceTimeVector t y - spaceTimeVector t z = spaceTimeVector 0 (y - z) := by
  ext k
  rw [PiLp.sub_apply, spaceTimeVector_apply, spaceTimeVector_apply, spaceTimeVector_apply]
  refine Fin.cases ?_ (fun j => ?_) k
  · simp
  · simp

/-- The difference of two frame-shifted positions at the same time. -/
theorem frameZ_sub_eq {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (i j : Fin n) :
    frameZ a P H τ b i - frameZ a P H τ b j =
      spaceTimeVector 0 (projection P (a.x (τ / H) i - a.x (τ / H) j)) := by
  unfold frameZ
  rw [spaceTimeVector_sub_same]
  congr 1
  rw [← projection_sub']
  congr 1
  abel

section chord
variable {n d : ℕ}

/-- `Z_u = (1-u) Z_j + u Z_i`. -/
noncomputable def Zu (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : Space (d + 1) :=
  chord u (frameZ a P H τ b i) (frameZ a P H τ b j)

/-- `h_u = Z_u' = (1-u) h_j + u h_i`. -/
noncomputable def Hu (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : Space (d + 1) :=
  chord u (frameH a P H τ b i) (frameH a P H τ b j)

/-- `(0, P A)` for an acceleration `A` (the derivative of `h`). -/
noncomputable def accelVec (P : CoordinateProj d) (A : Pos) : Space (d + 1) :=
  spaceTimeVector 0 (projection P A)

/-- The Jensen gap `z = (1-u) φ(Z_j) + u φ(Z_i) - φ(Z_u)`. -/
noncomputable def chordGap (φ : Space (d + 1) → ℝ) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  (1 - u) * φ (frameZ a P H τ b j) + u * φ (frameZ a P H τ b i) - φ (Zu a P H τ b i j u)

/-- `z'` as an explicit formula (defined for all `τ`, continuous on `[0, H s]`). -/
noncomputable def chordGap1 (φ : Space (d + 1) → ℝ) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  (1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j)) (frameH a P H τ b j) +
    u * inner ℝ (gradient φ (frameZ a P H τ b i)) (frameH a P H τ b i) -
    inner ℝ (gradient φ (Zu a P H τ b i j u)) (Hu a P H τ b i j u)

/-- `z''` as an explicit a.e. formula. -/
noncomputable def chordGap2 (p : StressParams) (φ : Space (d + 1) → ℝ) (a : StressPaths n)
    (P : CoordinateProj d) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) : ℝ :=
  (1 - u) * (quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
      inner ℝ (gradient φ (frameZ a P H τ b j)) (accelVec P (scaledAccel p a H τ j))) +
    u * (quad φ (frameZ a P H τ b i) (frameH a P H τ b i) +
      inner ℝ (gradient φ (frameZ a P H τ b i)) (accelVec P (scaledAccel p a H τ i))) -
    (chordK a P H τ b φ i j u +
      inner ℝ (gradient φ (Zu a P H τ b i j u))
        (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j))))

/-- The gradient of a 1-Lipschitz function has norm at most one. -/
theorem norm_gradient_le_of_lip {m : ℕ} {φ : Space m → ℝ} (hL : LipschitzWith 1 φ)
    (z : Space m) : ‖gradient φ z‖ ≤ 1 := by
  have h1 : ‖fderiv ℝ φ z‖ ≤ 1 := by
    have := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := z)
    simpa using this
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  exact h1

/-- (D1) Bounds `0 ≤ z ≤ 2 r` (even `z ≤ 2u(1-u) r`), `|z'| ≤ 3 (1 + ‖V_u - b‖ + ‖W‖)` and
`‖Z_i - Z_j‖ ≤ r`, for a convex 1-Lipschitz `φ`; every `τ`, every `u ∈ [0,1]`. -/
theorem chordGap_bounds {φ : Space (d + 1) → ℝ} (hφ : ConvexLip φ) (hφd : Differentiable ℝ φ)
    (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame) (i j : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    ‖frameZ a P H τ b i - frameZ a P H τ b j‖ ≤ scaledR a H τ i j ∧
    0 ≤ chordGap φ a P H b i j u τ ∧
    chordGap φ a P H b i j u τ ≤ 2 * scaledR a H τ i j ∧
    |chordGap1 φ a P H b i j u τ| ≤
      3 * (1 + ‖Vu a H τ i j u - frameVec b‖ + ‖scaledW a H τ i j‖) := by
  obtain ⟨hu0, hu1⟩ := hu
  have h1u : (0:ℝ) ≤ 1 - u := by linarith
  have hsum : (1 - u) + u = 1 := by ring
  have hconv : ConvexOn ℝ univ φ := hφ.1
  have hL : LipschitzWith 1 φ := hφ.2
  have hg : ∀ x, ‖gradient φ x‖ ≤ 1 := norm_gradient_le_of_lip hL
  have hin : ∀ (x : Space (d + 1)) (h : Space (d + 1)),
      |inner ℝ (gradient φ x) h| ≤ ‖h‖ := fun x h =>
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hg x))
  have hr0 : 0 ≤ scaledR a H τ i j := norm_nonneg _
  have hZ : ‖frameZ a P H τ b i - frameZ a P H τ b j‖ ≤ scaledR a H τ i j := by
    rw [frameZ_sub_eq]
    exact (projection_norms P _ 0).2.1
  have hZi : ‖frameZ a P H τ b i - Zu a P H τ b i j u‖ ≤ scaledR a H τ i j :=
    (chord_dist_left u ⟨hu0, hu1⟩ _ _).trans hZ
  have hZj : ‖frameZ a P H τ b j - Zu a P H τ b i j u‖ ≤ scaledR a H τ i j := by
    exact (chord_dist_right u ⟨hu0, hu1⟩ _ _).trans hZ
  -- Lipschitz bounds on the two chord differences of `φ`
  have hLj : φ (frameZ a P H τ b j) - φ (Zu a P H τ b i j u) ≤ scaledR a H τ i j := by
    have h1 := hL.dist_le_mul (frameZ a P H τ b j) (Zu a P H τ b i j u)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    exact (le_abs_self _).trans (h1.trans hZj)
  have hLi : φ (frameZ a P H τ b i) - φ (Zu a P H τ b i j u) ≤ scaledR a H τ i j := by
    have h1 := hL.dist_le_mul (frameZ a P H τ b i) (Zu a P H τ b i j u)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    exact (le_abs_self _).trans (h1.trans hZi)
  -- the Jensen gap as a combination of the two differences
  have hkey : chordGap φ a P H b i j u τ =
      (1 - u) * (φ (frameZ a P H τ b j) - φ (Zu a P H τ b i j u)) +
        u * (φ (frameZ a P H τ b i) - φ (Zu a P H τ b i j u)) := by
    unfold chordGap
    ring
  have hJ : 0 ≤ chordGap φ a P H b i j u τ := by
    have h := hconv.2 (mem_univ (frameZ a P H τ b j)) (mem_univ (frameZ a P H τ b i)) h1u hu0 hsum
    simp only [smul_eq_mul] at h
    unfold chordGap Zu chord
    linarith
  refine ⟨hZ, hJ, ?_, ?_⟩
  · rw [hkey]
    calc (1 - u) * (φ (frameZ a P H τ b j) - φ (Zu a P H τ b i j u)) +
          u * (φ (frameZ a P H τ b i) - φ (Zu a P H τ b i j u))
        ≤ (1 - u) * scaledR a H τ i j + u * scaledR a H τ i j :=
          add_le_add (mul_le_mul_of_nonneg_left hLj h1u) (mul_le_mul_of_nonneg_left hLi hu0)
      _ = scaledR a H τ i j := by ring
      _ ≤ 2 * scaledR a H τ i j := by linarith
  · -- the derivative bound
    set K := 1 + ‖Vu a H τ i j u - frameVec b‖ + ‖scaledW a H τ i j‖ with hK
    have hK0 : 0 ≤ K := by positivity
    have hVi : ‖scaledV a H τ i - frameVec b‖ ≤ ‖Vu a H τ i j u - frameVec b‖ +
        ‖scaledW a H τ i j‖ := by
      have e1 : scaledV a H τ i - frameVec b =
          (scaledV a H τ i - Vu a H τ i j u) + (Vu a H τ i j u - frameVec b) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have := chord_dist_left u ⟨hu0, hu1⟩ (scaledV a H τ i) (scaledV a H τ j)
      unfold Vu scaledW chord at *
      linarith [this]
    have hVj : ‖scaledV a H τ j - frameVec b‖ ≤ ‖Vu a H τ i j u - frameVec b‖ +
        ‖scaledW a H τ i j‖ := by
      have e1 : scaledV a H τ j - frameVec b =
          (scaledV a H τ j - Vu a H τ i j u) + (Vu a H τ i j u - frameVec b) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have := chord_dist_right u ⟨hu0, hu1⟩ (scaledV a H τ i) (scaledV a H τ j)
      unfold Vu scaledW chord at *
      linarith [this]
    have hHi : ‖frameH a P H τ b i‖ ≤ K := by
      unfold frameH
      have := (projection_norms P (scaledV a H τ i - frameVec b) 1).2.2
      rw [abs_one] at this
      linarith [this, hVi]
    have hHj : ‖frameH a P H τ b j‖ ≤ K := by
      unfold frameH
      have := (projection_norms P (scaledV a H τ j - frameVec b) 1).2.2
      rw [abs_one] at this
      linarith [this, hVj]
    have hHu : ‖Hu a P H τ b i j u‖ ≤ K := by
      unfold Hu chord
      calc ‖(1 - u) • frameH a P H τ b j + u • frameH a P H τ b i‖
          ≤ ‖(1 - u) • frameH a P H τ b j‖ + ‖u • frameH a P H τ b i‖ := norm_add_le _ _
        _ = (1 - u) * ‖frameH a P H τ b j‖ + u * ‖frameH a P H τ b i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1u, Real.norm_of_nonneg hu0]
        _ ≤ (1 - u) * K + u * K :=
          add_le_add (mul_le_mul_of_nonneg_left hHj h1u) (mul_le_mul_of_nonneg_left hHi hu0)
        _ = K := by ring
    have hA : |(1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j)) (frameH a P H τ b j)| ≤
        (1 - u) * K := by
      rw [abs_mul, abs_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_left ((hin _ _).trans hHj) h1u
    have hB : |u * inner ℝ (gradient φ (frameZ a P H τ b i)) (frameH a P H τ b i)| ≤ u * K := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left ((hin _ _).trans hHi) hu0
    have hC : |inner ℝ (gradient φ (Zu a P H τ b i j u)) (Hu a P H τ b i j u)| ≤ K :=
      (hin _ _).trans hHu
    unfold chordGap1
    have hbig := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC)
    have hid : (1 - u) * K + u * K + K = 2 * K := by ring
    linarith [hbig, hid, hK0]

/-- The norm of a chord is at most the convex combination of the norms of its endpoints. -/
theorem chord_norm_le {m : ℕ} (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (x y : Space m) :
    ‖chord u x y‖ ≤ (1 - u) * ‖y‖ + u * ‖x‖ := by
  unfold chord
  calc ‖(1 - u) • y + u • x‖ ≤ ‖(1 - u) • y‖ + ‖u • x‖ := norm_add_le _ _
    _ = (1 - u) * ‖y‖ + u * ‖x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hu.2]),
        Real.norm_of_nonneg hu.1]

/-- A gradient of norm at most one pairs with `h` to at most `‖h‖`. -/
theorem abs_inner_grad_le {m : ℕ} {φ : Space m → ℝ} (hg : ∀ x, ‖gradient φ x‖ ≤ 1)
    (x h : Space m) : |inner ℝ (gradient φ x) h| ≤ ‖h‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hg x))

/-- (D3) The pointwise Jensen inequality (item (4)), an algebraic identity once `‖∇φ‖ ≤ 1`:
`K_u ≤ (1-u) K_j + u K_i - z'' + 2 (|V_i'| + |V_j'|)`, for every `τ`. -/
theorem chord_jensen (p : StressParams) {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ)
    (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame) (i j : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    chordK a P H τ b φ i j u ≤
      (1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
        u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i) -
        chordGap2 p φ a P H b i j u τ + 2 * accelSum p a H τ i j := by
  obtain ⟨hu0, hu1⟩ := hu
  have h1u : (0:ℝ) ≤ 1 - u := by linarith
  have hg : ∀ x, ‖gradient φ x‖ ≤ 1 := norm_gradient_le hφ
  have hin := abs_inner_grad_le (φ := φ) hg
  have hAj : |inner ℝ (gradient φ (frameZ a P H τ b j))
      (accelVec P (scaledAccel p a H τ j))| ≤ ‖scaledAccel p a H τ j‖ :=
    (hin _ _).trans (projection_norms P (scaledAccel p a H τ j) 0).2.1
  have hAi : |inner ℝ (gradient φ (frameZ a P H τ b i))
      (accelVec P (scaledAccel p a H τ i))| ≤ ‖scaledAccel p a H τ i‖ :=
    (hin _ _).trans (projection_norms P (scaledAccel p a H τ i) 0).2.1
  have hBu : |inner ℝ (gradient φ (Zu a P H τ b i j u))
      (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j)))| ≤
      (1 - u) * ‖scaledAccel p a H τ j‖ + u * ‖scaledAccel p a H τ i‖ := by
    refine (hin _ _).trans ((chord_norm_le u ⟨hu0, hu1⟩ _ _).trans ?_)
    have hj := (projection_norms P (scaledAccel p a H τ j) 0).2.1
    have hi := (projection_norms P (scaledAccel p a H τ i) 0).2.1
    exact add_le_add (mul_le_mul_of_nonneg_left hj h1u) (mul_le_mul_of_nonneg_left hi hu0)
  have hT1 : |(1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j))
      (accelVec P (scaledAccel p a H τ j))| ≤ (1 - u) * ‖scaledAccel p a H τ j‖ := by
    rw [abs_mul, abs_of_nonneg h1u]
    exact mul_le_mul_of_nonneg_left hAj h1u
  have hT2 : |u * inner ℝ (gradient φ (frameZ a P H τ b i))
      (accelVec P (scaledAccel p a H τ i))| ≤ u * ‖scaledAccel p a H τ i‖ := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul_of_nonneg_left hAi hu0
  have hw1 : (1 - u) * ‖scaledAccel p a H τ j‖ ≤ ‖scaledAccel p a H τ j‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hw2 : u * ‖scaledAccel p a H τ i‖ ≤ ‖scaledAccel p a H τ i‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hu1
  have hS : (1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j))
        (accelVec P (scaledAccel p a H τ j)) +
      u * inner ℝ (gradient φ (frameZ a P H τ b i)) (accelVec P (scaledAccel p a H τ i)) -
      inner ℝ (gradient φ (Zu a P H τ b i j u))
        (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j)))
      ≤ 2 * accelSum p a H τ i j := by
    unfold accelSum
    linarith [le_abs_self ((1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j))
        (accelVec P (scaledAccel p a H τ j))),
      le_abs_self (u * inner ℝ (gradient φ (frameZ a P H τ b i)) (accelVec P (scaledAccel p a H τ i))),
      neg_abs_le (inner ℝ (gradient φ (Zu a P H τ b i j u))
        (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j)))),
      neg_le_abs (inner ℝ (gradient φ (Zu a P H τ b i j u))
        (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j)))),
      hT1, hT2, hBu, hw1, hw2]
  have hid : (1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
        u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i) -
        chordGap2 p φ a P H b i j u τ =
      chordK a P H τ b φ i j u -
        ((1 - u) * inner ℝ (gradient φ (frameZ a P H τ b j)) (accelVec P (scaledAccel p a H τ j)) +
          u * inner ℝ (gradient φ (frameZ a P H τ b i)) (accelVec P (scaledAccel p a H τ i)) -
          inner ℝ (gradient φ (Zu a P H τ b i j u))
            (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j)))) := by
    unfold chordGap2
    ring
  linarith [hid, hS]

/-- The space-time vector splits into the spatial part and `t` times the time direction. -/
theorem chord_spaceTimeVector_add {m : ℕ} (t : ℝ) (y : Space m) :
    spaceTimeVector t y = spaceTimeVector 0 y + t • spaceTimeVector 1 0 := by
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, spaceTimeVector_apply, smul_eq_mul]
  cases k using Fin.cases <;> simp

/-- The linear map `x ↦ (0, P x)` from `Pos` to `Space (d+1)`, as a continuous linear map. -/
noncomputable def chordProjST {d : ℕ} (P : CoordinateProj d) : Pos →L[ℝ] Space (d + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => spaceTimeVector 0 (projection P x)
      map_add' := by
        intro x y
        ext k
        simp only [PiLp.add_apply]
        cases k using Fin.cases <;> simp [spaceTimeVector_apply, projection]
      map_smul' := by
        intro c x
        ext k
        simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        cases k using Fin.cases <;> simp [spaceTimeVector_apply, projection] }

theorem chordProjST_apply {d : ℕ} (P : CoordinateProj d) (x : Pos) :
    chordProjST P x = spaceTimeVector 0 (projection P x) := rfl

/-- Absolute continuity from continuity on `Icc`, a.e. derivative data on `Ioo`, and an
integrable derivative (the fundamental theorem of calculus for vector-valued functions). -/
theorem chord_ac_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} {α β : ℝ} (hαβ : α ≤ β) (hc : ContinuousOn f (Icc α β))
    (hd : ∀ x ∈ Ioo α β, HasDerivAt f (g x) x) (hg : IntervalIntegrable g volume α β) :
    AbsolutelyContinuousOnInterval f α β := by
  refine ac_of_integral_repr hαβ hg ?_
  intro t ht
  have hint : IntervalIntegrable g volume α t :=
    hg.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hαβ]
      exact Icc_subset_Icc le_rfl ht.2)
  have hcont : ContinuousOn f (Icc α t) := hc.mono (Icc_subset_Icc le_rfl ht.2)
  have hder : ∀ x ∈ Ioo α t, HasDerivAt f (g x) x :=
    fun x hx => hd x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hder hint
  rw [h]
  abel

/-- The inner product of two absolutely continuous vector-valued functions is absolutely
continuous (polarization through `‖·‖²`). -/
theorem chord_ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G H : ℝ → E} {α β : ℝ} (hαβ : α ≤ β) (hG : AbsolutelyContinuousOnInterval G α β)
    (hH : AbsolutelyContinuousOnInterval H α β) :
    AbsolutelyContinuousOnInterval (fun t => inner ℝ (G t) (H t)) α β := by
  have hsq : ∀ F : ℝ → E, AbsolutelyContinuousOnInterval F α β →
      AbsolutelyContinuousOnInterval (fun t => ‖F t‖ ^ 2) α β := fun F hF =>
    ac_comp_contDiffOn (f := fun v : E => ‖v‖ ^ 2) isOpen_univ
      (contDiff_norm_sq ℝ).contDiffOn hαβ hF (fun _ _ => mem_univ _)
  have h1 := hsq (fun t => G t + H t) (hG.add hH)
  have h2 := hsq G hG
  have h3 := hsq H hH
  have key : (fun t => inner ℝ (G t) (H t)) =
      fun t => (1 / 2 : ℝ) * (‖G t + H t‖ ^ 2 - ‖G t‖ ^ 2 - ‖H t‖ ^ 2) := by
    funext t
    rw [norm_add_sq_real]
    ring
  rw [key]
  exact ((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)

theorem chord_gradient_contDiff {m : ℕ} {φ : Space m → ℝ} (hC : ContDiff ℝ (2 : ℕ∞) φ) :
    ContDiff ℝ (1 : ℕ∞) (gradient φ) := by
  unfold gradient
  exact (LinearIsometryEquiv.contDiff _).comp (hC.fderiv_right (m := (1 : ℕ∞)) (by norm_num))

/-- Chain rule for `φ ∘ Z` with the gradient as the derivative pairing. -/
theorem chord_hasDerivAt_phi {m : ℕ} {φ : Space m → ℝ} (hd : Differentiable ℝ φ)
    {Z : ℝ → Space m} {Zd : Space m} {τ : ℝ} (hZ : HasDerivAt Z Zd τ) :
    HasDerivAt (fun t => φ (Z t)) (inner ℝ (gradient φ (Z τ)) Zd) τ := by
  have h := ((hd (Z τ)).hasFDerivAt).comp_hasDerivAt τ hZ
  refine h.congr_deriv ?_
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- Derivative of `⟨∇φ ∘ Z, W⟩`. -/
theorem chord_hasDerivAt_inner {m : ℕ} {φ : Space m → ℝ} (hC : ContDiff ℝ (2 : ℕ∞) φ)
    {Z W : ℝ → Space m} {τ : ℝ} {Zd Wd : Space m} (hZ : HasDerivAt Z Zd τ)
    (hW : HasDerivAt W Wd τ) :
    HasDerivAt (fun t => inner ℝ (gradient φ (Z t)) (W t))
      (inner ℝ (gradient φ (Z τ)) Wd + inner ℝ (fderiv ℝ (gradient φ) (Z τ) Zd) (W τ)) τ := by
  have hG : HasDerivAt (fun t => gradient φ (Z t)) (fderiv ℝ (gradient φ) (Z τ) Zd) τ :=
    (((chord_gradient_contDiff hC).differentiable (by norm_num) (Z τ)).hasFDerivAt).comp_hasDerivAt
      τ hZ
  exact hG.inner ℝ hW

/-- Frame-shifted position and its AC/derivative facts, for one index `k`. -/
theorem chord_frame_facts {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (b : Frame)
    (k : Fin n) :
    AbsolutelyContinuousOnInterval (fun t => frameZ a P H t b k) 0 (H * s) ∧
    ContinuousOn (fun t => frameZ a P H t b k) (Icc 0 (H * s)) ∧
    ContinuousOn (fun t => frameH a P H t b k) (Icc 0 (H * s)) ∧
    AbsolutelyContinuousOnInterval (fun t => frameH a P H t b k) 0 (H * s) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (fun t => frameZ a P H t b k) (frameH a P H τ b k) τ) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun t => frameH a P H t b k) (accelVec P (scaledAccel p a H τ k)) τ) := by
  obtain ⟨hAV, hAVd, hXAC, hXd, hVc⟩ := path_regularity p a ha hH hs k
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hfZ : ∀ t, frameZ a P H t b k = chordProjST P (a.x (t / H) k - t • frameVec b) +
      t • spaceTimeVector 1 0 := by
    intro t
    unfold frameZ
    rw [chord_spaceTimeVector_add t (projection P (a.x (t / H) k - t • frameVec b)),
      chordProjST_apply]
  have hfH : ∀ t, frameH a P H t b k = chordProjST P (scaledV a H t k - frameVec b) +
      spaceTimeVector 1 0 := by
    intro t
    unfold frameH
    rw [chord_spaceTimeVector_add (1 : ℝ) (projection P (scaledV a H t k - frameVec b)),
      one_smul, chordProjST_apply]
  have hfZeq : (fun t => frameZ a P H t b k) = fun t =>
      chordProjST P (a.x (t / H) k - t • frameVec b) + t • spaceTimeVector 1 0 := funext hfZ
  have hfHeq : (fun t => frameH a P H t b k) = fun t =>
      chordProjST P (scaledV a H t k - frameVec b) + spaceTimeVector 1 0 := funext hfH
  have hXc : ContinuousOn (fun t => a.x (t / H) k) (Icc 0 (H * s)) := by
    have h := hXAC.continuousOn
    rwa [uIcc_of_le hHs0] at h
  have hfZc : ContinuousOn (fun t => frameZ a P H t b k) (Icc 0 (H * s)) := by
    rw [hfZeq]
    exact ((chordProjST P).continuous.comp_continuousOn
        (hXc.sub (continuousOn_id.smul continuousOn_const))).add
      (continuousOn_id.smul continuousOn_const)
  have hfHc : ContinuousOn (fun t => frameH a P H t b k) (Icc 0 (H * s)) := by
    rw [hfHeq]
    exact ((chordProjST P).continuous.comp_continuousOn (hVc.sub continuousOn_const)).add
      continuousOn_const
  have hF : ContDiff ℝ (1 : ℕ∞) (fun v : Pos =>
      chordProjST P (v - frameVec b) + spaceTimeVector 1 0) :=
    ((chordProjST P).contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hfHac : AbsolutelyContinuousOnInterval (fun t => frameH a P H t b k) 0 (H * s) := by
    rw [hfHeq]
    exact ac_comp_contDiffOn (f := fun v : Pos =>
        chordProjST P (v - frameVec b) + spaceTimeVector 1 0) isOpen_univ hF.contDiffOn
      hHs0 hAV (fun _ _ => mem_univ _)
  have hZd : ∀ τ ∈ Ioo 0 (H * s),
      HasDerivAt (fun t => frameZ a P H t b k) (frameH a P H τ b k) τ := by
    intro τ hτ
    have h2 : HasDerivAt (fun t : ℝ => t • frameVec b) (frameVec b) τ := by
      simpa using (hasDerivAt_id τ).smul_const (frameVec b)
    have hsub := (hXd τ hτ).sub h2
    have hP := (chordProjST P).hasFDerivAt.comp_hasDerivAt τ hsub
    have hT : HasDerivAt (fun t : ℝ => t • (spaceTimeVector 1 0 : Space (d + 1)))
        (spaceTimeVector 1 0 : Space (d + 1)) τ := by
      simpa using (hasDerivAt_id τ).smul_const (spaceTimeVector 1 0 : Space (d + 1))
    rw [hfZeq, hfH τ]
    exact hP.add hT
  have hZac : AbsolutelyContinuousOnInterval (fun t => frameZ a P H t b k) 0 (H * s) :=
    chord_ac_of_deriv hHs0 hfZc hZd
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hHs0]; exact hfHc))
  have hHd : ∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (fun t => frameH a P H t b k) (accelVec P (scaledAccel p a H τ k)) τ := by
    filter_upwards [hAVd] with τ hτ hIoo
    have hs' := (hτ hIoo).sub_const (frameVec b)
    have hP := (chordProjST P).hasFDerivAt.comp_hasDerivAt τ hs'
    have hfin := hP.add_const (spaceTimeVector 1 0)
    rw [hfHeq]
    refine hfin.congr_deriv ?_
    rfl
  exact ⟨hZac, hfZc, hfHc, hfHac, hZd, hHd⟩

/-- (D2) `z` is `C¹` in the interior with `z' = chordGap1` (chain rule for `φ ∘ Z_u`,
`Z_u` has derivative `h_u` by `hasDerivAt_frameZ`), and `z'` is AC with the a.e. derivative `chordGap2`
(A3 with the state `(V_i, V_j, x_i, x_j, τ)`, `φ` smooth, then product with the AC `h`'s). -/
theorem chordGap_derivatives (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (u : ℝ) :
    AbsolutelyContinuousOnInterval (chordGap φ a P H b i j u) 0 (H * s) ∧
    (∀ τ ∈ Ioo 0 (H * s), HasDerivAt (chordGap φ a P H b i j u) (chordGap1 φ a P H b i j u τ) τ) ∧
    AbsolutelyContinuousOnInterval (chordGap1 φ a P H b i j u) 0 (H * s) ∧
    (∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (chordGap1 φ a P H b i j u) (chordGap2 p φ a P H b i j u τ) τ) ∧
    ContinuousOn (fun τ => chordK a P H τ b φ i j u) (Icc 0 (H * s)) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hZi_ac, -, -, hHi_ac, hZi_d, hHi_d⟩ := chord_frame_facts p a ha hH hs P b i
  obtain ⟨hZj_ac, -, -, hHj_ac, hZj_d, hHj_d⟩ := chord_frame_facts p a ha hH hs P b j
  have hC2 : ContDiff ℝ (2 : ℕ∞) φ := hφ.2.1.of_le (by exact_mod_cast le_top)
  have hC1 : ContDiff ℝ (1 : ℕ∞) φ := hC2.of_le (by norm_num)
  have hφd : Differentiable ℝ φ := hC1.differentiable (by norm_num)
  have hG1 : ContDiffOn ℝ (1 : ℕ∞) (gradient φ) univ :=
    (chord_gradient_contDiff hC2).contDiffOn
  have hFD : Continuous (fderiv ℝ (gradient φ)) :=
    (chord_gradient_contDiff hC2).continuous_fderiv (by norm_num)
  have hZu_fun : (fun τ => Zu a P H τ b i j u) = fun τ =>
      (1 - u) • frameZ a P H τ b j + u • frameZ a P H τ b i := rfl
  have hHu_fun : (fun τ => Hu a P H τ b i j u) = fun τ =>
      (1 - u) • frameH a P H τ b j + u • frameH a P H τ b i := rfl
  have hZu_ac : AbsolutelyContinuousOnInterval (fun τ => Zu a P H τ b i j u) 0 (H * s) := by
    rw [hZu_fun]
    exact (hZj_ac.const_smul (1 - u)).add (hZi_ac.const_smul u)
  have hHu_ac : AbsolutelyContinuousOnInterval (fun τ => Hu a P H τ b i j u) 0 (H * s) := by
    rw [hHu_fun]
    exact (hHj_ac.const_smul (1 - u)).add (hHi_ac.const_smul u)
  have hZu_d : ∀ τ ∈ Ioo 0 (H * s),
      HasDerivAt (fun τ => Zu a P H τ b i j u) (Hu a P H τ b i j u) τ := by
    intro τ hτ
    rw [hZu_fun]
    exact ((hZj_d τ hτ).const_smul (1 - u)).add ((hZi_d τ hτ).const_smul u)
  have hHu_d : ∀ᵐ τ, τ ∈ Ioo 0 (H * s) → HasDerivAt (fun τ => Hu a P H τ b i j u)
      (chord u (accelVec P (scaledAccel p a H τ i)) (accelVec P (scaledAccel p a H τ j))) τ := by
    filter_upwards [hHj_d, hHi_d] with τ h1 h2 hτ
    rw [hHu_fun]
    exact ((h1 hτ).const_smul (1 - u)).add ((h2 hτ).const_smul u)
  have hφZ : ∀ Z : ℝ → Space (d + 1), AbsolutelyContinuousOnInterval Z 0 (H * s) →
      AbsolutelyContinuousOnInterval (fun τ => φ (Z τ)) 0 (H * s) := fun Z hZ =>
    ac_comp_contDiffOn isOpen_univ hC1.contDiffOn hHs0 hZ (fun _ _ => mem_univ _)
  have hGk : ∀ Z : ℝ → Space (d + 1), AbsolutelyContinuousOnInterval Z 0 (H * s) →
      AbsolutelyContinuousOnInterval (fun τ => gradient φ (Z τ)) 0 (H * s) := fun Z hZ =>
    ac_comp_contDiffOn isOpen_univ hG1 hHs0 hZ (fun _ _ => mem_univ _)
  have hchord_ac : AbsolutelyContinuousOnInterval (chordGap φ a P H b i j u) 0 (H * s) :=
    (((hφZ _ hZj_ac).const_mul (1 - u)).add ((hφZ _ hZi_ac).const_mul u)).sub (hφZ _ hZu_ac)
  have hchord1_ac : AbsolutelyContinuousOnInterval (chordGap1 φ a P H b i j u) 0 (H * s) :=
    (((chord_ac_inner hHs0 (hGk _ hZj_ac) hHj_ac).const_mul (1 - u)).add
      ((chord_ac_inner hHs0 (hGk _ hZi_ac) hHi_ac).const_mul u)).sub
      (chord_ac_inner hHs0 (hGk _ hZu_ac) hHu_ac)
  have hchord_d : ∀ τ ∈ Ioo 0 (H * s),
      HasDerivAt (chordGap φ a P H b i j u) (chordGap1 φ a P H b i j u τ) τ := by
    intro τ hτ
    have h := (((chord_hasDerivAt_phi hφd (hZj_d τ hτ)).const_mul (1 - u)).add
      ((chord_hasDerivAt_phi hφd (hZi_d τ hτ)).const_mul u)).sub
      (chord_hasDerivAt_phi hφd (hZu_d τ hτ))
    unfold chordGap1
    exact h
  have hG1_d : ∀ᵐ τ, τ ∈ Ioo 0 (H * s) →
      HasDerivAt (chordGap1 φ a P H b i j u) (chordGap2 p φ a P H b i j u τ) τ := by
    filter_upwards [hHj_d, hHi_d, hHu_d] with τ h1 h2 h3 hτ
    have dj := chord_hasDerivAt_inner hC2 (hZj_d τ hτ) (h1 hτ)
    have di := chord_hasDerivAt_inner hC2 (hZi_d τ hτ) (h2 hτ)
    have du := chord_hasDerivAt_inner hC2 (hZu_d τ hτ) (h3 hτ)
    have h := ((dj.const_mul (1 - u)).add (di.const_mul u)).sub du
    refine h.congr_deriv ?_
    simp only [chordGap2, chordK, quad, Zu, Hu]
    ring
  have hchordK_c : ContinuousOn (fun τ => chordK a P H τ b φ i j u) (Icc 0 (H * s)) := by
    have hZuc : ContinuousOn (fun τ => Zu a P H τ b i j u) (Icc 0 (H * s)) := by
      have h := hZu_ac.continuousOn
      rwa [uIcc_of_le hHs0] at h
    have hHuc : ContinuousOn (fun τ => Hu a P H τ b i j u) (Icc 0 (H * s)) := by
      have h := hHu_ac.continuousOn
      rwa [uIcc_of_le hHs0] at h
    have hFDc : ContinuousOn (fun τ => fderiv ℝ (gradient φ) (Zu a P H τ b i j u))
        (Icc 0 (H * s)) :=
      hFD.comp_continuousOn hZuc
    exact (hFDc.clm_apply hHuc).inner hHuc
  exact ⟨hchord_ac, hchord_d, hchord1_ac, hG1_d, hchordK_c⟩

end chord

end RepulsiveChaos.StressChord
