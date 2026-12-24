module

public import RepulsiveChaos.Final.Example.RegDefs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Joint regularity, part 1 (plan `ExampleSplit`, stream J)

Statements of the plan `harness/blueprint/lean/ExampleSplit.lean`, verbatim, in the namespace
`RepulsiveChaos.ExampleSplit`: J0 (time derivative from the equation), J1 (start of the joint
ladder), J2a/J2b/J2 (joint regularity of the self field), J6/J6' (monotonicity in the weight/order).
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- Time part of the derivative of `F(t,z) = f t z` at `(t,z)`: `D F(t,z)(1,0) = -(D_z f_t)(z)(v, E_t(x))`
(from the equation; `z = (x,v)`). -/
theorem ex_fderiv_time {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (t : ℝ) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0) =
      -(fderiv ℝ (f t) z (z.2, E f t z.1)) := by
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hFdef
  have hFd : DifferentiableAt ℝ F (t, z) :=
    (hf.contDiff.differentiable (by norm_num)) _
  set L := fderiv ℝ F (t, z) with hL
  have hB : fderiv ℝ (f t) z (z.2, E f t z.1) = L (0, (z.2, E f t z.1)) := by
    have hline : HasFDerivAt (fun z' : Phase => (t, z'))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) z :=
      (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
    have h2 : HasFDerivAt (f t) (L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase))) z :=
      hFd.hasFDerivAt.comp z hline
    rw [h2.fderiv]
    simp
  have heq := hf.equation t z.1 z.2
  rw [Prod.mk.eta] at heq
  have hsplit : ((1 : ℝ), (z.2, E f t z.1)) = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), (z.2, E f t z.1)) := by
    simp
  have hlin : L (1, (z.2, E f t z.1)) = L (1, 0) + L (0, (z.2, E f t z.1)) := by
    rw [← map_add, ← hsplit]
  have heq' : L (1, (z.2, E f t z.1)) = 0 := heq
  rw [hB]
  linarith [hlin, heq']

/-- Space part: `D F(t,z)(0,w) = D_z f_t(z) w`. -/
theorem ex_fderiv_space {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (t : ℝ) (z : Phase) (w : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, w) = fderiv ℝ (f t) z w := by
  set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hFdef
  have hFd : DifferentiableAt ℝ F (t, z) :=
    (hf.contDiff.differentiable (by norm_num)) _
  set L := fderiv ℝ F (t, z) with hL
  have hline : HasFDerivAt (fun z' : Phase => (t, z'))
      ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have h2 : HasFDerivAt (f t) (L.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase))) z :=
    hFd.hasFDerivAt.comp z hline
  rw [h2.fderiv]
  simp

/-- (J0) The equation as a time derivative: Part A's `equation` says `D(t,z)(1, (v, E)) = 0` for the jointly `C^1`
function; the chain rule along `s ↦ (s, z)` and `z' ↦ (t, z')` gives `HasDerivAt (s ↦ f s z) (-(D_z f_t(z))(v, E_t(x))) t`.
[~40 lines] -/
theorem ex_hasDerivAt_time {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (t : ℝ) (z : Phase) :
    HasDerivAt (fun s => f s z) (-(fderiv ℝ (f t) z) (z.2, E f t z.1)) t := by
  have hFd : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
    (hf.contDiff.differentiable (by norm_num)) _
  have hline : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : Phase)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hA := hFd.hasFDerivAt.comp_hasDerivAt t hline
  rw [ex_fderiv_time hf] at hA
  exact hA

/-- Weight monotonicity used repeatedly: `C e^{-c‖z‖} ≤ max C 0 e^{-c'‖z‖}` for `c' ≤ c`. -/
theorem ex_weight_mono_aux (C c c' : ℝ) (hc : c' ≤ c) (z : Phase) :
    C * Real.exp (-c * ‖z‖) ≤ max C 0 * Real.exp (-c' * ‖z‖) := by
  have h1 : C * Real.exp (-c * ‖z‖) ≤ max C 0 * Real.exp (-c * ‖z‖) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h2 : Real.exp (-c * ‖z‖) ≤ Real.exp (-c' * ‖z‖) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
  have h3 : max C 0 * Real.exp (-c * ‖z‖) ≤ max C 0 * Real.exp (-c' * ‖z‖) :=
    mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
  linarith

/-- (J6) Monotonicity in the weight (`e^{-c‖z‖} ≤ e^{-c'‖z‖}` for `c' ≤ c`).  [~25 lines] -/
theorem jointW_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c c' : ℝ} (hc : c' ≤ c) {k : ℕ}
    {u : ℝ → Phase → W} (h : JointW c k u) : JointW c' k u := by
  refine ⟨h.1, fun a b ha hb => ?_⟩
  obtain ⟨C, hC⟩ := h.2 a b ha hb
  refine ⟨max C 0, fun j hj t ht z => ?_⟩
  exact (hC j hj t ht z).trans (ex_weight_mono_aux C c c' hc z)

/-- (J6') Same for `ZReg`, also lowering the order.  [~25 lines] -/
theorem zreg_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {c c' : ℝ} (hc : c' ≤ c) {n N : ℕ}
    (hn : n ≤ N) {u : ℝ → Phase → W} (h : ZReg N c u) : ZReg n c' u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun t ht => (h1 t ht).of_le (by exact_mod_cast hn), fun j hj => h2 j (hj.trans hn), ?_⟩
  intro a b ha hb
  obtain ⟨C, hC⟩ := h3 a b ha hb
  refine ⟨max C 0, fun j hj t ht z => ?_⟩
  exact (hC j (hj.trans hn) t ht z).trans (ex_weight_mono_aux C c c' hc z)

/-- Polynomial-exponential absorption: `(x + K) e^{-2a x} ≤ (1/a + K) e^{-a x}` for `a > 0`, `K ≥ 0`, `x ≥ 0`. -/
theorem ex_poly_exp (a K x : ℝ) (ha : 0 < a) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    (x + K) * Real.exp (-(2 * a) * x) ≤ (1 / a + K) * Real.exp (-a * x) := by
  have h1 : a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
  have hE1 := Real.exp_pos (-a * x)
  have hprod : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add]; simp
  have h2 : x * Real.exp (-a * x) ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left h1 hE1.le]
  have h4 : Real.exp (-a * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h3 : Real.exp (-(2 * a) * x) = Real.exp (-a * x) * Real.exp (-a * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h3]
  calc (x + K) * (Real.exp (-a * x) * Real.exp (-a * x))
      = (x * Real.exp (-a * x) + K * Real.exp (-a * x)) * Real.exp (-a * x) := by ring
    _ ≤ (1 / a + K) * Real.exp (-a * x) :=
        mul_le_mul_of_nonneg_right (by linarith [h2, mul_le_of_le_one_right hK h4]) hE1.le

/-- (J1) Start of the joint ladder, from the `z`-decay of `f_t` (V1 with `m = 1`) and the bound on `E_t`
(`MS f φ 1`); both are taken as hypotheses here, see `ex_joint_one`.  [~50 lines] -/
theorem ex_joint_one_of {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (hE : ∃ C : ℝ, ∀ t ∈ I2, ∀ x : Pos, ‖E f t x‖ ≤ C)
    (hdec : ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ I2, ∀ j ≤ 1, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z) :
    ∃ c : ℝ, 0 < c ∧ JointW c 1 f := by
  obtain ⟨CE, hCE⟩ := hE
  obtain ⟨C0, c0, hc0, hdec⟩ := hdec
  set κ := c0 / 2 with hκ
  have hκpos : 0 < κ := by positivity
  have hc0' : c0 = 2 * κ := by rw [hκ]; ring
  set CE' := max CE 0 with hCE'
  set C0' := max C0 0 with hC0'
  have hCE'0 : 0 ≤ CE' := le_max_right _ _
  have hC0'0 : 0 ≤ C0' := le_max_right _ _
  set K := C0' * (1 / κ + (CE' + 1)) with hK
  have hdec' : ∀ t ∈ I2, ∀ j ≤ 1, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C0' * Real.exp (-c0 * ‖z‖) := fun t ht j hj z =>
    (hdec t ht j hj z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hE' : ∀ t ∈ I2, ∀ x : Pos, ‖E f t x‖ ≤ CE' := fun t ht x =>
    (hCE t ht x).trans (le_max_left _ _)
  have key : ∀ t ∈ I2, ∀ z : Phase,
      ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z)‖ ≤ K * Real.exp (-κ * ‖z‖) := by
    intro t ht z
    have hd1 := hdec' t ht 1 le_rfl z
    rw [norm_iteratedFDeriv_one] at hd1
    have hnorm : ‖(z.2, E f t z.1)‖ ≤ ‖z‖ + CE' := by
      rw [Prod.norm_def]
      apply max_le
      · linarith [norm_snd_le z, norm_nonneg z]
      · linarith [hE' t ht z.1, norm_nonneg z]
    have hA' : ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0)‖ ≤
        C0' * Real.exp (-c0 * ‖z‖) * (‖z‖ + CE') := by
      rw [ex_fderiv_time hf, norm_neg]
      calc ‖fderiv ℝ (f t) z (z.2, E f t z.1)‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖(z.2, E f t z.1)‖ :=
            (fderiv ℝ (f t) z).le_opNorm _
        _ ≤ (C0' * Real.exp (-c0 * ‖z‖)) * (‖z‖ + CE') :=
            mul_le_mul hd1 hnorm (norm_nonneg _) (mul_nonneg hC0'0 (Real.exp_pos _).le)
        _ = C0' * Real.exp (-c0 * ‖z‖) * (‖z‖ + CE') := rfl
    set L := fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) with hL
    have hLp : ∀ p : ℝ × Phase, L p = p.1 • L (1, 0) + L (0, p.2) := by
      intro p
      have e1 : p = p.1 • ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), p.2) := by ext <;> simp
      calc L p = L (p.1 • ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), p.2)) := by rw [← e1]
        _ = p.1 • L (1, 0) + L (0, p.2) := by rw [map_add, map_smul]
    have hLs : ∀ w : Phase, L (0, w) = fderiv ℝ (f t) z w := fun w => ex_fderiv_space hf t z w
    have hM : ∀ p : ℝ × Phase, ‖L p‖ ≤ (‖L (1, 0)‖ + ‖fderiv ℝ (f t) z‖) * ‖p‖ := by
      intro p
      rw [hLp p]
      have h1 : ‖p.1 • L (1, 0)‖ ≤ ‖L (1, 0)‖ * ‖p‖ := by
        rw [norm_smul]
        calc ‖p.1‖ * ‖L (1, 0)‖ = ‖L (1, 0)‖ * ‖p.1‖ := mul_comm _ _
          _ ≤ ‖L (1, 0)‖ * ‖p‖ := mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)
      have h2 : ‖L (0, p.2)‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖p‖ := by
        rw [hLs]
        exact (fderiv ℝ (f t) z).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
      have h3 := norm_add_le (p.1 • L (1, 0)) (L (0, p.2))
      nlinarith
    have hop : ‖L‖ ≤ ‖L (1, 0)‖ + ‖fderiv ℝ (f t) z‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) hM
    have hpoly := ex_poly_exp κ (CE' + 1) ‖z‖ hκpos (by positivity) (norm_nonneg z)
    have hexp : Real.exp (-c0 * ‖z‖) = Real.exp (-(2 * κ) * ‖z‖) := by rw [hc0']
    calc ‖L‖ ≤ ‖L (1, 0)‖ + ‖fderiv ℝ (f t) z‖ := hop
      _ ≤ C0' * Real.exp (-c0 * ‖z‖) * (‖z‖ + CE') + C0' * Real.exp (-c0 * ‖z‖) :=
          add_le_add hA' hd1
      _ = C0' * (Real.exp (-c0 * ‖z‖) * (‖z‖ + (CE' + 1))) := by ring
      _ = C0' * ((‖z‖ + (CE' + 1)) * Real.exp (-c0 * ‖z‖)) := by ring
      _ ≤ C0' * ((1 / κ + (CE' + 1)) * Real.exp (-κ * ‖z‖)) := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_left hpoly hC0'0
      _ = K * Real.exp (-κ * ‖z‖) := by rw [hK]; ring
  refine ⟨κ, hκpos, hf.contDiff.contDiffOn, fun a' b' ha' hb' => ⟨K, fun j hj t ht z => ?_⟩⟩
  have hI : t ∈ I2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · have h0 := hdec' t hI 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero] at h0
    rw [norm_iteratedFDeriv_zero]
    show ‖f t z‖ ≤ K * Real.exp (-κ * ‖z‖)
    have hw : Real.exp (-c0 * ‖z‖) ≤ Real.exp (-κ * ‖z‖) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
    have hK1 : C0' ≤ K := by
      have := mul_nonneg hC0'0 (by positivity : (0:ℝ) ≤ 1 / κ + CE')
      rw [hK]; nlinarith
    have hw2 : C0' * Real.exp (-c0 * ‖z‖) ≤ C0' * Real.exp (-κ * ‖z‖) :=
      mul_le_mul_of_nonneg_left hw hC0'0
    have hK2 : C0' * Real.exp (-κ * ‖z‖) ≤ K * Real.exp (-κ * ‖z‖) :=
      mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le
    linarith
  · rw [norm_iteratedFDeriv_one]
    exact key t hI z

/-- An interval with endpoints in `(-1,2)` stays in `(-1,2)`. -/
theorem ex_uIcc_Ioo {t s : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (hs : s ∈ Ioo (-1 : ℝ) 2) :
    uIcc t s ⊆ Ioo (-1 : ℝ) 2 := by
  intro r hr
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- Slices of a jointly `C^1` family are differentiable in `z` (no completeness). -/
theorem ex_slice_diff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ → Phase → W}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (z : Phase) : DifferentiableAt ℝ (fun x => u t x) z := by
  have hFd : DifferentiableAt ℝ (fun p : ℝ × Phase => u p.1 p.2) (t, z) :=
    (hu.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  exact hFd.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)).differentiableAt

/-- Post-composition with a continuous linear map commutes with `fderiv`. -/
theorem ex_fderiv_clm_post {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) {h : X → Y} {x : X} (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun y => L (h y)) x = L.comp (fderiv ℝ h x) :=
  (L.hasFDerivAt.comp x hh.hasFDerivAt).fderiv

/-- Composition with a linear isometry `ι` on the left is an isometry of continuous linear maps. -/
theorem ex_compL_isometry {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ι : W →L[ℝ] Y) (hι : ∀ w, ‖ι w‖ = ‖w‖) :
    Isometry (ContinuousLinearMap.compL ℝ Phase W Y ι) := by
  have hnorm : ∀ M : Phase →L[ℝ] W, ‖(ContinuousLinearMap.compL ℝ Phase W Y ι) M‖ = ‖M‖ := by
    intro M
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
      intro x
      rw [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hι]
      exact M.le_opNorm x
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have := ((ContinuousLinearMap.compL ℝ Phase W Y ι) M).le_opNorm x
      rw [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hι] at this
      exact this
  refine Isometry.of_dist_eq fun M M' => ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm, ← dist_eq_norm]

/-- Transfer of a derivative along an isometric linear embedding (no completeness). -/
theorem ex_hasDerivAt_of_isometry {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (j : X →L[ℝ] Y) (hj : Isometry j) {φ : ℝ → X} {x' : X}
    {t : ℝ} (h : HasDerivAt (fun s => j (φ s)) (j x') t) : HasDerivAt φ x' t := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have hs : slope (fun s => j (φ s)) t = fun s => j (slope φ t s) := by
    funext s
    simp [slope, map_smul, map_sub]
  rw [hs] at h
  exact (hj.isEmbedding.tendsto_nhds_iff).mpr h

/-- (J3, complete target) The integral proof of `ex_comm_deriv`, for a complete `W`. -/
theorem ex_comm_deriv_of_complete {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {u g : ℝ → Phase → W}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => u s z) (g t z) t)
    (hgd : ∀ t ∈ Ioo (-1 : ℝ) 2, Differentiable ℝ (g t))
    (hgc : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (g p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => fderiv ℝ (u s) z) (fderiv ℝ (g t) z) t := by
  have hOP : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hFdiff : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => u p.1 p.2) (t, z) := fun t ht z =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hOP.mem_nhds ⟨ht, trivial⟩)
  have hUd : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase, DifferentiableAt ℝ (fun x => u t x) z :=
    fun t ht z => ex_slice_diff hu ht z
  have hgeq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, g t z = fderiv ℝ (fun p : ℝ × Phase => u p.1 p.2) (t, z) (1, 0) := by
    intro t ht z
    have hline : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : Phase)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hA := (hFdiff t ht z).hasFDerivAt.comp_hasDerivAt t hline
    exact (heq t ht z).unique hA
  have hgcont : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p (1, 0))
        (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      (hu.continuousOn_fderiv_of_isOpen hOP (by norm_num)).clm_apply continuousOn_const
    refine h1.congr ?_
    intro p hp
    exact hgeq p.1 hp.1 p.2
  have hFTC : ∀ t0 ∈ Ioo (-1 : ℝ) 2, ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      u s z - u t0 z = ∫ r in t0..s, g r z := by
    intro t0 ht0 s hs z
    have hsub := ex_uIcc_Ioo ht0 hs
    have hc : ContinuousOn (fun r : ℝ => g r z) (uIcc t0 s) :=
      (hgcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r hr => ⟨hsub hr, Set.mem_univ _⟩))
    have hd : ∀ r ∈ uIcc t0 s, HasDerivAt (fun x => u x z) (g r z) r :=
      fun r hr => heq r (hsub hr) z
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm
  have hLeib : ∀ t0 ∈ Ioo (-1 : ℝ) 2, ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ z : Phase,
      fderiv ℝ (u s) z - fderiv ℝ (u t0) z = ∫ r in t0..s, fderiv ℝ (g r) z := by
    intro t0 ht0 s hs z
    have hsub := ex_uIcc_Ioo ht0 hs
    have hfun : (fun x => u s x - u t0 x) = fun x => ∫ r in t0..s, g r x :=
      funext fun x => hFTC t0 ht0 s hs x
    have hF1 : ContinuousOn (fun q : Phase × ℝ => g q.2 q.1) (univ ×ˢ uIcc t0 s) :=
      hgcont.comp (continuousOn_snd.prodMk continuousOn_fst)
        (fun q hq => ⟨hsub hq.2, Set.mem_univ _⟩)
    have hF3 : ContinuousOn (fun q : Phase × ℝ => fderiv ℝ (g q.2) q.1) (univ ×ˢ uIcc t0 s) :=
      hgc.comp (continuousOn_snd.prodMk continuousOn_fst)
        (fun q hq => ⟨hsub hq.2, Set.mem_univ _⟩)
    have hD1 : HasFDerivAt (fun x => ∫ r in t0..s, g r x) (∫ r in t0..s, fderiv ℝ (g r) z) z :=
      intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (u := univ) Filter.univ_mem hF1
        (fun r hr => (hgd r (hsub hr)).differentiableOn) hF3
    have hD2 : HasFDerivAt (fun x => u s x - u t0 x) (fderiv ℝ (u s) z - fderiv ℝ (u t0) z) z :=
      (hUd s hs z).hasFDerivAt.sub (hUd t0 ht0 z).hasFDerivAt
    have h3 : HasFDerivAt (fun x => u s x - u t0 x) (∫ r in t0..s, fderiv ℝ (g r) z) z := by
      rw [hfun]; exact hD1
    exact hD2.unique h3
  intro t ht z
  have hcr : ContinuousOn (fun r : ℝ => fderiv ℝ (g r) z) (Ioo (-1 : ℝ) 2) :=
    hgc.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr, Set.mem_univ _⟩)
  have hint : HasDerivAt (fun s => ∫ r in t..s, fderiv ℝ (g r) z) (fderiv ℝ (g t) z) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hcr.mono (ex_uIcc_Ioo ht ht)).intervalIntegrable
    · exact hcr.stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hcr.continuousAt (isOpen_Ioo.mem_nhds ht)
  refine (hint.const_add (fderiv ℝ (u t) z)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have := hLeib t ht s hs z
  show fderiv ℝ (u s) z = fderiv ℝ (u t) z + ∫ r in t..s, fderiv ℝ (g r) z
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp this

/-- (J3) Commuting `∂_t` and `D_z`: if `u` is jointly `C^1` on `(-1,2) × Phase`, `∂_t u = g` with `g_t` differentiable and `D_z g`
jointly continuous, then `∂_t (D_z u) = D_z g`.  Route: for `h` small, `u(t+h,z) - u(t,z) = ∫_0^h g(t+σ,z) dσ`; both sides are
differentiable in `z`; differentiate the right under the integral (`intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv`);
uniqueness of the derivative; then FTC at `h = 0` with the continuity of `D_z g`.  The integral calculus needs completeness of the
target, so the proof passes to the completion `UniformSpace.Completion W` (an isometric embedding, `ex_hasDerivAt_of_isometry`).
[~90 lines] -/
theorem ex_comm_deriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {u g : ℝ → Phase → W}
    (hu : ContDiffOn ℝ 1 (fun p : ℝ × Phase => u p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => u s z) (g t z) t)
    (hgd : ∀ t ∈ Ioo (-1 : ℝ) 2, Differentiable ℝ (g t))
    (hgc : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (g p.1) p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ)) :
    ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => fderiv ℝ (u s) z) (fderiv ℝ (g t) z) t := by
  set ι : W →L[ℝ] UniformSpace.Completion W :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := W)).toContinuousLinearMap with hιdef
  have hι : ∀ w, ‖ι w‖ = ‖w‖ := fun w => by
    rw [hιdef]; exact (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := W)).norm_map w
  set j := ContinuousLinearMap.compL ℝ Phase W (UniformSpace.Completion W) ι with hjdef
  have hj : Isometry j := ex_compL_isometry ι hι
  have hu' : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ι (u p.1 p.2)) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
    ι.contDiff.comp_contDiffOn hu
  have heq' : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ z, HasDerivAt (fun s => ι (u s z)) (ι (g t z)) t :=
    fun t ht z => ι.hasFDerivAt.comp_hasDerivAt t (heq t ht z)
  have hgd' : ∀ t ∈ Ioo (-1 : ℝ) 2, Differentiable ℝ (fun z => ι (g t z)) :=
    fun t ht => ι.differentiable.comp (hgd t ht)
  have hgc' : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun z => ι (g p.1 z)) p.2)
      (Ioo (-1 : ℝ) 2 ×ˢ univ) := by
    have e : ∀ p ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase),
        fderiv ℝ (fun z => ι (g p.1 z)) p.2 = j (fderiv ℝ (g p.1) p.2) := fun p hp =>
      ex_fderiv_clm_post ι ((hgd p.1 hp.1) p.2)
    exact ContinuousOn.congr (j.continuous.comp_continuousOn hgc) e
  have hC := ex_comm_deriv_of_complete hu' heq' hgd' hgc'
  intro t ht z
  have hfun : (fun s => j (fderiv ℝ (u s) z)) =ᶠ[nhds t] (fun s => fderiv ℝ (fun x => ι (u s x)) z) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (ex_fderiv_clm_post ι (ex_slice_diff hu hs z)).symm
  have h2 : HasDerivAt (fun s => j (fderiv ℝ (u s) z)) (j (fderiv ℝ (g t) z)) t := by
    have h1 := hC t ht z
    rw [ex_fderiv_clm_post ι (hgd t ht z)] at h1
    exact h1.congr_of_eventuallyEq hfun
  exact ex_hasDerivAt_of_isometry j hj h2

end RepulsiveChaos.ExampleSplit
