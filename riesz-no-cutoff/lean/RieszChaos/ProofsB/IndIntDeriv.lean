module

public import RieszChaos.ProofsB.MshSSC
public import RieszChaos.ProofsB.MshPairPhi
public import RieszChaos.Proofs.RegKernelFlow

/-!
# Derivative and measurability lemmas for `IndInt`

Phase derivative bounds of the shell pair kernel, partial derivatives of `micForcePair`,
continuity and measurability of the drift, the force and the Riesz field.  Split from `IndInt`.

For the clamped pair average `P = mshPClamp T h β Φ` with the shell kernel `β`, the transport
derivative `D_N P` equals (by `eq:lag`, `msh_shell_lag`) the free drift average plus the force sum
`N⁻¹ Σ_{i<j} micForcePair`, on collision-free configurations.  This file proves that each of the
three pieces is integrable under the product law, with constants depending on `N, r, h, s`.

Ingredients: a uniform bound on the phase derivative of `micTriKernel` (from the bounded phase
derivative of the shell kernel and of the two-time flow), continuity of the drift and of the
phase derivative, and the integrability of `|K(x_i - x_j)|` under the product law (a separate
input, recorded as a hypothesis `hKi`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Two-time flow derivative bound `‖D_z Φ_{t,s}(a) v‖ ≤ M M' ‖v‖` for `t, s ∈ [0,T+1]`,
from the forward bound `M` (`rk_flow_fderiv_bound`) and a backward bound `M'`. -/
lemma ind_Phi_fderiv_apply_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {M M' : ℝ}
    (hM : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M)
    (hM' : ∀ t ∈ profileTimeInterval T, ∀ a : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) a‖ ≤ M')
    {t s : ℝ} (ht : t ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T) (a v : Phase) :
    ‖fderiv ℝ (fun z : Phase => Φ t s z) a v‖ ≤ M * M' * ‖v‖ := by
  rw [msh_Phi_fderiv_formula hframe ht hs a, ContinuousLinearMap.comp_apply]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht a)
  have hMb : 0 ≤ M' := (norm_nonneg _).trans (hM' s hs a)
  calc ‖(fderiv ℝ (fun y : Phase => Φ t 0 y) (Φ 0 s a))
          (fderiv ℝ (fun z : Phase => Φ 0 s z) a v)‖
      ≤ ‖fderiv ℝ (fun y : Phase => Φ t 0 y) (Φ 0 s a)‖ *
          ‖fderiv ℝ (fun z : Phase => Φ 0 s z) a v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (M' * ‖v‖) := by
        apply mul_le_mul (hM t ht _) _ (norm_nonneg _) hM0
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM' s hs a) (norm_nonneg v))
    _ = M * M' * ‖v‖ := by ring

/-- Uniform bound on the phase derivative of the shell triangular kernel: for `r > 0`,
`‖D_w micTriKernel_s‖ ≤ C` for all `s ∈ [0,T+1]` and all `w`, with `C = h · sup‖Dβ‖ · M M'`. -/
lemma ind_micTri_fderiv_le {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h)
    {M M' : ℝ} (hM : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤ M)
    (hM' : ∀ t ∈ profileTimeInterval T, ∀ a : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) a‖ ≤ M') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase =>
        micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s q.1 q.2) w‖ ≤ C := by
  have hT : 0 < T := hbase.hT
  obtain ⟨Cb, hCb0, hCb⟩ := msh_shell_fderiv_bounded hα hbase hχ hr
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hK0 : 0 ≤ M * M' := mul_nonneg ((norm_nonneg _).trans (hM 0 h0 0))
    ((norm_nonneg _).trans (hM' 0 h0 0))
  refine ⟨Cb * (M * M') * h, mul_nonneg (mul_nonneg hCb0 hK0) hh.le, fun s hs w => ?_⟩
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) w :=
    fun t ht w => msh_shell_differentiableAt hα hbase hχ hr ht w
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hr
  have hfun : (fun q : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s
      q.1 q.2) = (fun q : Phase × Phase => ∫ u in (0 : ℝ)..h,
        mshF T h (shellSymmetrisedKernel α χ r f) Φ s q u) :=
    funext fun q => mshF_eq_micTri hs q
  rw [hfun]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCb0 hK0) hh.le) fun v => ?_
  rw [mshInt_fderiv_apply hT hframe hh hβc hβd hβpg s w v]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) h, ‖mshDv T h (shellSymmetrisedKernel α χ r f) Φ s w u v‖
      ≤ Cb * (M * M') * ‖v‖ := by
    intro u hu
    rw [uIoc_of_le hh.le] at hu
    obtain ⟨hu0, huh⟩ := hu
    have ht' : micClamp T (s + u) ∈ profileTimeInterval T := micClamp_mem hT _
    have hs' : micClamp T s ∈ profileTimeInterval T := micClamp_mem hT _
    have hw1 : 0 ≤ 1 - u / h := by
      rw [sub_nonneg, div_le_one hh]; exact huh
    have hw2 : 1 - u / h ≤ 1 := by
      have : 0 ≤ u / h := div_nonneg hu0.le hh.le
      linarith
    set φ : Phase × Phase :=
      (fderiv ℝ (fun z : Phase => Φ (micClamp T (s + u)) (micClamp T s) z) w.1 v.1,
        fderiv ℝ (fun z : Phase => Φ (micClamp T (s + u)) (micClamp T s) z) w.2 v.2) with hφ
    have hφb : ‖φ‖ ≤ M * M' * ‖v‖ := by
      rw [Prod.norm_def]
      apply max_le
      · exact (ind_Phi_fderiv_apply_le hframe hM hM' ht' hs' w.1 v.1).trans
          (mul_le_mul_of_nonneg_left (by
            have := norm_fst_le v; linarith [norm_nonneg v.1]) hK0)
      · exact (ind_Phi_fderiv_apply_le hframe hM hM' ht' hs' w.2 v.2).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le v) hK0)
    have hD := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f
        (micClamp T (s + u)) q.1 q.2)
        (Φ (micClamp T (s + u)) (micClamp T s) w.1, Φ (micClamp T (s + u)) (micClamp T s) w.2))
      φ)
    have hDn := hCb _ ht'
      (Φ (micClamp T (s + u)) (micClamp T s) w.1, Φ (micClamp T (s + u)) (micClamp T s) w.2)
    unfold mshDv
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw1]
    calc (1 - u / h) * ‖fderiv ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f
          (micClamp T (s + u)) q.1 q.2)
          (Φ (micClamp T (s + u)) (micClamp T s) w.1, Φ (micClamp T (s + u)) (micClamp T s) w.2) φ‖
        ≤ 1 * (Cb * (M * M' * ‖v‖)) := by
          apply mul_le_mul hw2 _ (norm_nonneg _) zero_le_one
          exact hD.trans (mul_le_mul hDn hφb (norm_nonneg _) hCb0)
      _ = Cb * (M * M') * ‖v‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun u => mshDv T h (shellSymmetrisedKernel α χ r f) Φ s w u v)
    (C := Cb * (M * M') * ‖v‖) hpt
  rw [sub_zero, abs_of_pos hh] at hint
  calc _ ≤ Cb * (M * M') * ‖v‖ * h := hint
    _ = Cb * (M * M') * h * ‖v‖ := by ring


/-- Partial derivative in the first slot of a function on `Phase × Phase`. -/
lemma ind_fderiv_fst_eq {G : Phase × Phase → ℝ} (hG : Differentiable ℝ G) (x c v : Phase) :
    fderiv ℝ (fun y : Phase => G (y, c)) x v = fderiv ℝ G (x, c) (v, 0) := by
  have hd : HasFDerivAt (fun y : Phase => (y, c)) ((ContinuousLinearMap.id ℝ Phase).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const c x)
  have key : fderiv ℝ (fun y : Phase => G (y, c)) x =
      (fderiv ℝ G (x, c)).comp ((ContinuousLinearMap.id ℝ Phase).prod 0) :=
    ((hG (x, c)).hasFDerivAt.comp x hd).fderiv
  rw [key, ContinuousLinearMap.comp_apply]
  simp

/-- Partial derivative in the second slot of a function on `Phase × Phase`. -/
lemma ind_fderiv_snd_eq {G : Phase × Phase → ℝ} (hG : Differentiable ℝ G) (x c v : Phase) :
    fderiv ℝ (fun y : Phase => G (c, y)) x v = fderiv ℝ G (c, x) (0, v) := by
  have hd : HasFDerivAt (fun y : Phase => (c, y)) ((0 : Phase →L[ℝ] Phase).prod
      (ContinuousLinearMap.id ℝ Phase)) x :=
    (hasFDerivAt_const c x).prodMk (hasFDerivAt_id x)
  have key : fderiv ℝ (fun y : Phase => G (c, y)) x =
      (fderiv ℝ G (c, x)).comp ((0 : Phase →L[ℝ] Phase).prod (ContinuousLinearMap.id ℝ Phase)) :=
    ((hG (c, x)).hasFDerivAt.comp x hd).fderiv
  rw [key, ContinuousLinearMap.comp_apply]
  simp

/-- The force pair term written through the derivative of `G = p_s` on `Phase × Phase`. -/
lemma ind_micForcePair_eq {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ) (p : ℝ → Phase → Phase → ℝ)
    (s : ℝ) (Z : Config N) (i j : Fin N)
    (hG : Differentiable ℝ (fun q : Phase × Phase => p s q.1 q.2)) :
    micForcePair α f p s Z i j =
      fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2) (Z i, Z j)
          ((0, rieszAcceleration α Z i - rieszField α f s (position (Z i))), 0) +
        fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2) (Z i, Z j)
          ((0 : Phase), (0, rieszAcceleration α Z j - rieszField α f s (position (Z j)))) := by
  unfold micForcePair
  exact congrArg₂ (· + ·) (ind_fderiv_fst_eq hG _ _ _) (ind_fderiv_snd_eq hG _ _ _)

/-- Pointwise bound of the force pair term by the phase derivative of `p_s` and the force
`Δ_i = 𝔞_i - E_s(x_i)`. -/
lemma ind_micForcePair_bound {N : ℕ} (α : ℝ) (f : ℝ → Phase → ℝ) (p : ℝ → Phase → Phase → ℝ)
    (s : ℝ) (Z : Config N) (i j : Fin N)
    (hG : Differentiable ℝ (fun q : Phase × Phase => p s q.1 q.2)) {C : ℝ}
    (hC : ∀ w : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2) w‖ ≤ C) :
    ‖micForcePair α f p s Z i j‖ ≤
      C * (‖rieszAcceleration α Z i - rieszField α f s (position (Z i))‖ +
        ‖rieszAcceleration α Z j - rieszField α f s (position (Z j))‖) := by
  rw [ind_micForcePair_eq α f p s Z i j hG]
  have hA := ContinuousLinearMap.le_opNorm (fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2)
    (Z i, Z j)) ((0, rieszAcceleration α Z i - rieszField α f s (position (Z i))), (0 : Phase))
  have hB := ContinuousLinearMap.le_opNorm (fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2)
    (Z i, Z j)) ((0 : Phase), (0, rieszAcceleration α Z j - rieszField α f s (position (Z j))))
  have hA' : ‖fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2) (Z i, Z j)
      ((0, rieszAcceleration α Z i - rieszField α f s (position (Z i))), (0 : Phase))‖ ≤
      C * ‖rieszAcceleration α Z i - rieszField α f s (position (Z i))‖ := by
    refine hA.trans (mul_le_mul (hC (Z i, Z j)) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC (Z i, Z j))))
    simp
  have hB' : ‖fderiv ℝ (fun q : Phase × Phase => p s q.1 q.2) (Z i, Z j)
      ((0 : Phase), (0, rieszAcceleration α Z j - rieszField α f s (position (Z j))))‖ ≤
      C * ‖rieszAcceleration α Z j - rieszField α f s (position (Z j))‖ := by
    refine hB.trans (mul_le_mul (hC (Z i, Z j)) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC (Z i, Z j))))
    simp
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hA' hB'
    _ = _ := by ring


/-- Restriction of a function continuous on `[0,T+1] × Phase × Phase` to a fixed time. -/
lemma ind_slice_continuous {T : ℝ} {E : Type*} [TopologicalSpace E] {G : ℝ × Phase × Phase → E}
    (hG : ContinuousOn G (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Continuous (fun q : Phase × Phase => G (s, q.1, q.2)) := by
  have h := hG.comp_continuous (f := fun q : Phase × Phase => (s, q.1, q.2))
    (by fun_prop) (fun q => ⟨hs, mem_univ _⟩)
  exact h

/-- Measurability of a pair average with continuous pair kernel. -/
lemma ind_pairAvg_measurable {N : ℕ} (P : Phase → Phase → ℝ)
    (hP : Continuous (fun q : Phase × Phase => P q.1 q.2)) :
    Measurable (fun Z : Config N => pairKernelAverage P Z) := by
  unfold pairKernelAverage
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hm : Measurable (fun Z : Config N => ((Z i, Z j) : Phase × Phase)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (hP.measurable.comp hm : Measurable ((fun q : Phase × Phase => P q.1 q.2) ∘
      (fun Z : Config N => ((Z i, Z j) : Phase × Phase))))
  · simp only [hij, if_false]
    exact measurable_const

/-- The spatial position of particle `i`, as a measurable function of the configuration. -/
lemma ind_position_measurable {N : ℕ} (i : Fin N) :
    Measurable (fun Z : Config N => position (Z i)) :=
  measurable_fst.comp (measurable_pi_apply i)

/-- The Riesz field at a time in `[0,T+1]` is continuous in the spatial variable. -/
lemma ind_field_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => rieszField α f s x) := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hK : LipschitzWith (Real.toNNReal (2 * L)) (fun x : Pos => rieszField α f s x) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
    have h1 := hL s hs (x, 0) (y, 0)
    have h2 : phaseDist (x, 0) (y, 0) ≤ 2 * ‖x - y‖ := by
      have e : ((x, 0) - (y, 0) : Phase) = (x - y, 0) := by simp
      have hp := (rk_norm_le_phaseNorm ((x - y, 0) : Phase)).2
      have e2 : ‖((x - y, 0) : Phase)‖ = ‖x - y‖ := by simp
      unfold phaseDist
      rw [e]
      rw [e2] at hp
      exact hp
    simp only [position] at h1
    calc ‖rieszField α f s x - rieszField α f s y‖ ≤ L * phaseDist (x, 0) (y, 0) := h1
      _ ≤ L * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 hL0
      _ = 2 * L * ‖x - y‖ := by ring
  exact hK.continuous

/-- Measurability of the force `𝔞_i - E_s(x_i)`. -/
lemma ind_force_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (i : Fin N) :
    Measurable (fun Z : Config N => rieszAcceleration α Z i - rieszField α f s (position (Z i))) := by
  refine Measurable.sub ?_ ?_
  · unfold rieszAcceleration
    have hsum : Measurable (fun Z : Config N => ∑ j ∈ Finset.univ.erase i,
        rieszKernel α (configPosition Z i - configPosition Z j)) := by
      refine Finset.measurable_sum _ (fun j _ => ?_)
      exact (pr_rieszKernel_measurable α).comp
        (((measurable_fst.comp (measurable_pi_apply i)).sub
          (measurable_fst.comp (measurable_pi_apply j))))
    exact hsum.const_smul ((N : ℝ)⁻¹)
  · exact (ind_field_continuous hbase hs).measurable.comp (ind_position_measurable i)

end RieszChaos.ProofsB
