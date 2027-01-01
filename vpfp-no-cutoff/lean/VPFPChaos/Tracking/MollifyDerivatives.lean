module

public import VPFPChaos.Tracking.MollifyTime
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# P6: every-order joint derivative bounds for the mollified field

`trkP3_mollField T n m E` is the convolution of the smooth compactly supported bump
kernel `trkP3_bumpKernel n m` with the clamped field `E (clamp ·)`.  We prove that each
iterated derivative of the mollified field is bounded on all of `ℝ × Pos` by a constant
depending only on the boundedness `C₀` of the clamped field and on the kernel.  The
argument differentiates the convolution by transferring the derivative to the kernel,
which is `C^∞` with compact support; the bound then follows from
`‖K_j ⋆ F‖ ≤ C₀ ∫ ‖K_j‖`.

Main declarations: `trkP3_conv_iteratedFDeriv_bound`, `trkP3_lsmul_norm_le`,
`trkP3_mollField_iteratedFDeriv_bound_all`, `trkP3_mollField_iteratedFDeriv_bound`,
`trkP3_mollField_iteratedFDeriv_apply_bound`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.P3
open VPFPChaos.Tracking.S2

/-- **Convolution derivative bound, every order.**  If `K : ℝ × Pos → X` is smooth with
compact support, `L : X →L[ℝ] Pos →L[ℝ] W` is a contraction (`‖L a‖ ≤ ‖a‖`), and
`F : ℝ × Pos → Pos` is locally integrable and bounded by `C`, then every iterated
derivative of the convolution `K ⋆[L] F` is bounded on `ℝ × Pos`.  The bound is not
claimed to be sharp; only its finiteness matters. -/
theorem trkP3_conv_iteratedFDeriv_bound (C : ℝ) (hC : 0 ≤ C) :
    ∀ (j : ℕ) {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (K : ℝ × Pos → X) (L : X →L[ℝ] Pos →L[ℝ] W),
      (∀ a : X, ‖L a‖ ≤ ‖a‖) → ContDiff ℝ (⊤ : ℕ∞) K → HasCompactSupport K →
      ∀ (F : ℝ × Pos → Pos), LocallyIntegrable F volume → (∀ q, ‖F q‖ ≤ C) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ × Pos,
        ‖iteratedFDeriv ℝ j (fun z : ℝ × Pos => (K ⋆[L, volume] F) z) z‖ ≤ M := by
  have hvol1 : (volume : Measure (ℝ × Pos)).IsAddLeftInvariant :=
    trkP3_volume_prod_addLeftInvariant
  have hvol2 : (volume : Measure (ℝ × Pos)).IsNegInvariant :=
    trkP3_volume_prod_negInvariant
  intro j
  induction j with
  | zero =>
    intro X W _ _ _ _ K L hL hK hKc F hFloc hFb
    have hKint : Integrable (fun p : ℝ × Pos => ‖K p‖) volume :=
      hK.continuous.norm.integrable_of_hasCompactSupport hKc.norm
    refine ⟨C * ∫ p : ℝ × Pos, ‖K p‖, ?_, ?_⟩
    · have hI : 0 ≤ ∫ p : ℝ × Pos, ‖K p‖ :=
        integral_nonneg (fun p => norm_nonneg (K p))
      exact mul_nonneg hC hI
    · intro z
      rw [norm_iteratedFDeriv_zero, convolution_def]
      have hbound : ∀ t : ℝ × Pos, ‖L (K t) (F (z - t))‖ ≤ C * ‖K t‖ := by
        intro t
        have h1 : ‖L (K t) (F (z - t))‖ ≤ ‖K t‖ * ‖F (z - t)‖ := by
          calc ‖L (K t) (F (z - t))‖
              ≤ ‖L (K t)‖ * ‖F (z - t)‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖K t‖ * ‖F (z - t)‖ :=
                mul_le_mul_of_nonneg_right (hL (K t)) (norm_nonneg _)
        have h2 : ‖K t‖ * ‖F (z - t)‖ ≤ ‖K t‖ * C :=
          mul_le_mul_of_nonneg_left (hFb (z - t)) (norm_nonneg (K t))
        calc ‖L (K t) (F (z - t))‖ ≤ ‖K t‖ * C := h1.trans h2
          _ = C * ‖K t‖ := by ring
      have hintg : Integrable (fun t : ℝ × Pos => C * ‖K t‖) volume :=
        hKint.const_mul C
      calc ‖∫ t : ℝ × Pos, L (K t) (F (z - t)) ∂volume‖
          ≤ ∫ t : ℝ × Pos, C * ‖K t‖ ∂volume :=
            norm_integral_le_of_norm_le hintg (Eventually.of_forall hbound)
        _ = C * ∫ t : ℝ × Pos, ‖K t‖ ∂volume := by rw [integral_const_mul]
  | succ j ih =>
    intro X W _ _ _ _ K L hL hK hKc F hFloc hFb
    have hK1 : ContDiff ℝ 1 K := hK.of_le (by simp)
    have hK' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ K) := hK.fderiv_right (le_refl _)
    have hKc' : HasCompactSupport (fderiv ℝ K) := hKc.fderiv ℝ
    have hL' : ∀ a : (ℝ × Pos) →L[ℝ] X, ‖(L.precompL (ℝ × Pos)) a‖ ≤ ‖a‖ := by
      intro a
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun b => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))
        fun e => ?_
      rw [ContinuousLinearMap.precompL_apply]
      have h1 : ‖(L (a e)) b‖ ≤ ‖a e‖ * ‖b‖ := by
        calc ‖(L (a e)) b‖ ≤ ‖L (a e)‖ * ‖b‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖a e‖ * ‖b‖ := mul_le_mul_of_nonneg_right (hL (a e)) (norm_nonneg b)
      have h2 : ‖a e‖ ≤ ‖a‖ * ‖e‖ := ContinuousLinearMap.le_opNorm a e
      calc ‖(L (a e)) b‖ ≤ ‖a e‖ * ‖b‖ := h1
        _ ≤ (‖a‖ * ‖e‖) * ‖b‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg b)
        _ = ‖a‖ * ‖b‖ * ‖e‖ := by ring
    have hFd : ∀ z : ℝ × Pos, HasFDerivAt (fun z : ℝ × Pos => (K ⋆[L, volume] F) z)
        ((fderiv ℝ K ⋆[L.precompL (ℝ × Pos), volume] F) z) z :=
      fun z => hKc.hasFDerivAt_convolution_left L hK1 hFloc z
    obtain ⟨M, hM0, hM⟩ :=
      ih (X := (ℝ × Pos) →L[ℝ] X) (W := (ℝ × Pos) →L[ℝ] W)
        (K := fderiv ℝ K) (L := L.precompL (ℝ × Pos)) hL' hK' hKc' F hFloc hFb
    refine ⟨M, hM0, fun z => ?_⟩
    have hfd : fderiv ℝ (fun z : ℝ × Pos => (K ⋆[L, volume] F) z) =
        fun z : ℝ × Pos => (fderiv ℝ K ⋆[L.precompL (ℝ × Pos), volume] F) z := by
      funext z
      exact (hFd z).fderiv
    rw [← norm_iteratedFDeriv_fderiv (f := fun z : ℝ × Pos => (K ⋆[L, volume] F) z) (n := j)]
    rw [hfd]
    exact hM z



/-- The scalar multiplication contraction `a ↦ (x ↦ a • x)` on `Pos` has `‖L a‖ ≤ ‖a‖`. -/
lemma trkP3_lsmul_norm_le (a : ℝ) :
    ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Pos) a‖ ≤ ‖a‖ := by
  have h1 : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Pos) a‖ ≤
      ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Pos)‖ * ‖a‖ :=
    ContinuousLinearMap.le_opNorm _ a
  have h2 : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Pos)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  calc ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Pos) a‖ ≤
        ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Pos)‖ * ‖a‖ := h1
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
    _ = ‖a‖ := one_mul _

/-- **P6 for the mollified field, all of `ℝ × Pos`.**  Every iterated derivative of
`trkP3_mollField T n m E` is globally bounded on `ℝ × Pos`. -/
theorem trkP3_mollField_iteratedFDeriv_bound_all
    {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n mm j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ × Pos,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => trkP3_mollField T n mm E q.1 q.2) z‖ ≤ M := by
  have hC₀ : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hFloc : LocallyIntegrable
      (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2) volume :=
    trkP3_field_clamp_locallyIntegrable hT hD
  have hFb : ∀ q : ℝ × Pos, ‖E (trkS2_clamp 0 T q.1) q.2‖ ≤ C₀ :=
    fun q => trkP3_field_clamp_bounded_at hT hD q.1 q.2
  obtain ⟨M, hM0, hM⟩ := trkP3_conv_iteratedFDeriv_bound C₀ hC₀ j
    (X := ℝ) (W := Pos)
    (K := trkP3_bumpKernel n mm) (L := ContinuousLinearMap.lsmul ℝ ℝ (E := Pos))
    (fun a => trkP3_lsmul_norm_le a)
    (trkP3_bumpKernel_contDiff n mm (k := (⊤ : ℕ∞)))
    (trkP3_bumpKernel_hasCompactSupport n mm)
    (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2) hFloc hFb
  refine ⟨M, hM0, fun z => ?_⟩
  have hfun : (fun q : ℝ × Pos => trkP3_mollField T n mm E q.1 q.2) =
      fun z : ℝ × Pos =>
        (trkP3_bumpKernel n mm ⋆[ContinuousLinearMap.lsmul ℝ ℝ (E := Pos), volume]
          (fun q : ℝ × Pos => E (trkS2_clamp 0 T q.1) q.2)) z := by
    funext q
    rfl
  rw [hfun]
  exact hM z

/-- **P6 for the mollified field on the slab.**  Every iterated derivative of
`trkP3_mollField T n m E` is bounded on `[0,T] × Pos` by a constant depending only on
`C₀`, the kernel and the order; the bound is qualitative. -/
theorem trkP3_mollField_iteratedFDeriv_bound
    {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n mm j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => trkP3_mollField T n mm E q.1 q.2)
        ((t, x) : ℝ × Pos)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := trkP3_mollField_iteratedFDeriv_bound_all hT hD n mm j
  exact ⟨M, hM0, fun t _ x => hM (t, x)⟩



/-- **P6 for the mollified field, in all directions.**  Every order-`j` derivative of
`trkP3_mollField T n m E` is bounded on `[0,T] × Pos` in the operator norm, hence also
directionwise: `‖D^j E'(t,x) (v₁,…,v_j)‖ ≤ M ∏ ‖v_i‖`. -/
theorem trkP3_mollField_iteratedFDeriv_apply_bound
    {T C₀ m κ ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (n mm j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ∀ v : Fin j → (ℝ × Pos),
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => trkP3_mollField T n mm E q.1 q.2)
          ((t, x) : ℝ × Pos) v‖ ≤ M * ∏ i, ‖v i‖ := by
  obtain ⟨M, hM0, hM⟩ := trkP3_mollField_iteratedFDeriv_bound hT hD n mm j
  refine ⟨M, hM0, fun t ht x v => ?_⟩
  calc ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => trkP3_mollField T n mm E q.1 q.2)
          ((t, x) : ℝ × Pos) v‖
      ≤ ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => trkP3_mollField T n mm E q.1 q.2)
          ((t, x) : ℝ × Pos)‖ * ∏ i, ‖v i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ M * ∏ i, ‖v i‖ :=
        mul_le_mul_of_nonneg_right (hM t ht x)
          (Finset.prod_nonneg fun i _ => norm_nonneg (v i))

end VPFPChaos.Tracking.P3
