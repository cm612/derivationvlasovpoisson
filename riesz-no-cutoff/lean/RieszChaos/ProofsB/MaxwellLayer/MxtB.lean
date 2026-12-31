module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxtA
public import RieszChaos.ProofsB.MaxwellLayer.MxtC
public import RieszChaos.ProofsB.MaxwellLayer.MxfB3
public import RieszChaos.ProofsB.MaxwellLayer.MxrD

/-! # Part 2b: Taylor's formula for the velocity score (`StepTaylor`)

Assembly of `mxt_taylor` from the exact first-order identity of `MxtC` and the uniform bounds on
the remainder `R_s`, which are taken from the statement `MxrRem`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos

namespace ProofsB.Mxw

/-- The symbol `a_τ(s, z) = τ⁻² ∇_v R_{s'}(z)` with `s' = min(max s 0, 2τ)`. -/
noncomputable def mxtSym (f : ℝ → Phase → ℝ) (τ s : ℝ) (z : Phase) : Pos :=
  (τ ^ 2)⁻¹ • mxtGradV (mxtRem f (min (max s 0) (2 * τ))) z

/-! ## Analytic inputs -/

/-- The remainder `R_s` is `O(s^2)` with all phase derivatives, polynomially weighted. -/
theorem mxt_rem_bound (hrem : MxrRem) {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun w => mxtRem f s w) z‖ ≤ C * s ^ 2 * japaneseBracket z ^ k :=
  (hrem h).bound n

/-- Smoothness of `R_s` in the phase variables, and joint continuity of its first phase
derivative and of all higher ones on `[0, T+1] × Phase`. -/
theorem mxt_rem_regular (hrem : MxrRem) {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) :
    (∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (mxtRem f s)) ∧
      ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (mxtRem f p.1) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) ∧
      ∀ n : ℕ, ContinuousOn
        (fun p : ℝ × Phase => iteratedFDeriv ℝ n (fun z => fderiv ℝ (mxtRem f p.1) z) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  have hD := mxr_deriv (hrem h)
  refine ⟨(hrem h).smooth, ?_, hD.cont⟩
  have h0 := hD.cont 0
  have h1 := (continuousMultilinearCurryFin0 ℝ Phase (Phase →L[ℝ] ℝ)).continuous.comp_continuousOn h0
  refine h1.congr fun p _ => ?_
  simp [Function.comp_def, iteratedFDeriv_zero_eq_comp]

/-- The coefficient `c` is smooth with polynomially bounded derivatives of every order. -/
theorem mxt_c_regular {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) :
    ContDiff ℝ (⊤ : ℕ∞) (mxtC ρ₀ β f) ∧
      ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Pos,
        ‖iteratedFDeriv ℝ n (mxtC ρ₀ β f) x‖ ≤ C * (1 + ‖x‖) ^ k :=
  mxf_c_regular h

/-! ## Properties of the symbol -/

/-- The clamped time lies in `[0, T+1]` when `2τ ≤ T+1`. -/
theorem mxt_clamp_mem {T τ s : ℝ} (hτ : 0 < τ) (h2 : 2 * τ ≤ T + 1) :
    min (max s 0) (2 * τ) ∈ profileTimeInterval T :=
  ⟨le_min (le_max_right _ _) (by linarith), (min_le_right _ _).trans h2⟩

/-- On `[0, 2τ]` the clamp is the identity, so the symbol is the scaled velocity gradient. -/
theorem mxt_sym_eq (f : ℝ → Phase → ℝ) {τ s : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 * τ)) (z : Phase) :
    mxtSym f τ s z = (τ ^ 2)⁻¹ • mxtGradV (mxtRem f s) z := by
  unfold mxtSym
  rw [max_eq_left hs.1, min_eq_left hs.2]

/-- The symbol is smooth in the phase variables. -/
theorem mxt_sym_contDiff (hrem : MxrRem) {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) {τ : ℝ} (hτ : 0 < τ) (h2 : 2 * τ ≤ T + 1) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mxtSym f τ s) := by
  have hR := (mxt_rem_regular hrem h).1 _ (mxt_clamp_mem (T := T) (s := s) hτ h2)
  have hfun : mxtSym f τ s = fun z => (τ ^ 2)⁻¹ • mxtLam (fderiv ℝ (mxtRem f (min (max s 0) (2 * τ))) z) := by
    funext z
    unfold mxtSym
    rw [mxtGradV_eq_lam (hR.differentiable (by simp)) z]
  rw [hfun]
  exact ContDiff.const_smul ((τ ^ 2)⁻¹)
    (mxtLam.contDiff.comp (hR.fderiv_right (by simp)))

/-- The symbol and its derivatives are jointly continuous in time and phase. -/
theorem mxt_sym_continuous (hrem : MxrRem) {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (τ : ℝ) (hτ : 0 < τ) (h2 : 2 * τ ≤ T + 1) :
    ContinuousOn (Function.uncurry (mxtSym f τ))
        (profileTimeInterval T ×ˢ (univ : Set Phase)) ∧
      ∀ n : ℕ, 0 < n → ContinuousOn
        (fun p : ℝ × Phase => iteratedFDeriv ℝ n (mxtSym f τ p.1) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  set φ : ℝ × Phase → ℝ × Phase := fun p => (min (max p.1 0) (2 * τ), p.2) with hφ
  have hφc : Continuous φ := by
    apply Continuous.prodMk _ continuous_snd
    exact (continuous_fst.max continuous_const).min continuous_const
  have hφmap : MapsTo φ (profileTimeInterval T ×ˢ (univ : Set Phase))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun p _ => ⟨mxt_clamp_mem hτ h2, mem_univ _⟩
  have hsmooth : ∀ p : ℝ × Phase, p.1 ∈ profileTimeInterval T ∨ True → True := fun _ _ => trivial
  constructor
  · have hF := (mxt_rem_regular hrem h).2.1.comp hφc.continuousOn hφmap
    have hG : ContinuousOn (fun p : ℝ × Phase =>
        (τ ^ 2)⁻¹ • mxtLam (fderiv ℝ (mxtRem f (min (max p.1 0) (2 * τ))) p.2))
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      (mxtLam.continuous.comp_continuousOn hF).const_smul ((τ ^ 2)⁻¹)
    refine hG.congr ?_
    rintro ⟨s, z⟩ _
    have hR := (mxt_rem_regular hrem h).1 _ (mxt_clamp_mem (T := T) (s := s) hτ h2)
    show mxtSym f τ s z = _
    unfold mxtSym
    rw [mxtGradV_eq_lam (hR.differentiable (by simp)) z]
  · intro n _
    have hF := (mxt_rem_regular hrem h).2.2 n |>.comp hφc.continuousOn hφmap
    have hL : ContinuousOn (fun p : ℝ × Phase =>
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => Phase)
          (Phase →L[ℝ] ℝ) Pos mxtLam) (iteratedFDeriv ℝ n
            (fun z => fderiv ℝ (mxtRem f (min (max p.1 0) (2 * τ))) z) p.2))
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => Phase)
          (Phase →L[ℝ] ℝ) Pos mxtLam).continuous.comp_continuousOn
        ((mxt_rem_regular hrem h).2.2 n |>.comp hφc.continuousOn hφmap)
    have hG : ContinuousOn (fun p : ℝ × Phase => (τ ^ 2)⁻¹ • (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => Phase)
          (Phase →L[ℝ] ℝ) Pos mxtLam) (iteratedFDeriv ℝ n
            (fun z => fderiv ℝ (mxtRem f (min (max p.1 0) (2 * τ))) z) p.2))
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      hL.const_smul ((τ ^ 2)⁻¹)
    refine hG.congr ?_
    rintro ⟨s, z⟩ hs
    have hR := (mxt_rem_regular hrem h).1 _ (mxt_clamp_mem (T := T) (s := s) hτ h2)
    have hfun : mxtSym f τ s = (τ ^ 2)⁻¹ • (⇑mxtLam ∘ fun w => fderiv ℝ (mxtRem f (min (max s 0) (2 * τ))) w) := by
      funext w
      unfold mxtSym
      rw [mxtGradV_eq_lam (hR.differentiable (by simp)) w]
      rfl
    have hC : ContDiff ℝ (⊤ : ℕ∞) (fun w => fderiv ℝ (mxtRem f (min (max s 0) (2 * τ))) w) :=
      hR.fderiv_right (by simp)
    show iteratedFDeriv ℝ n (mxtSym f τ s) z = _
    rw [hfun, iteratedFDeriv_const_smul_apply
        (((mxtLam.contDiff.comp hC).contDiffAt (x := z)).of_le (by simp)),
      ContinuousLinearMap.iteratedFDeriv_comp_left mxtLam (hC.contDiffAt (x := z)) (i := n) (by simp)]
    rfl

/-- The uniform bound on the symbol, uniform in `τ ∈ (0, (T+1)/2]`. -/
theorem mxt_sym_bound (hrem : MxrRem) {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → 2 * τ ≤ T + 1 →
      ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
        ‖iteratedFDeriv ℝ n (mxtSym f τ s) z‖ ≤ C * japaneseBracket z ^ k := by
  obtain ⟨k, C0, hC0, hb⟩ := mxt_rem_bound hrem h (n + 1)
  refine ⟨k, 4 * ‖mxtLam‖ * C0, mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg mxtLam)) hC0, ?_⟩
  intro τ hτ h2 s hs z
  set s' := min (max s 0) (2 * τ) with hs'
  have hs'I : s' ∈ profileTimeInterval T := mxt_clamp_mem hτ h2
  have hs'0 : 0 ≤ s' := hs'I.1
  have hs'2 : s' ≤ 2 * τ := min_le_right _ _
  have hR : ContDiff ℝ (⊤ : ℕ∞) (mxtRem f s') := (mxt_rem_regular hrem h).1 s' hs'I
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun w => mxtGradV (mxtRem f s') w) := by
    have hfun : (fun w => mxtGradV (mxtRem f s') w) = fun w => mxtLam (fderiv ℝ (mxtRem f s') w) :=
      funext fun w => mxtGradV_eq_lam (hR.differentiable (by simp)) w
    rw [hfun]
    exact mxtLam.contDiff.comp (hR.fderiv_right (by simp))
  have hsym : mxtSym f τ s = (τ ^ 2)⁻¹ • (fun w => mxtGradV (mxtRem f s') w) := by
    funext w
    rfl
  have hJ : 0 ≤ japaneseBracket z ^ k := pow_nonneg (by
    unfold japaneseBracket
    positivity) _
  have hnorm : ‖iteratedFDeriv ℝ n (mxtSym f τ s) z‖ ≤
      (τ ^ 2)⁻¹ * (‖mxtLam‖ * (C0 * s' ^ 2 * japaneseBracket z ^ k)) := by
    rw [hsym, iteratedFDeriv_const_smul_apply ((hG.contDiffAt (x := z)).of_le (by simp))]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (mxtGradV_iteratedFDeriv_le hR n z).trans
      (mul_le_mul_of_nonneg_left (hb s' hs'I z) (norm_nonneg mxtLam))
  refine hnorm.trans ?_
  have hs2 : s' ^ 2 ≤ 4 * τ ^ 2 := by nlinarith
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hτne : τ ≠ 0 := hτ.ne'
  calc (τ ^ 2)⁻¹ * (‖mxtLam‖ * (C0 * s' ^ 2 * japaneseBracket z ^ k))
      ≤ (τ ^ 2)⁻¹ * (‖mxtLam‖ * (C0 * (4 * τ ^ 2) * japaneseBracket z ^ k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg mxtLam)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hC0) hJ
    _ = 4 * ‖mxtLam‖ * C0 * japaneseBracket z ^ k := by
        field_simp

/-! ## Taylor's formula -/

/-- Step 1 (TeX 2176–2181): Taylor's formula for the score, uniformly in `τ`. -/
theorem mxt_taylor (hrem : MxrRem) : StepTaylor := by
  intro β T ρ₀ f h
  obtain ⟨hc, hcpoly⟩ := mxt_c_regular h
  refine ⟨mxtC ρ₀ β f, hc, hcpoly, fun τ s => mxtSym f τ.1 s, ?_, ?_⟩
  · refine ⟨fun τ => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s _
      exact mxt_sym_contDiff hrem h τ.2.1 τ.2.2 s
    · exact (mxt_sym_continuous hrem h τ.1 τ.2.1 τ.2.2).1
    · exact (mxt_sym_continuous hrem h τ.1 τ.2.1 τ.2.2).2
    · intro n
      obtain ⟨k, C, hC, hb⟩ := mxt_sym_bound hrem h n
      exact ⟨k, C, hC, fun s hs z => hb τ.1 τ.2.1 τ.2.2 s hs z⟩
    · intro n
      obtain ⟨k, C, hC, hb⟩ := mxt_sym_bound hrem h n
      exact ⟨k, C, hC, fun i s hs z => hb i.1 i.2.1 i.2.2 s hs z⟩
  · intro τ s hs z
    have hτ : 0 < τ.1 := τ.2.1
    have h2 : 2 * τ.1 ≤ T + 1 := τ.2.2
    have hsI : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans h2⟩
    have hv : velocityScore f s z = mxtGradV (fun w => Real.log (f s w)) z :=
      velocityScore_of_pos f s z (mxt_positive h s hsI z)
    show velocityScore f s z = -β • velocity z + s • mxtC ρ₀ β f z.1 +
      τ.1 ^ 2 • mxtSym f τ.1 s z
    rw [hv, mxt_grad_log_identity h (hc.differentiable (by simp)) hsI z, mxt_sym_eq f hs,
      smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hτ.ne'), one_smul, neg_smul]

end ProofsB.Mxw

end RieszChaos
