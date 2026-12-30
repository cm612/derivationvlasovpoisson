module

public import RieszChaos.ProofsB.VarSup.ProcessPerturb
public import RieszChaos.ProofsB.VarSup.ProcessHSIntegral
public import RieszChaos.ProofsB.SchattenDuhamel

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- The integrated generator difference controls the Hilbert–Schmidt
distance between the two propagators. -/
theorem varSup_perturb_hs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : 0 ≤ t) (T R U V : ℝ → E →L[ℝ] E)
    (hc : ContinuousOn T (Icc 0 t)) (hr : ContinuousOn R (Icc 0 t))
    (hu : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt U (-(T s * U s)) (Icc 0 t) s)
    (hv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt V (V s * R s) (Icc 0 t) s)
    (hu0 : U 0 = 1) (hvt : V t = 1)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hm : ∀ s ∈ Icc (0 : ℝ) t, ‖T s‖ ≤ M ∧ ‖R s‖ ≤ M ∧ ‖U s‖ ≤ M ∧ ‖V s‖ ≤ M)
    (hb : ∀ s ∈ Icc (0 : ℝ) t, ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, T r - R r),
      hsNorm _ h ≤ B) :
    ∃ h : IsHilbertSchmidt (V 0 - U t), hsNorm _ h ≤ (M + 2 * t * M ^ 3) * B := by
  let F (s : ℝ) := ∫ r in (0 : ℝ)..s, T r - R r
  let G (s : ℝ) := V s * (R s * F s - F s * T s) * U s
  have hleft {X Y : E →L[ℝ] E} {c : ℝ}
      (hx : ‖X‖ ≤ M) (hy : ∃ h : IsHilbertSchmidt Y, hsNorm _ h ≤ c) :
      ∃ h : IsHilbertSchmidt (X * Y), hsNorm _ h ≤ M * c := by
    obtain ⟨hy, hbound⟩ := hy
    have hxy : IsHilbertSchmidt (X * Y) := ps_isHilbertSchmidt_comp_left X Y hy
    exact ⟨hxy, (sd_hsNorm_comp_left_le hy hxy).trans
      (mul_le_mul hx hbound (hsNorm_nonneg _ hy) hM)⟩
  have hright {X Y : E →L[ℝ] E} {c : ℝ}
      (hx : ∃ h : IsHilbertSchmidt X, hsNorm _ h ≤ c) (hy : ‖Y‖ ≤ M) :
      ∃ h : IsHilbertSchmidt (X * Y), hsNorm _ h ≤ M * c := by
    obtain ⟨hx, hbound⟩ := hx
    have hxy : IsHilbertSchmidt (X * Y) := ps_isHilbertSchmidt_comp_right X Y hx
    exact ⟨hxy, (sd_hsNorm_comp_right_le hx hxy).trans
      (mul_le_mul hy hbound (hsNorm_nonneg _ hx) hM)⟩
  have hsub {X Y : E →L[ℝ] E} {c d : ℝ}
      (hx : ∃ h : IsHilbertSchmidt X, hsNorm _ h ≤ c)
      (hy : ∃ h : IsHilbertSchmidt Y, hsNorm _ h ≤ d) :
      ∃ h : IsHilbertSchmidt (X - Y), hsNorm _ h ≤ c + d := by
    obtain ⟨hx, hxbound⟩ := hx
    obtain ⟨hy, hybound⟩ := hy
    have hn : IsHilbertSchmidt (-Y) := ps_isHilbertSchmidt_neg Y hy
    have hnNorm : hsNorm (-Y) hn = hsNorm Y hy := by
      calc
        _ = hsNorm ((-1 : ℝ) • Y) (isHilbertSchmidt_smul Y hy (-1)) :=
          sd_hsNorm_congr_op (neg_one_smul ℝ Y).symm _ _
        _ = _ := by rw [sd_hsNorm_smul Y hy]; simp
    have hsum := ps_isHilbertSchmidt_add X (-Y) hx hn
    have hbound := sd_hsNorm_add_le hx hn hsum
    rw [hnNorm] at hbound
    simpa only [sub_eq_add_neg] using
      (show ∃ h : IsHilbertSchmidt (X + -Y), hsNorm _ h ≤ c + d from
        ⟨hsum, hbound.trans (add_le_add hxbound hybound)⟩)
  have hG (s : ℝ) (hs : s ∈ Icc 0 t) :
      ∃ h : IsHilbertSchmidt (G s), hsNorm _ h ≤ 2 * M ^ 3 * B := by
    obtain ⟨hT, hR, hU, hV⟩ := hm s hs
    have hF : ∃ h : IsHilbertSchmidt (F s), hsNorm _ h ≤ B := hb s hs
    obtain ⟨h, hnorm⟩ := hright (hleft hV (hsub (hleft hR hF) (hright hF hT))) hU
    exact ⟨h, hnorm.trans_eq (by ring)⟩
  have hGc : ContinuousOn G (Icc 0 t) := varSup_perturb_cont ht T R U V hc hr hu hv
  have hInt := varSup_hs_integral ht (by positivity : 0 ≤ 2 * M ^ 3 * B) G hGc hG
  have hF : ∃ h : IsHilbertSchmidt (F t), hsNorm _ h ≤ B := hb t ⟨ht, le_rfl⟩
  have hEnd := hright hF (hm t ⟨ht, le_rfl⟩).2.2.1
  obtain ⟨hDelta, hNorm⟩ := hsub hEnd hInt
  have hEq : V 0 - U t = F t * U t - ∫ s in (0 : ℝ)..t, G s :=
    varSup_perturb ht T R U V hc hr hu hv hu0 hvt
  have h : IsHilbertSchmidt (V 0 - U t) := hEq ▸ hDelta
  refine ⟨h, ?_⟩
  rw [sd_hsNorm_congr_op hEq h hDelta]
  exact hNorm.trans_eq (by ring)

end RieszChaos.ProofsB
