module

public import RieszChaos.ProofsB.CovarianceModulus.CovarianceModulus
public import RieszChaos.ProofsB.ZeroSub.ZsbCovariance

/-! # Volterra estimate for a flat generator with an HS primitive -/
@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

def ZsbPrimitive (D : LinearisedData α T f) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, s ≤ t →
    ∃ h : IsHilbertSchmidt (∫ r in s..t, D.Tfam r),
      hsNorm _ h ≤ C * Real.sqrt (t - s)

/-- Ordered two-endpoint Hilbert--Schmidt modulus for the covariance defect. -/
theorem zsb_defect_ordered
    (hbase : FlatProfile α T f) (D : LinearisedData α T f) (hprim : ZsbPrimitive D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ t ∈ profileTimeInterval T, s ≤ t →
        ∃ h : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s),
          hsNorm (A_t D.Ufam t - A_t D.Ufam s) h ≤ C * Real.sqrt (t - s) := by
  obtain ⟨Cp, hCp0, hCp⟩ := hprim
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_norm_bound (T := T) D
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_two_time_opNorm_bound (f := f) (T := T) D
  let C1 : ℝ := Real.sqrt 2 * Cp * Real.exp (MT ^ 2 * (T + 1) ^ 2)
  have hC10 : 0 ≤ C1 := by
    have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.exp (MT ^ 2 * (T + 1) ^ 2) := (Real.exp_pos _).le
    positivity
  let C : ℝ := C1 * (MU + 1) * MU ^ 2
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ MU + 1 := by linarith
    positivity
  refine ⟨C, hC0, fun s hs t ht hst => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hI : Set.Icc s t ⊆ profileTimeInterval T := fun r hr =>
    ⟨le_trans hs.1 hr.1, le_trans hr.2 ht.2⟩
  have hFB : ∀ u ∈ Set.Icc s t,
      ∃ h : IsHilbertSchmidt (∫ r in s..u, D.Tfam r),
        hsNorm (∫ r in s..u, D.Tfam r) h ≤ Cp * Real.sqrt (t - s) := by
    intro u hu
    have huprof : u ∈ profileTimeInterval T := hI hu
    obtain ⟨h, hle⟩ := hCp s hs u huprof hu.1
    have hle' : hsNorm (∫ r in s..u, D.Tfam r) h ≤ Cp * Real.sqrt (u - s) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hu.1)] using hle
    refine ⟨h, hle'.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hCp0
    exact Real.sqrt_le_sqrt (by linarith [hu.2])
  obtain ⟨hW, hWle⟩ := hsvolterra_isLinearisedPropagator_sub_one
    (μ := vlasovMeasure f 0) (S := profileTimeInterval T) (u := s) (v := t)
    hst hI D.propagator (D.T_continuous.mono hI)
    (fun r hr => hMT r (hI hr))
    (mul_nonneg hCp0 (Real.sqrt_nonneg _)) hFB
  have hWbound : hsNorm (D.Ufam t s - 1) hW ≤ C1 * Real.sqrt (t - s) := by
    have htsT : t - s ≤ T + 1 := by
      have h1 := ht.2
      have h2 := hs.1
      linarith
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hsq : (t - s) ^ 2 ≤ (T + 1) ^ 2 :=
      pow_le_pow_left₀ hts0 htsT 2
    have hexp : Real.exp (MT ^ 2 * (t - s) ^ 2) ≤
        Real.exp (MT ^ 2 * (T + 1) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq (sq_nonneg MT))
    have hfac : 0 ≤ Real.sqrt 2 * (Cp * Real.sqrt (t - s)) := by
      have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      have h2 : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
      positivity
    calc hsNorm (D.Ufam t s - 1) hW
        ≤ Real.sqrt 2 * (Cp * Real.sqrt (t - s)) *
            Real.exp (MT ^ 2 * (t - s) ^ 2) := hWle
      _ ≤ Real.sqrt 2 * (Cp * Real.sqrt (t - s)) *
            Real.exp (MT ^ 2 * (T + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp hfac
      _ = C1 * Real.sqrt (t - s) := by
          dsimp [C1]
          ring
  let W : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    D.Ufam t s
  let Us : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    D.Ufam s 0
  have hUt : D.Ufam t 0 = W ∘L Us :=
    (D.propagator.composition t ht s hs 0 h0).symm
  let Wm : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    W - 1
  have hWm : IsHilbertSchmidt Wm := hW
  have hWmAdj : (Wm)† = (W)† - 1 := by
    change ContinuousLinearMap.adjoint (W - 1) = ContinuousLinearMap.adjoint W - 1
    simp
  have hWid : (Wm)† ∘L W + Wm = (W)† ∘L W - 1 := by
    rw [hWmAdj]
    ext x
    simp [Wm]
  let Eop : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    (Wm)† ∘L W + Wm
  have hAdjW : IsHilbertSchmidt ((Wm)†) :=
    ps_isHilbertSchmidt_adjoint Wm hWm
  have hleft : IsHilbertSchmidt ((Wm)† ∘L W) :=
    (isHilbertSchmidt_comp_bounded_right ((Wm)†) W hAdjW).1
  have hEop : IsHilbertSchmidt Eop :=
    ps_isHilbertSchmidt_add ((Wm)† ∘L W) Wm hleft hWm
  have hWnorm : ‖W‖ ≤ MU := hMU s hs t ht
  have hWbound' : hsNorm Wm hWm ≤ C1 * Real.sqrt (t - s) := by
    simpa [Wm, W] using hWbound
  have hEopNorm : hsNorm Eop hEop ≤ (MU + 1) * (C1 * Real.sqrt (t - s)) := by
    have h1 := hsNorm_add_le hleft hWm hEop
    have h2 : hsNorm ((Wm)† ∘L W) hleft ≤ ‖W‖ * hsNorm ((Wm)†) hAdjW :=
      hsNorm_comp_right_le hAdjW hleft
    have h3 : hsNorm ((Wm)†) hAdjW = hsNorm Wm hWm :=
      hsNorm_adjoint_eq Wm hWm
    have hWle' : ‖W‖ * hsNorm Wm hWm ≤ MU * (C1 * Real.sqrt (t - s)) := by
      refine mul_le_mul hWnorm hWbound' (hsNorm_nonneg _ _) hMU0
    calc hsNorm Eop hEop
        ≤ hsNorm ((Wm)† ∘L W) hleft + hsNorm Wm hWm := h1
      _ ≤ ‖W‖ * hsNorm ((Wm)†) hAdjW + hsNorm Wm hWm :=
          add_le_add h2 le_rfl
      _ = ‖W‖ * hsNorm Wm hWm + hsNorm Wm hWm := by rw [h3]
      _ ≤ MU * (C1 * Real.sqrt (t - s)) + C1 * Real.sqrt (t - s) := by
          linarith
      _ = (MU + 1) * (C1 * Real.sqrt (t - s)) := by ring
  have hL : IsHilbertSchmidt ((Us)† ∘L Eop) :=
    (isHilbertSchmidt_comp_bounded_left ((Us)†) Eop hEop).1
  have hR : IsHilbertSchmidt (((Us)† ∘L Eop) ∘L Us) :=
    (isHilbertSchmidt_comp_bounded_right ((Us)† ∘L Eop) Us hL).1
  have hdiff : A_t D.Ufam t - A_t D.Ufam s = ((Us)† ∘L Eop) ∘L Us := by
    simp only [A_t, U_t, hUt, Eop, W, Us, ContinuousLinearMap.adjoint_comp, hWid]
    ext x
    simp
  have hUs0 : ‖Us‖ ≤ MU := hMU 0 h0 s hs
  have hRnorm : hsNorm (((Us)† ∘L Eop) ∘L Us) hR ≤ C * Real.sqrt (t - s) := by
    have h1 : hsNorm (((Us)† ∘L Eop) ∘L Us) hR ≤ ‖Us‖ * hsNorm ((Us)† ∘L Eop) hL :=
      hsNorm_comp_right_le hL hR
    have h2 : hsNorm ((Us)† ∘L Eop) hL ≤ ‖((Us)†)‖ * hsNorm Eop hEop :=
      hsNorm_comp_left_le hEop hL
    have h3 : ‖((Us)†)‖ = ‖Us‖ := norm_adjoint_eq' Us
    have hEop0 : 0 ≤ hsNorm Eop hEop := hsNorm_nonneg _ _
    have hstep : ‖Us‖ * (‖Us‖ * hsNorm Eop hEop) ≤
        MU * (MU * ((MU + 1) * (C1 * Real.sqrt (t - s)))) := by
      have hinner : ‖Us‖ * hsNorm Eop hEop ≤
          MU * ((MU + 1) * (C1 * Real.sqrt (t - s))) :=
        mul_le_mul hUs0 hEopNorm hEop0 hMU0
      exact mul_le_mul hUs0 hinner (mul_nonneg (norm_nonneg Us) hEop0) hMU0
    calc hsNorm (((Us)† ∘L Eop) ∘L Us) hR
        ≤ ‖Us‖ * hsNorm ((Us)† ∘L Eop) hL := h1
      _ ≤ ‖Us‖ * (‖((Us)†)‖ * hsNorm Eop hEop) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg Us)
      _ = ‖Us‖ * (‖Us‖ * hsNorm Eop hEop) := by rw [h3]
      _ ≤ MU * (MU * ((MU + 1) * (C1 * Real.sqrt (t - s)))) := hstep
      _ = C * Real.sqrt (t - s) := by
          dsimp [C]
          ring
  have hHS : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s) := by
    rw [hdiff]
    exact hR
  refine ⟨hHS, ?_⟩
  have hEqnorm : hsNorm (A_t D.Ufam t - A_t D.Ufam s) hHS =
      hsNorm (((Us)† ∘L Eop) ∘L Us) hR :=
    hsNorm_congr_op hdiff hHS hR
  rw [hEqnorm]
  exact hRnorm

/-- Uniform two-endpoint Hilbert--Schmidt modulus for the covariance defect
`A_t D.Ufam t - A_t D.Ufam s` on `[0,T]`. -/
theorem zsb_defect
    (hbase : FlatProfile α T f) (D : LinearisedData α T f) (hprim : ZsbPrimitive D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∃ h : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s),
          hsNorm (A_t D.Ufam t - A_t D.Ufam s) h ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C, hC0, hC⟩ := zsb_defect_ordered
    (f := f) (T := T) hbase D hprim
  refine ⟨C, hC0, fun s hs t ht => ?_⟩
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have htP : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
  rcases le_total s t with hst | hts
  · obtain ⟨h, hle⟩ := hC s hsP t htP hst
    refine ⟨h, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle
  · obtain ⟨h, hle⟩ := hC t htP s hsP hts
    let X : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
      A_t D.Ufam s - A_t D.Ufam t
    have hHSneg : IsHilbertSchmidt ((-1 : ℝ) • X) :=
      RieszChaos.isHilbertSchmidt_smul X h (-1)
    have hEq : A_t D.Ufam t - A_t D.Ufam s = (-1 : ℝ) • X := by
      change A_t D.Ufam t - A_t D.Ufam s =
        (-1 : ℝ) • (A_t D.Ufam s - A_t D.Ufam t)
      rw [neg_one_smul]
      abel
    have hHS' : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s) := by
      rw [hEq]
      exact hHSneg
    refine ⟨hHS', ?_⟩
    have hcongr : hsNorm (A_t D.Ufam t - A_t D.Ufam s) hHS' =
        hsNorm ((-1 : ℝ) • X) hHSneg :=
      hsNorm_congr_op hEq hHS' hHSneg
    rw [hcongr]
    have hsmul := sd_hsNorm_smul X h (-1)
    have habs : Real.sqrt |t - s| = Real.sqrt (s - t) := by
      congr 1
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hts)
    have hbound : |(-1 : ℝ)| * hsNorm X h ≤ C * Real.sqrt |t - s| := by
      rw [habs]
      simpa using hle
    calc hsNorm ((-1 : ℝ) • X) hHSneg
        = |(-1 : ℝ)| * hsNorm X h := hsmul
      _ ≤ C * Real.sqrt |t - s| := hbound


#print axioms zsb_defect_ordered
#print axioms zsb_defect

end RieszChaos.ProofsB
