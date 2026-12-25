module

public import RieszChaos.ProofsB.InfoGram.LogQuotientRemainder

/-! # Uniform stability of approximate log-score Volterra identities -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- On the common short interval, the approximate score integral
equation is a contraction in the uniform norm. This makes the true
finite log-difference quotients Cauchy without third parameter jets. -/
theorem infoGram_short_log_quotient_contraction {Ω : Type*} [Nonempty Ω]
    {T Q B E : ℝ} (hT : 0≤T) (hQ : 0≤Q) (hB : 0≤B) (hE : 0≤E)
    (hSmall : Q*T≤1/2) (w : ℝ→Ω→ℝ) (F : ℝ→Ω→ℝ)
    (hBound : ∀ t∈Icc (0:ℝ) T,∀ p,|w t p|≤B)
    (hForce : ∀ M : ℝ,0≤M→ (∀ t∈Icc (0:ℝ) T,∀ p,|w t p|≤M) →
      ∀ t∈Icc (0:ℝ) T,∀ p,|F t p|≤Q*M)
    (hEq : ∀ t∈Icc (0:ℝ) T,∀ p,|w t p-∫ s in (0:ℝ)..t,F s p|≤E) :
    ∀ t∈Icc (0:ℝ) T,∀ p,|w t p|≤2*E := by
  let S : Set ℝ := {q | ∃ t∈Icc (0:ℝ) T, ∃ p, q=|w t p|}
  have hS : S.Nonempty := ⟨|w 0 (Classical.choice inferInstance)|,0,⟨le_rfl,hT⟩,
    Classical.choice inferInstance,rfl⟩
  have hb : BddAbove S := ⟨B,fun q hq=>by
    obtain ⟨t,ht,p,rfl⟩ := hq
    exact hBound t ht p⟩
  let D := sSup S
  have hDs (t : ℝ) (ht : t∈Icc (0:ℝ) T) (p : Ω) : |w t p|≤D :=
    le_csSup hb ⟨t,ht,p,rfl⟩
  have hD : 0≤D := (abs_nonneg _).trans (hDs 0 ⟨le_rfl,hT⟩ (Classical.choice inferInstance))
  have hD' : D≤ E+Q*D*T := by
    apply csSup_le hS
    rintro q ⟨t,ht,p,rfl⟩
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun s=>F s p)
      (a:=0) (b:=t) (C:=Q*D) (fun s hs=>by
        rw [uIoc_of_le ht.1] at hs
        simpa only [Real.norm_eq_abs] using hForce D hD hDs s ⟨hs.1.le,hs.2.trans ht.2⟩ p)
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at hI
    have H := abs_add_le (w t p-∫ s in (0:ℝ)..t,F s p) (∫ s in (0:ℝ)..t,F s p)
    rw [sub_add_cancel] at H
    exact H.trans (add_le_add (hEq t ht p) (hI.trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hQ hD))))
  have h := mul_le_mul_of_nonneg_right hSmall hD
  have hDsmall : D≤2*E := by nlinarith only [hD',h]
  exact fun t ht p=>(hDs t ht p).trans hDsmall

end RieszChaos.ProofsB
