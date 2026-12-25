module

public import RieszChaos.ProofsB.InfoGram.LogQuotientForceError
public import RieszChaos.ProofsB.Dense.LogCharacteristicIntegral

/-! # The actual log-density quotient has a vanishing Volterra residual -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- Freeze the true reference flow, subtract the exact characteristic
identity, and approximate only the scalar force integrand. The defect
is uniform in the phase point. -/
theorem infoGram_log_quotient_volterra_residual {T t h M B e C : ℝ}
    {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase} (H : DenseShortFrame 2 T f Φ)
    (hf : SoftProfileCoulomb T f) (hg : SoftProfileCoulomb T (fixedDatumProfile x))
    (ht : t∈fixedTimeInterval T) (hh : h≠0) (hM : 0 ≤ M) (hsmall : M*|h| ≤ 1)
    (hB : 0 ≤ B) (he : 0 ≤ e) (hC : 0 ≤ C)
    (z : Phase) (hftrans : f t (Φ t 0 z)=f 0 z) :
    let g := fixedDatumProfile x
    let V (s : ℝ) (q : Phase) := (Real.log (g s q)-Real.log (f s q))/h
    let A (s : ℝ) := inner ℝ (velocityScore g s (Φ s 0 z))
      (rieszField 2 f s (Φ s 0 z).1-rieszField 2 g s (Φ s 0 z).1)
    let K (s : ℝ) := inner ℝ (velocityScore f s (Φ s 0 z))
      (∫ q : Phase,(f s q*V s q) • rieszKernel 2 ((Φ s 0 z).1-q.1))
    IntervalIntegrable A volume 0 t →
    IntervalIntegrable K volume 0 t →
    (∀ s∈Ioc 0 t,∀ q,|Real.log (g s q)-Real.log (f s q)| ≤ M*|h|) →
    (∀ s∈Ioc 0 t,‖velocityScore f s (Φ s 0 z)‖ ≤ B) →
    (∀ s∈Ioc 0 t,‖velocityScore g s (Φ s 0 z)-velocityScore f s (Φ s 0 z)‖ ≤ e) →
    (∀ s∈Ioc 0 t,‖h⁻¹ • (rieszField 2 g s (Φ s 0 z).1-rieszField 2 f s (Φ s 0 z).1)‖ ≤ M) →
    (∀ s∈Ioc 0 t,(∫ q : Phase,f s q*‖rieszKernel 2 ((Φ s 0 z).1-q.1)‖) ≤ C) →
    |V t (Φ t 0 z)-V 0 z+(∫ s in (0:ℝ)..t,K s)| ≤ (e*M+B*(M^2*|h| * C))*t := by
  intro g V A K hA hK hLog hScore hScoreErr hField hRow
  have hId := dense_log_characteristic_integral hx H ht z hA
  change Real.log (g t (Φ t 0 z))=Real.log (g 0 z)+∫ s in (0:ℝ)..t,A s at hId
  have hV : V t (Φ t 0 z)-V 0 z=(∫ s in (0:ℝ)..t,A s)/h := by
    change (Real.log (g t (Φ t 0 z))-Real.log (f t (Φ t 0 z)))/h -
      (Real.log (g 0 z)-Real.log (f 0 z))/h = _
    rw [hId,hftrans,← sub_div]
    congr 1
    ring
  have hV' : V t (Φ t 0 z)-V 0 z+(∫ s in (0:ℝ)..t,K s) =
      ∫ s in (0:ℝ)..t,(A s/h+K s) := by
    rw [hV,intervalIntegral.integral_add (hA.div_const _) hK,intervalIntegral.integral_div]
  rw [hV']
  have hbound (s : ℝ) (hs : s∈Ioc (0:ℝ) t) : |A s/h+K s| ≤ e*M+B*(M^2*|h| * C) := by
    have Hf := infoGram_log_quotient_force_error hf hg (show s∈softTimeInterval T from ⟨hs.1.le,hs.2.trans ht.2⟩)
      hh hM hsmall (hLog s hs) (Φ s 0 z) (hScore s hs) (hScoreErr s hs) (hField s hs)
    have hSame : A s/h+K s =
        -(inner ℝ (velocityScore g s (Φ s 0 z))
          (h⁻¹ • (rieszField 2 g s (Φ s 0 z).1-rieszField 2 f s (Φ s 0 z).1))-K s) := by
      dsimp only [A]
      rw [real_inner_smul_right,inner_sub_right,inner_sub_right,div_eq_mul_inv]
      ring
    rw [hSame,abs_neg]
    exact Hf.trans (by gcongr; exact hRow s hs)
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun s=>A s/h+K s) (a:=0) (b:=t) (C:=e*M+B*(M^2*|h| * C))
    (fun s hs=>by rw [uIoc_of_le ht.1] at hs; simpa only [Real.norm_eq_abs] using hbound s hs)
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] using bound

end RieszChaos.ProofsB
