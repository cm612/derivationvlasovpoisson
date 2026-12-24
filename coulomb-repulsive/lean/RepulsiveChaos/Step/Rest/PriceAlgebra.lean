module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical

/-- RP8: the pair dwell price is quadratic after multiplying by q/r. -/
theorem price_sum_algebra {ι : Type*} (C₀ P L D q : ℝ) (E : Finset (ι)) (b r u : ι → ℝ)
    (adj : ι → ι → Prop)
    [DecidableRel adj] (hq : q = D^3) (hD : 0 < D) (hL : 1 ≤ L)
    (hb : ∀ e ∈ E, 0 ≤ b e) (hr : ∀ e ∈ E, 0 < r e) (hu : ∀ e ∈ E, 0 < u e)
    (hbe : ∀ e ∈ E, b e = q/(r e*u e)) (hu' : ∀ e ∈ E, u e ≤ C₀*L) (hP :
      (∑ e ∈ E, (b e)^2/u e) +
      (∑ e ∈ E,∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b e*b f/r e) ≤ P)
    (hC₀ : 0 < C₀) :
    (∑ e ∈ E,b e*(D^3/r e+L*b e/u e+∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b f/r e)) ≤
      (1+L*(1+C₀^2*L^2))*P := by
  let A := ∑ e ∈ E,(b e)^2/u e
  let B := ∑ e ∈ E,∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b e*b f/r e
  have hA : 0 ≤ A := Finset.sum_nonneg fun e he => div_nonneg (sq_nonneg _) (hu e he).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun e he => Finset.sum_nonneg fun f hf => by
    exact div_nonneg (mul_nonneg (mul_nonneg hD.le (hb e he)) (hb f (Finset.mem_filter.mp hf).1)) (hr e he).le
  have hL0 : 0 ≤ L := by linarith
  have heq (e : ι) (he : e ∈ E) : b e*(D^3/r e)=(b e)^2*u e := by
    rw [← hq,hbe e he]
    field_simp [(hr e he).ne',(hu e he).ne']
  have hterm (e : ι) (he : e ∈ E) :
      b e*(D^3/r e+L*b e/u e+∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b f/r e) ≤
        (C₀^2*L^2+L)*((b e)^2/u e)+∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b e*b f/r e := by
    have hsq : (u e)^2 ≤ (C₀*L)^2 := pow_le_pow_left₀ (hu e he).le (hu' e he) _
    have hh : (b e)^2*u e ≤ C₀^2*L^2*((b e)^2/u e) := by
      calc
        _ = ((b e)^2/u e)*(u e)^2 := by field_simp [(hu e he).ne']
        _ ≤ ((b e)^2/u e)*(C₀*L)^2 := mul_le_mul_of_nonneg_left hsq (div_nonneg (sq_nonneg _) (hu e he).le)
        _ = _ := by ring
    rw [mul_add,mul_add,heq e he,Finset.mul_sum]
    have hsum : (∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),b e*(D*b f/r e)) =
        ∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b e*b f/r e := by
      apply Finset.sum_congr rfl
      intro f _
      ring
    rw [hsum]
    linarith [show b e*(L*b e/u e)=L*((b e)^2/u e) by ring]
  calc
    _ ≤ ∑ e ∈ E,((C₀^2*L^2+L)*((b e)^2/u e)+∑ f ∈ E.filter (fun f => f ≠ e ∧ adj e f),D*b e*b f/r e) :=
      Finset.sum_le_sum hterm
    _ = (C₀^2*L^2+L)*A+B := by rw [Finset.sum_add_distrib,← Finset.mul_sum]
    _ ≤ (1+L*(1+C₀^2*L^2))*(A+B) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (mul_nonneg (sq_nonneg C₀) (mul_nonneg (sq_nonneg L) hA)),
        mul_nonneg hB (by positivity : 0 ≤ L*(1+C₀^2*L^2))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

end RepulsiveChaos.StepRest
