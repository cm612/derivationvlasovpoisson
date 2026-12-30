module

public import RieszChaos.ProofsB.Mid.MidVectorL1

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- Triangle inequality for a sum indexed by all n-tuples, with exact
N^n counting. Distinct-tuple terms may be extended by zero. -/
theorem mid_tuple_sum_l1 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {N n : ℕ}
    (F : (Fin n→Fin N)→Ω→ℝ) {M : ℝ} (hM : 0≤M)
    (hInt : ∀ p,Integrable (F p) μ) (hRow : ∀ p,∫ ω,|F p ω| ∂μ≤M) :
    (∫ ω,|∑ p : Fin n→Fin N,F p ω| ∂μ)≤(N:ℝ)^n*M := by
  have H : Integrable (fun ω=>∑ p : Fin n→Fin N,|F p ω|) μ :=
    integrable_finsetSum _ (fun p _=>(hInt p).abs)
  calc
    _ ≤ ∫ ω,∑ p : Fin n→Fin N,|F p ω| ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun ω=>abs_nonneg _) H (ae_of_all _ fun ω=>Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ p : Fin n→Fin N,∫ ω,|F p ω| ∂μ := integral_finsetSum _ (fun p _=>(hInt p).abs)
    _ ≤ ∑ _p : Fin n→Fin N,M := Finset.sum_le_sum (fun p _=>hRow p)
    _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]

end RieszChaos.ProofsB
