module
public import RieszChaos.ProofsB.InfoData.VariantFinitePolynomial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Quantitative effective sphere of scales in eq:variant. This lemma
does not assume that the cutoff is nonzero or that the exponent is below
2 strictly. The two infinite terms in the minimum are handled by the
actual definition variantMinExponent. -/
theorem w1_variant_effective_to_polynomial (P b B c₀ c A : ℝ)
    (hP : 1≤P) (hb : 0<b) (hB : 0<B) (hc₀ : 0<c₀) (hc : 0<c) (hA : 0<A) :
    ∃ L : ℝ,1≤L ∧ ∀ N : ℕ,2≤N → ∀ α ρ logm : ℝ,
      α≤2 → 0≤ρ → ρ≤(N:ℝ)^(-b) → 2-α≤B/Real.log (N:ℝ) →
      c₀*Real.log (N:ℝ)≤logm →
      A*Real.exp (-c*L*variantMinExponent logm α ρ)≤A*(N:ℝ)^(-10*P-10) := by
  let d := min c₀ (min b (1/B))
  have hd : 0<d := lt_min hc₀ (lt_min hb (one_div_pos.mpr hB))
  let L := 1+(10*P+10)/(c*d)
  have hcd : 0<c*d := mul_pos hc hd
  have hL : 1≤L := by
    dsimp [L]
    have hh : 0≤(10*P+10)/(c*d) := by positivity
    linarith
  refine ⟨L,hL,?_⟩
  intro N hN α ρ logm hα hρ hρb hαb hm
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hlog : 0≤Real.log (N:ℝ) := (Real.log_pos hN1).le
  have hMin : d*Real.log (N:ℝ)≤variantMinExponent logm α ρ :=
    variantMinExponent_lower_bound hN hb hB hc₀ hα hρ hρb hαb hm
  have hPrice : 10*P+10≤c*L*d := by
    have h := (div_mul_cancel₀ (10*P+10) hcd.ne')
    dsimp [L]
    calc
      _ = ((10*P+10)/(c*d))*(c*d) := h.symm
      _ ≤ (1+(10*P+10)/(c*d))*(c*d) :=
        mul_le_mul_of_nonneg_right (by linarith) hcd.le
      _ = _ := by ring
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left hMin (mul_nonneg hc.le (zero_le_one.trans hL))
  have h2 := mul_le_mul_of_nonneg_right hPrice hlog
  linarith only [h1,h2,show c*L*(d*Real.log (N:ℝ))=(c*L*d)*Real.log (N:ℝ) by ring,
    show -c*L*variantMinExponent logm α ρ=-(c*L*variantMinExponent logm α ρ) by ring,
    show Real.log (N:ℝ)*(-10*P-10)=-((10*P+10)*Real.log (N:ℝ)) by ring]

end RieszChaos.ProofsB
