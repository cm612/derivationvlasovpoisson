module
public import ThermalChaos.Chaos.Entropy.Variational

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal

/-- Abstract entropy absorption, in the probability convention. Crucially, finiteness
of the likelihood logarithm is supplied before applying Gibbs variational. -/
theorem kl_absorb {α : Type*} [MeasurableSpace α] (L P : Measure α)
    [IsProbabilityMeasure L] [IsProbabilityMeasure P]
    (hvar : klDiv L P ≠ ⊤ → ∀ f : α → ℝ, Measurable f → Integrable f L → Integrable (fun x=>Real.exp (f x)) P →
      ∫ x,f x ∂L ≤ (klDiv L P).toReal + Real.log (∫ x,Real.exp (f x) ∂P))
    (d m J D : α → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x)
    (hL : L = P.withDensity (fun x=>ENNReal.ofReal (d x)))
    (hlog : Integrable (fun x=>Real.log (d x)) L)
    (hm : Integrable m L) (hJ : Integrable J L) (hD : Integrable D L)
    (hDm : Measurable D) (b : ℝ) (hb : ∀ x, |D x| ≤ b)
    (S : Set α) (hS : MeasurableSet S) (hLS : ∀ᵐ x ∂L, x ∈ S)
    (β Λ Cm δ Cr : ℝ) (hβ : 0 < β) (hΛ : 0 ≤ Λ) (hCm : 0 ≤ Cm)
    (hδ : 0 ≤ δ) (hCr : 1 ≤ Cr)
    (hlik : ∀ᵐ x ∂L, Real.log (d x) ≤ Λ * m x + β * (D x + J x) + Real.log 2)
    (hme : ∫ x, m x ∂L ≤ Cm) (hJe : ∫ x, J x ∂L ≤ 2*δ)
    (hR : ∫⁻ x, S.indicator (fun x=>ENNReal.ofReal (Real.exp (2*β*D x))) x ∂P ≤ ENNReal.ofReal Cr) :
    klDiv L P ≤ ENNReal.ofReal (2*(Λ*Cm+2*β*δ+Real.log 2)+Real.log Cr) := by
  have hac : L ≪ P := by rw [hL]; exact withDensity_absolutelyContinuous _ _
  have hllr : llr L P =ᵐ[L] fun x=>Real.log (d x) := by
    apply hac.ae_le
    have hr := Measure.rnDeriv_withDensity P (ENNReal.measurable_ofReal.comp hd)
    filter_upwards [hr] with x hx
    change (P.withDensity (fun x=>ENNReal.ofReal (d x))).rnDeriv P x = ENNReal.ofReal (d x) at hx
    unfold llr
    rw [hL, hx, ENNReal.toReal_ofReal (hd0 x)]
  have hint : Integrable (llr L P) L := hlog.congr hllr.symm
  have hkl : klDiv L P ≠ ⊤ := klDiv_ne_top_iff.mpr ⟨hac,hint⟩
  have hkl' : (klDiv L P).toReal = ∫ x,Real.log (d x) ∂L := by
    rw [toReal_klDiv_of_measure_eq hac (by simp),integral_congr_ae hllr]
  have hup : (klDiv L P).toReal ≤ Λ*Cm + β*(∫ x,D x ∂L) + 2*β*δ + Real.log 2 := by
    rw [hkl']
    have h := integral_mono_ae hlog
      (((hm.const_mul Λ).add ((hD.add hJ).const_mul β)).add (integrable_const (Real.log 2))) hlik
    simp only [Pi.add_apply] at h
    have hma : Integrable (fun x=>Λ*m x) L := hm.const_mul Λ
    have hDJ : Integrable (fun x=>D x+J x) L := hD.add hJ
    have hja : Integrable (fun x=>β*(D x+J x)) L := hDJ.const_mul β
    have hsa : Integrable (fun x=>Λ*m x+β*(D x+J x)) L := hma.add hja
    have he1 := integral_add hsa (integrable_const (Real.log 2))
    have he2 := integral_add hma hja
    have he3 := integral_add hD hJ
    rw [he1,he2,integral_const_mul,integral_const_mul,he3] at h
    simp at h
    linarith [mul_le_mul_of_nonneg_left hme hΛ,mul_le_mul_of_nonneg_left hJe hβ.le]
  have hv := gibbs_on_support L P (hvar hkl) S hS hLS (fun x=>2*β*D x) (hDm.const_mul _)
    (2*β*b) (fun x=>by rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*β)]; gcongr; exact hb x) Cr hCr hR
  rw [integral_const_mul] at hv
  have hbound : (klDiv L P).toReal ≤ 2*(Λ*Cm+2*β*δ+Real.log 2)+Real.log Cr := by linarith
  rw [← ENNReal.ofReal_toReal hkl]
  exact ENNReal.ofReal_le_ofReal hbound

end ThermalChaos.ChaosProofs
