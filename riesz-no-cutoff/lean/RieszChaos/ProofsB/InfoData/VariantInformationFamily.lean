module
public import RieszChaos.ProofsB.InfoData.VariantPosteriorProduct
public import RieszChaos.ProofsB.InfoData.VariantFiniteEnsemble

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A fixed product of uniform blocks belongs to all its parameter boxes
almost surely. -/
theorem w1_all_variant_blocks_in_box (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j,0 < a j) :
    ∀ᵐ p ∂(Measure.infinitePi fun j=>uniformParameterMeasure (a j) (ell j)),
      ∀ j,p j∈parameterBox (a j) (ell j) := by
  letI (j : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (a j) (ell j)) :=
    isProbabilityMeasure_uniformParameterMeasure (ha j)
  apply ae_all_iff.mpr
  intro j
  have hmp : MeasurePreserving (fun p : ∀ i,ParameterSpace (ell i)=>p j)
      (Measure.infinitePi fun i=>uniformParameterMeasure (a i) (ell i))
      (uniformParameterMeasure (a j) (ell j)) :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
  exact hmp.quasiMeasurePreserving.ae (ae_mem_parameterBox (ha j))

/-- The exact remaining analytic information family. Constants preceding
L are genuinely uniform; a single law and a single short horizon are
used across N. The certificate contains the exact Fisher gap on the
doubled box, not an averaged-affinity assumption. -/
def W1VariantInformationFamily (M : ℕ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ) : Prop :=
  ∃ τ c C cI c₀ : ℝ,0 < τ ∧ 0 < c ∧ 0 < C ∧ 0 < cI ∧ 0 < c₀ ∧
    ∀ L : ℝ,1 ≤ L → ∃ (Cstar : ℝ) (ell : ℕ → ℕ) (a : ℕ → ℝ) (j m : ℕ → ℕ)
      (x : (∀ k,ParameterSpace (ell k)) → VariantDatumRaw),
      0 < Cstar ∧ (∀ k,0 < a k) ∧
      (∀ p,(∀ k,p k∈parameterBox (a k) (ell k)) → IsFiniteVariantDatum M (τ/L) α ρ χ (x p)) ∧
      (∀ N (i : FixedQChoice×ℝ),Measurable (fun p=>variantDatumAffinity (x p) N i.1 i.2)) ∧
      (∀ᶠ N : ℕ in atTop, c₀*Real.log (N:ℝ) ≤ Real.log (m N:ℝ) ∧
        2 ≤ m N ∧ (m N:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
        (ell (j N):ℝ) ≤ C*(m N:ℝ)^6 ∧ (N:ℝ)^(-(1:ℝ)/100) ≤ a (j N) ∧
        ∀ choice : FixedQChoice,∀ t∈fixedMidTimeInterval (τ/L),
        Nonempty (W1VariantBlockCertificate (α:=α) (ρ:=ρ) (χ:=χ) (j N) (m N) M N (a (j N)) (τ/L) t c C Cstar
          (cI*L^2*t*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N)) choice x
          (Measure.infinitePi fun k : {k : ℕ // k≠j N}=>uniformParameterMeasure (a k.1) (ell k.1))))

/-- Exact conversion of the genuine block-level information to the
effective ensemble bound. The only remaining input is the analytic
Fisher gap plus a compatible common measurable family. -/
theorem w1_variant_effective_of_information {M : ℕ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ}
    (hα : ∀ N≥2,α N ≤ 2) (hρ : ∀ N≥2,0 ≤ ρ N)
    (bcut Bpow : ℝ) (hbcut : 0 < bcut) (hBpow : 0 < Bpow)
    (hcut : ∀ N≥2,ρ N ≤ (N:ℝ)^(-bcut))
    (hexp : ∀ N≥2,2-α N ≤ Bpow/Real.log (N:ℝ))
    (H : W1VariantInformationFamily M α ρ χ) : W1VariantEffectiveEnsemble M α ρ χ := by
  obtain ⟨τ,c,C,cI,c₀,hτ,hc,hC,hcI,hc₀,H⟩ := H
  obtain ⟨b,hb,HB⟩ := w1_variant_posterior_product c C hc hC
  refine ⟨b*cI*τ/2,c₀,by positivity,hc₀,?_⟩
  intro L hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨Cstar,ell,a,j,m,x,hCs,ha,hdata,hMeas,hcert⟩ := H L hL
  obtain ⟨e,he,hlim,HE⟩ := HB Cstar hCs
  letI (k : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (a k) (ell k)) :=
    isProbabilityMeasure_uniformParameterMeasure (ha k)
  let Law : W1VariantFiniteLaw M (τ/L) α ρ χ :=
    { Ω := ∀ k,ParameterSpace (ell k)
      mΩ := inferInstance
      μ := Measure.infinitePi fun k=>uniformParameterMeasure (a k) (ell k)
      prob := inferInstance
      datum := x
      datum_ae := (w1_all_variant_blocks_in_box ell a ha).mono hdata }
  refine ⟨τ/L,2,(fun N=>Real.log (m N:ℝ)),Law,div_pos hτ hL0,by norm_num,
    hcert.mono (fun N hN=>hN.1),hMeas,?_⟩
  filter_upwards [hcert,hlim.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (2:ℕ)] with N hN hsmall hN2
  intro choice t ht
  obtain ⟨hmLog,hm,hmN,hell,haN,hcertN⟩ := hN
  obtain ⟨cert⟩ := hcertN choice t ht
  have hT : 0 < τ/L := div_pos hτ hL0
  have ht0 : 0 < t := (by positivity : 0 < (τ/L)/2).trans_le ht.1
  have ht' : t∈fixedTimeInterval (τ/L) := ⟨ht0.le,ht.2⟩
  let I := cI*L^2*t*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N)
  have haff := HE ell a ha α ρ χ (j N) (m N) M N ht' ht0 choice I x hN2 hm hmN hell haN
    (hMeas N (choice,t)) cert
  have hmin : 0 ≤ variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N) := by
    have H := variantMinExponent_lower_bound hN2 hbcut hBpow hc₀ (hα N hN2) (hρ N hN2) (hcut N hN2) (hexp N hN2) hmLog
    exact (mul_nonneg (le_min hc₀.le (le_min hbcut.le (one_div_pos.mpr hBpow).le))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))).trans H
  have htime : τ/2 ≤ L*t := by
    have H := (div_le_iff₀ hL0).mp (show τ/2/L ≤ t from by convert ht.1 using 1 <;> ring)
    linarith
  have hgain : (b*cI*τ/2)*L*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N) ≤ b*I := by
    unfold I
    nlinarith only [mul_le_mul_of_nonneg_left htime (show 0 ≤ b*cI*L*variantMinExponent (Real.log (m N:ℝ)) (α N) (ρ N) by positivity)]
  refine haff.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul (by linarith : 1+e N ≤ 2) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (by norm_num)

end RieszChaos.ProofsB
