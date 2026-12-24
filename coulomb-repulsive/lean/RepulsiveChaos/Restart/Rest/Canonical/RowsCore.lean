module
public import RepulsiveChaos.Restart.Rest.Canonical.NearBasic
public import RepulsiveChaos.Restart.Rest.Canonical.Arithmetic
public import RepulsiveChaos.Likelihood.Outer.GradBounds
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- CP5. One row omission applied to the sum of the absolute primitives.
Both the pointwise supremum and N times the row mean are bounded by
a common envelope of scale L D N^(-δ/12). -/
theorem canonical_rows_of_moments (δ σ T pad Cdata cdata a₀ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀)
    (hmom : ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ f, RepulsiveData T pad Cdata cdata f → ∀ φ, TransportsReference T pad f φ →
      ∀ t∈Icc 0 T,
        let U := nearPrimitiveAbs δ σ χ N f φ t
        Measurable (Function.uncurry U) ∧
        (∀ z z', 0≤U z z' ∧ U z z'≤C*logScale N*charge N/coreRadius δ N) ∧
        (∀ z, Integrable (U z) (markLaw f t) ∧
          (N:ℝ)*(∫ z', U z z' ∂markLaw f t)≤C*logScale N*(charge N/coreRadius δ N+avgTau δ N*radiusR δ N))) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∃ removed : Config N → Finset (Fin N), (∀ i, MeasurableSet {Z | i ∈ removed Z}) ∧
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ((removed Z).card:ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
        ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z),
          (|primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)| +
            avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t (Z i) (Z j)|)) ≤
          spacingD N*(N:ℝ)^(-γ) := by
  obtain ⟨C,hC,Nc,hMom⟩ := hmom
  obtain ⟨Co,hCo,K,No,hOmit⟩ := omit_rows (α:=Phase) (1/6-δ/8) a₀ 1 0 (by linarith) ha₀ one_pos
  obtain ⟨Na,hAbsorb⟩ := polylog_le_rpow (δ/24) (2*C*Co) (by positivity) (K+1) (by positivity)
  refine ⟨Co,δ/24,hCo,by positivity,K,max Nc (max No Na),?_⟩
  intro N hN hN2 f hf φ hφ t ht
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤N := by omega
  have hL : 1≤logScale N := outer_logScale_one_le hN2
  have htw : t∈paddedWindow T pad := ⟨by linarith [hf.pad_pos,ht.1],by linarith [hf.pad_pos,ht.2]⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t htw).1
  obtain ⟨hmeas,hSup,hMean⟩ := hMom N (by omega) hN2 f hf φ hφ t ht
  obtain ⟨hscale,hscale'⟩ := canonical_scale δ N hN1 hδ
  let Q := spacingD N*(N:ℝ)^(-δ/12)
  let M := 2*C*logScale N*Q
  have hQ : 0<Q := by unfold Q spacingD;positivity
  have hM : 0<M := by unfold M;positivity
  let U := fun z z' => nearPrimitiveAbs δ σ χ N f φ t z z'/M
  have hUmeas : Measurable (Function.uncurry U) := hmeas.div_const _
  have hUsup (z z' : Phase) : 0≤U z z' ∧ U z z'≤1 := by
    refine ⟨div_nonneg (hSup z z').1 hM.le,(div_le_one hM).2 ?_⟩
    refine (hSup z z').2.trans ?_
    unfold M Q
    rw [mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left hscale (show 0≤C*logScale N by positivity)
    have hb : 0≤C*logScale N*(spacingD N*(N:ℝ)^(-δ/12)) := by unfold spacingD;positivity
    nlinarith only [h,hb]
  have hUmean (z : Phase) : (N:ℝ)*(∫ z',U z z' ∂markLaw f t)≤1*logScale N^0 := by
    simp only [pow_zero,mul_one]
    unfold U
    rw [integral_div,← mul_div_assoc,div_le_one hM]
    refine (hMean z).2.trans ?_
    unfold M Q
    rw [hscale']
    have h := mul_le_mul_of_nonneg_left hscale (show 0≤C*logScale N by positivity)
    nlinarith only [h]
  obtain ⟨removed,hm,G,hGm,hGp,hRows⟩ := hOmit N (by omega) hN2 (markLaw f t) U hUmeas hUsup hUmean
  refine ⟨removed,hm,G,⟨hGm,?_⟩,?_⟩
  · change productLaw f t N Gᶜ ≤ ENNReal.ofReal (1*Real.exp (-a₀*likelihoodScale δ N))
    rw [(markLaw_facts hf t htw).2 N]
    simpa only [likelihoodScale,one_mul] using hGp
  intro Z hZ
  obtain ⟨hc,hrow⟩ := hRows Z hZ
  refine ⟨by simpa [likelihoodScale,mul_comm,mul_left_comm,mul_assoc] using hc,?_⟩
  intro i
  rw [show -(δ/24:ℝ)= -δ/24 by ring]
  change (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉removed Z),
    nearPrimitiveAbs δ σ χ N f φ t (Z i) (Z j))≤spacingD N*(N:ℝ)^(-δ/24)
  have h := mul_le_mul_of_nonneg_left (hrow i) hM.le
  have he (z z' : Phase) : M*U z z'=nearPrimitiveAbs δ σ χ N f φ t z z' := by unfold U;field_simp
  rw [Finset.mul_sum] at h
  simp only [he] at h
  refine h.trans ?_
  have hpow := mul_le_mul_of_nonneg_right (hAbsorb N (by omega)) hQ.le
  unfold M Q at *
  rw [pow_succ] at hpow
  have hR : (N:ℝ)^(δ/24)*(spacingD N*(N:ℝ)^(-δ/12))=spacingD N*(N:ℝ)^(-δ/24) := by
    rw [show (N:ℝ)^(δ/24)*(spacingD N*(N:ℝ)^(-δ/12)) =
      spacingD N*((N:ℝ)^(δ/24)*(N:ℝ)^(-δ/12)) by ring,← Real.rpow_add hn]
    congr 1
    ring
  rw [hR] at hpow
  nlinarith only [hpow]

end RepulsiveChaos.RestartRest
