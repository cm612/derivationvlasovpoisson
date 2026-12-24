module
public import ChaosF.Section6.Proofs.CoarseMass
public import ChaosF.Section6.Proofs.ProbeFubini

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- First occupation moment by Tonelli, valid for arbitrary (even unbounded)
fixed mark. -/
theorem coarse_occupation_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (V : Ω → Set ℝ) (hV : MeasurableSet {p : Ω × ℝ | p.2 ∈ V p.1})
    (I : Set ℝ) (hI : MeasurableSet I) (hsub : ∀ z, V z ⊆ I)
    (B : ℝ≥0∞) (hbound : ∀ t ∈ I, μ {z | t ∈ V z} ≤ B) :
    ∫⁻ z, volume (V z) ∂μ ≤ B * volume I := by
  let A : Set (Ω × ℝ) := {p | p.2 ∈ V p.1}
  let L : Ω × ℝ → ℝ≥0∞ := A.indicator 1
  have hL : Measurable L := measurable_const.indicator hV
  have h1 (z : Ω) : volume (V z) = ∫⁻ t, L (z,t) := by
    have hm : MeasurableSet (V z) := (measurable_const.prodMk measurable_id) hV
    rw [←lintegral_indicator_one hm]
    apply lintegral_congr
    intro t
    by_cases h : t ∈ V z <;> simp [L,A,h]
  have h2 (t : ℝ) : ∫⁻ z, L (z,t) ∂μ = μ {z | t ∈ V z} := by
    have hm : MeasurableSet {z | t ∈ V z} := (measurable_id.prodMk measurable_const) hV
    rw [←lintegral_indicator_one hm]
    apply lintegral_congr
    intro z
    by_cases h : t ∈ V z <;> simp [L,A,h]
  calc
    _ = ∫⁻ z, (∫⁻ t : ℝ, L (z,t)) ∂μ := lintegral_congr h1
    _ = ∫⁻ p, L p ∂(μ.prod volume) := (lintegral_prod _ hL.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ z, L (z,t) ∂μ := lintegral_prod_symm' _ hL
    _ = ∫⁻ t, μ {z | t ∈ V z} := lintegral_congr h2
    _ ≤ ∫⁻ t, I.indicator (fun _ => B) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ I
      · rw [indicator_of_mem ht]
        exact hbound t ht
      · rw [indicator_of_notMem ht]
        change μ {z | t ∈ V z} ≤ 0
        have he : {z | t ∈ V z} = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => ht (hsub z hz))
        rw [he,measure_empty]
    _ = _ := by rw [lintegral_indicator hI,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem coarse_ref_occupation {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 ≤ τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad)
    (μ : Measure Phase) [SigmaFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z₀ : Phase) (r : ℝ) (hr : 0 < r) :
    ∫⁻ z, volume {t ∈ Icc α (α+τ) | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r} ∂μ ≤
      ENNReal.ofReal (K*coarseMassK C c*τ*r^3) := by
  let I := Icc α (α+τ)
  let V := fun z : Phase => {t ∈ I | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r}
  have hclip : ∀ t : ℝ, max α (min (α+τ) t) ∈ I := fun t => ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let k := fun t : ℝ => max α (min (α+τ) t)
  have hk : Continuous k := by unfold k; fun_prop
  have hki : ∀ t ∈ I, k t = t := fun t ht => by unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hc : Continuous (fun p : Phase × ℝ => φ (k p.2) s p.1) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn ?_
    intro p _
    exact ⟨hwin (hclip p.2),hs,mem_univ _⟩
  have h0 : Continuous (fun p : Phase × ℝ => φ (k p.2) s z₀) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_const)).continuousOn ?_
    intro p _
    exact ⟨hwin (hclip p.2),hs,mem_univ _⟩
  have hV : MeasurableSet {p : Phase × ℝ | p.2 ∈ V p.1} := by
    have he : {p : Phase × ℝ | p.2 ∈ V p.1} =
      Prod.snd ⁻¹' I ∩ {p | ‖(φ (k p.2) s z₀).1-(φ (k p.2) s p.1).1‖ ≤ r} := by
      ext p
      constructor
      · rintro ⟨ht,hx⟩
        refine ⟨ht,?_⟩
        change ‖(φ (k p.2) s z₀).1-(φ (k p.2) s p.1).1‖ ≤ r
        rwa [hki p.2 ht]
      · rintro ⟨ht,hx⟩
        refine ⟨ht,?_⟩
        change ‖(φ (k p.2) s z₀).1-(φ (k p.2) s p.1).1‖ ≤ r at hx
        rwa [hki p.2 ht] at hx
    rw [he]
    exact (measurable_snd measurableSet_Icc).inter (measurableSet_le (h0.measurable.fst.sub hc.measurable.fst).norm measurable_const)
  have hbound (t : ℝ) (ht : t ∈ I) : μ {z | t ∈ V z} ≤ ENNReal.ofReal (K*coarseMassK C c*r^3) := by
    have he : {z | t ∈ V z} = {z | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r} := by ext z; simp [V,ht]
    rw [he]
    exact coarse_one_mass hf hφ hs (hwin ht) μ K hK hμ _ r hr
  calc
    _ ≤ ENNReal.ofReal (K*coarseMassK C c*r^3) * volume I :=
      coarse_occupation_mean μ V hV I measurableSet_Icc (fun _ _ ht => ht.1) _ hbound
    _ = _ := by
      change _ * volume (Icc α (α+τ)) = _
      rw [Real.volume_Icc,show α+τ-α=τ by ring,←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hK (coarseMassK_nonneg C c hf.C_pos.le)) (pow_nonneg hr.le _))]
      congr 1
      ring
end ChaosF.Proofs
