module
public import ChaosF.Section6.Proofs.CoarseTimeKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Two-time mass controls the second occupation moment. The bound on
the lag kernel is dimension-specific but the Tonelli step is abstract. -/
theorem coarse_occupation_second {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (V : Ω → Set ℝ) (hV : MeasurableSet {p : Ω × ℝ | p.2 ∈ V p.1})
    (I : Set ℝ) (hI : MeasurableSet I) (hsub : ∀ z, V z ⊆ I)
    (r : ℝ) (hr : 0 < r) (B : ℝ≥0∞)
    (hbound : ∀ t ∈ I, ∀ u ∈ I, μ {z | t ∈ V z ∧ u ∈ V z} ≤ B * coarseLag r (u-t)) :
    ∫⁻ z, volume (V z)^2 ∂μ ≤ B * ENNReal.ofReal (3*r^4) * volume I := by
  let νI := (volume : Measure ℝ).restrict I
  let A : Set (Ω × (ℝ × ℝ)) := {p | p.2.1 ∈ V p.1 ∧ p.2.2 ∈ V p.1}
  let L : Ω × (ℝ × ℝ) → ℝ≥0∞ := A.indicator 1
  have hA : MeasurableSet A := by
    change MeasurableSet (((fun p : Ω × (ℝ × ℝ) => (p.1,p.2.1)) ⁻¹' {a : Ω × ℝ | a.2 ∈ V a.1}) ∩
      ((fun p : Ω × (ℝ × ℝ) => (p.1,p.2.2)) ⁻¹' {a : Ω × ℝ | a.2 ∈ V a.1}))
    exact ((measurable_fst.prodMk measurable_snd.fst) hV).inter ((measurable_fst.prodMk measurable_snd.snd) hV)
  have hL : Measurable L := measurable_const.indicator hA
  have hVm (z : Ω) : MeasurableSet (V z) := (measurable_const.prodMk measurable_id) hV
  have h1 (z : Ω) : volume (V z)^2 = ∫⁻ p, L (z,p) ∂(νI.prod νI) := by
    have he : (fun p : ℝ × ℝ => L (z,p)) = (V z ×ˢ V z).indicator 1 := by
      funext p
      by_cases hp : p.1 ∈ V z ∧ p.2 ∈ V z <;> simp [L,A,hp]
    rw [he,lintegral_indicator_one ((hVm z).prod (hVm z)),Measure.prod_prod,pow_two]
    unfold νI
    rw [Measure.restrict_apply (hVm z),inter_eq_left.mpr (hsub z)]
  have h2 (p : ℝ × ℝ) : ∫⁻ z, L (z,p) ∂μ = μ {z | p.1 ∈ V z ∧ p.2 ∈ V z} := by
    have hm : MeasurableSet {z | p.1 ∈ V z ∧ p.2 ∈ V z} := (measurable_id.prodMk measurable_const) hA
    rw [←lintegral_indicator_one hm]
    apply lintegral_congr
    intro z
    by_cases ht : p.1 ∈ V z ∧ p.2 ∈ V z <;> simp [L,A,ht]
  have hmeas : Measurable (fun p : ℝ × ℝ => μ {z | p.1 ∈ V z ∧ p.2 ∈ V z}) := by
    rw [show (fun p : ℝ × ℝ => μ {z | p.1 ∈ V z ∧ p.2 ∈ V z}) = fun p => ∫⁻ z, L (z,p) ∂μ from funext fun p => (h2 p).symm]
    exact hL.lintegral_prod_left'
  calc
    _ = ∫⁻ z, ∫⁻ p, L (z,p) ∂(νI.prod νI) ∂μ := lintegral_congr h1
    _ = ∫⁻ p, L p ∂(μ.prod (νI.prod νI)) := (lintegral_prod _ hL.aemeasurable).symm
    _ = ∫⁻ p, ∫⁻ z, L (z,p) ∂μ ∂(νI.prod νI) := lintegral_prod_symm' _ hL
    _ = ∫⁻ p : ℝ × ℝ, μ {z | p.1 ∈ V z ∧ p.2 ∈ V z} ∂(νI.prod νI) := lintegral_congr h2
    _ = ∫⁻ t, ∫⁻ u, μ {z | t ∈ V z ∧ u ∈ V z} ∂νI ∂νI := lintegral_prod _ hmeas.aemeasurable
    _ ≤ ∫⁻ _t, B * ENNReal.ofReal (3*r^4) ∂νI := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hI] with t ht
      calc
        _ ≤ ∫⁻ u, B * coarseLag r (u-t) ∂νI := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hI] with u hu
          exact hbound t ht u hu
        _ = B * ∫⁻ u, coarseLag r (u-t) ∂νI := lintegral_const_mul _ ((coarseLag_meas r).comp (measurable_id.sub_const _))
        _ ≤ _ := by gcongr; exact coarseLag_shift r t hr I
    _ = _ := by rw [lintegral_const]; unfold νI; rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem coarse_ref_occupation_second {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 ≤ τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/4)
    (μ : Measure Phase) [SigmaFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z₀ : Phase) (r : ℝ) (hr : 0 < r) :
    ∫⁻ z, (volume {t ∈ Icc α (α+τ) | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r})^2 ∂μ ≤
      ENNReal.ofReal (3*K*(coarseMassK C c+64*C*RepulsiveChaos.spatialBallConstant^2)*τ*r^4) := by
  let I := Icc α (α+τ)
  let V := fun z : Phase => {t ∈ I | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r}
  let M := K*(coarseMassK C c+64*C*RepulsiveChaos.spatialBallConstant^2)
  have hMass := coarseMassK_nonneg C c hf.C_pos.le
  have hC := hf.C_pos.le
  have hM : 0 ≤ M := by unfold M; positivity
  let k := fun t : ℝ => max α (min (α+τ) t)
  have hclip (t : ℝ) : k t ∈ I := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hk : Continuous k := by unfold k; fun_prop
  have hki (t : ℝ) (ht : t ∈ I) : k t = t := by unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hc : Continuous (fun p : Phase × ℝ => φ (k p.2) s p.1) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn ?_
    exact fun p _ => ⟨hwin (hclip p.2),hs,mem_univ _⟩
  have h0 : Continuous (fun p : Phase × ℝ => φ (k p.2) s z₀) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_const)).continuousOn ?_
    exact fun p _ => ⟨hwin (hclip p.2),hs,mem_univ _⟩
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
  have hbound (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ I) :
      μ {z | t ∈ V z ∧ u ∈ V z} ≤ ENNReal.ofReal M * coarseLag r (u-t) := by
    let Q := {z : Phase | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r ∧ ‖(φ u s z₀).1-(φ u s z).1‖ ≤ r}
    have he : {z | t ∈ V z ∧ u ∈ V z} = Q := by ext z; simp [Q,V,ht,hu]
    rw [he]
    by_cases hnear : |u-t| ≤ r
    · calc
        _ ≤ μ {z | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r} := measure_mono (show Q ⊆ {z | ‖(φ t s z₀).1-(φ t s z).1‖ ≤ r} from fun _ hz => hz.1)
        _ ≤ ENNReal.ofReal (K*coarseMassK C c*r^3) := coarse_one_mass hf hφ hs (hwin ht) μ K hK hμ _ r hr
        _ ≤ ENNReal.ofReal (M*r^3) := by apply ENNReal.ofReal_le_ofReal; unfold M; gcongr; exact le_add_of_nonneg_right (by positivity)
        _ = ENNReal.ofReal M * ENNReal.ofReal (r^3) := ENNReal.ofReal_mul hM
        _ ≤ _ := by gcongr; exact coarseLag_near r (u-t) hr hnear
    · have hfar : r < |u-t| := lt_of_not_ge hnear
      have hsmall' : C*|u-t|^2 ≤ 1/4 := by
        have hlen : |u-t| ≤ τ := abs_le.mpr ⟨by linarith [ht.2,hu.1],by linarith [ht.1,hu.2]⟩
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlen _) hf.C_pos.le).trans hsmall
      have htwo : μ Q ≤ ENNReal.ofReal (K*(64*C*RepulsiveChaos.spatialBallConstant^2)*(r^6/|u-t|^3)) := by
        by_cases htu : t < u
        · rw [abs_of_nonneg (sub_nonneg.mpr htu.le)] at hsmall' ⊢
          exact coarse_two_mass hf hφ hs (hwin ht) (hwin hu) htu hsmall' μ K hK hμ z₀ r hr
        · have hut : u < t := by by_contra! heq; have : u=t := le_antisymm (le_of_not_gt htu) heq; rw [this,sub_self,abs_zero] at hfar; linarith
          rw [abs_of_nonpos (sub_nonpos.mpr hut.le),neg_sub] at hsmall' ⊢
          have hh := coarse_two_mass hf hφ hs (hwin hu) (hwin ht) hut hsmall' μ K hK hμ z₀ r hr
          simpa only [Q,and_comm] using hh
      calc
        _ ≤ _ := htwo
        _ ≤ ENNReal.ofReal (M*(r^6/|u-t|^3)) := by apply ENNReal.ofReal_le_ofReal; unfold M; gcongr; exact le_add_of_nonneg_left hMass
        _ = ENNReal.ofReal M * ENNReal.ofReal (r^6/|u-t|^3) := ENNReal.ofReal_mul hM
        _ ≤ _ := by gcongr; exact coarseLag_far r (u-t) hr hfar
  calc
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (3*r^4) * volume I :=
      coarse_occupation_second μ V hV I measurableSet_Icc (fun _ _ ht => ht.1) r hr _ hbound
    _ = _ := by
      change _ * volume (Icc α (α+τ)) = _
      rw [Real.volume_Icc,show α+τ-α=τ by ring,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (mul_nonneg hM (by positivity))]
      congr 1
      unfold M
      ring

end ChaosF.Proofs
