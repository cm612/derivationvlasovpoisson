module
public import ChaosF.Section6.Proofs.CoarseInverseVelocity
public import ChaosF.Section6.Proofs.CoarseOccupation

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Fourth occupation moment, without a velocity mesh. The deterministic
regularized-speed cap turns the cube of the occupation length into an
inverse-cube instantaneous velocity weight. The logarithmic singularity is
integrated against the phase density at the same time. -/
theorem coarse_ref_occupation_fourth {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (μ : Measure Phase) [SigmaFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z : Phase) (r : ℝ) (hr : 0 < r) (hrτ : r ≤ τ) :
    ∫⁻ z', (volume {t ∈ Icc α (α+τ) | ‖(φ t s z).1-(φ t s z').1‖ ≤ r})^4 ∂μ ≤
      ENNReal.ofReal (4096*K*τ*r^6*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (τ/r)+2)+coarseMassK C c)) := by
  let I := Icc α (α+τ)
  let ν := (volume : Measure ℝ).restrict I
  let V := fun z' : Phase => {t ∈ I | ‖(φ t s z).1-(φ t s z').1‖ ≤ r}
  let a := r/τ
  have ha : 0 < a := div_pos hr hτ
  have ha1 : a ≤ 1 := (div_le_one hτ).mpr hrτ
  let k := fun t : ℝ => max α (min (α+τ) t)
  have hk : Continuous k := by unfold k; fun_prop
  have hki (t : ℝ) : k t ∈ I := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hke (t : ℝ) (ht : t ∈ I) : k t = t := by unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hc : Continuous (fun p : Phase × ℝ => φ (k p.2) s p.1) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn ?_
    exact fun p _ => ⟨hwin (hki p.2),hs,mem_univ _⟩
  have h0 : Continuous (fun p : Phase × ℝ => φ (k p.2) s z) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_const)).continuousOn ?_
    exact fun p _ => ⟨hwin (hki p.2),hs,mem_univ _⟩
  let X := fun p : Phase × ℝ => ‖(φ (k p.2) s z).1-(φ (k p.2) s p.1).1‖
  let U := fun p : Phase × ℝ => ‖(φ (k p.2) s z).2-(φ (k p.2) s p.1).2‖
  have hX : Measurable X := (h0.measurable.fst.sub hc.measurable.fst).norm
  have hU : Measurable U := (h0.measurable.snd.sub hc.measurable.snd).norm
  let G := ({p : Phase × ℝ | X p ≤ r}).indicator (fun p => ENNReal.ofReal (((a+U p)^3)⁻¹))
  have hG : Measurable G := (ENNReal.measurable_ofReal.comp ((measurable_const.add hU).pow_const _).inv).indicator (measurableSet_le hX measurable_const)
  have hV (z' : Phase) : MeasurableSet (V z') := by
    have he : V z' = I ∩ {t | X (z',t) ≤ r} := by
      ext t
      constructor
      · rintro ⟨ht,hx⟩
        refine ⟨ht,?_⟩
        change X (z',t) ≤ r
        simpa only [X,hke t ht] using hx
      · rintro ⟨ht,hx⟩
        refine ⟨ht,?_⟩
        change X (z',t) ≤ r at hx
        simpa only [X,hke t ht] using hx
    rw [he]
    exact measurableSet_Icc.inter (measurableSet_le (hX.comp (measurable_const.prodMk measurable_id)) measurable_const)
  have hpoint (z' : Phase) : volume (V z')^4 ≤ ENNReal.ofReal ((16*r)^3)*∫⁻ t, G (z',t) ∂ν := by
    let L := (volume (V z')).toReal
    have hL : 0 ≤ L := ENNReal.toReal_nonneg
    have hfin : volume (V z') ≠ ∞ := ne_of_lt ((measure_mono (show V z' ⊆ I from fun _ ht => ht.1)).trans_lt measure_Icc_lt_top)
    have hb (t : ℝ) (ht : t ∈ I) : (V z').indicator (fun _ => ENNReal.ofReal (L^3)) t ≤ ENNReal.ofReal ((16*r)^3)*G (z',t) := by
      by_cases hvisit : t ∈ V z'
      · rw [indicator_of_mem hvisit]
        have hcap := coarse_ref_regularized_cap hf hφ hs hτ hwin hsmall z z' r hr t ht hvisit.2
        have hcap' : L ≤ 16*r/(a+U (z',t)) := by
          apply (le_div_iff₀ (by unfold U; positivity : 0 < a+U (z',t))).mpr
          simpa only [U,hke t ht] using hcap
        have hg : G (z',t) = ENNReal.ofReal (((a+U (z',t))^3)⁻¹) := by
          unfold G
          exact indicator_of_mem (show X (z',t) ≤ r by simpa only [X,hke t ht] using hvisit.2) _
        rw [hg,←ENNReal.ofReal_mul (by positivity : 0 ≤ (16*r)^3)]
        apply ENNReal.ofReal_le_ofReal
        rw [←div_eq_mul_inv,←div_pow]
        exact pow_le_pow_left₀ hL hcap' _
      · rw [indicator_of_notMem hvisit]
        exact zero_le
    calc
      _ = ∫⁻ t, (V z').indicator (fun _ => ENNReal.ofReal (L^3)) t ∂ν := by
        rw [lintegral_indicator (hV z'),lintegral_const,Measure.restrict_apply_univ]
        unfold ν
        rw [Measure.restrict_apply (hV z'),inter_eq_left.mpr (show V z' ⊆ I from fun _ ht => ht.1)]
        rw [ENNReal.ofReal_pow hL,ENNReal.ofReal_toReal hfin]
        rw [pow_succ]
      _ ≤ ∫⁻ t, ENNReal.ofReal ((16*r)^3)*G (z',t) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
        exact hb t ht
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  let M := K*r^3*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/a)+2)+coarseMassK C c)
  have hB : ∀ᵐ t ∂ν, ∫⁻ z', G (z',t) ∂μ ≤ ENNReal.ofReal M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    have he : (fun z' => G (z',t)) =
        ({z' | ‖(φ t s z).1-(φ t s z').1‖ ≤ r}).indicator
          (fun z' => ENNReal.ofReal (((a+‖(φ t s z).2-(φ t s z').2‖)^3)⁻¹)) := by
      funext z'
      by_cases hv : ‖(φ t s z).1-(φ t s z').1‖ ≤ r
      · unfold G
        rw [indicator_of_mem (show X (z',t) ≤ r by simpa only [X,hke t ht] using hv),indicator_of_mem hv]
        simp [U,hke t ht]
      · unfold G
        rw [indicator_of_notMem (show ¬X (z',t) ≤ r by simpa only [X,hke t ht] using hv),indicator_of_notMem hv]
    rw [he]
    exact coarse_inverse_velocity hf hφ hs (hwin ht) μ K hK hμ z r a hr ha ha1
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal ((16*r)^3)*∫⁻ t, G (z',t) ∂ν ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal ((16*r)^3)*∫⁻ z', ∫⁻ t, G (z',t) ∂ν ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((16*r)^3)*∫⁻ p, G p ∂(μ.prod ν) := by rw [lintegral_prod _ hG.aemeasurable]
    _ = ENNReal.ofReal ((16*r)^3)*∫⁻ t, ∫⁻ z', G (z',t) ∂μ ∂ν := by rw [lintegral_prod_symm' _ hG]
    _ ≤ ENNReal.ofReal ((16*r)^3)*(∫⁻ _t, ENNReal.ofReal M ∂ν) := mul_le_mul_right (lintegral_mono_ae hB) _
    _ = _ := by
      have hlog : 0 ≤ Real.logb 2 (1/a) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ ha).mpr (by simpa using ha1))
      have hC := hf.C_pos.le
      have hmass := coarseMassK_nonneg C c hC
      have hM : 0 ≤ M := by unfold M; positivity
      rw [lintegral_const]
      unfold ν I
      rw [Measure.restrict_apply_univ,Real.volume_Icc,show α+τ-α=τ by ring,←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold M a
      rw [one_div_div]
      ring

theorem coarse_ref_occupation_fourth_uniform {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (μ : Measure Phase) [SigmaFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z : Phase) (R r : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hRr : R ≤ r) :
    ∫⁻ z', (volume {t ∈ Icc α (α+τ) | ‖(φ t s z).1-(φ t s z').1‖ ≤ r})^4 ∂μ ≤
      ENNReal.ofReal (4096*K*τ*r^6*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c)) := by
  have hr := hR.trans_le hRr
  have hC := hf.C_pos.le
  have hmass := coarseMassK_nonneg C c hC
  have hlog : 0 ≤ Real.logb 2 (1/R) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hR).mpr (by simpa using hR1))
  by_cases h : r ≤ τ
  · refine (coarse_ref_occupation_fourth hf hφ hs hτ hwin hsmall μ K hK hμ z r hr h).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hL : Real.logb 2 (τ/r) ≤ Real.logb 2 (1/R) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hτ hr) ((div_le_div_of_nonneg_right hτ1 hr.le).trans (div_le_div_of_nonneg_left zero_le_one hR hRr))
    gcongr
  · let V := fun z' : Phase => {t ∈ Icc α (α+τ) | ‖(φ t s z).1-(φ t s z').1‖ ≤ r}
    have hpt (z' : Phase) : volume (V z') ≤ ENNReal.ofReal τ := by
      refine (measure_mono (show V z' ⊆ Icc α (α+τ) from fun _ ht => ht.1)).trans ?_
      rw [Real.volume_Icc,show α+τ-α=τ by ring]
    have hmean := coarse_ref_occupation hf hφ hs hτ.le hwin μ K hK hμ z r hr
    calc
      _ ≤ ∫⁻ z', ENNReal.ofReal (τ^3) * volume (V z') ∂μ := by
        apply lintegral_mono
        intro z'
        change volume (V z')^4 ≤ _
        rw [pow_succ,ENNReal.ofReal_pow hτ.le]
        change volume (V z')^3*volume (V z') ≤ (ENNReal.ofReal τ)^3*volume (V z')
        gcongr
        exact hpt z'
      _ = ENNReal.ofReal (τ^3) * ∫⁻ z', volume (V z') ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (τ^3) * ENNReal.ofReal (K*coarseMassK C c*τ*r^3) := mul_le_mul_right hmean _
      _ = ENNReal.ofReal (K*coarseMassK C c*τ^4*r^3) := by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hτr : τ ≤ r := le_of_lt (lt_of_not_ge h)
        have hpow := pow_le_pow_left₀ hτ.le hτr 3
        calc
          _ ≤ K*coarseMassK C c*τ*r^6 := by
            calc
              _ = (K*coarseMassK C c*τ*r^3)*τ^3 := by ring
              _ ≤ (K*coarseMassK C c*τ*r^3)*r^3 := mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = _ := by ring
          _ ≤ _ := by
            have hsum : coarseMassK C c ≤ 8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c := le_add_of_nonneg_left (by positivity)
            calc
              _ ≤ K*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c)*τ*r^6 := by gcongr
              _ ≤ 4096*(K*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c)*τ*r^6) := by nlinarith [show 0 ≤ K*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c)*τ*r^6 by positivity]
              _ = _ := by ring
end ChaosF.Proofs
