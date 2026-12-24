module
public import ChaosF.Section6.Proofs.CoarseRowMoments

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Second moments of full inverse-square and inverse-cube temporal
reference kernels from the two-time occupation bound. -/
theorem coarse_kernel_second {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z : Phase) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ L : ℝ, L = 3*K*(coarseMassK C c+64*C*RepulsiveChaos.spatialBallConstant^2)*τ+τ^2 ∧
    (∫⁻ z', (∫⁻ t in Icc α (α+τ), ENNReal.ofReal (((R+‖(φ t s z).1-(φ t s z').1‖)^2)⁻¹))^2 ∂μ ≤
      ENNReal.ofReal (L*(1+4*(Real.logb 2 (1/R)+2))^2)) ∧
    (∫⁻ z', (∫⁻ t in Icc α (α+τ), ENNReal.ofReal (((R+‖(φ t s z).1-(φ t s z').1‖)^3)⁻¹))^2 ∂μ ≤
      ENNReal.ofReal (L*(17/R)^2)) := by
  let I := Icc α (α+τ)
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
  let d := fun p : Phase × ℝ => ‖(φ (k p.2) s z).1-(φ (k p.2) s p.1).1‖
  have hd : Measurable d := (h0.measurable.fst.sub hc.measurable.fst).norm
  let L₀ := 3*K*(coarseMassK C c+64*C*RepulsiveChaos.spatialBallConstant^2)*τ
  let L := L₀+τ^2
  have hC := hf.C_pos.le
  have hmass := coarseMassK_nonneg C c hC
  have hL₀ : 0 ≤ L₀ := by unfold L₀; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  let a := fun r : ℝ => ENNReal.ofReal (r^2)
  have hM (r : ℝ) (hr : R ≤ r) : ∫⁻ z', volume {t ∈ I | d (z',t) ≤ r}^2 ∂μ ≤ ENNReal.ofReal L*(a r)^2 := by
    have hr0 := hR.trans_le hr
    have he (z' : Phase) : {t ∈ I | d (z',t) ≤ r} = {t ∈ I | ‖(φ t s z).1-(φ t s z').1‖ ≤ r} := by
      ext t
      constructor <;> rintro ⟨ht,hh⟩
      · refine ⟨ht,?_⟩
        simpa only [d,hke t ht] using hh
      · refine ⟨ht,?_⟩
        simpa only [d,hke t ht] using hh
    simp_rw [he]
    have hv := coarse_ref_occupation_second hf hφ hs hτ.le hwin hsmall μ K hK hμ z r hr0
    calc
      _ ≤ ENNReal.ofReal (L₀*r^4) := hv
      _ ≤ ENNReal.ofReal (L*r^4) := by apply ENNReal.ofReal_le_ofReal; unfold L; gcongr; exact le_add_of_nonneg_right (sq_nonneg τ)
      _ = _ := by unfold a; rw [←ENNReal.ofReal_pow (sq_nonneg _),←ENNReal.ofReal_mul hL]; congr 1; ring
  have hTime : (volume I)^2 ≤ ENNReal.ofReal L := by
    unfold I
    rw [Real.volume_Icc,show α+τ-α=τ by ring,←ENNReal.ofReal_pow hτ.le]
    exact ENNReal.ofReal_le_ofReal (by unfold L; linarith)
  have he (m : ℕ) (z' : Phase) : ∫⁻ t in I, ENNReal.ofReal (((R+d (z',t))^m)⁻¹) =
      ∫⁻ t in I, ENNReal.ofReal (((R+‖(φ t s z).1-(φ t s z').1‖)^m)⁻¹) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    simp only [d,hke t ht]
  refine ⟨L,rfl,?_,?_⟩
  · obtain ⟨n,hn,hm⟩ := coarse_time_shell_moment μ I measurableSet_Icc d hd (fun _ => norm_nonneg _) R hR hR1 2 2 (by decide) (ENNReal.ofReal L) a hTime hM
    simp_rw [he] at hm
    refine hm.trans ?_
    unfold a
    rw [coarse_weight_second_two R hR n,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  · obtain ⟨n,hn,hm⟩ := coarse_time_shell_moment μ I measurableSet_Icc d hd (fun _ => norm_nonneg _) R hR hR1 3 2 (by decide) (ENNReal.ofReal L) a hTime hM
    simp_rw [he] at hm
    refine hm.trans ?_
    unfold a
    calc
      _ ≤ ENNReal.ofReal L*(ENNReal.ofReal (17/R))^2 := by gcongr; exact coarse_weight_second_three R hR hR1 n
      _ = _ := by rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul hL]
end ChaosF.Proofs
