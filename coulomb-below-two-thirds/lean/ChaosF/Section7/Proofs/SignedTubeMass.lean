module

public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section6.Proofs.CoarseMass

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- A one-mark tube estimate at the effective speed scale. The
probability gains the velocity volume when the relative speed is small,
and only the spatial marginal is used at larger speeds. -/
theorem signed_tube_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s a b y u : ℝ}
    (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad)
    (hsmall : Cf*(b-a)^2 ≤ 1/4) (hy : 0 < y) (hu : 0 < u) (hyu : y ≤ (b-a)*u)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s) (z : Phase) :
    μ {z' | ∃ t ∈ Icc a b, ‖(φ t s z).1-(φ t s z').1‖ ≤ y ∧
          ‖(φ t s z).2-(φ t s z').2‖ ≤ u} ≤
      ENNReal.ofReal (216*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*
        ((b-a)*y^2*u*min 1 (u^3))) := by
  have hl : 0 < b-a := by
    by_contra! hn
    exact hy.not_ge (hyu.trans (mul_nonpos_of_nonpos_of_nonneg hn hu.le))
  have hab' : a ≤ b := by linarith
  let c := fun t : ℝ => max a (min t b)
  have hc (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _,max_le hab' (min_le_right _ _)⟩
  have hce (t : ℝ) (ht : t∈Icc a b) : c t=t := by
    unfold c
    rw [min_eq_left ht.2,max_eq_right ht.1]
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcflow := visit_flow_continuous_on_clock hφ hs c hcc (fun t => hab (hc t))
  let A : Set (Phase × ℝ) := {p | ‖(φ (c p.2) s z).1-(φ (c p.2) s p.1).1‖ ≤ 3*y ∧
      ‖(φ (c p.2) s z).2-(φ (c p.2) s p.1).2‖ ≤ 2*u}
  have hfix : Continuous (fun p : Phase × ℝ => φ (c p.2) s z) :=
    hcflow.comp (continuous_const.prodMk continuous_snd)
  have hAm : MeasurableSet A :=
    (measurableSet_le (hfix.fst.sub hcflow.fst).norm.measurable measurable_const).inter
      (measurableSet_le (hfix.snd.sub hcflow.snd).norm.measurable measurable_const)
  let B : Set Phase := {z' | ∃ t ∈ Icc a b, ‖(φ t s z).1-(φ t s z').1‖ ≤ y ∧
    ‖(φ t s z).2-(φ t s z').2‖ ≤ u}
  let C := coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2
  let Q := 216*K*C*y^3*min 1 (u^3)
  have hmC : 0 ≤ coarseMassK Cf cf := coarseMassK_nonneg Cf cf hf.C_pos.le
  have hmP : 0 ≤ Cf*RepulsiveChaos.spatialBallConstant^2 :=
    mul_nonneg hf.C_pos.le (sq_nonneg _)
  have hQ : 0 ≤ Q := by
    unfold Q C
    have : 0 ≤ min 1 (u^3) := le_min zero_le_one (by positivity)
    positivity
  have hprob (t : ℝ) (ht : t∈Icc a b) : μ ((fun w => (w,t)) ⁻¹' A) ≤ ENNReal.ofReal Q := by
    have he : (fun w => (w,t)) ⁻¹' A =
        {w | ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y ∧ ‖(φ t s z).2-(φ t s w).2‖ ≤ 2*u} := by
      ext w
      simp [A,hce t ht]
    rw [he]
    rcases le_total (u^3) 1 with hv | hv
    · have htr := (coarse_reference_transport hf hφ hs (hab ht)).2
      have hbox := visit_phase_box hf.toRepulsive hφ hs (hab ht) htr
        (φ t s z).1 (φ t s z).2 (3*y) (2*u) (by positivity) (by positivity)
      refine (hμ _).trans ?_
      rw [Measure.smul_apply]
      change ENNReal.ofReal K * RepulsiveChaos.markLaw f s _ ≤ _
      refine (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hbox) bot_le).trans ?_
      rw [←ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      unfold Q
      rw [min_eq_right hv]
      calc
        _ = 216*K*(Cf*RepulsiveChaos.spatialBallConstant^2)*y^3*u^3 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hmC
    · refine ((measure_mono (show {w | ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y ∧
          ‖(φ t s z).2-(φ t s w).2‖ ≤ 2*u} ⊆ {w | ‖(φ t s z).1-(φ t s w).1‖ ≤ 3*y}
            from fun _ hw => hw.1)).trans
        (coarse_one_mass hf hφ hs (hab ht) μ K hK hμ (φ t s z).1 (3*y) (by positivity))).trans ?_
      apply ENNReal.ofReal_le_ofReal
      unfold Q
      rw [min_eq_left hv]
      calc
        _ = 27*K*coarseMassK Cf cf*y^3 := by ring
        _ ≤ 216*K*C*y^3 := by
          have hCM : coarseMassK Cf cf ≤ C := le_add_of_nonneg_right hmP
          gcongr <;> first | exact hCM | norm_num
        _ = _ := by ring
  have hδ : 0 < y/u := div_pos hy hu
  have hocc : ENNReal.ofReal (y/u) * μ B ≤ ∫⁻ t in Icc a b, μ ((fun w => (w,t)) ⁻¹' A) :=
    visit_occupation_mass μ (volume.restrict (Icc a b)) A hAm B _ (fun w hw => by
      obtain ⟨t,ht,htx,htv⟩ := hw
      have hv := visit_flow_occupation hf.toRepulsive hφ hs hab le_rfl hl.le hu hyu hsmall z w ht htx htv
      have hwin := visit_window_volume a b t (y/u) ht hδ.le ((div_le_iff₀ hu).mpr hyu)
      refine hwin.trans ?_
      rw [Measure.restrict_apply' measurableSet_Icc]
      apply measure_mono
      rintro q ⟨hq,hnear⟩
      have ht' : |q-t|≤y/u := abs_le.mpr ⟨by linarith [hnear.1],by linarith [hnear.2]⟩
      refine ⟨?_,hq⟩
      change ‖(φ (c q) s z).1-(φ (c q) s w).1‖ ≤ 3*y ∧
        ‖(φ (c q) s z).2-(φ (c q) s w).2‖ ≤ 2*u
      rw [hce q hq]
      exact ⟨hv.2 q hq ht',hv.1 q hq⟩)
  have hoccup : (∫⁻ t in Icc a b, μ ((fun w => (w,t)) ⁻¹' A)) ≤ ENNReal.ofReal ((b-a)*Q) := by
    calc
      _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal Q := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hprob t ht
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,mul_comm,←ENNReal.ofReal_mul hl.le]
  have hv := visit_bound_of_mass hδ (mul_nonneg hl.le hQ) (hocc.trans hoccup)
  change μ B ≤ _
  refine hv.trans_eq ?_
  congr 1
  unfold Q C
  field_simp [hy.ne',hu.ne']
  <;> ring

end ChaosF.S7
