module

public import RieszChaos.ProofsB.ZeroSub.Zsp5ContBnd

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- Integrability of the weighted kernel against the Vlasov measure, from the weight bound. -/
theorem zsp5c_weight_int {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {D : LinearisedData α T f} (hα : IsRieszExponent α) (hb : ZspBasic D F)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hFm : Measurable (F N s))
    (hnn : ∀ z, 0 ≤ F N s z) (x : Pos) :
    Integrable (fun w : Phase => F N s w ^ (-p) * ‖rieszKernel α (x - w.1)‖)
        (vlasovMeasure (F N) s) ∧
      Integrable (fun w : Phase => F N s w ^ (-p)) (vlasovMeasure (F N) s) := by
  obtain ⟨c, hc, hw⟩ := hb.weight p hp0 hp1
  obtain ⟨M, hM, hK⟩ := zsp9_K_row hα
  obtain ⟨h1, h2⟩ := hw N hN s hs
  have hpow : Measurable (fun w : Phase => F N s w ^ (-p)) := hFm.pow_const _
  have hKm : Measurable (fun w : Phase => ‖rieszKernel α (x - w.1)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
  have hpn : ∀ w, 0 ≤ F N s w ^ (-p) := fun w => Real.rpow_nonneg (hnn w) _
  refine ⟨⟨(hpow.mul hKm).aestronglyMeasurable, ?_⟩, ⟨hpow.aestronglyMeasurable, ?_⟩⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      fun w => mul_nonneg (hpn w) (norm_nonneg _))]
    have hg : Measurable (fun u : Pos => ENNReal.ofReal ‖rieszKernel α u‖) :=
      (pr_rieszKernel_measurable α).norm.ennreal_ofReal
    have hle := h2 _ hg x
    exact lt_of_le_of_lt ((lintegral_congr fun w => ENNReal.ofReal_mul (hpn w)).le.trans
      (hle.trans (mul_le_mul_of_nonneg_left (hK x) zero_le))) (ENNReal.mul_lt_top hc (lt_top_iff_ne_top.2 hM))
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpn)]
    exact lt_of_le_of_lt h1 hc

set_option maxHeartbeats 800000 in
/-- Continuity of the backward kernel in the terminal time, jointly measurable in the space variables. -/
theorem zsp5c_phys_cont {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hb : ZspBasic D F) (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2) := by
  obtain ⟨M, _, hM⟩ := hb.deriv
  have hΦ : Continuous (D.Φ 0 s) := (hM s hs).1.continuous
  obtain ⟨C, _, hbd⟩ := hP.2.1 R hR (1/16) (by norm_num) (by norm_num)
  have hcK := (hbd N hN s hs t ht).1
  exact hcK.continuous.comp ((hΦ.comp continuous_fst).prodMk (hΦ.comp continuous_snd))

set_option maxHeartbeats 800000 in
/-- Measurability of the regularised Riesz field in the space variable. -/
theorem zsp5c_regE_meas {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {f : ℝ → Phase → ℝ} {t : ℝ} (hF : Measurable (f t)) :
    Measurable (regularisedRieszField α χ R f t) := by
  have hρ : Measurable (spatialDensity f t) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable
  have hK := pr_regKernel_measurable (α := α) hχ hR
  have hG : Measurable (fun p : Pos × Pos =>
      spatialDensity f t p.2 • regularisedKernel α χ R (p.1 - p.2)) :=
    (hρ.comp measurable_snd).smul (hK.comp (measurable_fst.sub measurable_snd))
  exact (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

set_option maxHeartbeats 800000 in
/-- Joint measurability of the regularised-minus-linearised kernel `Q`. -/
theorem zsp5c_Q_meas {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel α χ R (F N) s p.1 p.2 - linearisedKernel α (F N) s p.1 p.2) := by
  have hψ : Measurable (fun p : Phase × Phase => velocityScore (F N) s p.1) :=
    (H.score_meas N hN s hs).comp measurable_fst
  have hregE : Measurable (regularisedRieszField α χ R (F N) s) :=
    zsp5c_regE_meas hχ hR (H.meas N s hs)
  have hE : Measurable (rieszField α (F N) s) := H.field_meas N hN s hs
  have hregK := pr_regKernel_measurable (α := α) hχ hR
  have hV1 : Measurable (fun p : Phase × Phase => regularisedForceKernel α χ R (F N) s p.1 p.2) :=
    (hregK.comp (measurable_fst.fst.sub measurable_snd.fst)).sub (hregE.comp measurable_fst.fst)
  have hV2 : Measurable (fun p : Phase × Phase => linearisedForceKernel α (F N) s p.1 p.2) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst)).sub
      (hE.comp measurable_fst.fst)
  exact (hψ.inner hV1).sub (hψ.inner hV2)

set_option maxHeartbeats 800000 in
/-- Pointwise and integrable dominating function for `zspPhys(a, w) Q(w, b)`. -/
theorem zsp5c_bound1 {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (a b : Phase) :
    ∃ c : ℝ, 0 ≤ c ∧
      Integrable (fun w : Phase => c * (F N s w ^ (-(3/16:ℝ)) * ‖rieszKernel α (b.1 - w.1)‖ +
        F N s w ^ (-(3/16:ℝ)))) (vlasovMeasure (F N) s) ∧
      ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
        ‖zspPhys D P R hR N hN s t a w *
          (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b)‖ ≤
        c * (F N s w ^ (-(3/16:ℝ)) * ‖rieszKernel α (b.1 - w.1)‖ + F N s w ^ (-(3/16:ℝ))) := by
  obtain ⟨Cp, hCp, hPb⟩ := zsp5c_phys_bound hb hP hR
  obtain ⟨Cq, hCq, hQb⟩ := zsp5c_Q_bound hα hχ hR H hN hs
  have hnn : ∀ z, 0 ≤ F N s z := (H.prob N s hs).1
  have hFm : Measurable (F N s) := H.meas N s hs
  have hI := zsp5c_weight_int hα hb hN hs (p := 3/16) (by norm_num) (by norm_num) hFm hnn b.1
  refine ⟨Cp * F N s a ^ (-(2 * (1/16:ℝ))) * Cq,
    mul_nonneg (mul_nonneg hCp (Real.rpow_nonneg (hnn a) _)) hCq,
    (hI.1.add hI.2).const_mul _, ?_⟩
  intro t ht w
  have hP1 : ‖zspPhys D P R hR N hN s t a w‖ ≤
      Cp * F N s a ^ (-(2 * (1/16:ℝ))) * F N s w ^ (-(2 * (1/16:ℝ))) := by
    rw [Real.norm_eq_abs]; exact hPb N hN s hs t ht a w
  have hQ1 := hQb w b
  rw [zsp5c_K_sub_comm α w.1 b.1] at hQ1
  have hw := zsp5c_rpow_mul (hnn w)
  have hPn : 0 ≤ Cp * F N s a ^ (-(2 * (1/16:ℝ))) * F N s w ^ (-(2 * (1/16:ℝ))) :=
    mul_nonneg (mul_nonneg hCp (Real.rpow_nonneg (hnn a) _)) (Real.rpow_nonneg (hnn w) _)
  have h3 := mul_le_mul hP1 hQ1 (norm_nonneg _) hPn
  rw [norm_mul]
  refine h3.trans (le_of_eq ?_)
  rw [← hw]
  ring

set_option maxHeartbeats 800000 in
/-- Pointwise and integrable dominating function for `Q(w, a) zspPhys(w, b)`. -/
theorem zsp5c_bound2 {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (a b : Phase) :
    ∃ c : ℝ, 0 ≤ c ∧
      Integrable (fun w : Phase => c * (F N s w ^ (-(3/16:ℝ)) * ‖rieszKernel α (a.1 - w.1)‖ +
        F N s w ^ (-(3/16:ℝ)))) (vlasovMeasure (F N) s) ∧
      ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
        ‖(regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
          zspPhys D P R hR N hN s t w b‖ ≤
        c * (F N s w ^ (-(3/16:ℝ)) * ‖rieszKernel α (a.1 - w.1)‖ + F N s w ^ (-(3/16:ℝ))) := by
  obtain ⟨Cp, hCp, hPb⟩ := zsp5c_phys_bound hb hP hR
  obtain ⟨Cq, hCq, hQb⟩ := zsp5c_Q_bound hα hχ hR H hN hs
  have hnn : ∀ z, 0 ≤ F N s z := (H.prob N s hs).1
  have hFm : Measurable (F N s) := H.meas N s hs
  have hI := zsp5c_weight_int hα hb hN hs (p := 3/16) (by norm_num) (by norm_num) hFm hnn a.1
  refine ⟨Cp * F N s b ^ (-(2 * (1/16:ℝ))) * Cq,
    mul_nonneg (mul_nonneg hCp (Real.rpow_nonneg (hnn b) _)) hCq,
    (hI.1.add hI.2).const_mul _, ?_⟩
  intro t ht w
  have hP1 : ‖zspPhys D P R hR N hN s t w b‖ ≤
      Cp * F N s w ^ (-(2 * (1/16:ℝ))) * F N s b ^ (-(2 * (1/16:ℝ))) := by
    rw [Real.norm_eq_abs]; exact hPb N hN s hs t ht w b
  have hQ1 := hQb w a
  rw [zsp5c_K_sub_comm α w.1 a.1] at hQ1
  have hw := zsp5c_rpow_mul (hnn w)
  have hPn : 0 ≤ Cp * F N s w ^ (-(2 * (1/16:ℝ))) * F N s b ^ (-(2 * (1/16:ℝ))) :=
    mul_nonneg (mul_nonneg hCp (Real.rpow_nonneg (hnn w) _)) (Real.rpow_nonneg (hnn b) _)
  have hQn : 0 ≤ Cq * (F N s w ^ (-(1/16:ℝ)) * (‖rieszKernel α (a.1 - w.1)‖ + 1)) :=
    mul_nonneg hCq (mul_nonneg (Real.rpow_nonneg (hnn w) _) (by positivity))
  have h3 := mul_le_mul hQ1 hP1 (norm_nonneg _) hQn
  rw [norm_mul]
  refine h3.trans (le_of_eq ?_)
  rw [← hw]
  ring

set_option maxHeartbeats 800000 in
/-- The phys-kernel is continuous in the terminal time. -/
theorem zsp5c_phys_tcont {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ} (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (x y : Phase) :
    ContinuousOn (fun t => zspPhys D P R hR N hN s t x y) (profileTimeInterval T) := by
  have hmap : ContinuousOn (fun t : ℝ => ((s, t), (D.Φ 0 s x, D.Φ 0 s y)))
      (profileTimeInterval T) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
  have hg : ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      (P R hR N hN).P p.1.1 p.1.2 p.2.1 p.2.2) ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ Set.univ) :=
    hP.1 R hR N hN
  have hmt : Set.MapsTo (fun t : ℝ => ((s, t), (D.Φ 0 s x, D.Φ 0 s y))) (profileTimeInterval T)
      ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ Set.univ) :=
    fun t ht => ⟨⟨hs, ht⟩, Set.mem_univ _⟩
  exact hg.comp hmap hmt

/-- Generic sections of a jointly measurable kernel (no unfolding of the kernel). -/
theorem zsp5c_section_right {G : Phase → Phase → ℝ} (hG : Measurable (Function.uncurry G))
    (b : Phase) : Measurable (fun w : Phase => G w b) :=
  hG.comp (measurable_id.prodMk measurable_const)

theorem zsp5c_section_left {G : Phase → Phase → ℝ} (hG : Measurable (Function.uncurry G))
    (a : Phase) : Measurable (fun w : Phase => G a w) :=
  hG.comp (measurable_const.prodMk measurable_id)

theorem zsp5c_swap_meas {G : Phase → Phase → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (transposedKernel G)) :=
  hG.comp measurable_swap

set_option maxHeartbeats 800000 in
theorem zsp5c_Q_right {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f))
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval T) (b : Phase) :
    Measurable (fun w : Phase =>
      regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b) :=
  zsp5c_section_right (G := fun a c : Phase =>
    regularisedLinearisedKernel α χ R (F N) s a c - linearisedKernel α (F N) s a c)
    (zsp5c_Q_meas hχ hR H hN hs) b

set_option maxHeartbeats 800000 in
theorem zsp5c_Q_left {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f))
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval T) (a : Phase) :
    Measurable (fun w : Phase =>
      regularisedLinearisedKernel α χ R (F N) s a w - linearisedKernel α (F N) s a w) :=
  zsp5c_section_left (G := fun a c : Phase =>
    regularisedLinearisedKernel α χ R (F N) s a c - linearisedKernel α (F N) s a c)
    (zsp5c_Q_meas hχ hR H hN hs) a

set_option maxHeartbeats 800000 in
theorem zsp5c_phys_meas_left {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hb : ZspBasic D F) (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {t : ℝ} (ht : t ∈ profileTimeInterval T) (a : Phase) :
    Measurable (fun w : Phase => zspPhys D P R hR N hN s t a w) := by
  have hc := zsp5c_phys_cont hb hP hR hN hs ht
  exact hc.measurable.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 800000 in
theorem zsp5c_phys_meas_right {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hb : ZspBasic D F) (hP : ZsbRegular P) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {t : ℝ} (ht : t ∈ profileTimeInterval T) (b : Phase) :
    Measurable (fun w : Phase => zspPhys D P R hR N hN s t w b) := by
  have hc := zsp5c_phys_cont hb hP hR hN hs ht
  exact hc.measurable.comp (measurable_id.prodMk measurable_const)

/-- Continuity in `t` of the first kernel composition in `zspQuad`. -/
theorem zsp5c_cont1 {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (a b : Phase) :
    ContinuousOn (fun t => ∫ w, zspPhys D P R hR N hN s t a w *
      (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b)
        ∂vlasovMeasure (F N) s) (profileTimeInterval T) := by
  obtain ⟨c, _, hBi, hbd⟩ := zsp5c_bound1 hα hχ hb hP hR H hN hs a b
  have hQw := zsp5c_Q_right hχ hR H hN hs b
  have hF : ∀ t ∈ profileTimeInterval T, AEStronglyMeasurable (fun w : Phase =>
      zspPhys D P R hR N hN s t a w *
        (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b))
      (vlasovMeasure (F N) s) := by
    intro t ht
    have hPm := zsp5c_phys_meas_left hb hP hR hN hs ht a
    exact (hPm.mul hQw).aestronglyMeasurable
  have hB : ∀ t ∈ profileTimeInterval T, ∀ᵐ w ∂(vlasovMeasure (F N) s),
      ‖zspPhys D P R hR N hN s t a w *
        (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b)‖ ≤
        c * (F N s w ^ (-(3/16:ℝ)) * ‖rieszKernel α (b.1 - w.1)‖ + F N s w ^ (-(3/16:ℝ))) :=
    fun t ht => ae_of_all _ (hbd t ht)
  have hC : ∀ᵐ w ∂(vlasovMeasure (F N) s), ContinuousOn (fun t =>
      zspPhys D P R hR N hN s t a w *
        (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b))
      (profileTimeInterval T) :=
    ae_of_all _ fun w => (zsp5c_phys_tcont hP hR hN hs a w).mul continuousOn_const
  exact continuousOn_of_dominated hF hB hBi hC

set_option maxHeartbeats 800000 in
/-- Continuity in `t` of the second kernel composition in `zspQuad`. -/
theorem zsp5c_cont2 {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (a b : Phase) :
    ContinuousOn (fun t => ∫ w,
      (regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
        zspPhys D P R hR N hN s t w b ∂vlasovMeasure (F N) s) (profileTimeInterval T) := by
  obtain ⟨c, _, hBi, hbd⟩ := zsp5c_bound2 hα hχ hb hP hR H hN hs a b
  have hQw := zsp5c_Q_right hχ hR H hN hs a
  have hF : ∀ t ∈ profileTimeInterval T, AEStronglyMeasurable (fun w : Phase =>
      (regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
        zspPhys D P R hR N hN s t w b) (vlasovMeasure (F N) s) := by
    intro t ht
    have hPm := zsp5c_phys_meas_right hb hP hR hN hs ht b
    exact (hQw.mul hPm).aestronglyMeasurable
  have hB : ∀ t ∈ profileTimeInterval T, ∀ᵐ w ∂(vlasovMeasure (F N) s),
      ‖(regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
        zspPhys D P R hR N hN s t w b‖ ≤
        c * (F N s w ^ (-(3/16:ℝ)) * ‖rieszKernel α (a.1 - w.1)‖ + F N s w ^ (-(3/16:ℝ))) :=
    fun t ht => ae_of_all _ (hbd t ht)
  have hC : ∀ᵐ w ∂(vlasovMeasure (F N) s), ContinuousOn (fun t =>
      (regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
        zspPhys D P R hR N hN s t w b) (profileTimeInterval T) :=
    ae_of_all _ fun w => continuousOn_const.mul (zsp5c_phys_tcont hP hR hN hs w b)
  exact continuousOn_of_dominated hF hB hBi hC

set_option maxHeartbeats 800000 in
/-- (i) Integrability of the two kernel compositions in `zspQuad`, for each `t`. -/
theorem zsp5c_quad_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (a b : Phase) :
    Integrable (fun w : Phase => zspPhys D P R hR N hN s t a w *
      (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b))
        (vlasovMeasure (F N) s) ∧
    Integrable (fun w : Phase =>
      (regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
        zspPhys D P R hR N hN s t w b) (vlasovMeasure (F N) s) := by
  obtain ⟨c, _, hBi1, hbd1⟩ := zsp5c_bound1 hα hχ hb hP hR H hN hs a b
  obtain ⟨c', _, hBi2, hbd2⟩ := zsp5c_bound2 hα hχ hb hP hR H hN hs a b
  have hQw := zsp5c_Q_right hχ hR H hN hs b
  have hQa := zsp5c_Q_right hχ hR H hN hs a
  have hPa := zsp5c_phys_meas_left hb hP hR hN hs ht a
  have hPb := zsp5c_phys_meas_right hb hP hR hN hs ht b
  have m1 : AEStronglyMeasurable (fun w : Phase => zspPhys D P R hR N hN s t a w *
      (regularisedLinearisedKernel α χ R (F N) s w b - linearisedKernel α (F N) s w b))
      (vlasovMeasure (F N) s) := (hPa.mul hQw).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w : Phase =>
      (regularisedLinearisedKernel α χ R (F N) s w a - linearisedKernel α (F N) s w a) *
        zspPhys D P R hR N hN s t w b) (vlasovMeasure (F N) s) := (hQa.mul hPb).aestronglyMeasurable
  exact ⟨hBi1.mono' m1 (ae_of_all _ fun w => hbd1 t ht w),
    hBi2.mono' m2 (ae_of_all _ fun w => hbd2 t ht w)⟩

set_option maxHeartbeats 800000 in
/-- (ii) Continuity in the terminal time of `zspQuad`, pointwise in `z, z'`. -/
theorem zsp5c_quad_cont {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z z' : Phase) :
    ContinuousOn (fun t => zspQuad D P R hR N hN s t z z') (profileTimeInterval T) := by
  have h1 := zsp5c_cont1 hα hχ hb hP hR H hN hs z z'
  have h2 := zsp5c_cont2 hα hχ hb hP hR H hN hs z z'
  simp only [zspQuad]
  exact h1.add h2

set_option maxHeartbeats 800000 in
/-- Measurability of a kernel composition, jointly in the two phase variables. -/
theorem zsp5c_comp_meas {μ : Measure Phase} [SFinite μ] {P Q : Phase → Phase → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry (kernelComposition μ P Q)) := by
  have hm : Measurable (fun p : (Phase × Phase) × Phase => P p.1.1 p.2 * Q p.2 p.1.2) :=
    (hP.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hQ.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
/-- (iii) Joint measurability of `zspQuad` for each `t`. -/
theorem zsp5c_quad_meas {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hb : ZspBasic D F) (hP : ZsbRegular P)
    {R : ℝ} (hR : 0 < R) (H : ZsbFamily α T f F (rieszField α f)) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (zspQuad D P R hR N hN s t)) := by
  have hK : Measurable (Function.uncurry (zspPhys D P R hR N hN s t)) :=
    (zsp5c_phys_cont hb hP hR hN hs ht).measurable
  have hQ : Measurable (Function.uncurry (fun a b : Phase =>
      regularisedLinearisedKernel α χ R (F N) s a b - linearisedKernel α (F N) s a b)) :=
    zsp5c_Q_meas hχ hR H hN hs
  have hQT := zsp5c_swap_meas hQ
  have h1 := zsp5c_comp_meas (μ := vlasovMeasure (F N) s) hK hQ
  have h2 := zsp5c_comp_meas (μ := vlasovMeasure (F N) s) hQT hK
  exact h1.add h2

end RieszChaos.ProofsB

end
