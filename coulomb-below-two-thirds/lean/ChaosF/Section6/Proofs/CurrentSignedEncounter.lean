module
public import ChaosF.Section6.Proofs.CoarseHitOccupation
public import ChaosF.Section6.Proofs.CoarseKernels
public import ChaosF.Section6.Proofs.CurrentInputs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def currentEncounter (F : Pred) {N : ℕ} (L : Restart N) (r U C : ℝ) (z z' : Phase) : Prop :=
  ‖z.2‖ ≤ U ∧ ‖z'.2‖ ≤ U ∧
  ENNReal.ofReal (min (L.I.h/2) (r/(2*(U+C*L.I.h)))) ≤
    volume {t ∈ Icc L.I.a (L.I.a+L.I.h) | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ 2*r}

theorem currentEncounter_symm (F : Pred) {N : ℕ} (L : Restart N) (r U C : ℝ) (z z' : Phase) :
    currentEncounter F L r U C z z' ↔ currentEncounter F L r U C z' z := by
  unfold currentEncounter
  simp only [norm_sub_rev (F.E.φ _ L.I.a z).1 (F.E.φ _ L.I.a z').1]
  tauto

theorem currentEncounter_of_visit {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (Λ : ℝ) (hL : L.Ok F Λ) (hh : 0<L.I.h) (hpad : L.I.h ≤ pad/2) (hr : 0 < r) (hU : 0 < U)
    (z z' : Phase) (hz : ‖z.2‖ ≤ U) (hz' : ‖z'.2‖ ≤ U)
    (hhit : ∃ t ∈ Icc L.I.a (L.I.a+L.I.h), ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ r) :
    currentEncounter F L r U Cf z z' := by
  obtain ⟨t,ht,hvisit⟩ := hhit
  have hs : L.I.a∈Icc L.I.a (L.I.a+L.I.h) := ⟨le_rfl,by linarith⟩
  have hp := h.env.data.pad_pos
  have hwin (t : ℝ) (ht : t ∈ Icc L.I.a (L.I.a+L.I.h)) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hL.start,h.env.data.pad_pos,ht.1],by linarith [h.ok.stop,hL.start,hL.stop,hL.suffix,hL.order,ht.2,hpad,h.env.data.pad_pos]⟩
  exact ⟨hz,hz',coarse_ref_hit_occupation h.env.data h.env.flow hs hh (fun _ ht => hwin _ ht) z z' r U hr hU hz hz' t ht hvisit⟩

theorem currentEncounter_time_meas {F : Pred} {N : ℕ} (L : Restart N) (r : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (Λ : ℝ) (hL : L.Ok F Λ) (hh : 0<L.I.h) (hpad : L.I.h ≤ pad/2) :
    Measurable (fun p : Phase × Phase => volume {t ∈ Icc L.I.a (L.I.a+L.I.h) | ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a p.2).1‖ ≤ 2*r}) := by
  let k := fun t : ℝ=>max L.I.a (min (L.I.a+L.I.h) t)
  have hkc : Continuous k := by unfold k; fun_prop
  have hki (t : ℝ) : k t∈Icc L.I.a (L.I.a+L.I.h) := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hke (t : ℝ) (ht : t∈Icc L.I.a (L.I.a+L.I.h)) : k t=t := by unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hs : L.I.a∈paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],
    by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hc : Continuous (fun p : Phase×ℝ=>F.E.φ (k p.2) L.I.a p.1) := by
    apply continuousOn_univ.mp
    refine h.env.flow.joint_continuous.comp ((hkc.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn ?_
    intro p _
    change (k p.2,L.I.a,p.1) ∈ paddedWindow F.E.T pad ×ˢ paddedWindow F.E.T pad ×ˢ univ
    exact ⟨⟨by linarith [(hki p.2).1,h.env.data.pad_pos,h.ok.start,hL.start],
      by linarith [(hki p.2).2,h.env.data.pad_pos,hpad,hL.start,hL.stop,hL.suffix,hL.order,h.ok.stop]⟩,hs,mem_univ _⟩
  let V := fun p : Phase × Phase => {t ∈ Icc L.I.a (L.I.a+L.I.h) | ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a p.2).1‖ ≤ 2*r}
  let d := fun p : (Phase × Phase) × ℝ => ‖(F.E.φ (k p.2) L.I.a p.1.1).1-(F.E.φ (k p.2) L.I.a p.1.2).1‖
  have hd : Measurable d := ((hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst.sub
    (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst).norm
  have hV : MeasurableSet {p : (Phase × Phase) × ℝ | p.2 ∈ V p.1} := by
    have he : {p : (Phase × Phase) × ℝ | p.2 ∈ V p.1} = Prod.snd ⁻¹' (Icc L.I.a (L.I.a+L.I.h)) ∩ {p | d p ≤ 2*r} := by
      ext p
      constructor
      · rintro ⟨ht,hh⟩
        refine ⟨ht,?_⟩
        change d p ≤ 2*r
        simpa only [d,hke p.2 ht] using hh
      · rintro ⟨ht,hh⟩
        refine ⟨ht,?_⟩
        change d p ≤ 2*r at hh
        simpa only [d,hke p.2 ht] using hh
    rw [he]
    exact (measurable_snd measurableSet_Icc).inter (measurableSet_le hd measurable_const)
  have he : (fun p : Phase × Phase => volume (V p)) =
      fun p => ∫⁻ t, ({q : (Phase × Phase) × ℝ | q.2 ∈ V q.1}).indicator (1 : ((Phase × Phase) × ℝ) → ℝ≥0∞) (p,t) := by
    funext p
    have hm : MeasurableSet (V p) := (measurable_const.prodMk measurable_id) hV
    rw [←lintegral_indicator_one hm]
    apply lintegral_congr
    intro t
    by_cases hh : t ∈ V p <;> simp [hh]
  change Measurable (fun p => volume (V p))
  rw [he]
  exact (measurable_const.indicator hV).lintegral_prod_right'

theorem currentEncounter_meas {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (Λ : ℝ) (hL : L.Ok F Λ) (hh : 0<L.I.h) (hpad : L.I.h ≤ pad/2) :
    MeasurableSet {p : Phase × Phase | currentEncounter F L r U Cf p.1 p.2} := by
  unfold currentEncounter
  exact (measurableSet_le measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_le measurable_snd.snd.norm measurable_const).inter
      (measurableSet_le measurable_const (currentEncounter_time_meas L r P Bs T pad Cf cf h Λ hL hh hpad)))

private theorem current_encounter_markov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → ℝ≥0∞) (hg : Measurable g) (τ r V M : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hV : 0 < V) (hM : 0 ≤ M) (hmean : ∫⁻ z, g z ∂μ ≤ ENNReal.ofReal (M*τ*(2*r)^3)) :
    μ {z | ENNReal.ofReal (min (τ/2) (r/(2*V))) ≤ g z} ≤ ENNReal.ofReal (16*M*(r^3+τ*r^2*V)) := by
  let δ := min (τ/2) (r/(2*V))
  have hδ : 0 < δ := lt_min (half_pos hτ) (by positivity)
  refine (meas_ge_le_lintegral_div hg.aemeasurable (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)) ENNReal.ofReal_ne_top).trans ?_
  calc
    _ ≤ ENNReal.ofReal (M*τ*(2*r)^3) / ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (M*τ*(2*r)^3/δ) := (ENNReal.ofReal_div_of_pos hδ).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold δ
      by_cases hh : τ/2 ≤ r/(2*V)
      · rw [min_eq_left hh]
        have he : M*τ*(2*r)^3/(τ/2)=16*M*r^3 := by field_simp <;> ring
        rw [he]
        nlinarith [mul_nonneg hM (show 0 ≤ τ*r^2*V by positivity)]
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hh))]
        have he : M*τ*(2*r)^3/(r/(2*V)) = 16*M*τ*r^2*V := by field_simp <;> ring
        rw [he]
        nlinarith [mul_nonneg hM (pow_nonneg hr.le 3)]

set_option maxHeartbeats 750000 in
theorem currentEncounter_mean {F : Pred} {N : ℕ} (L : Restart N) (r : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (Λ : ℝ) (hL : L.Ok F Λ) (hh : 0<L.I.h) (hpad : L.I.h ≤ pad/2) (hr : 0 < r)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) (z : Phase) :
    (∫⁻ z', volume {t ∈ Icc L.I.a (L.I.a+L.I.h) | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ 2*r} ∂μ) ≤
      ENNReal.ofReal (K*coarseMassK Cf cf*L.I.h*(2*r)^3) := by
  have hp := h.env.data.pad_pos
  have hs : L.I.a ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ Icc L.I.a (L.I.a+L.I.h)) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hL.start,h.env.data.pad_pos,ht.1],by linarith [h.ok.stop,hL.start,hL.stop,hL.suffix,hL.order,ht.2,hpad,h.env.data.pad_pos]⟩
  exact coarse_ref_occupation h.env.data h.env.flow hs hh.le hwin μ K hK hμ z (2*r) (by positivity)

private theorem encounter_fiber {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α × α → β) (hf : Measurable f) (z : α) : Measurable (fun y => f (z,y)) :=
  hf.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 750000 in
theorem currentEncounter_prob {F : Pred} {N : ℕ} (L : Restart N) (r U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (Λ : ℝ) (hL : L.Ok F Λ) (hh : 0<L.I.h) (hpad : L.I.h ≤ pad/2) (hr : 0 < r) (hU : 0 < U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) (z : Phase) :
    μ {z' | currentEncounter F L r U Cf z z'} ≤
      ENNReal.ofReal (16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))) := by
  have hCf := h.env.data.C_pos.le
  let g := fun z' : Phase => volume {t ∈ Icc L.I.a (L.I.a+L.I.h) | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖ ≤ 2*r}
  have hgm := currentEncounter_time_meas L r P Bs T pad Cf cf h Λ hL hh hpad
  have hg := encounter_fiber _ hgm z
  change Measurable g at hg
  have hmean := currentEncounter_mean L r P Bs T pad Cf cf h Λ hL hh hpad hr μ K hK hμ z
  change ∫⁻ z', g z' ∂μ ≤ ENNReal.ofReal (K*coarseMassK Cf cf*L.I.h*(2*r)^3) at hmean
  have hsub : {z' | currentEncounter F L r U Cf z z'} ⊆
      {z' | ENNReal.ofReal (min (L.I.h/2) (r/(2*(U+Cf*L.I.h)))) ≤ g z'} := fun _ hz' => hz'.2.2
  have hV : 0 < U+Cf*L.I.h := add_pos_of_pos_of_nonneg hU (mul_nonneg hCf hh.le)
  have hM : 0 ≤ K*coarseMassK Cf cf := mul_nonneg hK (coarseMassK_nonneg Cf cf hCf)
  have hm := current_encounter_markov μ g hg (L.I.h) r (U+Cf*L.I.h) (K*coarseMassK Cf cf) hh hr hV hM hmean
  rw [mul_assoc 16 K (coarseMassK Cf cf)]
  exact (measure_mono hsub).trans hm
end ChaosF.Proofs
