module
public import ChaosF.Section6.Proofs.CoarseHitOccupation
public import ChaosF.Section6.Proofs.CoarseKernels

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseEncounter (F : Pred) (N : ℕ) (s r U C : ℝ) (z z' : Phase) : Prop :=
  ‖z.2‖ ≤ U ∧ ‖z'.2‖ ≤ U ∧
  ENNReal.ofReal (min (scTau N/2) (r/(2*(U+C*scTau N)))) ≤
    volume {t ∈ F.hor N | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 2*r}

theorem coarseEncounter_symm (F : Pred) (N : ℕ) (s r U C : ℝ) (z z' : Phase) :
    coarseEncounter F N s r U C z z' ↔ coarseEncounter F N s r U C z' z := by
  unfold coarseEncounter
  simp only [norm_sub_rev (F.E.φ _ s z).1 (F.E.φ _ s z').1]
  tauto

theorem coarseEncounter_of_visit {F : Pred} {N : ℕ} (s r U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (hr : 0 < r) (hU : 0 < U)
    (z z' : Phase) (hz : ‖z.2‖ ≤ U) (hz' : ‖z'.2‖ ≤ U)
    (hhit : ∃ t ∈ F.hor N, ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ r) :
    coarseEncounter F N s r U Cf z z' := by
  obtain ⟨t,ht,hh⟩ := hhit
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hs : s ∈ F.hor N := ⟨h.mem.1,by linarith [h.mem.2,h.ok.length]⟩
  have hp := h.env.data.pad_pos
  have hwin (t : ℝ) (ht : t ∈ F.hor N) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,ht.1],by linarith [h.ok.stop,h.ok.order,ht.2]⟩
  exact ⟨hz,hz',coarse_ref_hit_occupation h.env.data h.env.flow hs hτ (fun _ ht => hwin _ ht) z z' r U hr hU hz hz' t ht hh⟩

theorem coarseEncounter_time_meas {F : Pred} {N : ℕ} (s r : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) :
    Measurable (fun p : Phase × Phase => volume {t ∈ F.hor N | ‖(F.E.φ t s p.1).1-(F.E.φ t s p.2).1‖ ≤ 2*r}) := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let V := fun p : Phase × Phase => {t ∈ F.hor N | ‖(F.E.φ t s p.1).1-(F.E.φ t s p.2).1‖ ≤ 2*r}
  let d := fun p : (Phase × Phase) × ℝ => ‖(F.E.φ (k p.2) s p.1.1).1-(F.E.φ (k p.2) s p.1.2).1‖
  have hd : Measurable d := ((hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst.sub
    (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst).norm
  have hV : MeasurableSet {p : (Phase × Phase) × ℝ | p.2 ∈ V p.1} := by
    have he : {p : (Phase × Phase) × ℝ | p.2 ∈ V p.1} = Prod.snd ⁻¹' F.hor N ∩ {p | d p ≤ 2*r} := by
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

theorem coarseEncounter_meas {F : Pred} {N : ℕ} (s r U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) :
    MeasurableSet {p : Phase × Phase | coarseEncounter F N s r U Cf p.1 p.2} := by
  unfold coarseEncounter
  exact (measurableSet_le measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_le measurable_snd.snd.norm measurable_const).inter
      (measurableSet_le measurable_const (coarseEncounter_time_meas s r P Bs T pad Cf cf h hpad)))

private theorem encounter_markov {α : Type*} [MeasurableSpace α] (μ : Measure α)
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
theorem coarseEncounter_mean {F : Pred} {N : ℕ} (s r : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (hr : 0 < r)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    (∫⁻ z', volume {t ∈ F.hor N | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 2*r} ∂μ) ≤
      ENNReal.ofReal (K*coarseMassK Cf cf*scTau N*(2*r)^3) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hp := h.env.data.pad_pos
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ F.hor N) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,ht.1],by linarith [h.ok.stop,h.ok.order,ht.2]⟩
  exact coarse_ref_occupation h.env.data h.env.flow hs hτ.le hwin μ K hK hμ z (2*r) (by positivity)

private theorem encounter_fiber {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α × α → β) (hf : Measurable f) (z : α) : Measurable (fun y => f (z,y)) :=
  hf.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 750000 in
theorem coarseEncounter_prob {F : Pred} {N : ℕ} (s r U : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (hr : 0 < r) (hU : 0 < U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    μ {z' | coarseEncounter F N s r U Cf z z'} ≤
      ENNReal.ofReal (16*K*coarseMassK Cf cf*(r^3+scTau N*r^2*(U+Cf*scTau N))) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hCf := h.env.data.C_pos.le
  let g := fun z' : Phase => volume {t ∈ F.hor N | ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ 2*r}
  have hgm := coarseEncounter_time_meas s r P Bs T pad Cf cf h hpad
  have hg := encounter_fiber _ hgm z
  change Measurable g at hg
  have hmean := coarseEncounter_mean s r P Bs T pad Cf cf h hpad hr μ K hK hμ z
  change ∫⁻ z', g z' ∂μ ≤ ENNReal.ofReal (K*coarseMassK Cf cf*scTau N*(2*r)^3) at hmean
  have hsub : {z' | coarseEncounter F N s r U Cf z z'} ⊆
      {z' | ENNReal.ofReal (min (scTau N/2) (r/(2*(U+Cf*scTau N)))) ≤ g z'} := fun _ hz' => hz'.2.2
  have hV : 0 < U+Cf*scTau N := add_pos_of_pos_of_nonneg hU (mul_nonneg hCf hτ.le)
  have hM : 0 ≤ K*coarseMassK Cf cf := mul_nonneg hK (coarseMassK_nonneg Cf cf hCf)
  have hm := encounter_markov μ g hg (scTau N) r (U+Cf*scTau N) (K*coarseMassK Cf cf) hτ hr hV hM hmean
  rw [mul_assoc 16 K (coarseMassK Cf cf)]
  exact (measure_mono hsub).trans hm
end ChaosF.Proofs
