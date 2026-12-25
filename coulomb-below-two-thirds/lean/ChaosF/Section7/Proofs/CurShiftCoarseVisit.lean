module
public import ChaosF.Section6.Proofs.CoarseEncounter
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Coarse encounter restricted to the actual current step, not the
longer averaging horizon. The speed restriction is imposed on both
launch marks. -/
noncomputable def curCoarseVisit (F : Pred) {N : ℕ} (L : Restart N) (r U Cf : ℝ) (z z' : Phase) : Prop :=
  ‖z.2‖≤U ∧ ‖z'.2‖≤U ∧
    (if L.I.a=L.I.b then ‖z.1-z'.1‖≤r else
    ENNReal.ofReal (min ((L.I.b-L.I.a)/2) (r/(2*(U+Cf*(L.I.b-L.I.a)))))≤
      volume {t∈Icc L.I.a L.I.b | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖≤2*r})

theorem cur_coarse_visit_of_hit {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (r U : ℝ) (hr : 0<r) (hU : 0<U) (z z' : Phase)
    (hz : ‖z.2‖≤U) (hz' : ‖z'.2‖≤U) (t : ℝ) (ht : t∈Icc L.I.a L.I.b)
    (hit : ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖≤r) :
    curCoarseVisit F L r U Cf z z' := by
  have hlen : L.I.a+(L.I.b-L.I.a)=L.I.b := by ring
  have hwin : Icc L.I.a (L.I.a+(L.I.b-L.I.a))⊆paddedWindow F.E.T pad := by
    intro u hu
    rw [hlen] at hu
    exact ⟨by linarith [hF.ok.start,hL.start,hu.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,hL.suffix,hL.stop,hu.2,hF.env.data.pad_pos]⟩
  refine ⟨hz,hz',?_⟩
  by_cases he : L.I.a=L.I.b
  · rw [if_pos he]
    have ht' : t=L.I.a := le_antisymm (ht.2.trans_eq he.symm) ht.1
    have ha := hwin (show L.I.a∈Icc L.I.a (L.I.a+(L.I.b-L.I.a)) from ⟨le_rfl,by linarith [hL.order]⟩)
    simpa only [ht',hF.env.flow.self _ ha] using hit
  rw [if_neg he]
  have hτ : 0<L.I.b-L.I.a := sub_pos.mpr (lt_of_le_of_ne hL.order he)
  have H := coarse_ref_hit_occupation hF.env.data hF.env.flow
    (α:=L.I.a) (τ:=L.I.b-L.I.a) (s:=L.I.a) ⟨le_rfl,by linarith⟩ hτ hwin z z' r U hr hU hz hz'
    t (by rwa [hlen]) hit
  rwa [hlen] at H

theorem cur_coarse_visit_time_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (r : ℝ) :
    Measurable (fun p : Phase×Phase=>volume {t∈Icc L.I.a L.I.b |
      ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a p.2).1‖≤2*r}) := by
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  let k := fun t : ℝ=>min L.I.b (max L.I.a t)
  have hk (t : ℝ) : k t∈Icc L.I.a L.I.b := ⟨le_min hL.order (le_max_left _ _),min_le_left _ _⟩
  have hk' (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : k t=t := by simp [k,max_eq_right ht.1,min_eq_right ht.2]
  let path := fun p : ℝ×Phase=>F.E.φ (k p.1) L.I.a p.2
  have hpc : Continuous path := continuousOn_univ.mp
    (hF.env.flow.joint_continuous.comp
      (((continuous_const.min (continuous_const.max continuous_fst)).prodMk
      (continuous_const.prodMk continuous_snd)).continuousOn)
      (fun p _=>⟨hwin _ (hk _),hwin _ ⟨le_rfl,hL.order⟩,mem_univ _⟩))
  let V := fun p : Phase×Phase=>{t∈Icc L.I.a L.I.b | ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a p.2).1‖≤2*r}
  let d := fun p : (Phase×Phase)×ℝ=>‖(path (p.2,p.1.1)).1-(path (p.2,p.1.2)).1‖
  have hd : Measurable d := ((hpc.measurable.comp (measurable_snd.prodMk measurable_fst.fst)).fst.sub
    (hpc.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).fst).norm
  have hV : MeasurableSet {p : (Phase×Phase)×ℝ | p.2∈V p.1} := by
    have he : {p : (Phase×Phase)×ℝ | p.2∈V p.1}=Prod.snd ⁻¹' Icc L.I.a L.I.b ∩ {p | d p≤2*r} := by
      ext p
      constructor
      · rintro ⟨ht,hx⟩
        refine ⟨ht,?_⟩
        change d p≤2*r
        simpa only [d,path,hk' p.2 ht] using hx
      · rintro ⟨ht,hx⟩
        refine ⟨ht,?_⟩
        change d p≤2*r at hx
        simpa only [d,path,hk' p.2 ht] using hx
    rw [he]
    exact (measurable_snd measurableSet_Icc).inter (measurableSet_le hd measurable_const)
  have he : (fun p : Phase×Phase=>volume (V p))=fun p=>∫⁻ t,
      ({q : (Phase×Phase)×ℝ | q.2∈V q.1}).indicator (1 : ((Phase×Phase)×ℝ)→ℝ≥0∞) (p,t) := by
    funext p
    have hm : MeasurableSet (V p) := (measurable_const.prodMk measurable_id) hV
    rw [←lintegral_indicator_one hm]
    apply lintegral_congr
    intro t
    by_cases hh : t∈V p <;> simp [hh]
  change Measurable (fun p=>volume (V p))
  rw [he]
  exact (measurable_const.indicator hV).lintegral_prod_right'

theorem cur_coarse_visit_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (r U : ℝ) : MeasurableSet {p : Phase×Phase | curCoarseVisit F L r U Cf p.1 p.2} := by
  unfold curCoarseVisit
  split_ifs with he
  · exact (measurableSet_le measurable_fst.snd.norm measurable_const).inter
      ((measurableSet_le measurable_snd.snd.norm measurable_const).inter
        (measurableSet_le (measurable_fst.fst.sub measurable_snd.fst).norm measurable_const))
  exact (measurableSet_le measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_le measurable_snd.snd.norm measurable_const).inter
      (measurableSet_le measurable_const (cur_coarse_visit_time_meas L P Bs T pad Cf cf Λ hF hL r)))

private theorem cur_encounter_markov {α : Type*} [MeasurableSpace α] (μ : Measure α)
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

private theorem cur_encounter_length (M τ h r U C : ℝ) (hM : 0≤M) (hτ : 0≤τ) (hτh : τ≤h)
    (hr : 0≤r) (hU : 0≤U) (hC : 0≤C) :
    16*M*(r^3+τ*r^2*(U+C*τ))≤16*M*(r^3+h*r^2*(U+C*h)) := by
  have hh : 0≤h := hτ.trans hτh
  gcongr

private theorem cur_encounter_zero (M h r U C : ℝ) (hM : 0≤M) (hh : 0≤h)
    (hr : 0≤r) (hU : 0≤U) (hC : 0≤C) :
    M*r^3≤16*M*(r^3+h*r^2*(U+C*h)) := by
  nlinarith [mul_nonneg hM (pow_nonneg hr 3),mul_nonneg hM (show 0≤h*r^2*(U+C*h) by positivity)]

set_option maxHeartbeats 750000 in
private theorem cur_coarse_visit_prob_eq {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (r U : ℝ) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • markLaw F.E.f L.I.a) (z : Phase) (he : L.I.a=L.I.b) :
    μ {z' | curCoarseVisit F L r U Cf z z'}≤
      ENNReal.ofReal (16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))) := by
  have hlen : L.I.a+(L.I.b-L.I.a)=L.I.b := by ring
  have hwin : Icc L.I.a (L.I.a+(L.I.b-L.I.a))⊆paddedWindow F.E.T pad := by
    intro u hu
    rw [hlen] at hu
    exact ⟨by linarith [hF.ok.start,hL.start,hu.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,hL.suffix,hL.stop,hu.2,hF.env.data.pad_pos]⟩
  have ha := hwin (show L.I.a∈Icc L.I.a (L.I.a+(L.I.b-L.I.a)) from ⟨le_rfl,by linarith [hL.order]⟩)
  have hCf := hF.env.data.C_pos.le
  have hM : 0≤K*coarseMassK Cf cf := mul_nonneg hK (coarseMassK_nonneg Cf cf hCf)
  have huv : 0≤U+Cf*L.I.h := by positivity
  have hs : {z' | curCoarseVisit F L r U Cf z z'} ⊆ {z' | ‖(F.E.φ L.I.a L.I.a z).1-(F.E.φ L.I.a L.I.a z').1‖≤r} := by
    intro z' hz'
    have h := hz'.2.2
    rw [if_pos he] at h
    simpa only [mem_setOf_eq,hF.env.flow.self _ ha] using h
  have H := coarse_one_mass hF.env.data hF.env.flow (s:=L.I.a) (t:=L.I.a) ha ha μ K hK hμ (F.E.φ L.I.a L.I.a z).1 r hr
  refine (measure_mono hs).trans (H.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc 16 K (coarseMassK Cf cf)]
  exact cur_encounter_zero (K*coarseMassK Cf cf) L.I.h r U Cf hM hh.le hr.le hU.le hCf

set_option maxHeartbeats 750000 in
private theorem cur_coarse_visit_mean {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (r : ℝ) (hr : 0<r) (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • markLaw F.E.f L.I.a) (z : Phase) :
    (∫⁻ z',volume {t∈Icc L.I.a L.I.b | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖≤2*r} ∂μ)≤
      ENNReal.ofReal (K*coarseMassK Cf cf*(L.I.b-L.I.a)*(2*r)^3) := by
  have hl : L.I.a+(L.I.b-L.I.a)=L.I.b := by ring
  have hw : Icc L.I.a (L.I.a+(L.I.b-L.I.a))⊆paddedWindow F.E.T pad := by
    intro u hu
    rw [hl] at hu
    exact ⟨by linarith [hF.ok.start,hL.start,hu.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,hL.suffix,hL.stop,hu.2,hF.env.data.pad_pos]⟩
  have ha := hw (show L.I.a∈Icc L.I.a (L.I.a+(L.I.b-L.I.a)) from ⟨le_rfl,by linarith [hL.order]⟩)
  have H := coarse_ref_occupation hF.env.data hF.env.flow (s:=L.I.a) (α:=L.I.a) (τ:=L.I.b-L.I.a)
    ha (sub_nonneg.mpr hL.order) hw μ K hK hμ z (2*r) (by positivity)
  simpa only [hl] using H

set_option maxHeartbeats 750000 in
private theorem cur_coarse_visit_prob_lt {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (r U : ℝ) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • markLaw F.E.f L.I.a) (z : Phase) (he : L.I.a<L.I.b) :
    μ {z' | curCoarseVisit F L r U Cf z z'}≤
      ENNReal.ofReal (16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))) := by
  have hCf := hF.env.data.C_pos.le
  have hM : 0≤K*coarseMassK Cf cf := mul_nonneg hK (coarseMassK_nonneg Cf cf hCf)
  have huv : 0≤U+Cf*L.I.h := by positivity
  let τ := L.I.b-L.I.a
  have hτ : 0<τ := sub_pos.mpr he
  have hτh : τ≤L.I.h := hL.len
  let g := fun z' : Phase=>volume {t∈Icc L.I.a L.I.b | ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1‖≤2*r}
  have hpair : Measurable (fun z' : Phase=>(z,z')) := measurable_const.prodMk measurable_id
  have hg : Measurable g := by
    change Measurable ((fun p : Phase×Phase=>volume {t∈Icc L.I.a L.I.b | ‖(F.E.φ t L.I.a p.1).1-(F.E.φ t L.I.a p.2).1‖≤2*r}) ∘ (fun z'=> (z,z')))
    exact (cur_coarse_visit_time_meas L P Bs T pad Cf cf Λ hF hL r).comp hpair
  have hmean : (∫⁻ z',g z' ∂μ)≤ENNReal.ofReal ((K*coarseMassK Cf cf)*τ*(2*r)^3) :=
    cur_coarse_visit_mean L P Bs T pad Cf cf Λ hF hL r hr μ K hK hμ z
  let V := U+Cf*τ
  have hV : 0<V := add_pos_of_pos_of_nonneg hU (mul_nonneg hCf hτ.le)
  let δ := min (τ/2) (r/(2*V))
  have hδ : 0<δ := lt_min (half_pos hτ) (by positivity)
  have hsub : {z' | curCoarseVisit F L r U Cf z z'}⊆{z' | ENNReal.ofReal δ≤g z'} :=
    by
      intro z' hz'
      have h := hz'.2.2
      rw [if_neg he.ne] at h
      exact h
  have H := cur_encounter_markov μ g hg τ r V (K*coarseMassK Cf cf) hτ hr hV hM hmean
  have H' := (measure_mono hsub).trans H
  refine H'.trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc 16 K (coarseMassK Cf cf)]
  exact cur_encounter_length (K*coarseMassK Cf cf) τ L.I.h r U Cf hM hτ.le hτh hr.le hU.le hCf

set_option maxHeartbeats 750000 in
theorem cur_coarse_visit_prob {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (r U : ℝ) (hr : 0<r) (hU : 0<U)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • markLaw F.E.f L.I.a) (z : Phase) :
    μ {z' | curCoarseVisit F L r U Cf z z'}≤
      ENNReal.ofReal (16*K*coarseMassK Cf cf*(r^3+L.I.h*r^2*(U+Cf*L.I.h))) := by
  by_cases he : L.I.a=L.I.b
  · exact cur_coarse_visit_prob_eq L P Bs T pad Cf cf Λ hF hL hh r U hr hU μ K hK hμ z he
  · exact cur_coarse_visit_prob_lt L P Bs T pad Cf cf Λ hF hL hh r U hr hU μ K hK hμ z (lt_of_le_of_ne hL.order he)

end ChaosF.Proofs
