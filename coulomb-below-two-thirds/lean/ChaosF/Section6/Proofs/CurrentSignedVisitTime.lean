module
public import ChaosF.Section6.Proofs.CoarseJcap
public import ChaosF.Section6.Proofs.CurrentInputs
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped ENNReal

/-- A coarse visit restricted to the current interval has speed-weighted
occupation at most 56R. This includes extremely slow speeds; no lower
bound on instantaneous relative velocity is needed. -/
theorem current_signed_visit_time_cap {N : ℕ} (F : Pred) (L : Restart N)
    (Zh : Config N) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) (hsmall : Cf*scTau N^2≤1/8) :
    let w := fun t=>if ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N then min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0
    IntegrableOn w (Icc L.I.a L.I.b) ∧ (∫ t in Icc L.I.a L.I.b,w t)≤56*scRf N := by
  intro w
  let R := scRf N
  have hr : 0<R := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  let J := {t∈Icc L.I.a L.I.b | ‖(F.rel L.I.a Zh i j t).1‖≤7*R}
  let J' := {t∈F.hor N | ‖(F.rel L.I.a Zh i j t).1‖≤7*R}
  let v := ‖(F.rel L.I.a Zh i j F.α).2‖
  have hv : 0≤v := norm_nonneg _
  have htime : Icc L.I.a L.I.b⊆F.hor N := by
    intro t ht
    exact ⟨hL.start.trans ht.1,by linarith [ht.2,hL.suffix,hL.stop,hF.ok.length]⟩
  have hJJ : J⊆J' := fun _ ht=>⟨htime ht.1,ht.2⟩
  have hT (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈Icc 0 F.E.T :=
    ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hJm : MeasurableSet J := by
    have h := ((xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp ((measurable_const (a:=Zh)).prodMk (measurable_id : Measurable (id : ℝ→ℝ)))).fst.norm
    have he : J=Icc L.I.a L.I.b∩{t | ‖(xvRel (F:=F) L.I.a i j (Zh,t)).1‖≤7*R} := by
      ext t
      constructor
      · intro ht
        refine ⟨ht.1,?_⟩
        change ‖(xvRel (F:=F) L.I.a i j (Zh,t)).1‖≤7*R
        rw [xv_rel_eq L.I.a i j (Zh,t) (hT t ht.1)]
        exact ht.2
      · intro ht
        refine ⟨ht.1,?_⟩
        have hh := ht.2
        change ‖(xvRel (F:=F) L.I.a i j (Zh,t)).1‖≤7*R at hh
        rw [xv_rel_eq L.I.a i j (Zh,t) (hT t ht.1)] at hh
        exact hh
    rw [he]
    exact measurableSet_Icc.inter (measurableSet_le h measurable_const)
  have hJfin : volume J≠⊤ := ((measure_mono (show J⊆Icc L.I.a L.I.b from fun _ ht=>ht.1)).trans_lt measure_Icc_lt_top).ne
  have hJ'fin : volume J'≠⊤ := ((measure_mono (show J'⊆F.hor N from fun _ ht=>ht.1)).trans_lt measure_Icc_lt_top).ne
  have hvisit := coarse_ref_visit L.I.a Zh P Bs T pad Cf cf hF hpad hsmall i j (7*R) (by positivity)
  have hd : v*(volume J').toReal≤8*(7*R) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvisit
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hv,ENNReal.toReal_ofReal (by positivity : 0≤8*(7*R))] at h
  have hmeas : IntegrableOn (J.indicator (fun _=>min 1 v)) (Icc L.I.a L.I.b) := by
    apply IntegrableOn.indicator _ hJm
    exact integrableOn_const (C:=min 1 v) measure_Icc_lt_top.ne
  have hEq (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : w t=J.indicator (fun _=>min 1 v) t := by
    by_cases hh : ‖(F.rel L.I.a Zh i j t).1‖≤7*R
    · rw [indicator_of_mem (show t∈J from ⟨ht,hh⟩)]
      unfold w v
      exact if_pos hh
    · rw [indicator_of_notMem (show t∉J from fun h=>hh h.2)]
      unfold w
      exact if_neg hh
  refine ⟨hmeas.congr_fun (fun t ht=>(hEq t ht).symm) measurableSet_Icc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc hEq,integral_indicator hJm,Measure.restrict_restrict hJm,
    inter_eq_left.mpr (show J⊆Icc L.I.a L.I.b from fun _ ht=>ht.1),setIntegral_const,smul_eq_mul]
  change (volume J).toReal*min 1 v≤56*R
  calc
    _ ≤ (volume J).toReal*v := mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
    _ ≤ (volume J').toReal*v := mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono hJ'fin (measure_mono hJJ)) hv
    _ ≤ _ := by nlinarith only [hd]

end ChaosF.Proofs
