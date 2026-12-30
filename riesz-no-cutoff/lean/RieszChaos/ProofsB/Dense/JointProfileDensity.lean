module

public import RieszChaos.ProofsB.Dense.UniformProfileContinuity

/-! # Joint continuity of the exact evolved one-particle density -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/-- The uniform log metric is independent of the time and phase point. -/
theorem dense_evolved_log_modulus {A T : ℝ} {X : CbSmoothProfile→FixedDatumRaw}
    (hA : 0≤A) (hdata : ∀ u∈profileOA A,IsSmoothFixedDatum T (X u))
    (hinit : ∀ u∈profileOA A,fixedDatumInitial (X u)=normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X)
    {u v : CbSmoothProfile} (hu : u∈profileOA A) (hv : v∈profileOA A)
    {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) :
    |Real.log (fixedDatumProfile (X u) t z)-Real.log (fixedDatumProfile (X v) t z)|
      ≤ 4*cbSmoothSeminorm 0 (u-v) := by
  have hx := (hdata u hu).toFinite 1
  have hy := (hdata v hv).toFinite 1
  let d := cbSmoothSeminorm 0 (u-v)
  have hi (q : Phase) :
      |Real.log (fixedDatumProfile (X u) 0 q)-Real.log (fixedDatumProfile (X v) 0 q)|≤2*d := by
    rw [hx.initial_eq,hy.initial_eq,hinit u hu,hinit v hv]
    exact dense_initial_log_modulus u v q
  have hLip (q p : Phase) :
      |Real.log (fixedDatumProfile (X v) 0 q)-Real.log (fixedDatumProfile (X v) 0 p)|
      ≤ (2+A)*‖q-p‖ := by
    rw [hy.initial_eq,hinit v hv]
    exact dense_initial_log_lipschitz hv q p
  have hfinite := dense_vlasov_finite_log_distance hx hy (B.hFrame u hu) (B.hFrame v hv)
    B.C (2*d) (2+A) B.hC (by linarith) (B.field u hu) (B.field v hv) hi hLip
  exact (dense_vlasov_log_stability hx hy (B.hFrame u hu) B.R B.Q (2*d) B.hR B.hQ
    B.timeSmall (B.density u hu) (B.density v hv) (B.score v hv) hi ⟨_,hfinite⟩ t ht z).trans_eq
      (by dsimp [d]; ring)

/-- Joint continuity on the actual strip and profile ball even though
the full Fréchet space of bounded smooth functions need not be
second countable. -/
theorem dense_joint_profile_density {A T : ℝ} {X : CbSmoothProfile→FixedDatumRaw}
    (hA : 0≤A) (hdata : ∀ u∈profileOA A,IsSmoothFixedDatum T (X u))
    (hinit : ∀ u∈profileOA A,fixedDatumInitial (X u)=normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X) :
    Continuous (fun p : profileOA A × (fixedTimeInterval T × Phase) =>
      fixedDatumProfile (X p.1) p.2.1 p.2.2) := by
  let L (p : profileOA A × (fixedTimeInterval T × Phase)) :=
    Real.log (fixedDatumProfile (X p.1) p.2.1 p.2.2)
  have hL : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro p
    let l (q : fixedTimeInterval T × Phase) := Real.log (fixedDatumProfile (X p.1) q.1 q.2)
    have hl : Continuous l := by
      apply Continuous.log
      · exact (hdata p.1 p.1.2).classical.contDiffOn.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)
          (fun q=>⟨q.1.2,mem_univ _⟩)
      · exact fun q=>((hdata p.1 p.1.2).positive q.1 q.1.2 q.2).ne'
    have ht : Tendsto (fun q : profileOA A×(fixedTimeInterval T×Phase)=>
        cbSmoothSeminorm 0 ((q.1:CbSmoothProfile)-p.1)) (𝓝 p) (𝓝 0) := by
      have hc : Continuous (fun q : profileOA A×(fixedTimeInterval T×Phase)=>
          (q.1:CbSmoothProfile)-p.1) :=
        (continuous_subtype_val.comp continuous_fst).sub continuous_const
      have h := ((cbSmoothSeminorm_continuous 0).comp hc).continuousAt (x:=p)
      change Tendsto ((cbSmoothSeminorm 0) ∘ (fun q : profileOA A×(fixedTimeInterval T×Phase)=>
        (q.1:CbSmoothProfile)-p.1)) (𝓝 p) (𝓝 0)
      simpa only [Function.comp_apply,sub_self,cbSmoothSeminorm_zero] using h.tendsto
    have ht' : Tendsto (fun q : profileOA A×(fixedTimeInterval T×Phase)=>|l q.2-l p.2|)
        (𝓝 p) (𝓝 0) := by
      have h : Continuous (fun q : profileOA A×(fixedTimeInterval T×Phase)=>|l q.2-l p.2|) :=
        ((hl.comp continuous_snd).sub continuous_const).abs
      simpa using (h.continuousAt (x:=p)).tendsto
    have ht'' : Tendsto (fun q : profileOA A×(fixedTimeInterval T×Phase)=>
        4*cbSmoothSeminorm 0 ((q.1:CbSmoothProfile)-p.1)+|l q.2-l p.2|) (𝓝 p) (𝓝 0) := by
      have h4 : Tendsto (fun _ : profileOA A×(fixedTimeInterval T×Phase)=>(4:ℝ)) (𝓝 p) (𝓝 4) := tendsto_const_nhds
      simpa using (h4.mul ht).add ht'
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun q=>abs_nonneg _)
      (Eventually.of_forall fun q=>?_ ) ht''
    have hgap := dense_evolved_log_modulus hA hdata hinit B q.1.2 p.1.2 q.2.1.2 q.2.2
    exact (abs_sub_le (L q) (l q.2) (L p)).trans (add_le_add hgap le_rfl)
  convert Real.continuous_exp.comp hL using 1
  funext p
  exact (Real.exp_log ((hdata p.1 p.1.2).positive p.2.1 p.2.1.2 p.2.2)).symm

end RieszChaos.ProofsB
