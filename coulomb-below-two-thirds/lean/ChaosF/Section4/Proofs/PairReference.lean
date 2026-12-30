module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.RatioVelocity
public import ChaosF.Section4.Proofs.PairFarIntegral
public import ChaosF.Section4.StepDefs
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The minimum defining the price is attained, and the actual
issuing relative velocity is stable on the shortened reference step. -/
theorem pair_reference_geometry {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N)
    (hh : 0<I.h) (hh1 : I.h≤1) (hsm1 : Cf*I.h≤1/16) (hsm2 : Cf*I.h^2≤1/16)
    (back : Bool) (z z' : Phase) :
    let X := fun s=>(I.path E back s z).1-(I.path E back s z').1
    let V := fun s=>(I.path E back s z).2-(I.path E back s z').2
    let ρ := fun s=>max (E.ε N) ‖X s‖
    let r := I.pr E back z z'
    let u := I.pu E back z z'
    0<r ∧ E.ε N≤r ∧ 0<u ∧ ContinuousOn ρ (Icc I.a I.b) ∧
    (∀ t∈Icc I.a I.b,r≤ρ t) ∧
    (∃ t₀∈Icc I.a I.b,r=ρ t₀ ∧ ∀ t∈Icc I.a I.b,|t-t₀|≤4*ρ t/u) ∧
    (∀ t∈Icc I.a I.b,HasDerivAt X (V t) t) ∧ ContinuousOn V (Icc I.a I.b) ∧
    (∀ t∈Icc I.a I.b,‖V t-(z.2-z'.2)‖≤u/4) := by
  intro X V ρ r u
  let F := fun s=>RepulsiveChaos.E E.f s (I.path E back s z).1-RepulsiveChaos.E E.f s (I.path E back s z').1
  let s := I.from' back
  have hs : s∈Icc I.a I.b := by cases back <;> simp [s,Step.from',ht.order]
  have hwin (t : ℝ) (ht' : t∈Icc I.a I.b) : t∈paddedWindow E.T pad :=
    ⟨by linarith [ht.start,ht'.1,hE.data.pad_pos],by linarith [ht.stop,ht'.2,hE.data.pad_pos]⟩
  have hXd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt X (V v) v :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin s hs) v (hwin v hv) z)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin s hs) v (hwin v hv) z'))
  have hVd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt V (F v) v :=
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin s hs) v (hwin v hv) z)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hE.flow.deriv s (hwin s hs) v (hwin v hv) z'))
  have hF (v : ℝ) (hv : v∈Icc I.a I.b) : ‖F v‖≤Cf*‖X v‖ :=
    (dns_reference_field_lip hE.data v (hwin v hv)).norm_sub_le _ _
  have hV0 : V s=z.2-z'.2 := by unfold V Step.path s; rw [hE.flow.self _ (hwin s hs),hE.flow.self _ (hwin s hs)]
  have hXc : ContinuousOn X (Icc I.a I.b) := fun t ht=>(hXd t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc I.a I.b) := fun t ht=>(hVd t ht).continuousAt.continuousWithinAt
  have hρc : ContinuousOn ρ (Icc I.a I.b) := continuousOn_const.sup' hXc.norm
  obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨I.a,le_rfl,ht.order⟩ hρc
  have hleast : IsLeast (ρ '' Icc I.a I.b) (ρ t₀) := ⟨⟨t₀,ht₀,rfl⟩,fun t ht=>by obtain ⟨v,hv,rfl⟩ := ht; exact hmin hv⟩
  have heq : r=ρ t₀ := hleast.csInf_eq
  have hε : 0<E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hεr : E.ε N≤r := by rw [heq]; exact le_max_left _ _
  have hr := hε.trans_le hεr
  have hmin' (t : ℝ) (ht' : t∈Icc I.a I.b) : r≤ρ t := by rw [heq]; exact hmin ht'
  have hU : r/I.h≤u := le_max_right _ _
  have hu : 0<u := (div_pos hr hh).trans_le hU
  have hvel : ‖V s‖≤u := by rw [hV0]; exact le_max_left _ _
  have hru : r≤u := ((div_le_iff₀ hh).1 hU).trans (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hh1)])
  have hpos : ‖X t₀‖≤r := by rw [heq]; exact le_max_right _ _
  have hsm₁ := (mul_le_mul_of_nonneg_left ht.length hE.data.C_pos.le).trans hsm1
  have hsm₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ht.order) ht.length 2) hE.data.C_pos.le).trans hsm2
  have hstab := ratio_velocity_stability (X:=X) (V:=V) (F:=F) Cf r u hs ht₀ hE.data.C_pos.le hsm₁ hsm₂ hr.le hu hru hXd hVd hF hpos hvel
  have hstab' (v : ℝ) (hv : v∈Icc I.a I.b) : ‖V v-(z.2-z'.2)‖≤u/4 := by rw [←hV0]; exact hstab v hv
  refine ⟨hr,hεr,hu,hρc,hmin',⟨t₀,ht₀,heq,?_⟩,hXd,hVc,hstab'⟩
  intro t ht'
  by_cases hslow : ‖z.2-z'.2‖≤r/I.h
  · have hu' : u=r/I.h := max_eq_right hslow
    apply (le_div_iff₀ hu).2
    have hlen : |t-t₀|≤I.h := (abs_le.mpr ⟨by linarith [ht'.1,ht₀.2,ht.length],by linarith [ht'.2,ht₀.1,ht.length]⟩)
    have he := mul_le_mul_of_nonneg_right hlen hu.le
    rw [hu'] at he
    have he' : I.h*(r/I.h)=r := by field_simp
    rw [he'] at he
    rw [hu']
    linarith [hmin' t ht',show 0≤ρ t from hr.le.trans (hmin' t ht')]
  · have hu' : u=‖z.2-z'.2‖ := max_eq_left (le_of_not_ge hslow)
    let e := u⁻¹ • (z.2-z'.2)
    have he : ‖e‖=1 := by unfold e; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),←hu',inv_mul_cancel₀ hu.ne']
    let g := fun v=>inner ℝ (X v) e
    let g' := fun v=>inner ℝ (V v) e
    have hgd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt g (g' v) v := by
      simpa only [g,g',inner_zero_right,zero_add] using HasDerivAt.inner ℝ (hXd v hv) (hasDerivAt_const v e)
    have hgl (v : ℝ) (hv : v∈Icc I.a I.b) : u/2≤g' v := by
      have hb := abs_real_inner_le_norm (V v-(z.2-z'.2)) e
      rw [he,mul_one,inner_sub_left] at hb
      have hvv : inner ℝ (z.2-z'.2) e=u := by unfold e; rw [real_inner_smul_right,real_inner_self_eq_norm_sq,←hu']; field_simp
      unfold g'
      linarith [neg_abs_le (inner ℝ (V v) e-inner ℝ (z.2-z'.2) e),hstab' v hv]
    let k := fun t=>g t-u/2*t
    have hkd (v : ℝ) (hv : v∈Icc I.a I.b) : HasDerivAt k (g' v-u/2) v :=
      (hgd v hv).sub (by simpa only [id_eq,mul_one] using ((hasDerivAt_id v).const_mul (u/2)))
    have hmon := monotoneOn_of_deriv_nonneg (convex_Icc I.a I.b)
      (fun v hv=>(hkd v hv).continuousAt.continuousWithinAt)
      (fun v hv=>(hkd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      (fun v hv=>by rw [(hkd v (interior_subset hv)).deriv]; exact sub_nonneg.mpr (hgl v (interior_subset hv)))
    have hgp (v : ℝ) : |g v|≤‖X v‖ := by unfold g; simpa only [he,mul_one] using abs_real_inner_le_norm (X v) e
    have hbound : u/2*|t-t₀|≤‖X t‖+‖X t₀‖ := by
      rcases le_total t₀ t with h|h
      · have hh := hmon ht₀ ht' h
        unfold k at hh
        rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hgp t,hgp t₀,le_abs_self (g t),neg_abs_le (g t₀)]
      · have hh := hmon ht' ht₀ h
        unfold k at hh
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hgp t,hgp t₀,le_abs_self (g t₀),neg_abs_le (g t)]
    have hρX : ‖X t‖≤ρ t := le_max_right _ _
    apply (le_div_iff₀ hu).2
    nlinarith only [hbound,hρX,hpos,hmin' t ht']

end ChaosF.Proofs
