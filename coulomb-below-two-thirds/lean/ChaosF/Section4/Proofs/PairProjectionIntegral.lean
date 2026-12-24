module
public import ChaosF.Section4.Proofs.PairKernelSecant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped Interval RealInnerProductSpace

/-- A compactly supported integrable square-root singularity. -/
noncomputable def pairInnerProfile (ε t : ℝ) : ℝ :=
    (Icc (-2*ε) (2*ε)).indicator (fun t=>Real.sqrt ε*|t|^(-1/2:ℝ)) t

theorem pair_inner_profile_integral (ε : ℝ) (hε : 0<ε) :
    Integrable (pairInnerProfile ε) ∧ (∀ t,0≤pairInnerProfile ε t) ∧
      (∫ t,pairInnerProfile ε t)≤6*ε := by
  let f := fun t : ℝ=>|t|^(-1/2:ℝ)
  have hn (t : ℝ) : 0≤f t := Real.rpow_nonneg (abs_nonneg _) _
  have hpos : IntervalIntegrable f volume 0 (2*ε) := by
    apply (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=2*ε) (r:=(-1/2:ℝ)) (by norm_num)).congr
    intro t ht
    rw [uIoc_of_le (by positivity : 0≤2*ε)] at ht
    simp only [f,abs_of_nonneg ht.1.le]
  have hneg : IntervalIntegrable f volume (-2*ε) 0 := by
    rw [IntervalIntegrable.iff_comp_neg,neg_zero,show -(-2*ε)=2*ε by ring]
    exact hpos.symm.congr (fun t _=>by simp [f])
  have hI := hneg.trans hpos
  have hI' : IntegrableOn f (Icc (-2*ε) (2*ε)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,←intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hI
  have hg : Integrable (pairInnerProfile ε) := by
    unfold pairInnerProfile
    rw [integrable_indicator_iff measurableSet_Icc]
    exact hI'.const_mul _
  refine ⟨hg,fun t=>by
    unfold pairInnerProfile
    by_cases ht : t∈Icc (-2*ε) (2*ε)
    · rw [indicator_of_mem ht]; positivity
    · rw [indicator_of_notMem ht],?_⟩
  have hepos : (∫ t in (0:ℝ)..2*ε,f t)=2*Real.sqrt (2*ε) := by
    calc
      _ = ∫ t in (0:ℝ)..2*ε,t^(-1/2:ℝ) := by
        apply intervalIntegral.integral_congr; intro t ht
        rw [uIcc_of_le (by positivity : 0≤2*ε)] at ht
        simp [f,abs_of_nonneg ht.1]
      _ = _ := by rw [integral_rpow (Or.inl (by norm_num))]; norm_num [Real.sqrt_eq_rpow]; ring
  have heneg : (∫ t in (-2*ε)..0,f t)=∫ t in (0:ℝ)..2*ε,f t := by
    have he : (∫ t in (-2*ε)..0,f (-t))=∫ t in (0:ℝ)..2*ε,f t := by
      simpa only [neg_zero,show -(-2*ε)=2*ε by ring] using (intervalIntegral.integral_comp_neg (a:=-2*ε) (b:=(0:ℝ)) (f:=f))
    simpa only [f,abs_neg] using he
  unfold pairInnerProfile
  rw [integral_indicator measurableSet_Icc,integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -2*ε≤2*ε),
    ←intervalIntegral.integral_add_adjacent_intervals hneg hpos,heneg,hepos]
  have hsq : Real.sqrt (2*ε)=Real.sqrt 2*Real.sqrt ε := Real.sqrt_mul (by norm_num) _
  have h2 : Real.sqrt 2≤3/2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  rw [hsq]
  calc
    _ = 4*Real.sqrt 2*(Real.sqrt ε)^2 := by ring
    _ = 4*Real.sqrt 2*ε := by rw [Real.sq_sqrt hε.le]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h2 hε.le]

/-- Monotone unit-direction projection gives an integrable
majorant of the singular part, with integral O(ε/u). -/
theorem pair_projection_majorant {X V : ℝ→Pos} {a b : ℝ}
    (hab : a≤b) (ε : ℝ) (hε : 0<ε) (v : Pos) (hv : 0<‖v‖)
    (hX : ∀ t∈Icc a b,HasDerivAt X (V t) t)
    (hV : ContinuousOn V (Icc a b))
    (hclose : ∀ t∈Icc a b,‖V t-v‖≤‖v‖/4) :
    ∃ G : ℝ→ℝ, IntervalIntegrable G volume a b ∧
      (∀ t∈Icc a b,0≤G t) ∧ (∫ t in a..b,G t)≤12*ε/‖v‖ ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), X t≠0 ∧
        (‖X t‖≤2*ε → Real.sqrt (ε/‖X t‖)≤G t) := by
  let w := ‖v‖
  let u := w⁻¹ • v
  have hu : ‖u‖=1 := by unfold u; rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
  let f := fun t=>inner ℝ (X t) u
  let f' := fun t=>inner ℝ (V t) u
  have hfd (t : ℝ) (ht : t∈Icc a b) : HasDerivAt f (f' t) t := by
    simpa only [inner_zero_right,zero_add,f,f'] using HasDerivAt.inner ℝ (hX t ht) (hasDerivAt_const t u)
  have hfc : ContinuousOn f (Icc a b) := fun t ht=>(hfd t ht).continuousAt.continuousWithinAt
  have hfl (t : ℝ) (ht : t∈Icc a b) : w/2≤f' t := by
    have hh := abs_real_inner_le_norm (V t-v) u
    rw [hu,mul_one,inner_sub_left] at hh
    have h₁ := neg_abs_le (inner ℝ (V t) u-inner ℝ v u)
    have he : inner ℝ v u=w := by
      unfold u
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      change w⁻¹*w^2=w
      field_simp
    unfold f'
    linarith [hh,h₁,hclose t ht,he]
  have hfmono : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hfc
    intro t ht
    rw [(hfd t (interior_subset ht)).deriv]
    exact (half_pos hv).trans_le (hfl t (interior_subset ht))
  have hfAB : f a≤f b := hfmono.monotoneOn ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  let g := pairInnerProfile ε
  obtain ⟨hg,hgn,hgb⟩ := pair_inner_profile_integral ε hε
  have hgi : IntervalIntegrable g volume (f a) (f b) := hg.intervalIntegrable
  have hfc' : ContinuousOn f (uIcc a b) := by simpa only [uIcc_of_le hab] using hfc
  have hfd' (t : ℝ) (ht : t∈Ioo (min a b) (max a b)) : HasDerivAt f (f' t) t :=
    hfd t (by simpa only [min_eq_left hab,max_eq_right hab] using Ioo_subset_Icc_self ht)
  have hfl' (t : ℝ) (ht : t∈Ioo (min a b) (max a b)) : 0≤f' t :=
    (half_pos hv).le.trans (hfl t (by simpa only [min_eq_left hab,max_eq_right hab] using Ioo_subset_Icc_self ht))
  have hInt : IntervalIntegrable (fun t=>(g ∘ f) t*f' t) volume a b :=
    (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hfc' hfd' hfl').2 hgi
  let G := fun t=>2/w*((g ∘ f) t*f' t)
  refine ⟨G,hInt.const_mul _,fun t ht=>mul_nonneg (by positivity) (mul_nonneg (hgn _) ((half_pos hv).le.trans (hfl t ht))),?_,?_⟩
  · unfold G
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hfc' hfd' hfl',intervalIntegral.integral_of_le hfAB]
    have h := setIntegral_le_integral hg (ae_of_all _ hgn) (s:=Ioc (f a) (f b))
    refine (mul_le_mul_of_nonneg_left (h.trans hgb) (by positivity)).trans_eq ?_
    ring
  · let B := {t | t∈Icc a b ∧ f t=0}
    have hB : B.Subsingleton := by
      intro t ht s hs
      exact hfmono.injOn ht.1 hs.1 (ht.2.trans hs.2.symm)
    have hzero : volume B=0 := hB.measure_zero _
    have hae : ∀ᵐ t ∂volume, t∉B := by
      rwa [ae_iff,show {t | ¬t∉B}=B by ext; simp]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hae] with t ht hNot
    have ht' := Ioc_subset_Icc_self ht
    have hf0 : f t≠0 := fun he=>hNot ⟨ht',he⟩
    have hp : |f t|≤‖X t‖ := by unfold f; simpa only [hu,mul_one] using abs_real_inner_le_norm (X t) u
    have hpos : 0 < |f t| := abs_pos.mpr hf0
    refine ⟨norm_pos_iff.mp (hpos.trans_le hp),?_⟩
    intro hx
    have hmem : f t∈Icc (-2*ε) (2*ε) := by obtain ⟨h1,h2⟩ := abs_le.mp (hp.trans hx); exact ⟨by linarith,h2⟩
    have hg' : g (f t)=Real.sqrt (ε/|f t|) := by
      unfold g pairInnerProfile
      rw [indicator_of_mem hmem,neg_div,Real.rpow_neg hpos.le,←Real.sqrt_eq_rpow,Real.sqrt_div hε.le,div_eq_mul_inv]
    have hcomp : Real.sqrt (ε/‖X t‖)≤g (f t) := by
      rw [hg']
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hε.le hpos hp)
    have hfac : 1≤2/w*f' t := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ hv).2 (by linarith [hfl t ht'])
    exact hcomp.trans (by unfold G; calc
      _ = 1*g (f t) := by ring
      _ ≤ (2/w*f' t)*g (f t) := mul_le_mul_of_nonneg_right hfac (hgn _)
      _ = _ := by simp only [Function.comp_apply]; ring)
end ChaosF.Proofs
