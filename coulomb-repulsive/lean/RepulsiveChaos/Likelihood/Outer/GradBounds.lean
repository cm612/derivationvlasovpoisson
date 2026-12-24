module

public import RepulsiveChaos.Likelihood.Outer.A05Bounds
public import RepulsiveChaos.Likelihood.Outer.Defs

/-! A05: centered velocity-derivative estimates of the actual primitive. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem outer_avgTau_eventually (δ : ℝ) (hδ' : δ ≤ 1/100) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, avgTau δ N ≤ η := by
  have hlim : Tendsto (avgTau δ) atTop (𝓝 0) := by
    unfold avgTau
    have hpos : 0 < (1/6-δ/6:ℝ) := by linarith
    have he : (-1/6+δ/6 : ℝ) = -(1/6-δ/6) := by ring
    rw [he]
    exact (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  exact ⟨N₀,fun N hN => (hN₀ N hN).le⟩

theorem outer_logScale_one_le {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  unfold logScale
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hnlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
  linarith

set_option maxHeartbeats 300000 in
theorem middleGrad_bounds_proof (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t ∈ Icc 0 T,
      let g := middleGrad χ δ σ N f φ t
      Measurable (Function.uncurry g) ∧
      (∀ z z', ‖g z z'‖ ≤ C*logScale N^K*charge N*avgTau δ N/(radiusR δ N)^2) ∧
      (∀ z, Integrable (g z) (markLaw f t) ∧ (∫ z', g z z' ∂markLaw f t) = 0 ∧
        Integrable (fun z' => ‖g z' z‖) (markLaw f t) ∧
        (∫ z', ‖g z z'‖ ∂markLaw f t) + (∫ z', ‖g z' z‖ ∂markLaw f t) ≤
          C*logScale N^K*charge N*(avgTau δ N)^2) := by
  by_cases hC : 0 < Cdata
  swap
  · exact ⟨1,by norm_num,1,0,fun f hf => False.elim (hC hf.C_pos)⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1,by norm_num,1,0,fun f hf => False.elim (hp hf.pad_pos)⟩
  obtain ⟨Cv,τ₀,hCv,hτ₀,hvisit⟩ := characteristic_visit T pad Cdata cdata 2 (by norm_num)
  obtain ⟨B,hB,hDb⟩ := outer_middle_deriv χ hχ
  obtain ⟨A,hA,hrows⟩ := outer_middle_rows χ hχ
  let V := max 1 Cv
  let L := Real.exp (1+Cdata)
  let M := |Cdata| *(∫ v : Pos, Real.exp (-(cdata*‖v‖)))
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hL : 0 < L := Real.exp_pos _
  have hV1 : 1 ≤ V := le_max_left _ _
  have hV : 0 ≤ V := zero_le_one.trans hV1
  let C₁ := Cdata*L+8*Cdata*L*B*V
  let C₂ := 3*Cdata*L*A*M
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let C := 1+2*C₁+4*C₂
  have hCout : 0 < C := by dsimp [C]; positivity
  obtain ⟨N₀,hN₀⟩ := outer_avgTau_eventually δ hδ' (min 1 (min τ₀ (pad/4))) (by positivity)
  refine ⟨C,hCout,1,N₀,?_⟩
  intro f hf φ hφ N hN hN2 t ht
  let τ := avgTau δ N
  let R := radiusR δ N
  let q := charge N
  let K := middleForce χ δ σ N
  let μ := markLaw f t
  let ν : Measure ℝ := volume.restrict (Icc 0 τ)
  let ℓ := logScale N
  have hn : (0:ℝ) < N := by positivity
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hq : 0 ≤ q := inv_nonneg.mpr hn.le
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hτ1 : τ ≤ 1 := (hN₀ N hN).trans (min_le_left _ _)
  have hτv : τ ≤ τ₀ := (hN₀ N hN).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτp : τ ≤ pad/4 := (hN₀ N hN).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRτ : R ≤ τ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hεR : coreRadius δ N < R := Real.rpow_lt_rpow_of_exponent_lt
    (by exact_mod_cast (show 1 < N by omega)) (by linarith)
  have hℓ1 : 1 ≤ ℓ := outer_logScale_one_le hN2
  have hℓ : 0 ≤ ℓ := zero_le_one.trans hℓ1
  have ht' : averagingWindow T pad τ t := ⟨ht,fun u hu => ⟨by linarith [hu.1,ht.1],by linarith [hu.2,ht.2]⟩,hτ⟩
  have htW : t ∈ paddedWindow T pad := ht'.2.1 ⟨le_rfl,by linarith⟩
  haveI : IsProbabilityMeasure μ := (markLaw_facts hf t htW).1
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  let a := -pad/2
  let b := T+pad/2
  have ha : a ∈ paddedWindow T pad := ⟨by dsimp [a]; linarith,by dsimp [a]; linarith [hf.T_pos]⟩
  have hb : b ∈ paddedWindow T pad := ⟨by dsimp [b]; linarith [hf.T_pos],by dsimp [b]; linarith⟩
  have hab : a < b := by dsimp [a,b]; linarith [hf.T_pos]
  obtain ⟨G,ψ,hGc,hGd,hGD,hGK,hψ,hagree⟩ := outer_reference_extension hf hφ.1 ha hb hab
  let LK : NNReal := ⟨1+Cdata,by positivity⟩
  have hψC := outer_global_joint_C1 (K:=LK) hGc hGd hGD hGK hψ
  have heq (u : ℝ) (hu : u ∈ Icc 0 τ) : φ (t+u) t = ψ (t+u) t :=
    hagree _ ⟨by dsimp [a]; linarith [ht.1,hu.1],by dsimp [b]; linarith [ht.2,hu.2]⟩
      t ⟨by dsimp [a]; linarith [ht.1],by dsimp [b]; linarith [ht.2]⟩
  have hD (u : ℝ) (hu : u ∈ Icc 0 τ) (x v : Pos) :
      ‖fderiv ℝ (fun w : Pos => ψ (t+u) t (x,w)) v‖ ≤ L := by
    have hh := (outer_global_velocity_derivatives (K:=LK) hGc hGd hGD hGK hψ
      (show t ≤ t+u by linarith [hu.1]) x v).1
    have he : t+u-t=u := by ring
    rw [he] at hh
    exact hh.trans (Real.exp_le_exp.mpr (by change (1+Cdata)*u ≤ 1+Cdata; nlinarith [hu.2,hτ1]))
  have hX (u : ℝ) (hu : u ∈ Icc 0 τ) (x v : Pos) :
      ‖fderiv ℝ (fun w : Pos => (ψ (t+u) t (x,w)).1) v‖ ≤ u*L := by
    have hh := (outer_global_velocity_derivatives (K:=LK) hGc hGd hGD hGK hψ
      (show t ≤ t+u by linarith [hu.1]) x v).2
    have he : t+u-t=u := by ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by change (1+Cdata)*u ≤ 1+Cdata; nlinarith [hu.2,hτ1])) hu.1)
  have hvisit' (r : ℝ) (hr : 0 < r) (z z' : Phase) :
      (∫ u in Icc 0 τ, if ‖(ψ (t+u) t z).1-(ψ (t+u) t z').1‖ ≤ 2*r then
        min 1 (r+‖(ψ (t+u) t z).2-(ψ (t+u) t z').2‖) else 0) ≤ V*r :=
    outer_weight_visit hf hφ hψC ht' hτv hV1 heq
      (fun r hr hrt z z' => (hvisit f hf φ hφ t τ r ht' hτv hr hrt z z').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)) z z' r hr
  have hsm := outer_middle_smooth (σ:=σ) hχ (show 1 ≤ N by omega) hRτ hεR
  have hK : ContDiff ℝ 1 K := hsm.1
  have hodd : ∀ x, K (-x) = -K x := hsm.2.1
  obtain ⟨hKsup,hDsup⟩ := outer_middle_caps hχ (show 1 ≤ N by omega) hRτ hεR hB.le (hDb δ σ N (by omega) hRτ hεR)
  let P : Phase → Phase → ℝ := fun z z' => q*∫ u in Icc 0 τ, outerWeight f K ψ t τ z z' u
  let D : Phase → Phase → VelDual := fun z z' => q • ∫ u in Icc 0 τ, outerWeightVel f K ψ t τ z z' u
  have hweight := outer_weight_continuous hf hK hψC ht'
  have hPm : Measurable (Function.uncurry P) :=
    (outer_interval_parameter_measurable τ hτ.le hweight.1).const_mul q
  have hDm : Measurable (Function.uncurry D) :=
    (show Measurable (fun _ : Phase × Phase => q) from measurable_const).smul (outer_interval_parameter_measurable τ hτ.le hweight.2)
  have hPbound (z z' : Phase) : ‖P z z'‖ ≤ q*(2*Cdata/R^2)*τ := by
    unfold P
    rw [norm_mul,Real.norm_of_nonneg hq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    change ‖∫ u, outerWeight f K ψ t τ z z' u ∂ν‖ ≤ _
    have hb : ∀ᵐ u ∂ν, ‖outerWeight f K ψ t τ z z' u‖ ≤ 2*Cdata/R^2 := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu
      have hs := ht'.2.1 (show t+u ∈ Icc t (t+τ) from ⟨by linarith [hu.1],by linarith [hu.2]⟩)
      have hS := (outer_score_spatial_bounds hf hs).2.1
      have hw : ‖1-u/τ‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith [(div_le_one hτ).mpr hu.2, div_nonneg hu.1 hτ.le]
      unfold outerWeight pairScore
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
      exact (norm_inner_le_norm _ _).trans (by
        calc _ ≤ (2*Cdata)*(1/R^2) := mul_le_mul
              ((norm_sub_le _ _).trans (by linarith [hS (ψ (t+u) t z),hS (ψ (t+u) t z')]))
              (hKsup _) (norm_nonneg _) (by positivity)
          _ = _ := by ring)
    exact (norm_integral_le_of_norm_le_const hb).trans_eq (by simp [Measure.real,ν,Real.volume_Icc,hτ.le])
  have hDderiv (z z' : Phase) : HasFDerivAt (fun v : Pos => P (z.1,v) z') (D z z') z.2 :=
    outer_rawPrimitive_deriv hf hK hψC ht' q z z'
  have hDbound (z z' : Phase) : ‖D z z'‖ ≤ q*C₁*τ/R^2 := by
    unfold D
    rw [norm_smul,Real.norm_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hq).trans ?_
    have hb := outer_weightVel_time_bound hf hχ (show 1 ≤ N by omega) hRτ hεR hψC ht'
      hL.le hV hB.le hD hX (hDb δ σ N (by omega) hRτ hεR) hvisit' z z'
    exact (mul_le_mul_of_nonneg_left hb hq).trans_eq (by dsimp [C₁]; ring)
  let Q : Phase → Phase → ℝ → VelDual := fun z z' u => outerWeightVel f K ψ t τ z z' u
  let B₀ := Cdata*L*(1/R^2) + (2*Cdata*τ*L)*(B/R^3)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hb (z z' : Phase) (u : ℝ) (hu : u ∈ Icc 0 τ) : ‖Q z z' u‖ ≤ B₀ := by
    have hdiff (u : ℝ) (_ : u ∈ Icc 0 τ) : Differentiable ℝ (ψ (t+u) t) :=
      by
        have hm : ContDiff ℝ 1 (fun z : Phase => (t+u,t,z)) := by fun_prop
        exact (hψC.comp hm).differentiable one_ne_zero
    have hh := outer_weightVel_bound hf (hK.differentiable one_ne_zero) ht' hL.le hdiff hD hX z z' hu
    let a := ψ (t+u) t z
    let b := ψ (t+u) t z'
    let d := a.1-b.1
    let m₀ := min 1 (‖d‖+‖a.2-b.2‖)
    have hm₀ : 0 ≤ m₀ := by dsimp [m₀]; positivity
    have hm₁ : m₀ ≤ 1 := min_le_left _ _
    change ‖Q z z' u‖ ≤ Cdata*L*‖K d‖+2*Cdata*m₀*(‖fderiv ℝ K d‖*(u*L)) at hh
    refine hh.trans ?_
    dsimp [B₀]
    have h1 := mul_le_mul_of_nonneg_left (hKsup d) (show 0 ≤ Cdata*L by positivity)
    have h2 : 2*Cdata*m₀*(‖fderiv ℝ K d‖*(u*L)) ≤ (2*Cdata*τ*L)*(B/R^3) := by
      have hUL : u*L ≤ τ*L := mul_le_mul_of_nonneg_right hu.2 hL.le
      have hDL : ‖fderiv ℝ K d‖*(u*L) ≤ (B/R^3)*(τ*L) :=
        mul_le_mul (hDsup d) hUL (mul_nonneg hu.1 hL.le) (by positivity)
      have hM : m₀*(‖fderiv ℝ K d‖*(u*L)) ≤ 1*((B/R^3)*(τ*L)) :=
        mul_le_mul hm₁ hDL (mul_nonneg (norm_nonneg _) (mul_nonneg hu.1 hL.le)) zero_le_one
      calc
        _ ≤ (2*Cdata)*(1*((B/R^3)*(τ*L))) := by
          convert mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*Cdata by positivity) using 1 <;> ring
        _ = _ := by ring
    exact add_le_add h1 h2
  have hinst (z : Phase) (u : ℝ) (hu : u ∈ Icc 0 τ) :
      (∫ z', ‖Q z z' u‖ ∂μ) ≤ C₂*τ*ℓ ∧ (∫ z', ‖Q z' z u‖ ∂μ) ≤ C₂*τ*ℓ := by
    have hs := ht'.2.1 (show t+u ∈ Icc t (t+τ) from ⟨by linarith [hu.1],by linarith [hu.2]⟩)
    have hm : μ.map (ψ (t+u) t) = markLaw f (t+u) := by
      rw [← heq u hu]; exact hφ.2 t htW _ hs
    have hrow := hrows hf hs δ σ N hδ hδ' hN2
    have hrow1 : ∀ x, (∫ z, ‖K (x-z.1)‖ ∂markLaw f (t+u)) ≤ A*M*τ := fun x => (hrow x).1
    have hrow2 : ∀ x, (∫ z, ‖fderiv ℝ K (x-z.1)‖ ∂markLaw f (t+u)) ≤ A*M*ℓ := fun x => (hrow x).2
    have hh := outer_weightVel_rows hf hK hodd ht' hψC hL.le hD hX
      (show 0 ≤ A*M*τ by positivity) (show 0 ≤ A*M*ℓ by positivity)
      (show 0 ≤ 1/R^2 by positivity) (show 0 ≤ B/R^3 by positivity)
      hKsup hDsup hu hm hrow1 hrow2 z
    have he : Cdata*L*(A*M*τ)+2*Cdata*u*L*(A*M*ℓ) ≤ C₂*τ*ℓ := by
      have h1 : Cdata*L*(A*M*τ) ≤ Cdata*L*(A*M*τ)*ℓ :=
        le_mul_of_one_le_right (by positivity) hℓ1
      have h2 : 2*Cdata*u*L*(A*M*ℓ) ≤ 2*Cdata*τ*L*(A*M*ℓ) := by
        gcongr; exact hu.2
      dsimp [C₂]
      linarith only [h1,h2]
    exact ⟨hh.1.trans he,hh.2.trans he⟩
  have hDr (z : Phase) : (∫ z', ‖D z z'‖ ∂μ) ≤ q*C₂*τ^2*ℓ := by
    have hc : ContinuousOn (fun p : Phase × ℝ => Q z p.1 p.2) (univ ×ˢ Icc 0 τ) :=
      by
        let pmap : Phase × ℝ → (Phase × Phase) × ℝ := fun p => ((z,p.1),p.2)
        have hm : Continuous pmap := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
        have hmaps : MapsTo pmap (univ ×ˢ Icc 0 τ) (univ ×ˢ Icc 0 τ) := fun p hp => ⟨mem_univ _,hp.2⟩
        exact hweight.2.comp hm.continuousOn hmaps
    have hh := outer_integral_row μ hτ.le hB₀ (Q z) hc (hb z) (fun u hu => (hinst z u hu).1)
    unfold D; simp_rw [norm_smul,Real.norm_of_nonneg hq,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by ring)
  have hDc (z : Phase) : (∫ z', ‖D z' z‖ ∂μ) ≤ q*C₂*τ^2*ℓ := by
    have hc : ContinuousOn (fun p : Phase × ℝ => Q p.1 z p.2) (univ ×ˢ Icc 0 τ) :=
      by
        let pmap : Phase × ℝ → (Phase × Phase) × ℝ := fun p => ((p.1,z),p.2)
        have hm : Continuous pmap := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
        have hmaps : MapsTo pmap (univ ×ˢ Icc 0 τ) (univ ×ˢ Icc 0 τ) := fun p hp => ⟨mem_univ _,hp.2⟩
        exact hweight.2.comp hm.continuousOn hmaps
    have hh := outer_integral_row μ hτ.le hB₀ (fun a u => Q a z u) hc (fun a u hu => hb a z u hu)
      (fun u hu => (hinst z u hu).2)
    unfold D; simp_rw [norm_smul,Real.norm_of_nonneg hq,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by ring)
  have hcenter := outer_centerKernel_derivative_rows P D hPm hDm hPbound hDbound hDderiv hDr hDc
  let g := fun (z z' : Phase) => gradient (fun v : Pos => centreKernel μ P (z.1,v) z') z.2
  have he (z z' : Phase) : middleGrad χ δ σ N f φ t z z' = g z z' := by
    unfold middleGrad g
    congr 1
    funext v
    exact outer_primitive_center_eq hf hφ hK (show 0 ≤ 1/R^2 by positivity) hKsup hψC ht' heq N _ _
  have hEq : middleGrad χ δ σ N f φ t = g := funext fun z => funext (he z)
  change Measurable (Function.uncurry (middleGrad χ δ σ N f φ t)) ∧
      (∀ z z', ‖middleGrad χ δ σ N f φ t z z'‖ ≤ C*ℓ^(1:ℕ)*q*τ/R^2) ∧
      (∀ z, Integrable (middleGrad χ δ σ N f φ t z) μ ∧
        (∫ z', middleGrad χ δ σ N f φ t z z' ∂μ) = 0 ∧
        Integrable (fun z' => ‖middleGrad χ δ σ N f φ t z' z‖) μ ∧
        (∫ z', ‖middleGrad χ δ σ N f φ t z z'‖ ∂μ) +
          (∫ z', ‖middleGrad χ δ σ N f φ t z' z‖ ∂μ) ≤ C*ℓ^(1:ℕ)*q*τ^2)
  rw [hEq]
  refine ⟨hcenter.1,?_,?_⟩
  · intro z z'
    have hCbig : 2*C₁ ≤ C*ℓ := by
      calc _ ≤ C := by dsimp [C]; linarith
        _ ≤ C*ℓ := le_mul_of_one_le_right hCout.le hℓ1
    refine (hcenter.2.1 z z').trans ?_
    rw [pow_one]
    calc _ = (2*C₁)*q*τ/R^2 := by ring
      _ ≤ _ := by gcongr
  · intro z
    obtain ⟨hi,hzero,hi',hr⟩ := hcenter.2.2 z
    refine ⟨hi,hzero,hi',hr.trans ?_⟩
    have hCbig : 4*C₂ ≤ C := by dsimp [C]; linarith
    rw [pow_one]
    calc _ = (4*C₂)*ℓ*q*τ^2 := by ring
      _ ≤ _ := by gcongr

end RepulsiveChaos
