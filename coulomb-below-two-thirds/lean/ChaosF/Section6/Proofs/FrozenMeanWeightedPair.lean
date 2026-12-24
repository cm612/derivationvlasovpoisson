module
public import ChaosF.Section6.Proofs.FrozenMeanAffineIntegral
public import ChaosF.Section6.Proofs.FrozenMeanCorrectionCompare
public import ChaosF.Section6.Proofs.FrozenMeanActualPair

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory ChaosF.Proofs
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Integrate a single fixed-source force term, with the same nonnegative
time weight in the true and affine models. The inverse-cube spatial
weight is not replaced by its time supremum. -/
theorem frozen_weighted_pair {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (z : Phase)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hr : 0<scRf N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ u ∂μ, u∈Icc s F.θ)
    (Y Y₀ : ℝ → Pos) (hY : Continuous Y) (hY₀ : Measurable Y₀)
    (weight : ℝ → ℝ) (hmw : Measurable weight)
    (hwn : ∀ᵐ u ∂μ, 0 ≤ weight u) (hwi : Integrable weight μ)
    (H : ℝ) (hH : 0 ≤ H)
    (hshift : ∀ u∈Icc s F.θ, ‖Y u-Y₀ u‖ ≤ 2*scRf N)
    (hX₂ : ∀ u∈Icc s F.θ, ContDiff ℝ 2 (frozenLeftPath F (N:=N) s z u) ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) s z u) x‖ ≤ H*scRf N^2) :
    let r := scRf N
    let U := ball (0:Pos) 3
    let X := frozenLeftPath F (N:=N) s z
    let W := fun u => ((r+‖X u 0-Y₀ u‖)^3)⁻¹
    let f := fun x => ∫ u, weight u • F.KR (X u x-Y u) ∂μ
    let g := fun x => ∫ u, weight u • F.KR (frozenTangent X u x-Y u) ∂μ
    let B := ∫ u, weight u*W u ∂μ
    let C₁ := max 0 (Bs 1)*10^3
    let C₂ := max 0 (Bs 2)*10^4
    ContDiffOn ℝ ∞ₛ g U ∧
    (∀ x∈U, ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j g x‖ ≤ 
      max 0 (Bs j)*2^j*10^3*r*B) ∧
    ∀ x∈U, DifferentiableAt ℝ f x ∧
      ‖f x-g x‖ ≤ (9*H*C₁)*r^2*B ∧
      ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ (9*H*(C₂*2+C₁))*r^2*B := by
  let r := scRf N
  let U := ball (0:Pos) 3
  let X := frozenLeftPath F (N:=N) s z
  let X₀ := fun u x => X (RepulsiveChaos.tpClamp F.E.T u) x
  let W := fun u => ((r+‖X₀ u 0-Y₀ u‖)^3)⁻¹
  let b := fun u => X₀ u 0-Y u
  let L := fun u => fderiv ℝ (X₀ u) 0
  let f := fun x u => weight u • F.KR (X₀ u x-Y u)
  let g := fun x u => weight u • F.KR (L u x+b u)
  let B := ∫ u, weight u*W u ∂μ
  let C₁ := max 0 (Bs 1)*10^3
  let C₂ := max 0 (Bs 2)*10^4
  obtain ⟨hC,hL,hClamp₀⟩ := frozen_left_path_time_meas s P Bs T pad Cf cf h z 0
  have hClamp (u : ℝ) (hu : u∈Icc s F.θ) : X₀ u = X u := hClamp₀ u hu
  have hXc (x : Pos) : Continuous (fun u => X₀ u x) :=
    hC.comp (continuous_id.prodMk continuous_const)
  have hbm : Measurable b := (hXc 0).measurable.sub hY.measurable
  have hFm : Continuous (fun p : ℝ×Pos => F.KR (X₀ p.1 p.2-Y p.1)) :=
    h.ok.trunc.smooth.continuous.comp (hC.sub (hY.comp continuous_fst))
  have hWm : Measurable W := by unfold W; fun_prop
  have hWN (u : ℝ) : 0 ≤ W u := by unfold W; positivity
  have hiW : Integrable (fun u => weight u*W u) μ := by
    have hi := hwi.const_mul ((r^3)⁻¹)
    apply hi.mono' (hmw.mul hWm).aestronglyMeasurable
    filter_upwards [hwn] with u hu
    change ‖weight u*W u‖ ≤ (r^3)⁻¹ * weight u
    rw [Real.norm_of_nonneg (mul_nonneg hu (hWN u)),mul_comm ((r^3)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ hu
    unfold W
    apply inv_anti₀ (by dsimp [r]; positivity)
    exact pow_le_pow_left₀ hr.le (le_add_of_nonneg_right (norm_nonneg _)) _
  have hM (u : ℝ) :
      ContDiff ℝ ∞ₛ (fun x => F.KR (L u x+b u)) :=
    h.ok.trunc.smooth.comp ((L u).contDiff.add contDiff_const)
  let C (j : ℕ) (u : ℝ) :=
    if j=0 then weight u*(max 0 (Bs 0)*((r^2)⁻¹))
    else (max 0 (Bs j)*2^j*10^3*r)*(weight u*W u)
  have hiC (j : ℕ) : Integrable (C j) μ := by
    unfold C
    split_ifs
    · exact hwi.mul_const _
    · exact hiW.const_mul _
  have hC0 (u : ℝ) (x : Pos) : ‖F.KR (L u x+b u)‖ ≤ max 0 (Bs 0)*(r^2)⁻¹ := by
    have hh := guard_KR_norm h.ok.trunc hr (L u x+b u)
    rw [div_eq_mul_inv] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    apply inv_anti₀ (by dsimp [r]; positivity)
    exact pow_le_pow_left₀ hr.le (le_add_of_nonneg_right (norm_nonneg _)) _
  have hpoint (u : ℝ) (hu : u∈Icc s F.θ) (x : Pos) (hx : x∈U) :=
    frozen_actual_pair_jets s P Bs T pad Cf cf h hexp hr z u hu (Y u) (Y₀ u) (hshift u hu)
      H hH (hX₂ u hu).1 (hX₂ u hu).2 x hx
  have hLCl (u : ℝ) (hu : u∈Icc s F.θ) :
      (fun x => L u x+b u) = (fun x => frozenTangent X u x-Y u) := by
    unfold L b
    rw [hClamp u hu]
    funext y
    unfold frozenTangent
    abel
  have hMaj : ∀ᵐ u ∂μ, ∀ x∈U, ∀ j,
      ‖weight u • iteratedFDeriv ℝ j (fun x => F.KR (L u x+b u)) x‖ ≤ C j u := by
    filter_upwards [hμ,hwn] with u hu hw x hx j
    rw [norm_smul,Real.norm_of_nonneg hw]
    by_cases hj : j=0
    · subst j
      unfold C
      rw [if_pos rfl,norm_iteratedFDeriv_zero]
      exact mul_le_mul_of_nonneg_left (hC0 u x) hw
    · have hjet := (hpoint u hu x hx).2.2.1 j (Nat.one_le_iff_ne_zero.mpr hj)
      unfold C
      rw [if_neg hj]
      have heq : (fun x => F.KR (L u x+b u)) =
          (fun x => F.KR (frozenTangent X u x-Y u)) := congrArg (fun p => F.KR ∘ p) (hLCl u hu)
      rw [heq]
      change _ ≤ _ * (weight u * ((r+‖X₀ u 0-Y₀ u‖)^3)⁻¹)
      rw [show X₀ u 0=X u 0 from congrFun (hClamp u hu) 0]
      exact (mul_le_mul_of_nonneg_left hjet hw).trans_eq (by ring)
  obtain ⟨hg,hgj⟩ := frozen_affine_integral_jet μ U isOpen_ball F.KR h.ok.trunc.smooth L b hL hbm weight hmw C hiC hMaj
  have hj0 (x : Pos) : Measurable (g x) :=
    hmw.smul (h.ok.trunc.smooth.continuous.measurable.comp
      (((ContinuousLinearMap.measurable_apply x).comp hL).add hbm))
  have hgI (x : Pos) (hx : x∈U) : Integrable (g x) μ := by
    apply (hiC 0).mono' (hj0 x).aestronglyMeasurable
    filter_upwards [hMaj] with u hu
    simpa only [g,norm_smul,norm_iteratedFDeriv_zero] using hu x hx 0
  have hf0 (x : Pos) : Measurable (f x) :=
    hmw.smul (hFm.measurable.comp (measurable_id.prodMk measurable_const))
  have hf1 (x : Pos) : AEStronglyMeasurable (fun u => fderiv ℝ (f · u) x) μ := by
    have hfm := (measurable_fderiv_with_param ℝ (f := fun u y => F.KR (X₀ u y-Y u)) hFm).comp
      (measurable_id.prodMk (measurable_const (a:=x)))
    refine (hmw.smul hfm).aestronglyMeasurable.congr ?_
    filter_upwards [hμ] with u hu
    have hh : DifferentiableAt ℝ (X₀ u) x := by
      rw [hClamp u hu]
      exact (hX₂ u hu).1.differentiable (by norm_num) x
    exact (((h.ok.trunc.smooth.differentiable (by simp) _).comp x (hh.sub_const _)).hasFDerivAt.const_smul
      (weight u)).fderiv.symm
  have hg1 (x : Pos) : AEStronglyMeasurable (fun u => fderiv ℝ (g · u) x) μ := by
    have hm := (frozen_affine_kernel_time_jet F.KR h.ok.trunc.smooth L b hL hbm x 1).aestronglyMeasurable (μ:=μ)
    have he (u : ℝ) :
        fderiv ℝ (g · u) x = weight u •
          continuousMultilinearCurryFin1 ℝ Pos Pos
            (iteratedFDeriv ℝ 1 (fun y => F.KR (L u y+b u)) x) := by
      have hD : continuousMultilinearCurryFin1 ℝ Pos Pos
          (iteratedFDeriv ℝ 1 (fun y => F.KR (L u y+b u)) x) =
          fderiv ℝ (fun y => F.KR (L u y+b u)) x := by
        ext v
        simp [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply,Fin.last_zero]
      rw [hD]
      exact (((hM u).differentiable (by simp) x).hasFDerivAt.const_smul (weight u)).fderiv
    exact (hmw.aestronglyMeasurable.smul
      ((continuousMultilinearCurryFin1 ℝ Pos Pos).continuous.comp_aestronglyMeasurable hm)).congr
      (ae_of_all _ fun u => (he u).symm)
  let K := fun u => (9*H*C₁)*r^2*(weight u*W u)
  let J := fun u => (9*H*(C₂*2+C₁))*r^2*(weight u*W u)
  have hdiff := frozen_correction_compare μ U isOpen_ball f g K J
    (hiW.const_mul _) (hiW.const_mul _) hgI
    (fun x _ => ((hf0 x).sub (hj0 x)).aestronglyMeasurable)
    (fun x _ => (hf1 x).sub (hg1 x))
  have hregular : ∀ᵐ u ∂μ, ∀ x∈U, ContDiffAt ℝ 1 (f · u) x ∧ ContDiffAt ℝ 1 (g · u) x := by
    filter_upwards [hμ] with u hu x hx
    have hf : ContDiff ℝ 1 (fun x => F.KR (X₀ u x-Y u)) := by
      have hc : ContDiff ℝ 1 (X₀ u) := by rw [hClamp u hu]; exact (hX₂ u hu).1.of_le (by norm_num)
      exact (h.ok.trunc.smooth.of_le (by simp)).comp (hc.sub contDiff_const)
    exact ⟨(hf.const_smul (weight u)).contDiffAt,
      ((hM u).of_le (by simp) |>.const_smul (weight u)).contDiffAt⟩
  have hdiffBound : ∀ᵐ u ∂μ, ∀ x∈U,
      ‖f x u-g x u‖ ≤ K u ∧ ‖fderiv ℝ (f · u) x-fderiv ℝ (g · u) x‖ ≤ J u := by
    filter_upwards [hμ,hwn] with u hu hw x hx
    have h1 := hpoint u hu x hx
    have hf : (fun x => F.KR (X₀ u x-Y u)) = (fun x => F.KR (X u x-Y u)) := by rw [hClamp u hu]
    have hg : (fun x => F.KR (L u x+b u)) = (fun x => F.KR (frozenTangent X u x-Y u)) :=
      congrArg (fun p => F.KR ∘ p) (hLCl u hu)
    have hd : DifferentiableAt ℝ (fun x => F.KR (X₀ u x-Y u)) x :=
      ((h.ok.trunc.smooth.differentiable (by simp) _).comp x (by
        have hh : DifferentiableAt ℝ (X₀ u) x := by rw [hClamp u hu]; exact (hX₂ u hu).1.differentiable (by norm_num) x
        exact hh.sub_const _))
    have hdg := (hM u).differentiable (by simp) x
    have hew : W u=((r+‖X u 0-Y₀ u‖)^3)⁻¹ := by dsimp [W]; rw [hClamp u hu]
    have hf' : fderiv ℝ (f · u) x = weight u • fderiv ℝ (fun x => F.KR (X₀ u x-Y u)) x :=
      (hd.hasFDerivAt.const_smul (weight u)).fderiv
    have hg' : fderiv ℝ (g · u) x = weight u • fderiv ℝ (fun x => F.KR (L u x+b u)) x :=
      (hdg.hasFDerivAt.const_smul (weight u)).fderiv
    constructor
    · change ‖weight u • (fun x => F.KR (X₀ u x-Y u)) x -
        weight u • (fun x => F.KR (L u x+b u)) x‖ ≤ K u
      rw [hf,hg,←smul_sub,norm_smul,Real.norm_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left h1.1 hw).trans_eq (by unfold K C₁; rw [hew]; ring)
    · rw [hf',hg',hf,hg]
      let A := fderiv ℝ (fun x => F.KR (X u x-Y u)) x
      let B := fderiv ℝ (fun x => F.KR (frozenTangent X u x-Y u)) x
      change ‖weight u • A-weight u • B‖ ≤ _
      rw [←(smul_sub (weight u) A B),norm_smul,Real.norm_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left h1.2.1 hw).trans_eq (by unfold J C₁ C₂; rw [hew]; ring)
  have hD (x : Pos) (hx : x∈U) := hdiff hregular hdiffBound x hx
  have hfEq : (fun x => ∫ u, f x u ∂μ) = fun x => ∫ u, weight u • F.KR (X u x-Y u) ∂μ := by
    funext x
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    change weight u • F.KR (X₀ u x-Y u) = _
    rw [hClamp u hu]
  have hgEq : (fun x => ∫ u, g x u ∂μ) = fun x => ∫ u, weight u • F.KR (frozenTangent X u x-Y u) ∂μ := by
    funext x
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    change weight u • F.KR ((fun x => L u x+b u) x) = _
    rw [hLCl u hu]
  have hBEq : B = ∫ u, weight u*((r+‖X u 0-Y₀ u‖)^3)⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with u hu
    unfold W
    rw [hClamp u hu]
  have hout :
      ContDiffOn ℝ ∞ₛ (fun x => ∫ u, g x u ∂μ) U ∧
      (∀ x∈U, ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun x => ∫ u, g x u ∂μ) x‖ ≤ 
        max 0 (Bs j)*2^j*10^3*r*B) ∧
      ∀ x∈U, DifferentiableAt ℝ (fun x => ∫ u, f x u ∂μ) x ∧
        ‖(fun x => ∫ u, f x u ∂μ) x-(fun x => ∫ u, g x u ∂μ) x‖ ≤ (9*H*C₁)*r^2*B ∧
        ‖fderiv ℝ (fun x => ∫ u, f x u ∂μ) x-fderiv ℝ (fun x => ∫ u, g x u ∂μ) x‖ ≤ 
          (9*H*(C₂*2+C₁))*r^2*B := by
    refine ⟨hg,?_,?_⟩
    · intro x hx j hj
      refine (hgj x hx j).trans_eq ?_
      unfold C
      simp only [Nat.ne_of_gt hj,ite_false]
      rw [integral_const_mul]
    · intro x hx
      obtain ⟨hD₁,hD₂,hD₃⟩ := hD x hx
      have hgd := (hg.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have hfd : DifferentiableAt ℝ (fun x => ∫ u, f x u ∂μ) x := by
        convert hD₁.add hgd using 1
        funext y
        exact (sub_add_cancel _ _).symm
      refine ⟨hfd,?_,?_⟩
      · exact hD₂.trans_eq (by unfold K; rw [integral_const_mul])
      · rw [←fderiv_sub hfd hgd]
        exact hD₃.trans_eq (by unfold J; rw [integral_const_mul])
  have hfa (x : Pos) := congrFun hfEq x
  have hga (x : Pos) := congrFun hgEq x
  simpa only [hfEq,hgEq,hBEq,hfa,hga] using hout

end ChaosF.S6
