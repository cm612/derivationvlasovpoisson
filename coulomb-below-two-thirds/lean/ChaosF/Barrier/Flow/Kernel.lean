module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import ChaosF.Setting.General
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section
open CoulombCutoff (Pos)
open Set Filter Metric
open scoped ContDiff NNReal Topology
namespace ChaosF.BarrierProofs

theorem bf_exterior_scalar (h : ℝ→ℝ) (R : ℝ)
    (hc : ContDiffOn ℝ 1 h (Ioi 0))
    (htail : ∀ r>0,R≤r→h r=r^(-2:ℝ))
    (η : ℝ) (hη : 0<η) :
    (∃ B : ℝ,0≤B∧∀ r≥η,|h r|≤B) ∧
    (∃ L : ℝ,0≤L∧∀ r s : ℝ,η≤r→η≤s→|h r-h s|≤L*|r-s|) := by
  let A := max η R+1
  have hA : η≤A := by dsimp [A];linarith [le_max_left η R]
  have hRA : R<A := by dsimp [A];linarith [le_max_right η R]
  have hA0 : 0<A := hη.trans_le hA
  have hsubset : Icc η A⊆Ioi 0 := fun r hr=>hη.trans_le hr.1
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=η) (b:=A)).exists_bound_of_continuousOn (hc.continuousOn.mono hsubset)
  have hdcont := hc.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨L,hL⟩ := (isCompact_Icc (a:=η) (b:=A)).exists_bound_of_continuousOn (hdcont.mono hsubset)
  constructor
  · refine ⟨max (max B 0) (η^(-2:ℝ)),by positivity,fun r hr=>?_⟩
    by_cases hrA : r≤A
    · have hb : |h r|≤B := by simpa [Real.norm_eq_abs] using hB r ⟨hr,hrA⟩
      exact hb.trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [htail r (hη.trans_le hr) (by linarith),abs_of_nonneg (Real.rpow_nonneg (hη.trans_le hr).le _)]
      exact (Real.rpow_le_rpow_of_nonpos hη hr (by norm_num)).trans (le_max_right _ _)
  · let C := max (max L 0) (2*η^(-3:ℝ))
    have hC : 0≤C := by positivity
    have hd (r : ℝ) (hr : η≤r) : DifferentiableAt ℝ h r :=
      (hc.differentiableOn (by norm_num) r (hη.trans_le hr)).differentiableAt (isOpen_Ioi.mem_nhds (hη.trans_le hr))
    have hb (r : ℝ) (hr : η≤r) : ‖deriv h r‖≤C := by
      by_cases hrA : r≤A
      · exact (hL r ⟨hr,hrA⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have hr0 := hη.trans_le hr
        have he : h =ᶠ[𝓝 r] fun x=>x^(-2:ℝ) := by
          filter_upwards [Ioi_mem_nhds (show max R 0<r by dsimp [A] at hrA; push_neg at hrA; exact max_lt (by linarith) hr0)] with x hx
          exact htail x (lt_of_le_of_lt (le_max_right _ _) hx) (le_of_lt ((le_max_left _ _).trans_lt hx))
        rw [he.deriv_eq,(Real.hasDerivAt_rpow_const (p:=(-2:ℝ)) (Or.inl hr0.ne')).deriv]
        rw [show (-2:ℝ)-1=(-3:ℝ) by norm_num,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤r^(-3:ℝ))]
        norm_num
        have hh : r^(-3:ℝ)≤η^(-3:ℝ) := Real.rpow_le_rpow_of_nonpos hη hr (by norm_num)
        have hfin : 2*r^(-3:ℝ)≤C := (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans (le_max_right _ _)
        simpa [Real.rpow_neg hr0.le,Real.rpow_natCast] using hfin
    refine ⟨C,hC,fun r s hr hs=>?_⟩
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Ici η) hs hr
    simpa [Real.norm_eq_abs] using hm

theorem bf_unit_secant (η : ℝ) (hη : 0<η) (x y : Pos) (hx : η≤‖x‖) (hy : η≤‖y‖) :
    ‖‖x‖⁻¹ • x-‖y‖⁻¹ • y‖≤(2/η)*‖x-y‖ := by
  have hr : 0<‖x‖ := hη.trans_le hx
  have hs : 0<‖y‖ := hη.trans_le hy
  have he : ‖x‖⁻¹ • x-‖y‖⁻¹ • y = ‖x‖⁻¹ • (x-y)+(‖x‖⁻¹-‖y‖⁻¹) • y := by module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  have hInv : |‖x‖⁻¹-‖y‖⁻¹|=|‖x‖-‖y‖|/(‖x‖*‖y‖) := by
    rw [show ‖x‖⁻¹-‖y‖⁻¹=(‖y‖-‖x‖)/(‖x‖*‖y‖) by field_simp,abs_div,abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)),abs_sub_comm]
  rw [hInv]
  have hh : |‖x‖-‖y‖|≤‖x-y‖ := abs_norm_sub_norm_le _ _
  have h1 : ‖x‖⁻¹*‖x-y‖≤‖x-y‖/η := by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hη hx
  have h2 : |‖x‖-‖y‖|/(‖x‖*‖y‖)*‖y‖≤‖x-y‖/η := by
    rw [show |‖x‖-‖y‖|/(‖x‖*‖y‖)*‖y‖=|‖x‖-‖y‖|/‖x‖ by field_simp]
    exact (div_le_div_of_nonneg_right hh hr.le).trans (div_le_div_of_nonneg_left (norm_nonneg _) hη hx)
  calc _≤‖x-y‖/η+‖x-y‖/η := add_le_add h1 h2
    _=_ := by ring

/-- A positive radial amplitude smooth away from zero and Coulomb outside a fixed
radius has every property of the general flow class. -/
theorem bf_radial_amplitude (K : Pos→Pos) (h : ℝ→ℝ) (R : ℝ)
    (hK : ∀ x,K x=if x=0 then 0 else h ‖x‖ • (‖x‖⁻¹ • x))
    (h0 : ∀ r>0,0≤h r) (hc : ContDiffOn ℝ 1 h (Ioi 0))
    (htail : ∀ r>0,R≤r→h r=r^(-2:ℝ)) :
    (∃ k : ℝ→ℝ,(∀ r,0≤k r)∧∀ x,K x=k ‖x‖ • x) ∧
    (∀ η : ℝ,0<η→∃ B : ℝ,∀ x,η≤‖x‖→‖K x‖≤B) ∧
    (∀ η : ℝ,0<η→∃ L : ℝ,0≤L∧∀ x y,η≤‖x‖→η≤‖y‖→‖K x-K y‖≤L*‖x-y‖) := by
  classical
  refine ⟨⟨fun r=>if 0<r then h r/r else 0,?_,?_⟩,?_,?_⟩
  · intro r;change 0≤(if 0<r then h r/r else 0);split_ifs with hr
    · exact div_nonneg (h0 r hr) hr.le
    · simp
  · intro x
    by_cases hx : x=0
    · simp [hx,hK]
    · simp [hK,hx,norm_pos_iff.mpr hx,smul_smul,div_eq_mul_inv]
  · intro η hη
    obtain ⟨⟨B,hB0,hB⟩,_⟩ := bf_exterior_scalar h R hc htail η hη
    refine ⟨B,fun x hx=>?_⟩
    have hp := hη.trans_le hx
    rw [hK,if_neg (norm_pos_iff.mp hp),norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',mul_one]
    exact hB ‖x‖ hx
  · intro η hη
    obtain ⟨⟨B,hB0,hB⟩,⟨L,hL0,hL⟩⟩ := bf_exterior_scalar h R hc htail η hη
    refine ⟨L+B*(2/η),by positivity,fun x y hx hy=>?_⟩
    have hxp := hη.trans_le hx
    have hyp := hη.trans_le hy
    have he := (hK x).trans (if_neg (norm_pos_iff.mp hxp))
    rw [he,hK y,if_neg (norm_pos_iff.mp hyp)]
    have he' : h ‖x‖ • (‖x‖⁻¹ • x)-h ‖y‖ • (‖y‖⁻¹ • y)=
        (h ‖x‖-h ‖y‖) • (‖x‖⁻¹ • x)+h ‖y‖ • (‖x‖⁻¹ • x-‖y‖⁻¹ • y) := by module
    rw [he']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hxp.le),inv_mul_cancel₀ hxp.ne',mul_one]
    have h1 := (hL ‖x‖ ‖y‖ hx hy).trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hL0)
    have h2 := mul_le_mul (hB ‖y‖ hy) (bf_unit_secant η hη x y hx hy) (norm_nonneg _) hB0
    nlinarith

/-- The cutoff profile in the barrier theorem is smooth on positive radii and
matches the uncut amplitude outside the cutoff. -/
theorem bf_cutoff_amplitude (σ : ℝ) (hσ : 0<σ) (hσ1 : σ<1) (ζ : ℝ→ℝ)
    (hsmooth : ContDiffOn ℝ ∞ ζ (Ici 0))
    (hζ : ∀ r≥0,ζ r∈Icc (0:ℝ) 1) (hζout : ∀ r,1≤r→ζ r=0)
    (ε : ℝ) (hε : 0<ε) :
    let h (r : ℝ) := ε^(-2:ℝ)*(ζ (r/ε)*(r/ε)^(1-σ)+(1-ζ (r/ε))*(r/ε)^(-2:ℝ))
    (∀ r>0,0≤h r) ∧ ContDiffOn ℝ 1 h (Ioi 0) ∧
        ∀ r>0,ε≤r→h r=r^(-2:ℝ) := by
  dsimp only
  have hc : ContDiffOn ℝ 1 (fun r : ℝ=>r/ε) (Ioi 0) := by fun_prop
  have hz : ContDiffOn ℝ 1 (fun r : ℝ=>ζ (r/ε)) (Ioi 0) :=
    (hsmooth.of_le (by simp)).comp hc (fun r hr=>div_nonneg hr.le hε.le)
  have hp (p : ℝ) : ContDiffOn ℝ 1 (fun r : ℝ=>(r/ε)^p) (Ioi 0) :=
    hc.rpow_const_of_ne (fun r hr=>(div_pos hr hε).ne')
  refine ⟨?_,contDiffOn_const.mul ((hz.mul (hp _)).add ((contDiffOn_const.sub hz).mul (hp _))),?_⟩
  · intro r hr
    obtain ⟨h1,h2⟩ := hζ (r/ε) (div_nonneg hr.le hε.le)
    positivity
  · intro r hr hrε
    rw [hζout _ ((le_div_iff₀ hε).mpr (by simpa using hrε)),zero_mul,zero_add,sub_zero,one_mul,Real.div_rpow hr.le hε.le]
    field_simp

theorem bf_barrierForce_of_formula (K : Pos→Pos) (σ : ℝ) (hσ : 0<σ) (hσ1 : σ<1)
    (ζ : ℝ→ℝ) (hζ : ChaosF.Cutoff ζ) (ε : ℝ) (hε : 0≤ε)
    (hK : ∀ x,K x=if ε=0 then CoulombCutoff.coulombKernel 1 x
      else if x=0 then 0 else (ε^(-2:ℝ)*(ζ (‖x‖/ε)*(‖x‖/ε)^(1-σ)+
        (1-ζ (‖x‖/ε))*(‖x‖/ε)^(-2:ℝ))) • (‖x‖⁻¹ • x)) :
    ChaosF.General.FlowKernel K := by
  classical
  by_cases he : ε=0
  · subst ε
    have hKe (x : Pos) : K x=if x=0 then 0 else ‖x‖^(-2:ℝ) • (‖x‖⁻¹ • x) := by
      rw [hK,if_pos rfl]
      by_cases hx : x=0
      · simp [hx,CoulombCutoff.coulombKernel]
      · simp only [CoulombCutoff.coulombKernel,if_neg hx,one_mul,smul_smul]
        congr 1
        rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two]
        field_simp
    have hc : ContDiffOn ℝ 1 (fun r : ℝ=>r^(-2:ℝ)) (Ioi 0) :=
      contDiffOn_id.rpow_const_of_ne (fun r hr=>(show 0<r from hr).ne')
    obtain ⟨hr,hb,hl⟩ := bf_radial_amplitude K (fun r=>r^(-2:ℝ)) 0 hKe
      (fun r hr=>Real.rpow_nonneg hr.le _) hc (fun _ _ _=>rfl)
    exact ⟨hr,hb,hl⟩
  · have hεpos := lt_of_le_of_ne hε (Ne.symm he)
    let h (r : ℝ) := ε^(-2:ℝ)*(ζ (r/ε)*(r/ε)^(1-σ)+(1-ζ (r/ε))*(r/ε)^(-2:ℝ))
    obtain ⟨h0,hc,hout⟩ := bf_cutoff_amplitude σ hσ hσ1 ζ hζ.smooth hζ.mem_Icc hζ.zero_of_ge ε hεpos
    have hKe (x : Pos) : K x=if x=0 then 0 else h ‖x‖ • (‖x‖⁻¹ • x) := by rw [hK,if_neg he]
    obtain ⟨hr,hb,hl⟩ := bf_radial_amplitude K h ε hKe h0 hc hout
    exact ⟨hr,hb,hl⟩

end ChaosF.BarrierProofs
