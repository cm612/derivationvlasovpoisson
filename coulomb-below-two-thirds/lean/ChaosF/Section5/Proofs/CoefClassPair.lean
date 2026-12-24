module
public import ChaosF.Section5.Proofs.CoefClassDefs
public import ChaosF.Section5.Proofs.CoefClassScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- A general continuous force split on the terminal reference
paths, including continuity of the reference mean. -/
theorem coef_class_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hh : 0 < I.h) (hpad : I.h < pad)
    (K : Pos→Pos) (hK : Continuous K) (x y : Phase) :
    ContinuousOn (fun u=>charge N • K ((E.φ u I.b x).1-(E.φ u I.b y).1)-
      ((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b x).1) (Icc (I.b-I.h) I.b) := by
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hc : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hW : Icc (I.b-I.h) I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out hc hb hu
  have hC (w : Phase) : ContinuousOn (fun u=>E.φ u I.b w) (Icc (I.b-I.h) I.b) :=
    fun u hu=>(hE.flow.deriv I.b hb u (hW hu) w).continuousAt.continuousWithinAt
  let k := fun u : ℝ=>max (I.b-I.h) (min u I.b)
  have hk : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hkw (u : ℝ) : k u∈Icc (I.b-I.h) I.b := ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have heq (u : ℝ) (hu : u∈Icc (I.b-I.h) I.b) : k u=u := by unfold k; rw [min_eq_left hu.2,max_eq_right hu.1]
  have hField := RepulsiveChaos.reference_clamped_field hE.data.toRepulsive k hk (fun u=>hW (hkw u))
  have hcfield : ContinuousOn (fun u=>ChaosF.E E.f u (E.φ u I.b x).1) (Icc (I.b-I.h) I.b) := by
    refine (hField.continuousOn.comp (continuous_id.continuousOn.prodMk (hC x).fst) (mapsTo_univ _ _)).congr ?_
    intro u hu; simp only [Function.comp_apply,id_eq,heq u hu]
  exact ((show ContinuousOn (fun _ : ℝ=>charge N) (Icc (I.b-I.h) I.b) from continuousOn_const).smul
    (hK.comp_continuousOn ((hC x).fst.sub (hC y).fst))).sub
    ((show ContinuousOn (fun _ : ℝ=>((N:ℝ)-1)⁻¹) (Icc (I.b-I.h) I.b) from continuousOn_const).smul hcfield)

/-- Both full-core and exterior impulses are bounded by the same
symmetric absolute envelope, and the near difference by the
absolute near envelope. The mean cancels exactly in the difference. -/
theorem coef_class_pair {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hd : 0 < I.d) (hε : 0 < E.ε N) (hpad : I.h < pad)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (x y : Phase) :
    let A := M x (endImp I E back x y)
    let B := M x (coefExterior χ I E back x y)
    let U := coefEnvelope E N Cf CM I.b x y
    ‖A‖ ≤ U ∧ ‖B‖ ≤ U ∧ ‖B‖ ≤ coefExteriorCap Cf CM N ∧
      ‖A-B‖ ≤ max 1 CM*coefNearAbs χ E N I.h I.d I.b x y := by
  intro A B U
  let K := E.K N
  let Kout := outForce χ E.ζ (E.ε N) I.d
  let Kin := radialForce χ K (I.d/4)
  let F := fun (K' : Pos→Pos) (u : ℝ)=>charge N • K' ((E.φ u I.b x).1-(E.φ u I.b y).1)-
      ((N:ℝ)-1)⁻¹ • ChaosF.E E.f u (E.φ u I.b x).1
  have hK := pointwise_core_cont hE.cut hε
  have hKin : Continuous Kin := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hKout : Continuous Kout := hK.sub hKin
  have hC := fun K' hK'=>coef_class_cont hE I ht hh hpad K' hK' x y
  have hsub : Icc I.a I.b⊆Icc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
  have hfb (K' : Pos→Pos) (hK' : Continuous K') : ContinuousOn (F K') (Icc I.a I.b) := (hC K' hK').mono hsub
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc : 0 ≤ max 1 CM := zero_le_one.trans (le_max_left _ _)
  have hn : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hA : ‖A‖ ≤ U := by
    have he := coef_abs_dominates hE hN I ht hh hε hpad back x y
    rw [hI.1] at he
    exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left he hc))
  have hqo : ((N:ℝ)-1)⁻¹ ≤ 2*charge N := by
    unfold charge
    have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    rw [inv_eq_one_div,inv_eq_one_div,show (2:ℝ)*(1/N)=2/N by ring]
    apply (div_le_div_iff₀ (sub_pos.mpr hn) (by positivity : 0 < (N:ℝ))).2
    linarith
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hcW : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hFbound (u : ℝ) (hu : u∈Icc (I.b-I.h) I.b) :
    ‖F Kout u‖ ≤ charge N*‖Kout ((E.φ u I.b x).1-(E.φ u I.b y).1)‖+2*Cf*charge N := by
    have hfield : ‖ChaosF.E E.f u (E.φ u I.b x).1‖ ≤ Cf := by
      have he := hE.data.field_score_derivatives u ((ordConnected_Ioo).out hcW hb hu) (E.φ u I.b x) 0 (by omega)
      simpa only [norm_iteratedFDeriv_zero] using (le_trans (le_add_of_nonneg_right (norm_nonneg _)) he)
    unfold F
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hq,Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hn.le))]
    exact add_le_add_right ((mul_le_mul hqo hfield (norm_nonneg _) (by positivity)).trans_eq (by ring)) _
  have hKle (z : Pos) : ‖Kout z‖ ≤ ‖K z‖ := by
    unfold Kout K
    rw [xt_out_factor,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ.range (‖z‖/(I.d/4))).1])
  have hFconstant (u : ℝ) (hu : u∈Icc I.a I.b) : ‖F Kout u‖ ≤ (16+2*Cf)*charge N/I.d^2 := by
    have he := hFbound u (hsub hu)
    have he' := mul_le_mul_of_nonneg_left (xt_out_le hχ hE.cut hε hd ((E.φ u I.b x).1-(E.φ u I.b y).1)).2 hq
    have hd1 : I.d ≤ 1 := hI.2.symm ▸ (future_step_scales N hN).2.2.2.2.2.2.1.trans (future_step_scales N hN).2.2.2.2.2.2.2.1
    have hdi : 1 ≤ (I.d^2)⁻¹ := (one_le_inv₀ (pow_pos hd 2)).2 (by nlinarith)
    have he2 := mul_le_mul_of_nonneg_left hdi (show 0 ≤ 2*Cf*charge N by positivity [hE.data.C_pos.le])
    change charge N*‖Kout ((E.φ u I.b x).1-(E.φ u I.b y).1)‖ ≤ charge N*(16/I.d^2) at he'
    calc
      _ ≤ charge N*(16/I.d^2)+2*Cf*charge N := he.trans (add_le_add_left he' _)
      _ ≤ charge N*(16/I.d^2)+2*Cf*charge N*(I.d^2)⁻¹ := add_le_add_right (by simpa using he2) _
      _ = _ := by ring
  have hBnorm := pointwise_impulse_norm I.a I.b I.h ht.order hh ht.length back (F Kout) (hfb Kout hKout)
  have hBcap : ‖B‖ ≤ coefExteriorCap Cf CM N := by
    refine (hM.bound x (coefExterior χ I E back x y)).trans ((mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) CM) (norm_nonneg (coefExterior χ I E back x y))).trans ?_)
    refine (mul_le_mul_of_nonneg_left hBnorm hc).trans ?_
    have hInt := intervalIntegral.integral_mono_on (μ:=volume) ht.order ((hfb Kout hKout).norm.intervalIntegrable_of_Icc ht.order) intervalIntegrable_const hFconstant
    rw [intervalIntegral.integral_const,smul_eq_mul] at hInt
    have he := mul_le_mul_of_nonneg_right ht.length (show 0 ≤ (16+2*Cf)*charge N/I.d^2 by positivity [hE.data.C_pos.le])
    have h := (mul_le_mul_of_nonneg_left (hInt.trans he) hc)
    unfold coefExteriorCap
    rw [←hI.1,←hI.2]
    exact h.trans_eq (by ring)
  have hBenv : ‖B‖ ≤ U := by
    refine (hM.bound x (coefExterior χ I E back x y)).trans ((mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) CM) (norm_nonneg (coefExterior χ I E back x y))).trans ?_)
    refine (mul_le_mul_of_nonneg_left hBnorm hc).trans ?_
    have hCf : 0 ≤ Cf := hE.data.C_pos.le
    have hX (z : Phase) : ContinuousOn (fun u=>E.φ u I.b z) (Icc (I.b-I.h) I.b) :=
      (fun u hu=>(hE.flow.deriv I.b hb u ((ordConnected_Ioo).out hcW hb hu) z).continuousAt.continuousWithinAt)
    have hXK : ContinuousOn (fun u=>‖K ((E.φ u I.b x).1-(E.φ u I.b y).1)‖) (Icc (I.b-I.h) I.b) := (hK.comp_continuousOn ((hX x).fst.sub (hX y).fst)).norm
    have hdom : Ioc I.a I.b⊆Ioc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
    rw [intervalIntegral.integral_of_le ht.order]
    have hInt : (∫ u in Ioc I.a I.b,‖F Kout u‖) ≤ coefAbsImpulse E N Cf I.h I.b x y := by
      calc
        _ ≤ ∫ u in Ioc (I.b-I.h) I.b,‖F Kout u‖ := setIntegral_mono_set ((hC Kout hKout).norm.intervalIntegrable_of_Icc (by linarith)).1
          (ae_of_all _ fun _=>norm_nonneg _) (Filter.Eventually.of_forall hdom)
        _ ≤ ∫ u in Ioc (I.b-I.h) I.b,charge N*‖K ((E.φ u I.b x).1-(E.φ u I.b y).1)‖+2*Cf*charge N := setIntegral_mono_on
          ((hC Kout hKout).norm.intervalIntegrable_of_Icc (by linarith)).1
          (((hXK.const_mul _).add continuousOn_const).intervalIntegrable_of_Icc (by linarith)).1 measurableSet_Ioc
          (fun u hu=>(hFbound u (Ioc_subset_Icc_self hu)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hKle _) hq) _))
        _ = _ := by
          rw [←intervalIntegral.integral_of_le (by linarith : I.b-I.h ≤ I.b),intervalIntegral.integral_add
            ((hXK.const_mul _).intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const,
            intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
          unfold coefAbsImpulse K
          ring
    unfold U coefEnvelope
    rw [←hI.1]
    exact mul_le_mul_of_nonneg_left hInt hc
  refine ⟨hA,hBenv,hBcap,?_⟩
  have hdiff : endImp I E back x y-coefExterior χ I E back x y=
    impulseVec I.h (I.from' back) (I.to' back) (fun u=>charge N • Kin ((E.φ u I.b x).1-(E.φ u I.b y).1)) := by
    have hIcc : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := by cases back <;> simp [Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
    change impulseVec _ _ _ (F K)-impulseVec _ _ _ (F Kout)=_
    rw [←pointwise_impulse_sub _ _ _ _ _ (hIcc.symm ▸ hfb K hK) (hIcc.symm ▸ hfb Kout hKout)]
    congr 1
    funext u
    unfold F Kout outForce Kin K Env.K
    simp [smul_sub] <;> abel
  have hlin := (hM.linear x).map_sub (endImp I E back x y) (coefExterior χ I E back x y)
  change ‖M x (endImp I E back x y)-M x (coefExterior χ I E back x y)‖ ≤ _
  rw [←hlin,hdiff]
  refine (hM.bound x _).trans ((mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) CM) (norm_nonneg _)).trans ?_)
  apply mul_le_mul_of_nonneg_left _ hc
  have hX (z : Phase) : ContinuousOn (fun u=>E.φ u I.b z) (Icc (I.b-I.h) I.b) :=
    fun u hu=>(hE.flow.deriv I.b hb u ((ordConnected_Ioo).out hcW hb hu) z).continuousAt.continuousWithinAt
  have hNK : ContinuousOn (fun u=>charge N • Kin ((E.φ u I.b x).1-(E.φ u I.b y).1)) (Icc (I.b-I.h) I.b) :=
    (show ContinuousOn (fun _ : ℝ=>charge N) (Icc (I.b-I.h) I.b) from continuousOn_const).smul (hKin.comp_continuousOn ((hX x).fst.sub (hX y).fst))
  refine (pointwise_impulse_norm I.a I.b I.h ht.order hh ht.length back _ (hNK.mono hsub)).trans ?_
  rw [intervalIntegral.integral_of_le ht.order]
  have hdom : Ioc I.a I.b⊆Ioc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
  calc
    _ ≤ ∫ u in Ioc (I.b-I.h) I.b,‖charge N • Kin ((E.φ u I.b x).1-(E.φ u I.b y).1)‖ :=
      setIntegral_mono_set (hNK.norm.intervalIntegrable_of_Icc (by linarith)).1 (ae_of_all _ fun _=>norm_nonneg _) (Filter.Eventually.of_forall hdom)
    _ = _ := by
      simp_rw [norm_smul,Real.norm_of_nonneg hq,integral_const_mul,←intervalIntegral.integral_of_le (by linarith : I.b-I.h ≤ I.b)]
      rfl

end ChaosF.Proofs
