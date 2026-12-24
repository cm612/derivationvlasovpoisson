module
public import ChaosF.Section6.Proofs.CoarseShellWeights
public import ChaosF.Section6.Proofs.CoarseSecondOccupation
public import ChaosF.Section6.Proofs.CoarseKernelBounds

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Fourth row moment for the common inverse-square temporal majorant. -/
theorem coarse_square_kernel_fourth {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s α τ : ℝ} (hs : s ∈ paddedWindow T pad) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hwin : Icc α (α+τ) ⊆ paddedWindow T pad) (hsmall : C*τ^2 ≤ 1/8)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    (z : Phase) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ z', (∫⁻ t in Icc α (α+τ), ENNReal.ofReal (((R+‖(φ t s z).1-(φ t s z').1‖)^2)⁻¹))^4 ∂μ ≤
      ENNReal.ofReal ((4096*K*τ*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c)+τ^4)*17^4/R^2) := by
  let I := Icc α (α+τ)
  let k := fun t : ℝ => max α (min (α+τ) t)
  have hk : Continuous k := by unfold k; fun_prop
  have hki (t : ℝ) : k t ∈ I := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hke (t : ℝ) (ht : t ∈ I) : k t = t := by unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hc : Continuous (fun p : Phase × ℝ => φ (k p.2) s p.1) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn ?_
    exact fun p _ => ⟨hwin (hki p.2),hs,mem_univ _⟩
  have h0 : Continuous (fun p : Phase × ℝ => φ (k p.2) s z) := by
    apply continuousOn_univ.mp
    refine hφ.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_const)).continuousOn ?_
    exact fun p _ => ⟨hwin (hki p.2),hs,mem_univ _⟩
  let d := fun p : Phase × ℝ => ‖(φ (k p.2) s z).1-(φ (k p.2) s p.1).1‖
  have hd : Measurable d := (h0.measurable.fst.sub hc.measurable.fst).norm
  let L := 4096*K*τ*(8*C*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK C c)
  have hC := hf.C_pos.le
  have hmass := coarseMassK_nonneg C c hC
  have hlog : 0 ≤ Real.logb 2 (1/R) := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hR).mpr (by simpa using hR1))
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : 0 ≤ L+τ^4 := by positivity
  let a := fun r : ℝ => ENNReal.ofReal (r*Real.sqrt r)
  have hM (r : ℝ) (hr : R ≤ r) : ∫⁻ z', volume {t ∈ I | d (z',t) ≤ r}^4 ∂μ ≤ ENNReal.ofReal (L+τ^4)*(a r)^4 := by
    have hr0 := hR.trans_le hr
    have he (z' : Phase) : {t ∈ I | d (z',t) ≤ r} = {t ∈ I | ‖(φ t s z).1-(φ t s z').1‖ ≤ r} := by
      ext t
      constructor <;> rintro ⟨ht,hh⟩
      · refine ⟨ht,?_⟩
        simpa only [d,hke t ht] using hh
      · refine ⟨ht,?_⟩
        simpa only [d,hke t ht] using hh
    simp_rw [he]
    have hv := coarse_ref_occupation_fourth_uniform hf hφ hs hτ hτ1 hwin hsmall μ K hK hμ z R r hR hR1 hr
    calc
      _ ≤ ENNReal.ofReal (L*r^6) := hv.trans_eq (by unfold L; congr 1; ring)
      _ ≤ ENNReal.ofReal ((L+τ^4)*r^6) := by gcongr; exact le_add_of_nonneg_right (pow_nonneg hτ.le _)
      _ = _ := by
        unfold a
        rw [←ENNReal.ofReal_pow (by positivity : 0 ≤ r*Real.sqrt r),←ENNReal.ofReal_mul hL']
        congr 1
        have hh := Real.sq_sqrt hr0.le
        rw [mul_pow,show Real.sqrt r^4=r^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hh]]
        ring
  have hTime : (volume I)^4 ≤ ENNReal.ofReal (L+τ^4) := by
    unfold I
    rw [Real.volume_Icc,show α+τ-α=τ by ring,←ENNReal.ofReal_pow hτ.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨n,hn,hm⟩ := coarse_time_shell_moment μ I measurableSet_Icc d hd (fun _ => norm_nonneg _) R hR hR1 2 4 (by decide) (ENNReal.ofReal (L+τ^4)) a hTime hM
  have he (z' : Phase) : ∫⁻ t in I, ENNReal.ofReal (((R+d (z',t))^2)⁻¹) =
      ∫⁻ t in I, ENNReal.ofReal (((R+‖(φ t s z).1-(φ t s z').1‖)^2)⁻¹) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with t ht
    simp only [d,hke t ht]
  simp_rw [he] at hm
  refine hm.trans ?_
  calc
    _ ≤ ENNReal.ofReal (L+τ^4)*(ENNReal.ofReal (17/Real.sqrt R))^4 := by
      gcongr
      exact coarse_weight_fourth_two R hR hR1 n
    _ = _ := by
      rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul hL']
      congr 1
      have hsR := Real.sqrt_pos.mpr hR
      have heR := Real.sq_sqrt hR.le
      rw [div_pow]
      have hh : Real.sqrt R^4=R^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,heR]
      rw [hh]
      unfold L
      ring

theorem coarse_fourth_row_bounds {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal ((coarseB F N s z z')^4 + (coarseC F N s z z'/scRf N)^4) ∂μ ≤
      ENNReal.ofReal (17*(charge N*scTau N/scRf N)^4*
        ((4096*K*scTau N*(8*Cf*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/scRf N)+2)+coarseMassK Cf cf)+scTau N^4)*17^4/scRf N^2)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hR1 : scRf N ≤ 1 := (od_scRf_bounds (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)).2
  have hτ1 : scTau N ≤ 1 := by
    unfold scTau powScale
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)
    exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])).trans_eq (Real.rpow_zero _)
  let R := scRf N
  let τ := scTau N
  let I := Icc F.α F.θ
  let J := F.hor N
  let D := charge N*τ/R
  have hD : 0 ≤ D := by unfold D R τ charge scTau scRf powScale; positivity
  have hsub : I ⊆ J := Icc_subset_Icc le_rfl (by linarith [h.ok.length])
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hwin (t : ℝ) (ht : t ∈ J) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,ht.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,ht.2]⟩
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  have hα : F.α ∈ J := ⟨le_rfl,by linarith⟩
  let x := fun p : Phase × ℝ => (F.E.φ (k p.2) s z).1-(F.E.φ (k p.2) s p.1).1
  let v := fun z' : Phase => (F.E.φ F.α s z).2-(F.E.φ F.α s z').2
  let b := fun p : Phase × ℝ => ((R+‖x p‖)^3)⁻¹
  let c := fun p : Phase × ℝ => Pred.Xi N (x p) (v p.1)/(R+‖x p‖)^2
  let u := fun p : Phase × ℝ => ((R+‖x p‖)^2)⁻¹
  let U := fun z' : Phase => ∫⁻ t in J, ENNReal.ofReal (u (z',t))
  have hx : Measurable x := (hc.measurable.comp (measurable_const.prodMk measurable_snd)).fst.sub hc.measurable.fst
  have hv : Measurable v := measurable_const.sub (coarse_reference_transport h.env.data h.env.flow hs (hwin _ hα)).1.measurable.snd
  have hb : Measurable b := ((measurable_const.add hx.norm).pow_const _).inv
  have hXi : Measurable (fun p : Phase × ℝ => Pred.Xi N (x p) (v p.1)) := by
    unfold Pred.Xi
    exact (Measurable.ite (measurableSet_le hx.norm measurable_const) measurable_const measurable_const).add
      (Measurable.ite ((measurableSet_le hx.norm measurable_const).inter (measurableSet_le (hv.comp measurable_fst).norm measurable_const)) measurable_const measurable_const)
  have hc' : Measurable c := hXi.div ((measurable_const.add hx.norm).pow_const _)
  have hu : Measurable u := ((measurable_const.add hx.norm).pow_const _).inv
  have hXi0 (p : Phase × ℝ) : 0 ≤ Pred.Xi N (x p) (v p.1) ∧ Pred.Xi N (x p) (v p.1) ≤ 2 := by
    unfold Pred.Xi
    split_ifs <;> norm_num
  have hb0 (p : Phase × ℝ) : 0 ≤ b p := by unfold b; positivity
  have hc0 (p : Phase × ℝ) : 0 ≤ c p := div_nonneg (hXi0 p).1 (sq_nonneg _)
  have hu0 (p : Phase × ℝ) : 0 ≤ u p := by unfold u; positivity
  have hbU (p : Phase × ℝ) : b p ≤ (1/R)*u p := by
    unfold b u
    rw [pow_succ, mul_inv,one_div]
    calc
      _ ≤ ((R+‖x p‖)^2)⁻¹ * R⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hR (le_add_of_nonneg_right (norm_nonneg (x p)))) (by positivity)
      _ = _ := mul_comm _ _
  have hcU (p : Phase × ℝ) : c p ≤ 2*u p := by
    unfold c u
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hXi0 p).2 (by positivity)
  have huB (p : Phase × ℝ) : u p ≤ (R^2)⁻¹ := by unfold u; apply inv_anti₀ (by positivity : 0 < R^2); gcongr; exact le_add_of_nonneg_right (norm_nonneg _)
  have hFinI : (volume : Measure ℝ) I < ∞ := measure_Icc_lt_top
  have hInt (g : Phase × ℝ → ℝ) (hg : Measurable g) (h0 : ∀ p, 0 ≤ g p) (A : ℝ) (hA : ∀ p, g p ≤ A) (z' : Phase) :
      IntegrableOn (fun t => g (z',t)) I := by
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable A (Filter.Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (h0 _)]; exact hA _)
  have hbInt := hInt b hb hb0 ((1/R)*(R^2)⁻¹) fun p => (hbU p).trans (mul_le_mul_of_nonneg_left (huB p) (by positivity))
  have hcInt := hInt c hc' hc0 (2*(R^2)⁻¹) fun p => (hcU p).trans (mul_le_mul_of_nonneg_left (huB p) (by norm_num))
  have hb_eq (z' : Phase) : coarseB F N s z z' = charge N*τ*∫ t in I, b (z',t) := by
    unfold coarseB τ
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [b,x,R]
    rw [hke t (hsub ht)]
  have hc_eq (z' : Phase) : coarseC F N s z z' = charge N*τ*∫ t in I, c (z',t) := by
    unfold coarseC τ
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [c,x,v,R]
    rw [hke t (hsub ht)]
  have hB (z' : Phase) : ENNReal.ofReal (coarseB F N s z z') ≤ ENNReal.ofReal D * U z' := by
    rw [hb_eq,ENNReal.ofReal_mul (by unfold charge τ scTau powScale; positivity),
      ofReal_integral_eq_lintegral_ofReal (hbInt z') (Filter.Eventually.of_forall fun t => hb0 _)]
    calc
      _ ≤ ENNReal.ofReal (charge N*τ)*∫⁻ t in I, ENNReal.ofReal ((1/R)*u (z',t)) := by
        gcongr
        exact hbU _
      _ = ENNReal.ofReal D * ∫⁻ t in I, ENNReal.ofReal (u (z',t)) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1/R)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,←ENNReal.ofReal_mul (by unfold charge τ scTau powScale; positivity)]
        congr 1; unfold D; ring
      _ ≤ _ := by
        unfold U
        apply mul_le_mul_right
        exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hC (z' : Phase) : ENNReal.ofReal (coarseC F N s z z'/R) ≤ ENNReal.ofReal (2*D)*U z' := by
    rw [hc_eq,show charge N*τ*(∫ t in I, c (z',t))/R = D*(∫ t in I, c (z',t)) by unfold D; ring,ENNReal.ofReal_mul hD,
      ofReal_integral_eq_lintegral_ofReal (hcInt z') (Filter.Eventually.of_forall fun t => hc0 _)]
    calc
      _ ≤ ENNReal.ofReal D * ∫⁻ t in I, ENNReal.ofReal (2*u (z',t)) := by
        gcongr
        exact hcU _
      _ = ENNReal.ofReal (2*D)*∫⁻ t in I, ENNReal.ofReal (u (z',t)) := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ac_rfl
      _ ≤ _ := by
        unfold U
        apply mul_le_mul_right
        exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hm := coarse_square_kernel_fourth h.env.data h.env.flow hs hτ hτ1 hwin hsmall μ K hK hμ z R hR hR1
  have hu_eq (z' : Phase) : U z' = ∫⁻ t in J, ENNReal.ofReal (((R+‖(F.E.φ t s z).1-(F.E.φ t s z').1‖)^2)⁻¹) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with t ht
    simp only [u,x,hke t ht]
  let M := (4096*K*τ*(8*Cf*RepulsiveChaos.spatialBallConstant^2*(Real.logb 2 (1/R)+2)+coarseMassK Cf cf)+τ^4)*17^4/R^2
  have hm' : ∫⁻ z', (U z')^4 ∂μ ≤ ENNReal.ofReal M := by simp_rw [hu_eq]; exact hm
  have hpoint (z' : Phase) : ENNReal.ofReal ((coarseB F N s z z')^4+(coarseC F N s z z'/R)^4) ≤
      ENNReal.ofReal (17*D^4)*(U z')^4 := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_pow (coarseB_nonneg F N s z z'),ENNReal.ofReal_pow (div_nonneg (coarseC_nonneg F N s z z') hR.le)]
    calc
      _ ≤ (ENNReal.ofReal D*U z')^4+(ENNReal.ofReal (2*D)*U z')^4 := by gcongr <;> first | exact hB z' | exact hC z'
      _ = _ := by
        rw [mul_pow,mul_pow,←add_mul,←ENNReal.ofReal_pow hD,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  change ∫⁻ z', ENNReal.ofReal ((coarseB F N s z z')^4+(coarseC F N s z z'/R)^4) ∂μ ≤ _
  calc
    _ ≤ ∫⁻ z', ENNReal.ofReal (17*D^4)*(U z')^4 ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal (17*D^4)*∫⁻ z', (U z')^4 ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (17*D^4)*ENNReal.ofReal M := mul_le_mul_right hm' _
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity)]

end ChaosF.Proofs
