module
public import RepulsiveChaos.Stress.Rest.TransitionBounds
public import RepulsiveChaos.Stress.Rest.Assemble
public import RepulsiveChaos.Stress.Chord.CorrectionAssemble

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal
open StressChord

/-- B9a, with the approved frame membership premise. -/
theorem correctionIntegrand_split {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ)
    (c : FrameTests d) (b : Frame) (i j : Fin n) (hc : c.Valid) (hb : b ∈ c.frames) :
    correctionIntegrand a P H τ c b i j =
      i1Core a P H τ (c.test b) b i j (scaledN a H τ i j) + i2Core a P H τ (c.test b) b i j :=
  correctionIntegrand_split_of_mem a P H τ c b i j hc hb

noncomputable def fastLevel {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n) : ℝ≥0∞ :=
  ∑' e : ℝ × ℝ, if DeepExcursion (fun t => scaledR a H t i j) (H*s) rho e ∧
    (1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖) then 1 else 0

noncomputable def frozenLevel {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s rho : ℝ) (c : FrameTests d) (i j : Fin n) : ℝ≥0∞ :=
  ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e then
    ∑ b ∈ c.frames, ∫⁻ t in Icc e.1 e.2, ENNReal.ofReal (frozenMajorant p a P H t (c.test b) b i j) else 0

noncomputable def correctionLevel {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H s rho : ℝ)
    (c : FrameTests d) (i j : Fin n) : ℝ :=
  ∑' e : ℝ × ℝ, if CompleteExcursion (fun t => scaledR a H t i j) (H*s) rho e then
    ciSum a P H e.2 c i j-ciSum a P H e.1 c i j else 0

theorem fastLevel_aemeasurable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) :
    AEMeasurable (fun rho => fastLevel a H s rho i j) (volume.restrict (Icc (1/2:ℝ) 1)) := by
  obtain ⟨count,pairs,hcount,hpairs,hd⟩ := scaled_deep_enum p a ha hH hs i j hij
  let W := fun t => scaledW a H (restClamp (H*s) t) i j
  have hW : Continuous W := scaledW_clamp_cont p a ha hH hs i j
  let F : ℕ → ℝ → ℝ≥0∞ := fun m rho => if m < count rho ∧
    (1 < ‖W (pairs m rho).1‖ ∨ 1 < ‖W (pairs m rho).2‖) then 1 else 0
  have hF (m : ℕ) : Measurable (F m) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const hcount).inter
        ((measurableSet_lt measurable_const ((hW.measurable.comp (measurable_fst.comp (hpairs m))).norm)).union
          (measurableSet_lt measurable_const ((hW.measurable.comp (measurable_snd.comp (hpairs m))).norm)))
    · exact measurable_const
    · exact measurable_const
  have hmF : Measurable (fun rho => ∑' m : ℕ,F m rho) := Measurable.tsum hF
  refine hmF.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with rho hρ
  obtain ⟨h1,h2,h3⟩ := hd rho hρ
  let I := Finset.range (count rho)
  let X := fun e : ℝ × ℝ => if DeepExcursion (fun t => scaledR a H t i j) (H*s) rho e ∧
    (1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖) then (1:ℝ≥0∞) else 0
  have hx : ∀ e ∉ I.image (fun m => pairs m rho), X e = 0 := by
    intro e he
    have hn : ¬DeepExcursion (fun t => scaledR a H t i j) (H*s) rho e := by
      intro hh
      obtain ⟨m,hm,hme⟩ := h2 e hh
      exact he (Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr hm,hme⟩)
    simp [X,hn]
  have hinj : Set.InjOn (fun m => pairs m rho) ↑I := fun m hm l hl he =>
    h3 m l (Finset.mem_range.mp hm) (Finset.mem_range.mp hl) he
  change (∑' m : ℕ,F m rho) = ∑' e : ℝ × ℝ,X e
  rw [tsum_eq_sum (s:=I) (fun m hm => by simp [F,show ¬m < count rho from fun h => hm (Finset.mem_range.mpr h)]),
    tsum_eq_sum hx,Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro m hm
  have he := h1 m (Finset.mem_range.mp hm)
  have hleft : (pairs m rho).1 ∈ Icc 0 (H*s) := ⟨he.1,he.2.1.le.trans he.2.2.1⟩
  have hright : (pairs m rho).2 ∈ Icc 0 (H*s) := ⟨he.1.trans he.2.1.le,he.2.2.1⟩
  simp only [F,X,W,Finset.mem_range.mp hm,true_and,restClamp_eq hleft,restClamp_eq hright,he]

theorem correctionLevel_aemeasurable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) :
    AEMeasurable (fun rho => correctionLevel a P H s rho c i j) volume := by
  obtain ⟨g,hg,heq,_,_⟩ := scaledR_c1_extension p a ha hH hs hij
  have h := complete_difference_aemeasurable (mul_nonneg (speedScale_pos hH).le hs.1) hg
    (ciSum_cont p a ha hH hs P c hc i j hij)
  refine h.congr (Eventually.of_forall (fun rho => ?_))
  unfold correctionLevel
  apply tsum_congr
  intro e
  rw [complete_congr_interval heq e]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem correctionLevel_bound {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (P : CoordinateProj d) (c : FrameTests d)
    (hc : c.Valid) (i j : Fin n) (hij : i ≠ j) {CI CR : ℝ} (hCI : 0 ≤ CI) (hCR : 0 ≤ CR)
    (hCap : ∀ t ∈ Icc 0 (H*s), |ciSum a P H t c i j| ≤ CI)
    (hRet : ∀ rho ≤ 1, ∀ e, retainedExcursion a H s rho i j e →
      ENNReal.ofReal |ciSum a P H e.2 c i j-ciSum a P H e.1 c i j| ≤
        ENNReal.ofReal CR * (ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H c i j e) +
          ∑ b ∈ c.frames,∫⁻ t in Icc e.1 e.2,ENNReal.ofReal (frozenMajorant p a P H t (c.test b) b i j))) :
    ∀ᵐ rho ∂volume.restrict (Icc (1/2:ℝ) 1),
      ENNReal.ofReal |correctionLevel a P H s rho c i j| ≤
        ENNReal.ofReal (∫ t in Icc 0 (H*s),shellD p a P H c i j t) +
        ENNReal.ofReal (2*CI)*fastLevel a H s rho i j +
        ENNReal.ofReal CR*(pairLevel a P H s rho c i j+frozenLevel p a P H s rho c i j) := by
  obtain ⟨g,hg,heq,_,_⟩ := scaledR_c1_extension p a ha hH hs hij
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc,
    ae_mono Measure.restrict_le_self (complete_ae_finite g (mul_nonneg (speedScale_pos hH).le hs.1) hg)] with rho hρ hfin
  obtain ⟨es,hes'⟩ := hfin
  let C := fun e => CompleteExcursion (fun t => scaledR a H t i j) (H*s) rho e
  let D := fun e => DeepExcursion (fun t => scaledR a H t i j) (H*s) rho e
  let R := fun e => retainedExcursion a H s rho i j e
  let Q := fun e : ℝ × ℝ => 1 < ‖scaledW a H e.1 i j‖ ∨ 1 < ‖scaledW a H e.2 i j‖
  let Δ := fun e : ℝ × ℝ => ciSum a P H e.2 c i j-ciSum a P H e.1 c i j
  let w := fun e => ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H c i j e)
  let J := fun e : ℝ × ℝ => ∑ b ∈ c.frames,∫⁻ t in Icc e.1 e.2,ENNReal.ofReal (frozenMajorant p a P H t (c.test b) b i j)
  have hes (e : ℝ × ℝ) : e ∈ es ↔ C e := (hes' e).trans (complete_congr_interval heq e)
  have hDC (e : ℝ × ℝ) (he : D e) : C e := ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1⟩
  have hRC (e : ℝ × ℝ) (he : R e) : C e := hDC e he.1
  have hS := shallow_finset_abs_le p a ha hH hs P c hc i j hij hρ (es.filter (fun e => ¬D e))
    (fun e he => ⟨(hes e).mp (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)
  have hcΔ (e : ℝ × ℝ) (he : C e) : |Δ e| ≤ 2*CI := by
    have hleft : e.1 ∈ Icc 0 (H*s) := ⟨he.1,he.2.1.le.trans he.2.2.1⟩
    have hright : e.2 ∈ Icc 0 (H*s) := ⟨he.1.trans he.2.1.le,he.2.2.1⟩
    unfold Δ
    have hh := abs_sub_le (ciSum a P H e.2 c i j) (0:ℝ) (ciSum a P H e.1 c i j)
    simp only [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by linarith [hCap _ hleft,hCap _ hright])
  have hterm (e : ℝ × ℝ) (he : e ∈ es) :
      ENNReal.ofReal |Δ e| ≤ (if ¬D e then ENNReal.ofReal |Δ e| else 0) +
        ENNReal.ofReal (2*CI)*(if D e ∧ Q e then 1 else 0) +
        ENNReal.ofReal CR*((if R e then w e else 0)+(if R e then J e else 0)) := by
    by_cases hd : D e
    · by_cases hq : Q e
      · have hn : ¬R e := by intro h; exact hq.elim (not_lt_of_ge h.2.1) (not_lt_of_ge h.2.2)
        simp only [hd,not_true_eq_false,if_false,true_and,hq,if_true,hn,mul_one,zero_add,add_zero,mul_zero]
        exact ENNReal.ofReal_le_ofReal (hcΔ e ((hes e).mp he))
      · have hret : R e := by
          unfold R retainedExcursion
          exact ⟨hd,le_of_not_gt (fun h => hq (Or.inl h)),le_of_not_gt (fun h => hq (Or.inr h))⟩
        simp only [hd,not_true_eq_false,if_false,true_and,hq,if_true,hret,mul_zero,zero_add]
        exact hRet rho hρ.2 e hret
    · have hn : ¬R e := fun h => hd h.1
      simp [hd,hn]
  have hCsum : correctionLevel a P H s rho c i j = ∑ e ∈ es,Δ e := by
    unfold correctionLevel
    rw [tsum_eq_sum (s:=es)]
    · apply Finset.sum_congr rfl; intro e he; rw [if_pos ((hes e).mp he)]
    · intro e he; rw [if_neg (fun h => he ((hes e).mpr h))]
  have hFsum : fastLevel a H s rho i j = ∑ e ∈ es, if D e ∧ Q e then 1 else 0 := by
    unfold fastLevel
    exact tsum_eq_sum (fun e he => by
      have hd : ¬D e := fun h => he ((hes e).mpr (hDC e h))
      simp [D,Q,hd])
  have hRsum : pairLevel a P H s rho c i j = ∑ e ∈ es, if R e then w e else 0 := by
    unfold pairLevel
    exact tsum_eq_sum (fun e he => by
      have hn : ¬R e := fun h => he ((hes e).mpr (hRC e h))
      simp [R,w,hn])
  have hJsum : frozenLevel p a P H s rho c i j = ∑ e ∈ es, if R e then J e else 0 := by
    unfold frozenLevel
    exact tsum_eq_sum (fun e he => by
      have hn : ¬R e := fun h => he ((hes e).mpr (hRC e h))
      simp [R,J,hn])
  rw [hCsum,hFsum,hRsum,hJsum]
  calc
    _ ≤ ENNReal.ofReal (∑ e ∈ es, |Δ e|) := ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e ∈ es, ENNReal.ofReal |Δ e| := ENNReal.ofReal_sum_of_nonneg (fun e _ => abs_nonneg _)
    _ ≤ ∑ e ∈ es, ((if ¬D e then ENNReal.ofReal |Δ e| else 0) +
        ENNReal.ofReal (2*CI)*(if D e ∧ Q e then 1 else 0) +
        ENNReal.ofReal CR*((if R e then w e else 0)+(if R e then J e else 0))) := Finset.sum_le_sum hterm
    _ = (∑ e ∈ es.filter (fun e => ¬D e), ENNReal.ofReal |Δ e|) +
        ENNReal.ofReal (2*CI)*(∑ e ∈ es, if D e ∧ Q e then 1 else 0) +
        ENNReal.ofReal CR*((∑ e ∈ es, if R e then w e else 0)+(∑ e ∈ es, if R e then J e else 0)) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_filter]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => abs_nonneg (Δ e))]
      exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hS) le_rfl) le_rfl


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
/-- The integrated absolute complete-excursion sum, with the shell coefficient
left untouched for the final absorption. -/
theorem complete_level_budget :
    ∃ CI CR CF CB : ℝ, 0 < CI ∧ 0 < CR ∧ 0 < CF ∧ 0 < CB ∧
      ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) {H s : ℝ}, (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (∀ i j, i ≠ j → ∀ t ∈ Icc 0 (H*s), |ciSum a P H t c i j| ≤ CI) ∧
      IntegrableOn (fun rho => ell p H * ∑ i,∑ j ∈ Finset.Ioi i,|correctionLevel a P H s rho c i j|) (Icc (1/2:ℝ) 1) ∧
      (∫ rho in Icc (1/2:ℝ) 1, ell p H * ∑ i,∑ j ∈ Finset.Ioi i,|correctionLevel a P H s rho c i j|) ≤
        ell p H*(∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 (H*s),shellD p a P H c i j t) +
        2*CI*CF*budgetW p a s+CR*((excursionBudget p a s).toReal+
          CB*(p.lam*(budgetB p a s+p.k*budgetE a s)+chordBudgetU p a P H s c)) := by
  obtain ⟨CI,hCI,hcap⟩ := correctionIntegrand_sum_le
  obtain ⟨CR,hCR,hret⟩ := retained_endpoint_variation
  obtain ⟨CF,hCF,hfast⟩ := fast_endpoint_excursions
  obtain ⟨CB,hCB,hfrozen⟩ := frozen_level_budget
  obtain ⟨CE,hCE,hfinite⟩ := excursionBudget_lt_top
  refine ⟨CI,CR,CF,CB,hCI,hCR,hCF,hCB,?_⟩
  intro n d p a ha P H s hd hH hs c hc
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 < ell p H := by unfold ell; exact div_pos hlam (sq_pos_of_pos (speedScale_pos hH))
  have hCap (i j : Fin n) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Icc 0 (H*s)) :
      |ciSum a P H t c i j| ≤ CI := by
    have hn : ‖scaledN a H t i j‖ = 1 :=
      norm_relN_eq_one a (t/H) i j (ha.distinct _ (map_time_mem hH1 hs ht) i j hij).ne'
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hcap a P H t c hc i j hn)
  refine ⟨hCap,?_⟩
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let L := fun rho => ell p H * ∑ i,∑ j ∈ Finset.Ioi i,|correctionLevel a P H s rho c i j|
  let S := ell p H*(∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 (H*s),shellD p a P H c i j t)
  let X := fun rho => ENNReal.ofReal (ell p H)*∑ i,∑ j ∈ Finset.Ioi i,fastLevel a H s rho i j
  let U := fun rho => levelBudget p a P H s rho c (fun _ _ _ => True)
  let J := fun rho => ENNReal.ofReal (ell p H)*∑ i,∑ j ∈ Finset.Ioi i,frozenLevel p a P H s rho c i j
  let M := p.lam*(budgetB p a s+p.k*budgetE a s)+chordBudgetU p a P H s c
  let E := (excursionBudget p a s).toReal
  have hL0 (rho : ℝ) : 0 ≤ L rho := mul_nonneg hell.le (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)))
  have hS0 : 0 ≤ S := mul_nonneg hell.le (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    integral_nonneg (shellD_nonneg p a P H c i j))))
  have hB := (budgets_continuous_nonneg p a ha).2.2.2.1 s hs
  have hW0 := hB.1
  have hM0 : 0 ≤ M := by
    unfold M
    exact add_nonneg (mul_nonneg hlam.le (add_nonneg hB.2.2.1 (mul_nonneg (by positivity) hB.2.2.2)))
      (chordBudgetU_nonneg ha P hH hs c hc)
  have hEfin : excursionBudget p a s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfinite p a ha s hs)
  have hUbound : (∫⁻ rho,U rho ∂μ) ≤ ENNReal.ofReal E := by
    unfold E
    rw [ENNReal.ofReal_toReal hEfin]
    apply le_sSup
    exact ⟨d,hd,P,H,c,hH,hc,rfl⟩
  have hXbound : (∫⁻ rho,X rho ∂μ) ≤ ENNReal.ofReal (CF*budgetW p a s) := by
    unfold X μ fastLevel
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact hfast p a ha hH hs
  have hJbound : (∫⁻ rho,J rho ∂μ) ≤ ENNReal.ofReal (CB*M) := hfrozen p a ha P H s hH hs c hc
  have hXm : AEMeasurable X μ := by
    have hrow (i : Fin n) : AEMeasurable (fun rho => ∑ j ∈ Finset.Ioi i,fastLevel a H s rho i j) μ := by
      have hh := Finset.aemeasurable_sum (Finset.Ioi i) (f := fun j rho => fastLevel a H s rho i j)
        (fun j hj => fastLevel_aemeasurable p a ha hH hs i j (ne_of_lt (Finset.mem_Ioi.mp hj)))
      convert hh using 1
      funext rho
      rw [Finset.sum_apply]
    have hh := Finset.aemeasurable_sum Finset.univ (f := fun i rho => ∑ j ∈ Finset.Ioi i,fastLevel a H s rho i j)
      (fun i _ => hrow i)
    exact aemeasurable_const.mul (by
      convert hh using 1
      funext rho
      rw [Finset.sum_apply])
  have hUm : AEMeasurable U μ := levelBudget_aemeasurable p a ha hH hs P c hc
  have hLm : AEMeasurable L μ := by
    have hrow (i : Fin n) : AEMeasurable (fun rho => ∑ j ∈ Finset.Ioi i,|correctionLevel a P H s rho c i j|) μ := by
      have hfm (j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (fun rho => |correctionLevel a P H s rho c i j|) μ :=
        continuous_abs.measurable.comp_aemeasurable ((correctionLevel_aemeasurable p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj))).mono_measure Measure.restrict_le_self)
      have hh := Finset.aemeasurable_sum (Finset.Ioi i) (f := fun j rho => |correctionLevel a P H s rho c i j|) hfm
      convert hh using 1
      funext rho
      rw [Finset.sum_apply]
    have hh := Finset.aemeasurable_sum Finset.univ (f := fun i rho => ∑ j ∈ Finset.Ioi i,|correctionLevel a P H s rho c i j|)
      (fun i _ => hrow i)
    exact aemeasurable_const.mul (by
      convert hh using 1
      funext rho
      rw [Finset.sum_apply])
  have hpair : ∀ᵐ rho ∂μ, ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      ENNReal.ofReal |correctionLevel a P H s rho c i j| ≤
        ENNReal.ofReal (∫ t in Icc 0 (H*s),shellD p a P H c i j t) +
        ENNReal.ofReal (2*CI)*fastLevel a H s rho i j +
        ENNReal.ofReal CR*(pairLevel a P H s rho c i j+frozenLevel p a P H s rho c i j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ Finset.Ioi i
    · have hij := ne_of_lt (Finset.mem_Ioi.mp hj)
      exact (correctionLevel_bound p a ha hH hs P c hc i j hij hCI.le hCR.le (hCap i j hij)
        (fun rho hρ e he => hret p a ha hH hs hρ P c hc i j hij e he)).mono (fun rho hh _ => hh)
    · exact Eventually.of_forall (fun _ h => (hj h).elim)
  have hpt : ∀ᵐ rho ∂μ, ENNReal.ofReal (L rho) ≤ ENNReal.ofReal S+ENNReal.ofReal (2*CI)*X rho+
      ENNReal.ofReal CR*(U rho+J rho) := by
    filter_upwards [hpair] with rho hr
    unfold L S X U J levelBudget
    rw [ENNReal.ofReal_mul hell.le,ENNReal.ofReal_mul hell.le,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => integral_nonneg (shellD_nonneg p a P H c i j)))]
    simp only [and_true,pairLevel]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => Finset.sum_le_sum (s := Finset.Ioi i) (fun j hj => hr i j hj))
    have hsum' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ ENNReal.ofReal (ell p H) from bot_le)
    have hsumA (i : Fin n) : ENNReal.ofReal (∑ j ∈ Finset.Ioi i, |correctionLevel a P H s rho c i j|) =
        ∑ j ∈ Finset.Ioi i, ENNReal.ofReal |correctionLevel a P H s rho c i j| :=
      ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)
    have hsumB (i : Fin n) : ENNReal.ofReal (∑ j ∈ Finset.Ioi i, ∫ t in Icc 0 (H*s),shellD p a P H c i j t) =
        ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (∫ t in Icc 0 (H*s),shellD p a P H c i j t) :=
      ENNReal.ofReal_sum_of_nonneg (fun j _ => integral_nonneg (shellD_nonneg p a P H c i j))
    simp_rw [hsumA,hsumB]
    simp only [pairLevel] at hsum'
    refine hsum'.trans_eq ?_
    simp_rw [Finset.sum_add_distrib,← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib]
    ring
  have hvol : μ univ ≤ 1 := by
    change volume.restrict (Icc (1/2:ℝ) 1) univ ≤ 1
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    norm_num
  have hV : (∫⁻ _rho,ENNReal.ofReal S ∂μ) ≤ ENNReal.ofReal S := by
    rw [lintegral_const]
    exact (mul_le_mul_of_nonneg_left hvol (show 0 ≤ ENNReal.ofReal S from bot_le)).trans_eq (mul_one _)
  have hLbound : (∫⁻ rho,ENNReal.ofReal (L rho) ∂μ) ≤
      ENNReal.ofReal (S+2*CI*CF*budgetW p a s+CR*(E+CB*M)) := by
    calc
      _ ≤ ∫⁻ rho,ENNReal.ofReal S+ENNReal.ofReal (2*CI)*X rho+ENNReal.ofReal CR*(U rho+J rho) ∂μ := lintegral_mono_ae hpt
      _ = (∫⁻ rho,ENNReal.ofReal S ∂μ)+ENNReal.ofReal (2*CI)*(∫⁻ rho,X rho ∂μ)+
          ENNReal.ofReal CR*((∫⁻ rho,U rho ∂μ)+(∫⁻ rho,J rho ∂μ)) := by
        have hm1 : AEMeasurable (fun rho => ENNReal.ofReal S+ENNReal.ofReal (2*CI)*X rho) μ :=
          aemeasurable_const.add (aemeasurable_const.mul hXm)
        have hm0 : AEMeasurable (fun _rho : ℝ => ENNReal.ofReal S) μ := aemeasurable_const
        rw [lintegral_add_left' hm1,lintegral_add_left' hm0,
          lintegral_const_mul' (ENNReal.ofReal (2*CI)) X ENNReal.ofReal_ne_top,
          lintegral_const_mul' (ENNReal.ofReal CR) (fun rho => U rho+J rho) ENNReal.ofReal_ne_top,
          lintegral_add_left' hUm]
      _ ≤ ENNReal.ofReal S+ENNReal.ofReal (2*CI)*ENNReal.ofReal (CF*budgetW p a s)+
          ENNReal.ofReal CR*(ENNReal.ofReal E+ENNReal.ofReal (CB*M)) :=
        add_le_add (add_le_add hV (mul_le_mul_of_nonneg_left hXbound bot_le)) (mul_le_mul_of_nonneg_left (add_le_add hUbound hJbound) bot_le)
      _ = _ := by
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hCB.le hM0),← ENNReal.ofReal_mul hCR.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*CI),← ENNReal.ofReal_add hS0 (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hLI : Integrable L μ :=
    ⟨hLm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)).mpr
      (hLbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hLI,?_⟩
  have hh := hLbound
  rw [← ofReal_integral_eq_lintegral_ofReal hLI (Eventually.of_forall hL0)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem transition_correction_bound_assembly (sigma B alpha : ℝ)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) (halpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      p.sigma = sigma → p.extBound = B → StressData p a →
      ∀ (P : CoordinateProj d) H s, (d = 1 ∨ d = 2) → speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      |transitionIntegral p a P H s c| ≤
        C * (p.lam * (p.k : ℝ) ^ 2 + budgetW p a s + budgetT p a s +
          p.lam * budgetB p a s + chordBudgetU p a P H s c + (excursionBudget p a s).toReal) +
        alpha * (actionFamily p a P H s c).toReal := by
  have hCg0 : 0 < ProfileFamily.Cg := lt_of_lt_of_le one_pos ProfileFamily.one_le
  obtain ⟨Cθ,hCθ,hθsmooth,hθ,_,_⟩ := theta_facts
  obtain ⟨CI,CR,CF,CB,hCI,hCR,hCF,hCB,hcomp⟩ := complete_level_budget
  obtain ⟨CS,hCS,hshell⟩ := shell_derivative_budget (alpha/(ProfileFamily.Cg*(2*Cθ))) (div_pos halpha (by have := hCg0; positivity)) sigma B hB
  refine ⟨2*ProfileFamily.Cg*Cθ*(CS+2*CI*CF+CR*(1+CB*(1+B))+2*CI),by positivity,?_⟩
  intro n d p a hpσ hpB ha P H s hd hH hs c hc
  obtain ⟨hCap,hLI,hLbudget⟩ := hcomp p a ha P hd hH hs c hc
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 < ell p H := by unfold ell; exact div_pos hlam (sq_pos_of_pos (speedScale_pos hH))
  have hell' : ell p H ≤ p.lam := by
    unfold ell
    exact div_le_self hlam.le (by nlinarith)
  let μ := volume.restrict (Icc (1/2:ℝ) 1)
  let F := fun (i j : Fin n) rho => |correctionLevel a P H s rho c i j|
  let L := fun rho => ell p H * ∑ i,∑ j ∈ Finset.Ioi i,F i j rho
  let K := fun (i j : Fin n) t => deriv stressTheta (scaledR a H t i j) *
    inner ℝ (scaledW a H t i j) (scaledN a H t i j) * ciSum a P H t c i j
  let Z := fun (i j : Fin n) => ∫ t in Icc 0 (H*s),K i j t
  have hFm (i j : Fin n) (hj : j ∈ Finset.Ioi i) : AEMeasurable (F i j) μ :=
    continuous_abs.measurable.comp_aemeasurable ((correctionLevel_aemeasurable p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj))).mono_measure Measure.restrict_le_self)
  have hFi (i j : Fin n) (hj : j ∈ Finset.Ioi i) : Integrable (F i j) μ := by
    have hJ : Integrable (fun rho => (ell p H)⁻¹*L rho) μ := hLI.const_mul _
    refine hJ.mono' (hFm i j hj).aestronglyMeasurable (Eventually.of_forall (fun rho => ?_))
    have h0 : 0 ≤ F i j rho := abs_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    have hh : (ell p H)⁻¹*L rho = ∑ i,∑ j ∈ Finset.Ioi i,F i j rho := by unfold L; field_simp [hell.ne']
    rw [hh]
    exact (Finset.single_le_sum (f := fun j => F i j rho) (fun j _ => abs_nonneg _) hj).trans
      (Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.Ioi i,F i j rho)
        (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ i))
  have hLsum : (∫ rho,L rho ∂μ) = ell p H * ∑ i,∑ j ∈ Finset.Ioi i,∫ rho,F i j rho ∂μ := by
    unfold L
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hFi i j hj))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j hj => hFi i j hj)
  have hY (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
      |∫ rho in Icc (1/2:ℝ) 1, deriv stressTheta rho * correctionLevel a P H s rho c i j| ≤
        Cθ * ∫ rho,F i j rho ∂μ := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hFi i j hj).const_mul Cθ) (Eventually.of_forall (fun rho => ?_))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hθ rho).1]
    exact mul_le_mul_of_nonneg_right (hθ rho).2 (abs_nonneg _)
  have hZ (i j : Fin n) (hj : j ∈ Finset.Ioi i) : |Z i j| ≤ Cθ* (∫ rho,F i j rho ∂μ)+2*Cθ*CI := by
    let Y := ∫ rho in Icc (1/2:ℝ) 1, deriv stressTheta rho * correctionLevel a P H s rho c i j
    have h := pair_level_formula p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj))
      (hCap i j (ne_of_lt (Finset.mem_Ioi.mp hj))) hθ
    change |Z i j-Y| ≤ 2*Cθ*CI at h
    have hh := abs_add_le (Z i j-Y) Y
    rw [sub_add_cancel] at hh
    linarith [hY i j hj]
  have hK (i j : Fin n) (hj : j ∈ Finset.Ioi i) : IntegrableOn (K i j) (Icc 0 (H*s)) volume := by
    have hij := ne_of_lt (Finset.mem_Ioi.mp hj)
    have hdθ := (contDiff_infty_iff_deriv.mp hθsmooth).2.continuous
    have hW : ContinuousOn (fun t => scaledW a H t i j) (Icc 0 (H*s)) :=
      (scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)
    have hN := scaledN_cont ha hH1 hs hij
    have hR := RepulsiveChaos.scaledR_cont ha hH1 hs i j
    exact (((hdθ.comp_continuousOn hR).mul (hW.inner hN)).mul
      (ciSum_cont p a ha hH hs P c hc i j hij)).integrableOn_Icc
  have htrans : transitionIntegral p a P H s c =
      (corrC0 p)*ell p H * ∑ i,∑ j ∈ Finset.Ioi i,Z i j := by
    unfold transitionIntegral Z
    congr 1
    have heq (t : ℝ) : (∑ b ∈ c.frames,∑ i,∑ j ∈ Finset.Ioi i,
        deriv stressTheta (scaledR a H t i j)*inner ℝ (scaledW a H t i j) (scaledN a H t i j)*
          correctionIntegrand a P H t c b i j) = ∑ i,∑ j ∈ Finset.Ioi i,K i j t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold K ciSum
      rw [Finset.mul_sum]
    simp_rw [heq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => hK i j hj))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ (fun j hj => hK i j hj)
  have hcard (i : Fin n) : ∑ j ∈ Finset.Ioi i,2*Cθ*CI ≤ (p.k:ℝ)*(2*Cθ*CI) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have hh : ((Finset.Ioi i).card : ℝ) ≤ p.k := by
      exact_mod_cast (Finset.card_le_univ (Finset.Ioi i)).trans (by simpa using ha.count)
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hcSum : ∑ i : Fin n,∑ j ∈ Finset.Ioi i,2*Cθ*CI ≤ (p.k:ℝ)^2*(2*Cθ*CI) := by
    calc
      _ ≤ ∑ _i : Fin n,(p.k:ℝ)*(2*Cθ*CI) := Finset.sum_le_sum (fun i _ => hcard i)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hn : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
        nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ (p.k:ℝ)*(2*Cθ*CI) by positivity)]
  have hZsum : ell p H * |∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤ Cθ*(∫ rho,L rho ∂μ)+2*Cθ*CI*(p.lam*(p.k:ℝ)^2) := by
    have h1 : |∑ i,∑ j ∈ Finset.Ioi i,Z i j| ≤ ∑ i,∑ j ∈ Finset.Ioi i,|Z i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    have h2 : ∑ i,∑ j ∈ Finset.Ioi i,|Z i j| ≤
        Cθ* (∑ i,∑ j ∈ Finset.Ioi i,∫ rho,F i j rho ∂μ) + ∑ i : Fin n,∑ j ∈ Finset.Ioi i,2*Cθ*CI := by
      calc
        _ ≤ ∑ i,∑ j ∈ Finset.Ioi i,(Cθ*(∫ rho,F i j rho ∂μ)+2*Cθ*CI) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => hZ i j hj))
        _ = _ := by simp_rw [Finset.sum_add_distrib,Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hell.le
    rw [hLsum]
    nlinarith [mul_le_mul_of_nonneg_left hcSum hell.le,
      mul_le_mul_of_nonneg_right hell' (show 0 ≤ (p.k:ℝ)^2*(2*Cθ*CI) by positivity)]
  have hden : 0 < 2-sigma := by linarith
  obtain ⟨hp1, hp2⟩ := corrC0_bounds (p := p) (by rw [hpσ]; exact hsigma) (by rw [hpσ]; exact hsigma')
  have hp0 : 0 ≤ corrC0 p := by linarith
  have htrans2 : |transitionIntegral p a P H s c| ≤
      (2*ProfileFamily.Cg)*(Cθ*(∫ rho,L rho ∂μ)+2*Cθ*CI*(p.lam*(p.k:ℝ)^2)) := by
    rw [htrans,abs_mul,abs_mul,abs_of_nonneg hp0,abs_of_pos hell]
    calc
      _ ≤ (2*ProfileFamily.Cg)*(ell p H * |∑ i,∑ j ∈ Finset.Ioi i,Z i j|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hZsum (by positivity)
  have hShell := hshell p a hpσ hpB ha P H s hd hH hs c hc
  let S := p.lam*(p.k:ℝ)^2 + budgetW p a s + budgetT p a s + p.lam*budgetB p a s + chordBudgetU p a P H s c
  let E := (excursionBudget p a s).toReal
  let A := (actionFamily p a P H s c).toReal
  have hbudget := (budgets_continuous_nonneg p a ha).2.2.2.1 s hs
  have hW0 := hbudget.1
  have hT0 := hbudget.2.1
  have hB0 := hbudget.2.2.1
  have hU := chordBudgetU_nonneg ha P hH hs c hc
  have hS : 0 ≤ S := by unfold S; nlinarith [mul_nonneg hlam.le hbudget.2.2.1,mul_nonneg hlam.le (sq_nonneg (p.k:ℝ))]
  have hW : budgetW p a s ≤ S+E := by unfold S E; nlinarith [mul_nonneg hlam.le hbudget.2.2.1,mul_nonneg hlam.le (sq_nonneg (p.k:ℝ)),ENNReal.toReal_nonneg (a:=excursionBudget p a s)]
  have hK2 : p.lam*(p.k:ℝ)^2 ≤ S+E := by unfold S E; nlinarith [mul_nonneg hlam.le hbudget.2.2.1,ENNReal.toReal_nonneg (a:=excursionBudget p a s)]
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hM : p.lam*(budgetB p a s+p.k*budgetE a s)+chordBudgetU p a P H s c ≤ (1+B)*(S+E) := by
    have he := budgetE_le p a ha hs
    rw [hpB] at he
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ p.lam*(p.k:ℝ) by positivity)
    have h' : p.lam*budgetB p a s+chordBudgetU p a P H s c ≤ S+E := by
      unfold S
      nlinarith [mul_nonneg hlam.le (sq_nonneg (p.k:ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hK2 hB]
  have hShellSum : ell p H*(∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 (H*s),shellD p a P H c i j t) ≤
      CS*S+(alpha/(ProfileFamily.Cg*(2*Cθ)))*A := by
    have hh : (∫ t in Icc 0 (H*s),∑ i,∑ j ∈ Finset.Ioi i,shellD p a P H c i j t) =
        ∑ i,∑ j ∈ Finset.Ioi i,∫ t in Icc 0 (H*s),shellD p a P H c i j t := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj => shellD_integrable p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj))))]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j hj => shellD_integrable p a ha hH hs P c hc i j (ne_of_lt (Finset.mem_Ioi.mp hj)))
    rw [← hh]
    exact hShell
  have hL' : (∫ rho,L rho ∂μ) ≤
      (CS+2*CI*CF+CR*(1+CB*(1+B)))*(S+E)+(alpha/(ProfileFamily.Cg*(2*Cθ)))*A := by
    have h1 := hShellSum.trans (add_le_add (mul_le_mul_of_nonneg_left (show S ≤ S+E by linarith) hCS.le) (le_refl ((alpha/(ProfileFamily.Cg*(2*Cθ)))*A)))
    have h2 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*CI*CF by positivity)
    have h3 := mul_le_mul_of_nonneg_left
      (add_le_add (show E ≤ S+E by linarith) (mul_le_mul_of_nonneg_left hM hCB.le)) hCR.le
    nlinarith only [hLbudget,h1,h2,h3]
  have hlast := add_le_add (mul_le_mul_of_nonneg_left hL' hCθ.le)
    (mul_le_mul_of_nonneg_left hK2 (show 0 ≤ 2*Cθ*CI by positivity))
  have hlast' := htrans2.trans (mul_le_mul_of_nonneg_left hlast (by positivity : (0:ℝ) ≤ 2*ProfileFamily.Cg))
  refine hlast'.trans_eq ?_
  change _ = 2*ProfileFamily.Cg*Cθ*(CS+2*CI*CF+CR*(1+CB*(1+B))+2*CI)*(S+E)+alpha*A
  field_simp [hCθ.ne']
  <;> ring

end RepulsiveChaos.StressRest
