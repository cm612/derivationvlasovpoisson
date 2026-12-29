module

public import RieszChaos.ProofsB.VarSup.PicardLinear
public import RieszChaos.ProofsB.VarSup.PicardReg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time integrals of the joint flow derivatives

Adapted from the InfoData estimates for PerturbJointVlasovJet, PerturbAugmentedFieldJet, PerturbODEJetIntegral, PerturbBackwardJetActual, PerturbBackwardFlowIntegral.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set
open scoped ContDiff

theorem joint_vlasov_phase_jets {I P : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ) (s : Set P) (hs : IsOpen s)
    (E : I→P×Pos→Pos)
    (hE : ∀ t,ContDiffOn ℝ r (E t) (s×ˢ univ))
    (hEc : ∀ j≤r,ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (E q.1) q.2) (univ×ˢ (s×ˢ univ))) :
    let F := fun t (q : P×Phase)=>(q.2.2,E t (q.1,q.2.1))
    (∀ t,ContDiffOn ℝ r (F t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (F q.1) q.2) (univ×ˢ (s×ˢ univ))) ∧
    ∀ j≤r,1≤j→∀ t (q : P×Phase),q.1∈s→‖iteratedFDeriv ℝ j (F t) q‖≤
      1+‖iteratedFDeriv ℝ j (E t) (q.1,q.2.1)‖ := by
  dsimp only
  let V := P×Phase
  let L : V→L[ℝ] (P×Pos) := (ContinuousLinearMap.fst ℝ P Phase).prod
    ((ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ P Phase))
  let M : Pos→L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos
  let B : V→L[ℝ] Phase := (ContinuousLinearMap.inl ℝ Pos Pos).comp
    ((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ P Phase))
  have hL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖(q.1,q.2.1)‖≤1*‖q‖
    simp only [Prod.norm_def,one_mul]
    exact max_le_max le_rfl (le_max_left _ _)
  have hM : ‖M‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖((0:Pos),q)‖≤1*‖q‖
    simp [Prod.norm_def]
  have hB : ‖B‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖(q.2.2,(0:Pos))‖≤1*‖q‖
    simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),one_mul]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hpre : L ⁻¹' (s×ˢ (univ : Set Pos))=s×ˢ (univ : Set Phase) := by
    ext q; change (q.1∈s ∧ q.2.1∈(univ : Set Pos)) ↔ q.1∈s ∧ q.2∈(univ : Set Phase); simp
  have H := timed_linear_jets r (s×ˢ univ) (hs.prod isOpen_univ) E hE hEc L M hL hM
  dsimp only at H
  rw [hpre] at H
  have H' := timed_add_linear_jets r _ (hs.prod isOpen_univ) _ H.1 H.2.1 B hB
  dsimp only at H'
  have he (t : I) : (fun q : V=>B q+M (E t (L q)))=fun q=>(q.2.2,E t (q.1,q.2.1)) := by
    funext q
    change (q.2.2,(0:Pos))+(0,E t (q.1,q.2.1))=_
    simp
  refine ⟨fun t=>he t ▸ H'.1 t,?_,?_⟩
  · intro j hj
    simpa only [he] using H'.2.1 j hj
  · intro j hj hj1 t q hq
    rw [←he]
    exact (H'.2.2 j hj hj1 t q ⟨hq,mem_univ _⟩).trans
      (add_le_add le_rfl (H.2.2 j hj t q ⟨hq,mem_univ _⟩))

end

section
open Set
open scoped ContDiff

theorem augmented_field_jets {I P : Type} [TopologicalSpace I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ) (s : Set P) (hs : IsOpen s)
    (F : I→P×Phase→Phase)
    (hF : ∀ t,ContDiffOn ℝ r (F t) (s×ˢ univ))
    (hFc : ∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (F q.1) q.2) (univ×ˢ (s×ˢ univ))) :
    let G := fun t (q : P×Phase)=>((0:P),F t q)
    (∀ t,ContDiffOn ℝ r (G t) (s×ˢ univ)) ∧
    (∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (G q.1) q.2) (univ×ˢ (s×ˢ univ))) ∧
    ∀ j≤r,∀ t (q : P×Phase),q.1∈s→‖iteratedFDeriv ℝ j (G t) q‖≤‖iteratedFDeriv ℝ j (F t) q‖ := by
  dsimp only
  let V := P×Phase
  let A : V→L[ℝ] V := ContinuousLinearMap.id ℝ V
  let M : Phase→L[ℝ] V := ContinuousLinearMap.inr ℝ P Phase
  have hA : ‖A‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q; change ‖q‖≤1*‖q‖; rw [one_mul]
  have hM : ‖M‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q; change ‖((0:P),q)‖≤1*‖q‖
    simp [Prod.norm_def]
  have hpre : A ⁻¹' (s×ˢ (univ : Set Phase))=s×ˢ (univ : Set Phase) := rfl
  have H := timed_linear_jets r (s×ˢ univ) (hs.prod isOpen_univ) F hF hFc A M hA hM
  dsimp only at H
  rw [hpre] at H
  exact ⟨H.1,H.2.1,fun j hj t q hq=>H.2.2 j hj t q ⟨hq,mem_univ _⟩⟩

end

section
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

theorem parametric_integral_jets {P G V : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [MeasurableSpace V] (μ : Measure V) {U : Set P} (hU : IsOpen U)
    {n : ℕ} {F : P→V→G}
    (hF : ∀ᵐ v ∂μ,ContDiffOn ℝ n (fun p=>F p v) U)
    (hmeas : ∀ j≤n,∀ p∈U,AEStronglyMeasurable (fun v=>iteratedFDeriv ℝ j (fun q=>F q v) p) μ)
    (hbd : ∀ j≤n,∃ g : V→ℝ,Integrable g μ ∧
      ∀ᵐ v ∂μ,∀ p∈U,‖iteratedFDeriv ℝ j (fun q=>F q v) p‖≤g v) :
    ContDiffOn ℝ n (fun p=>∫ v,F p v ∂μ) U ∧
      ∀ j≤n,∀ p∈U,iteratedFDeriv ℝ j (fun p=>∫ v,F p v ∂μ) p=
        ∫ v,iteratedFDeriv ℝ j (fun q=>F q v) p ∂μ := by
  choose! g hgi hgb using hbd
  have hall : ∀ᵐ v ∂μ,∀ i,i≤n→∀ x∈U,
      ‖ftaylorSeriesWithin ℝ (fun q=>F q v) U x i‖≤g i v := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i≤n
    · filter_upwards [hgb i hi] with v hv
      intro _ x hx
      rw [ftaylor_eq_iteratedFDeriv hU _ hx i]
      exact hv x hx
    · exact ae_of_all _ fun v h=>absurd h hi
  have hT : HasFTaylorSeriesUpToOn (n:ℕ∞ω) (fun p=>∫ v,F p v ∂μ)
      (fun p i=>∫ v,ftaylorSeriesWithin ℝ (fun q=>F q v) U p i ∂μ) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound:=g) hU
    · intro x hx i hi
      have hi' : i≤n := by exact_mod_cast hi
      refine (hmeas i hi' x hx).congr (ae_of_all _ fun v=>?_)
      exact (ftaylor_eq_iteratedFDeriv hU _ hx i).symm
    · filter_upwards [hall] with v hv using fun x hx i hi=>hv i (by exact_mod_cast hi) x hx
    · intro i hi
      exact hgi i (by exact_mod_cast hi)
    · filter_upwards [hF] with v hv using hv.ftaylorSeriesWithin hU.uniqueDiffOn
  refine ⟨hT.contDiffOn,fun j hj p hp=>?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m:=j) (by exact_mod_cast hj) hU.uniqueDiffOn hp
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=fun p=>∫ v,F p v ∂μ) j hU hp
  rw [←e1,←h1]
  exact integral_congr_ae (ae_of_all _ fun v=>ftaylor_eq_iteratedFDeriv hU _ hp j)

theorem backward_jet_integral_le {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} (hs : IsOpen s) {n : ℕ} {a b : ℝ} (hab : a≤b)
    (I : E→F) (Φ : E→F) (G : ℝ→E→F)
    (hI : ContDiffOn ℝ n I s)
    (hEq : EqOn Φ (fun x=>I x-∫ r in a..b,G r x) s)
    (hreg : ∀ᵐ r ∂(volume.restrict (Ioc a b)),ContDiffOn ℝ n (G r) s)
    (hmeas : ∀ j≤n,∀ x∈s,AEStronglyMeasurable (fun r=>iteratedFDeriv ℝ j (G r) x) (volume.restrict (Ioc a b)))
    (hbd : ∀ j≤n,∃ H : ℝ→ℝ,IntegrableOn H (Ioc a b) ∧
      ∀ᵐ r ∂(volume.restrict (Ioc a b)),∀ x∈s,‖iteratedFDeriv ℝ j (G r) x‖≤H r) :
    ContDiffOn ℝ n Φ s ∧
      ∀ j≤n,∀ x∈s,∀ H : ℝ→ℝ,IntegrableOn H (Ioc a b) →
        (∀ᵐ r ∂(volume.restrict (Ioc a b)),‖iteratedFDeriv ℝ j (G r) x‖≤H r) →
        ‖iteratedFDeriv ℝ j Φ x‖≤‖iteratedFDeriv ℝ j I x‖+∫ r in a..b,H r := by
  obtain ⟨hG,hformula⟩ := parametric_integral_jets (volume.restrict (Ioc a b)) hs
    (n:=n) (F:=fun x r=>G r x) hreg hmeas hbd
  let J := fun x=>∫ r in a..b,G r x
  have he : J=fun x=>∫ r in Ioc a b,G r x := by funext x; exact intervalIntegral.integral_of_le hab
  have hJ : ContDiffOn ℝ n J s := he ▸ hG
  have hΦ : ContDiffOn ℝ n Φ s := (hI.sub hJ).congr hEq
  refine ⟨hΦ,?_⟩
  intro j hj x hx H hH hHb
  rw [←iteratedFDerivWithin_of_isOpen j hs hx,iteratedFDerivWithin_congr hEq hx,
    iteratedFDerivWithin_of_isOpen j hs hx]
  have hId : ContDiffAt ℝ (j:ℕ) I x := (hI.of_le (by exact_mod_cast hj)).contDiffAt (hs.mem_nhds hx)
  have hJd : ContDiffAt ℝ (j:ℕ) J x := (hJ.of_le (by exact_mod_cast hj)).contDiffAt (hs.mem_nhds hx)
  change ‖iteratedFDeriv ℝ j (I-J) x‖≤_
  rw [iteratedFDeriv_sub_apply hId hJd,he,hformula j hj x hx]
  refine (norm_sub_le _ _).trans (add_le_add_right ((norm_integral_le_integral_norm _).trans ?_) _)
  rw [intervalIntegral.integral_of_le hab]
  exact integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hH hHb

end

section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Interval

theorem backward_jet_actual {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (U : Set E) (hU : IsOpen U) {a b : ℝ} (hab : a≤b)
    (I Φ : E→F) (G : ℝ→E→F)
    (hI : ContDiffOn ℝ k I U)
    (hEq : EqOn Φ (fun x=>I x-∫ r in a..b,G r x) U)
    (hreg : ∀ t∈Icc a b,ContDiffOn ℝ k (G t) U)
    (hc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G q.1) q.2) (Icc a b×ˢ U)) :
    ∀ j≤k,∀ x∈U,‖iteratedFDeriv ℝ j Φ x‖≤‖iteratedFDeriv ℝ j I x‖+
      ∫ r in a..b,‖iteratedFDeriv ℝ j (G r) x‖ := by
  intro j hj x hx
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let V := ball x (R/2)
  have hV : IsOpen V := isOpen_ball
  have hVu : V⊆U := (ball_subset_ball (by linarith)).trans hball
  have hclosed : closedBall x (R/2)⊆U := (closedBall_subset_ball (by linarith)).trans hball
  have hxV : x∈V := mem_ball_self (by positivity)
  have htime (i : ℕ) (hi : i≤k) (y : E) (hy : y∈U) :
      ContinuousOn (fun r=>iteratedFDeriv ℝ i (G r) y) (Icc a b) :=
    (hc i hi).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht=>⟨ht,hy⟩)
  have hm (i : ℕ) (hi : i≤k) (y : E) (hy : y∈V) :
      AEStronglyMeasurable (fun r=>iteratedFDeriv ℝ i (G r) y) (volume.restrict (Ioc a b)) :=
    ((htime i hi y (hVu hy)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbd (i : ℕ) (hi : i≤k) : ∃ H : ℝ→ℝ,IntegrableOn H (Ioc a b) ∧
      ∀ᵐ r ∂(volume.restrict (Ioc a b)),∀ y∈V,‖iteratedFDeriv ℝ i (G r) y‖≤H r := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x (R/2))).exists_bound_of_continuousOn
      ((hc i hi).mono (fun q hq=>⟨hq.1,hclosed hq.2⟩))
    refine ⟨fun _=>C,?_,?_⟩
    · exact integrableOn_const (by simp) (by simp)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc
        (fun r hr y hy=>hC (r,y) ⟨Ioc_subset_Icc_self hr,ball_subset_closedBall hy⟩)
  have H := backward_jet_integral_le hV hab I Φ G (hI.mono hVu) (hEq.mono hVu)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr=>(hreg r (Ioc_subset_Icc_self hr)).mono hVu)
    hm hbd
  have hi : IntervalIntegrable (fun r=>‖iteratedFDeriv ℝ j (G r) x‖) volume a b := ((htime j hj x hx).norm).intervalIntegrable_of_Icc hab
  exact H.2 j hj x hxV _ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mp hi)
    (ae_of_all _ fun _=>le_rfl)

end

section
open Set MeasureTheory Filter
open scoped ContDiff Topology Interval

theorem backward_flow_integral {E V F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {t : ℝ} (_ht : 0≤t) (k : ℕ) (U : Set E) (W : Set V) (hU : IsOpen U) (hW : IsOpen W)
    (I : E→F) (Φ : ℝ→E→F) (Ψ : ℝ→E→V) (G : ℝ→V→F)
    (hI : ContDiffOn ℝ k I U)
    (hself : ∀ x∈U,Φ t x=I x)
    (hderiv : ∀ x∈U,∀ r∈Icc 0 t,HasDerivAt (fun u=>Φ u x) (G r (Ψ r x)) r)
    (hmap : ∀ r∈Icc 0 t,MapsTo (Ψ r) U W)
    (hΨ : ∀ r∈Icc 0 t,ContDiffOn ℝ k (Ψ r) U)
    (hG : ∀ r∈Icc 0 t,ContDiffOn ℝ k (G r) W)
    (hΨc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (Ψ q.1) q.2) (Icc 0 t×ˢ U))
    (hGc : ∀ j≤k,ContinuousOn (fun q : ℝ×V=>iteratedFDeriv ℝ j (G q.1) q.2) (Icc 0 t×ˢ W)) :
    ∀ s∈Icc 0 t,∀ j≤k,∀ x∈U,‖iteratedFDeriv ℝ j (Φ s) x‖≤
      ‖iteratedFDeriv ℝ j I x‖+∫ r in s..t,‖iteratedFDeriv ℝ j (G r ∘ Ψ r) x‖ := by
  let J := Icc 0 t
  let g := fun (r : J)=>G r
  let ψ := fun (r : J)=>Ψ r
  have hcomp := timed_comp_jet k U W hU hW ψ g
    (fun r=>hmap r r.property) (fun r=>hΨ r r.property) (fun r=>hG r r.property)
    (fun j hj=>(hΨc j hj).comp (continuous_subtypeVal.prodMap continuous_id).continuousOn
      (fun q hq=>⟨q.1.property,hq.2⟩))
    (fun j hj=>(hGc j hj).comp (continuous_subtypeVal.prodMap continuous_id).continuousOn
      (fun q hq=>⟨q.1.property,hq.2⟩))
  have hc (j : ℕ) (hj : j≤k) :
      ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G q.1 ∘ Ψ q.1) q.2) (J×ˢ U) := by
    -- Transfer the continuity statement from the time subtype to the rectangle.
    rw [continuousOn_iff_continuous_domRestrict]
    let L : (J×ˢ U : Set (ℝ×E))→(univ×ˢ U : Set (J×E)) :=
      fun q=>⟨(⟨q.1.1,q.2.1⟩,q.1.2),mem_univ _,q.2.2⟩
    have hL : Continuous L := ((continuous_fst.comp continuous_subtypeVal).subtype_mk
      (fun q=>q.2.1) |>.prodMk (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
    exact ((continuousOn_iff_continuous_domRestrict.mp (hcomp.2 j hj)).comp hL)
  intro s hs j hj x hx
  have hEq : EqOn (Φ s) (fun x=>I x-∫ r in s..t,(G r ∘ Ψ r) x) U := by
    intro y hy
    have hcy : ContinuousOn (fun r=>G r (Ψ r y)) (Icc s t) := by
      have H : ContinuousOn (fun r=>iteratedFDeriv ℝ 0 (G r ∘ Ψ r) y) (Icc s t) := (hc 0 (Nat.zero_le _)).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr=>⟨⟨hs.1.trans hr.1,hr.2⟩,hy⟩)
      have H' := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn H
      exact H'.congr (fun r hr=>by simp [iteratedFDeriv_zero_eq_comp,Function.comp_apply])
    have hΦ : ContinuousOn (fun r=>Φ r y) (Icc s t) :=
      fun r hr=>(hderiv y hy r ⟨hs.1.trans hr.1,hr.2⟩).continuousAt.continuousWithinAt
    have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hΦ
      (fun r hr=>hderiv y hy r ⟨hs.1.trans hr.1.le,hr.2.le⟩)
      (hcy.intervalIntegrable_of_Icc hs.2)
    rw [hself y hy] at hInt
    dsimp only
    rw [show (fun r=>(G r ∘ Ψ r) y)=fun r=>G r (Ψ r y) by rfl,hInt]
    abel
  exact backward_jet_actual k U hU hs.2 I (Φ s) (fun r=>G r ∘ Ψ r) hI hEq
    (fun r hr=>(hG r ⟨hs.1.trans hr.1,hr.2⟩).comp (hΨ r ⟨hs.1.trans hr.1,hr.2⟩)
      (hmap r ⟨hs.1.trans hr.1,hr.2⟩))
    (fun i hi=>(hc i hi).mono (fun q hq=>⟨⟨hs.1.trans hq.1.1,hq.1.2⟩,hq.2⟩)) j hj x hx

end

end RieszChaos.ProofsB.VarSupPicard
