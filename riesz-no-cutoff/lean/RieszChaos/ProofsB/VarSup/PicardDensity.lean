module

public import RieszChaos.ProofsB.VarSup.PicardInitial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Integration of parameter and phase jets

Adapted from the InfoData estimates for PerturbDensityJets, PerturbJointDensity, PerturbTimedIntegralJet, PerturbTimedDensityJet.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open MeasureTheory Set
open scoped ContDiff

theorem ftaylor_eq_iteratedFDeriv {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set P} (hU : IsOpen U) (f : P → G) {x : P}
    (hx : x ∈ U) (i : ℕ) :
    ftaylorSeriesWithin ℝ f U x i = iteratedFDeriv ℝ i f x :=
  iteratedFDerivWithin_of_isOpen i hU hx

theorem contDiffOn_integral_of_dom {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {U : Set P}
    (hU : IsOpen U) {n : ℕ} {F : P → Pos → G}
    (hF : ∀ᵐ v : Pos ∂(volume : Measure Pos), ContDiffOn ℝ n (fun p => F p v) U)
    (hmeas : ∀ j ≤ n, ∀ p ∈ U, AEStronglyMeasurable
      (fun v : Pos => iteratedFDeriv ℝ j (fun q => F q v) p) volume)
    (hbd : ∀ j ≤ n, ∃ g : Pos → ℝ, Integrable g volume ∧
      ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ p ∈ U, ‖iteratedFDeriv ℝ j (fun q => F q v) p‖ ≤ g v) :
    ContDiffOn ℝ n (fun p => ∫ v : Pos, F p v) U ∧
      ∀ j ≤ n, ∀ p ∈ U, iteratedFDeriv ℝ j (fun p => ∫ v : Pos, F p v) p =
        ∫ v : Pos, iteratedFDeriv ℝ j (fun q => F q v) p := by
  choose! g hgi hgb using hbd
  have hall : ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ i, i ≤ n → ∀ x ∈ U,
      ‖ftaylorSeriesWithin ℝ (fun q => F q v) U x i‖ ≤ g i v := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ≤ n
    · filter_upwards [hgb i hi] with v hv
      intro _ x hx
      rw [ftaylor_eq_iteratedFDeriv hU _ hx i]
      exact hv x hx
    · exact ae_of_all _ fun v h => absurd h hi
  have hT : HasFTaylorSeriesUpToOn (n : ℕ∞ω) (fun p => ∫ v : Pos, F p v)
      (fun p i => ∫ v : Pos, ftaylorSeriesWithin ℝ (fun q => F q v) U p i ∂volume) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := g) hU
    · intro x hx i hi
      have hi' : i ≤ n := by exact_mod_cast hi
      refine (hmeas i hi' x hx).congr (ae_of_all _ fun v => ?_)
      exact (ftaylor_eq_iteratedFDeriv hU _ hx i).symm
    · filter_upwards [hall] with v hv using fun x hx i hi => hv i (by exact_mod_cast hi) x hx
    · intro i hi
      exact hgi i (by exact_mod_cast hi)
    · filter_upwards [hF] with v hv using hv.ftaylorSeriesWithin hU.uniqueDiffOn
  refine ⟨hT.contDiffOn, fun j hj p hp => ?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by exact_mod_cast hj)
    hU.uniqueDiffOn hp
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun p => ∫ v : Pos, F p v) j hU hp
  rw [← e1, ← h1]
  exact integral_congr_ae (ae_of_all _ fun v => ftaylor_eq_iteratedFDeriv hU _ hp j)

noncomputable def PosWeight (x : Pos) : ℝ := ((1+‖x‖)^4)⁻¹

theorem pos_weight_integrable : Integrable PosWeight := by
  have ht : Integrable (fun x : Pos=>(1+‖x‖)^(-(4:ℝ))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    norm_num
  convert ht using 1
  funext x
  unfold PosWeight
  rw [Real.rpow_neg (by positivity),show (4:ℝ)=(4:ℕ) from rfl,Real.rpow_natCast]

theorem pos_weight_nonneg (x : Pos) : 0 ≤ PosWeight x := by
  unfold PosWeight; positivity

theorem pos_weight_le_one (x : Pos) : PosWeight x≤1 := by
  unfold PosWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]) (n:=4))

theorem phase_weight_product (x v : Pos) :
    (japaneseBracket ((x,v):Phase)^10)⁻¹ ≤ 256*PosWeight x*PosWeight v := by
  let J := japaneseBracket ((x,v):Phase)
  have hJ : 1 ≤ J := (le_max_left _ _).trans (jb_norm_comparison ((x,v):Phase)).1
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hc := jb_component_le ((x,v):Phase)
  have hx : 1+‖x‖ ≤ 2*J := by linarith [hc.1]
  have hv : 1+‖v‖ ≤ 2*J := by linarith [hc.2]
  have hprod : (1+‖x‖)^4*(1+‖v‖)^4 ≤ 256*J^10 := by
    calc
      _ ≤ (2*J)^4*(2*J)^4 := mul_le_mul
        (pow_le_pow_left₀ (by positivity) hx _) (pow_le_pow_left₀ (by positivity) hv _)
        (by positivity) (by positivity)
      _ = 256*J^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ (by omega)) (by norm_num)
  change (J^10)⁻¹ ≤ 256*((1+‖x‖)^4)⁻¹*((1+‖v‖)^4)⁻¹
  rw [←div_eq_mul_inv,←div_eq_mul_inv,div_div]
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hprod

end

section
open Set MeasureTheory Finset
open scoped ContDiff

section Joint
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def jointInsert : (P×Pos)→L[ℝ] (P×Phase) :=
  (ContinuousLinearMap.fst ℝ P Pos).prod
    ((ContinuousLinearMap.snd ℝ P Pos).prod (0 : (P×Pos)→L[ℝ] Pos))

theorem jointInsert_norm : ‖(jointInsert : (P×Pos)→L[ℝ] (P×Phase))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖(p.1,p.2,(0:Pos))‖≤1*‖p‖
  simp [Prod.norm_def]

theorem joint_partial_eq {s : Set P} (hs : IsOpen s) {f : P×Phase→ℝ}
    {r : ℕ} (hf : ContDiffOn ℝ r f (s×ˢ univ)) {j : ℕ} (hj : j≤r)
    (v : Pos) (p : P×Pos) (hp : p.1∈s) :
    iteratedFDeriv ℝ j (fun q : P×Pos=>f (q.1,q.2,v)) p =
      (iteratedFDeriv ℝ j f (p.1,p.2,v)).compContinuousLinearMap
        (fun _ : Fin j=>(jointInsert : (P×Pos)→L[ℝ] (P×Phase))) := by
  let L : (P×Pos)→L[ℝ] (P×Phase) := jointInsert
  let a : P×Phase := (0,0,v)
  let S := s×ˢ (univ : Set Phase)
  let U := s×ˢ (univ : Set Pos)
  let g := fun q : P×Phase=>f (a+q)
  have hS : IsOpen S := hs.prod isOpen_univ
  have hU : IsOpen U := hs.prod isOpen_univ
  have hmap : MapsTo (fun q : P×Phase=>a+q) S S := by intro q hq; exact ⟨by simpa [a] using hq.1,mem_univ _⟩
  have hg : ContDiffOn ℝ r g S := hf.comp (contDiff_const.add contDiff_id).contDiffOn hmap
  have hpre : L ⁻¹' S=U := by ext q; simp [L,jointInsert,S,U]
  have hp' : L p∈S := by rw [←Set.mem_preimage,hpre]; exact ⟨hp,mem_univ _⟩
  have he : (fun q : P×Pos=>f (q.1,q.2,v))=g ∘ L := by
    funext q
    unfold g L jointInsert a
    simp
  rw [he,←iteratedFDerivWithin_of_isOpen j hU (show p∈U from ⟨hp,mem_univ _⟩),←hpre]
  rw [L.iteratedFDerivWithin_comp_right hg hS.uniqueDiffOn (hpre ▸ hU.uniqueDiffOn) hp' (by exact_mod_cast hj)]
  rw [iteratedFDerivWithin_of_isOpen j hS hp']
  change (iteratedFDeriv ℝ j (fun q=>f (a+q)) (L p)).compContinuousLinearMap _=_
  rw [iteratedFDeriv_comp_add_left]
  have he' : a+L p=(p.1,p.2,v) := by simp [a,L,jointInsert]
  rw [he']

theorem joint_partial_norm_le {s : Set P} (hs : IsOpen s) {f : P×Phase→ℝ}
    {r : ℕ} (hf : ContDiffOn ℝ r f (s×ˢ univ)) {j : ℕ} (hj : j≤r)
    (v : Pos) (p : P×Pos) (hp : p.1∈s) :
    ‖iteratedFDeriv ℝ j (fun q : P×Pos=>f (q.1,q.2,v)) p‖≤
      ‖iteratedFDeriv ℝ j f (p.1,p.2,v)‖ := by
  rw [joint_partial_eq hs hf hj v p hp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h : ∏ _ : Fin j,‖(jointInsert : (P×Pos)→L[ℝ] (P×Phase))‖≤1 := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) jointInsert_norm
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg (iteratedFDeriv ℝ j f (p.1,p.2,v)))

end Joint

end

section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

theorem timed_integral_jet {I P G : Type} [TopologicalSpace I]
    [FirstCountableTopology I] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (r : ℕ) (U : Set P) (hU : IsOpen U) (F : I→P→Pos→G)
    (hs : ∀ t,∀ᵐ v : Pos,ContDiffOn ℝ r (fun p=>F t p v) U)
    (hm : ∀ j≤r,∀ t p,p∈U→AEStronglyMeasurable
      (fun v : Pos=>iteratedFDeriv ℝ j (fun q=>F t q v) p) volume)
    (hc : ∀ j≤r,∀ᵐ v : Pos,ContinuousOn
      (fun q : I×P=>iteratedFDeriv ℝ j (fun p=>F q.1 p v) q.2) (univ×ˢ U))
    (hb : ∀ p∈U,∀ j≤r,∃ b : Pos→ℝ,Integrable b ∧
      ∀ᵐ v : Pos,∀ t q,q∈U∩ball p 1→‖iteratedFDeriv ℝ j (fun x=>F t x v) q‖≤b v) :
    (∀ t,ContDiffOn ℝ r (fun p=>∫ v : Pos,F t p v) U) ∧
    (∀ j≤r,∀ t p,p∈U→iteratedFDeriv ℝ j (fun q=>∫ v : Pos,F t q v) p =
      ∫ v : Pos,iteratedFDeriv ℝ j (fun q=>F t q v) p) ∧
    ∀ j≤r,ContinuousOn (fun q : I×P=>iteratedFDeriv ℝ j
      (fun p=>∫ v : Pos,F q.1 p v) q.2) (univ×ˢ U) := by
  have H (t : I) (p : P) (hp : p∈U) :=
    contDiffOn_integral_of_dom (U:=U∩ball p 1) (hU.inter (isOpen_ball : IsOpen (ball p 1)))
      (F:=F t) (n:=r)
      ((hs t).mono fun v hv=>hv.mono inter_subset_left)
      (fun j hj q hq=>hm j hj t q hq.1)
      (fun j hj=>by
        obtain ⟨b,hi,hb'⟩ := hb p hp j hj
        exact ⟨b,hi,hb'.mono fun v hv q hq=>hv t q hq⟩)
  have hformula : ∀ j≤r,∀ t p,p∈U→iteratedFDeriv ℝ j (fun q=>∫ v : Pos,F t q v) p =
      ∫ v : Pos,iteratedFDeriv ℝ j (fun q=>F t q v) p := by
    intro j hj t p hp
    exact (H t p hp).2 j hj p ⟨hp,mem_ball_self one_pos⟩
  refine ⟨?_,hformula,?_⟩
  · intro t p hp
    exact ((H t p hp).1.contDiffAt ((hU.inter isOpen_ball).mem_nhds
      ⟨hp,mem_ball_self one_pos⟩)).contDiffWithinAt
  · intro j hj x hx
    let W := (univ : Set I)×ˢ (U∩ball x.2 1)
    have hW : IsOpen W := isOpen_univ.prod (hU.inter isOpen_ball)
    have hxW : x∈W := ⟨mem_univ _,hx.2,mem_ball_self one_pos⟩
    obtain ⟨b,hi,hb'⟩ := hb x.2 hx.2 j hj
    have hcont : ContinuousOn (fun q : I×P=>∫ v : Pos,
        iteratedFDeriv ℝ j (fun p=>F q.1 p v) q.2) W := by
      apply continuousOn_of_dominated (bound:=b)
      · intro q hq
        exact hm j hj q.1 q.2 hq.2.1
      · intro q hq
        exact hb'.mono fun v hv=>hv q.1 q.2 hq.2
      · exact hi
      · exact (hc j hj).mono fun v hv=>hv.mono (fun q hq=>⟨hq.1,hq.2.1⟩)
    have hcont' := hcont.congr (fun q hq=>hformula j hj q.1 q.2 hq.2.1)
    exact (hcont'.continuousAt (hW.mem_nhds hxW)).continuousWithinAt

end

section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

theorem timed_density_jet {I P : Type} [TopologicalSpace I] [FirstCountableTopology I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (r : ℕ) (s : Set P) (hs : IsOpen s)
    (f : I→P×Phase→ℝ) (A : ℕ→ℝ)
    (hf : ∀ t,ContDiffOn ℝ r (f t) (s×ˢ univ))
    (hfc : ∀ j≤r,ContinuousOn (fun q : I×(P×Phase)=>iteratedFDeriv ℝ j (f q.1) q.2) (univ×ˢ (s×ˢ univ)))
    (hA : ∀ j≤r,0≤A j)
    (hb : ∀ j≤r,∀ t (p : P×Phase),p.1∈s→japaneseBracket p.2^10*‖iteratedFDeriv ℝ j (f t) p‖≤A j) :
    ∀ j≤r,ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j
      (fun p : P×Pos=>∫ v : Pos,f q.1 (p.1,p.2,v)) q.2) (univ×ˢ (s×ˢ univ)) := by
  let U := s×ˢ (univ : Set Pos)
  let S := s×ˢ (univ : Set Phase)
  let F := fun (t : I) (q : P×Pos) (v : Pos)=>f t (q.1,q.2,v)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hS : IsOpen S := hs.prod isOpen_univ
  have hslice (t : I) (v : Pos) : ContDiffOn ℝ r (fun q=>F t q v) U :=
    (hf t).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q hq=>⟨hq.1,mem_univ _⟩)
  have hmeas (j : ℕ) (hj : j≤r) (t : I) (q : P×Pos) (hq : q∈U) :
      AEStronglyMeasurable (fun v : Pos=>iteratedFDeriv ℝ j (fun p=>F t p v) q) volume := by
    have hc' : ContinuousOn (iteratedFDeriv ℝ j (f t)) S :=
      ((hf t).continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j hS).symm
    have hcont : Continuous (fun v : Pos=>iteratedFDeriv ℝ j (f t) (q.1,q.2,v)) :=
      continuousOn_univ.mp (hc'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        (fun _ _=>⟨hq.1,mem_univ _⟩))
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp hcont
    exact (hcl.congr fun v=>(joint_partial_eq hs (hf t) hj v q hq.1).symm).aestronglyMeasurable
  have hcont (j : ℕ) (hj : j≤r) (v : Pos) :
      ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (fun p=>F q.1 p v) q.2) (univ×ˢ U) := by
    have hcomp : ContinuousOn (fun q : I×(P×Pos)=>iteratedFDeriv ℝ j (f q.1) (q.2.1,q.2.2,v)) (univ×ˢ U) := (hfc j hj).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))).continuousOn
      (fun q hq=>show (q.1,q.2.1,q.2.2,v)∈(univ : Set I)×ˢ S from ⟨hq.1,hq.2.1,mem_univ _⟩)
    have hcl := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j=>(jointInsert : (P×Pos)→L[ℝ] (P×Phase)))).continuous.comp_continuousOn hcomp
    exact hcl.congr fun q hq=>(joint_partial_eq hs (hf q.1) hj v q.2 hq.2.1)
  have hbound (j : ℕ) (hj : j≤r) (t : I) (q : P×Pos) (hq : q∈U) (v : Pos) :
      ‖iteratedFDeriv ℝ j (fun p=>F t p v) q‖≤256*A j*PosWeight v := by
    refine (joint_partial_norm_le hs (hf t) hj v q hq.1).trans ?_
    have hh : ‖iteratedFDeriv ℝ j (f t) (q.1,q.2,v)‖≤A j*(japaneseBracket (q.2,v)^10)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos (japaneseBracket_pos _) _),mul_comm]
      exact hb j hj t (q.1,q.2,v) hq.1
    refine hh.trans ((mul_le_mul_of_nonneg_left (phase_weight_product q.2 v) (hA j hj)).trans ?_)
    calc
      _ = 256*A j*PosWeight q.2*PosWeight v := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hA j hj)) (pos_weight_le_one q.2))
        (pos_weight_nonneg v)
  exact (timed_integral_jet r U hU F (fun t=>ae_of_all _ (hslice t)) hmeas
    (fun j hj=>ae_of_all _ (hcont j hj))
    (fun p hp j hj=>⟨fun v=>256*A j*PosWeight v,pos_weight_integrable.const_mul _,
      ae_of_all _ fun v t q hq=>hbound j hj t q hq.1 v⟩)).2.2

end

end RieszChaos.ProofsB.VarSupPicard
