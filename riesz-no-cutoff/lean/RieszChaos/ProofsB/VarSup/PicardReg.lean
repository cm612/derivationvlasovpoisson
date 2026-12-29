module

public import RieszChaos.ProofsB.VarSup.PicardFlowJet
public import RieszChaos.ProofsB.VarSup.PicardReserve
public import CoulombCutoff.Infra.VP.LocalClass

/-! # Restricted joint regularity for the parameter-dependent flow

Adapted from the InfoData estimates for PerturbJetHContDiff, PerturbOpenJetCompose, PerturbJointFlowRegularity, PerturbJointFlowWindow.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set
open scoped ContDiff

theorem jetH_contDiff (m : ℕ) :
    ∀ {I V W : Type} [TopologicalSpace I]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : I→V→W),JetH unitW 0 m W g →
      (∀ i,ContDiff ℝ m (g i)) ∧
      ∀ j≤m,Continuous (fun p : I×V=>iteratedFDeriv ℝ j (g p.1) p.2) := by
  induction m with
  | zero =>
    intro I V W _ _ _ _ _ g hg
    refine ⟨fun i=>contDiff_zero.mpr (hg.1.comp (continuous_const.prodMk continuous_id)),?_⟩
    intro j hj
    have h : j=0 := by omega
    subst j
    have H := (continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp hg.1
    exact H.congr (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp])
  | succ m ih =>
    intro I V W _ _ _ _ _ g hg
    obtain ⟨hc,hd,hB,hJ⟩ := hg
    obtain ⟨hf,hcont⟩ := ih (fun i=>fderiv ℝ (g i)) hJ
    refine ⟨?_,?_⟩
    · intro i
      have H : ContDiff ℝ ((m:ℕ∞ω)+1) (g i) :=
        contDiff_succ_iff_fderiv.mpr ⟨hd i,by simp,hf i⟩
      exact_mod_cast H
    · intro j hj
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · exact ((continuousMultilinearCurryFin0 ℝ V W).symm.continuous.comp hc).congr
          (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp])
      · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
        subst j
        have H := (continuousMultilinearCurryRightEquiv' ℝ r V W).symm.continuous.comp (hcont r (by omega))
        exact H.congr (fun p=>by simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right])

end

section
open Set
open scoped ContDiff

theorem open_jet_precomp_zero (m : ℕ) :
    ∀ {I V W V' : Type} [TopologicalSpace I]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup V'] [NormedSpace ℝ V']
      (s : Set V) (_hs : IsOpen s) (g : I→V→W) (L : V'→V),
      (∀ x,L x∈s) → ContDiff ℝ m L →
      (∃ R : ℝ,∀ j≤m,1≤j→∀ x,‖iteratedFDeriv ℝ j L x‖≤R) →
      (∀ i,ContDiffOn ℝ m (g i) s) →
      (∀ j≤m,ContinuousOn (fun p : I×V=>iteratedFDeriv ℝ j (g p.1) p.2) (univ×ˢ s)) →
      (∃ K : ℝ,∀ j≤m,∀ i y,y∈s→‖iteratedFDeriv ℝ j (g i) y‖≤K) →
      JetH unitW 0 m W (fun i x=>g i (L x)) := by
  induction m with
  | zero =>
    intro I V W V' _ _ _ _ _ _ _ s hs g L hmap hL hLb hg hcont hgb
    obtain ⟨K,hK⟩ := hgb
    have hcomp : Continuous (fun p : I×V'=>iteratedFDeriv ℝ 0 (g p.1) (L p.2)) :=
      continuousOn_univ.mp ((hcont 0 le_rfl).comp
        (continuous_fst.prodMk (hL.continuous.comp continuous_snd)).continuousOn
        (fun p _=>⟨mem_univ _,hmap _⟩))
    have hC : Continuous (fun p : I×V'=>g p.1 (L p.2)) := by
      refine ((continuousMultilinearCurryFin0 ℝ V W).continuous.comp hcomp).congr ?_
      intro p
      simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
    have hbound (i : I) (x : V') : ‖g i (L x)‖≤max K 0 :=
      (by simpa using hK 0 le_rfl i (L x) (hmap x) : ‖g i (L x)‖≤K).trans (le_max_left _ _)
    refine ⟨hC,⟨max K 0,fun i x=>by simpa [unitW] using hbound i x⟩,2*max K 0,?_⟩
    intro i x y _
    simp only [Real.rpow_zero,mul_one,unitW]
    exact (norm_sub_le _ _).trans (by linarith [hbound i x,hbound i y])
  | succ m ih =>
    intro I V W V' _ _ _ _ _ _ _ s hs g L hmap hL hLb hg hcont hgb
    obtain ⟨K,hK⟩ := hgb
    obtain ⟨R,hR⟩ := hLb
    have hcomp : Continuous (fun p : I×V'=>iteratedFDeriv ℝ 0 (g p.1) (L p.2)) :=
      continuousOn_univ.mp ((hcont 0 (Nat.zero_le _)).comp
        (continuous_fst.prodMk (hL.continuous.comp continuous_snd)).continuousOn
        (fun p _=>⟨mem_univ _,hmap _⟩))
    have hC : Continuous (fun p : I×V'=>g p.1 (L p.2)) := by
      refine ((continuousMultilinearCurryFin0 ℝ V W).continuous.comp hcomp).congr ?_
      intro p
      simp only [Function.comp_apply,iteratedFDeriv_zero_eq_comp,LinearIsometryEquiv.apply_symm_apply]
    have hgd (i : I) (x : V') : DifferentiableAt ℝ (g i) (L x) :=
      ((hg i).contDiffAt (hs.mem_nhds (hmap x))).differentiableAt (by norm_num)
    have hLd : Differentiable ℝ L := hL.differentiable (by norm_num)
    have hD (i : I) (x : V') : fderiv ℝ (fun q=>g i (L q)) x=(fderiv ℝ (g i) (L x)).comp (fderiv ℝ L x) :=
      ((hgd i x).hasFDerivAt.comp x (hLd x).hasFDerivAt).fderiv
    have hKg (i : I) (x : V') : ‖fderiv ℝ (g i) (L x)‖≤max K 0 :=
      (by simpa only [norm_iteratedFDeriv_one] using hK 1 (by omega) i (L x) (hmap x) : _≤K).trans (le_max_left _ _)
    have hRL (x : V') : ‖fderiv ℝ L x‖≤max R 0 :=
      (by simpa only [norm_iteratedFDeriv_one] using hR 1 (by omega) le_rfl x : _≤R).trans (le_max_left _ _)
    refine ⟨hC,fun i x=>((hgd i x).hasFDerivAt.comp x (hLd x).hasFDerivAt).differentiableAt,
      ⟨max K 0*max R 0,?_⟩,?_⟩
    · intro i x
      rw [hD]
      simpa [unitW] using (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hKg i x) (hRL x) (norm_nonneg _) (le_max_right _ _))
    · have hg' (i : I) : ContDiffOn ℝ m (fderiv ℝ (g i)) s := by
        have hgs : ContDiffOn ℝ ((m:ℕ∞ω)+1) (g i) s := by exact_mod_cast hg i
        exact ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hgs).2.2
      have hcont' (j : ℕ) (hj : j≤m) :
          ContinuousOn (fun p : I×V=>iteratedFDeriv ℝ j (fderiv ℝ (g p.1)) p.2) (univ×ˢ s) := by
        have H := hcont (j+1) (by omega)
        have H' := (continuousMultilinearCurryRightEquiv' ℝ j V W).continuous.comp_continuousOn H
        refine H'.congr ?_
        intro p hp
        simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,LinearIsometryEquiv.apply_symm_apply]
      have hJg : JetH unitW 0 m (V→L[ℝ] W) (fun i x=>fderiv ℝ (g i) (L x)) :=
        ih s hs (fun i=>fderiv ℝ (g i)) L hmap (hL.of_le (by exact_mod_cast (Nat.le_succ m)))
          ⟨R,fun j hj h1 x=>hR j (by omega) h1 x⟩ hg' hcont'
          ⟨K,fun j hj i y hy=>by rw [norm_iteratedFDeriv_fderiv]; exact hK (j+1) (by omega) i y hy⟩
      have hL' : ContDiff ℝ m (fderiv ℝ L) := hL.fderiv_right (by norm_cast)
      have hJL : JetH (ι:=I) unitW 0 m (V'→L[ℝ] V) (fun _ x=>fderiv ℝ L x) :=
        jet_of_contDiff_zero (jet_unit_slow _) m hL'
          ⟨R,fun j hj x=>by rw [norm_iteratedFDeriv_fderiv,unitW,mul_one]; exact hR (j+1) (by omega) (by omega) x⟩
      have hJ := jet_prod (jet_unit_slow _) (jet_unit_slow _) (by norm_num : (0:ℝ)≤0)
        (by norm_num : (0:ℝ)≤1) m (ContinuousLinearMap.compL ℝ V' V W)
        (⟨max K 0,fun i x=>by simpa [unitW] using hKg i x⟩)
        (⟨max R 0,fun _ x=>by simpa [unitW] using hRL x⟩) hJg hJL
      have he : (fun i x=>fderiv ℝ (fun q=>g i (L q)) x)=
          (fun i x=>(ContinuousLinearMap.compL ℝ V' V W) (fderiv ℝ (g i) (L x)) (fderiv ℝ L x)) := by
        funext i x
        rw [hD]
        rfl
      rw [he]
      have hw : (fun y : V'=>unitW y*unitW y)=unitW := by funext y; simp [unitW]
      rw [hw] at hJ
      exact hJ

end

section
open Set Filter CoulombCutoff
open scoped ContDiff Topology

theorem joint_flow_regularity (ell k : ℕ) (hk : 1≤k)
    (s : Set (ParameterSpace ell)) (hs : IsOpen s) (hcv : Convex ℝ s)
    (E : ℝ→ParameterSpace ell×Pos→Pos)
    (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
    (hE : ∀ t,ContDiffOn ℝ k (E t) (s×ˢ univ))
    (hEc : ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Pos)=>iteratedFDeriv ℝ j (E q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hEb : ∃ K : ℝ,∀ j≤k,∀ t y,y∈s×ˢ univ→‖iteratedFDeriv ℝ j (E t) y‖≤K)
    (hφ : ∀ p∈s,IsTimeDepFlow (CoulombCutoff.vlasovField (fun t x=>E t (p,x))) (φ p))
    (S : Set (ℝ×ℝ)) (hS : Bornology.IsBounded S) :
    let Ψ := fun (u : S) (q : ParameterSpace ell×Phase)=>(q.1,φ q.1 u.1.1 u.1.2 q.2)
    (∀ u,ContDiffOn ℝ k (Ψ u) (s×ˢ univ)) ∧
    ∀ j≤k,ContinuousOn (fun q : S×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ q.1) q.2)
      (univ×ˢ (s×ˢ univ)) := by
  dsimp only
  let P := ParameterSpace ell
  let V := P×Phase
  let Ψ := fun (u : S) (q : V)=>(q.1,φ q.1 u.1.1 u.1.2 q.2)
  have H (p : P) (hp : p∈s) :
      ∃ ψ : S→V→V,(∀ u,ContDiff ℝ k (ψ u)) ∧
        (∀ j≤k,Continuous (fun q : S×V=>iteratedFDeriv ℝ j (ψ q.1) q.2)) ∧
        ∃ U : Set P,IsOpen U ∧ p∈U ∧ ∀ q∈U,∀ u z,ψ u (q,z)=Ψ u (q,z) := by
    obtain ⟨σ,hσmap,hσc,hσeq,hσb⟩ := parameter_saturation ell k s hs hcv p hp
    let L := fun q : V=>(σ q.1,position q.2)
    have hL := saturation_embed_jets ell k σ hσc hσb
    have hJ := open_jet_precomp_zero k (s×ˢ (univ : Set Pos)) (hs.prod isOpen_univ)
      E L (fun x=>⟨hσmap _,mem_univ _⟩) hL.1 hL.2 hE hEc hEb
    let A : Pos→L[ℝ] V := (ContinuousLinearMap.inr ℝ P Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
    let B : V→L[ℝ] V := ((ContinuousLinearMap.inr ℝ P Phase).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)).comp
      ((ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ P Phase))
    have hA := jet_postcomp k A hJ
    have hB := jet_linear (ι:=ℝ) (by norm_num : (0:ℝ)≤0) hk B
    let G : ℝ→V→V := fun t x=>B x+A (E t (L x))
    have hG : JetH unitW 0 k V G := jet_add k hB hA
    let Φ : ℝ→ℝ→V→V := fun t r q=>(q.1,φ (σ q.1) t r q.2)
    have hΦ : IsTimeDepFlow G Φ := by
      constructor
      · intro t q
        simp only [Φ,(hφ _ (hσmap _)).self,Prod.eta]
      · intro r q t
        have hh := (hasDerivAt_const t q.1).prodMk ((hφ (σ q.1) (hσmap q.1)).deriv r q.2 t)
        change HasDerivAt (fun u=>(q.1,φ (σ q.1) u r q.2))
          ((0,(φ (σ q.1) t r q.2).2,0)+(0,0,E t (σ q.1,(φ (σ q.1) t r q.2).1))) t
        simpa [CoulombCutoff.vlasovField] using hh
    have hflow := flow_jet (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1) hk hG hΦ S hS
    obtain ⟨hc,hjc⟩ := jetH_contDiff k _ hflow
    obtain ⟨U,hU,hUopen,hpU⟩ := mem_nhds_iff.mp hσeq
    refine ⟨fun u=>Φ u.1.1 u.1.2,hc,hjc,U,hUopen,hpU,?_⟩
    intro q hq u z
    have he : σ q=q := hU hq
    simp [Φ,Ψ,he]
  constructor
  · intro u x hx
    obtain ⟨ψ,hψ,_,U,hU,hxU,he⟩ := H x.1 hx.1
    have hnear : U×ˢ (univ : Set Phase)∈𝓝 x := (hU.prod isOpen_univ).mem_nhds ⟨hxU,mem_univ _⟩
    have hEq : Ψ u =ᶠ[𝓝 x] ψ u := by
      filter_upwards [hnear] with y hy
      exact (he y.1 hy.1 u y.2).symm
    exact ((hψ u).contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro j hj x hx
    obtain ⟨ψ,_,hψ,U,hU,hxU,he⟩ := H x.2.1 hx.2.1
    have hnear : (univ : Set S)×ˢ (U×ˢ (univ : Set Phase))∈𝓝 x :=
      (isOpen_univ.prod (hU.prod isOpen_univ)).mem_nhds ⟨mem_univ _,hxU,mem_univ _⟩
    have hEq : (fun q : S×V=>iteratedFDeriv ℝ j (Ψ q.1) q.2) =ᶠ[𝓝 x]
        (fun q : S×V=>iteratedFDeriv ℝ j (ψ q.1) q.2) := by
      filter_upwards [hnear] with y hy
      have hnear' : U×ˢ (univ : Set Phase)∈𝓝 y.2 :=
        (hU.prod isOpen_univ).mem_nhds hy.2
      have hEq' : Ψ y.1 =ᶠ[𝓝 y.2] ψ y.1 := by
        filter_upwards [hnear'] with z hz
        exact (he z.1 hz.1 y.1 z.2).symm
      exact (hEq'.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds
    exact ((hψ j hj).continuousAt.congr hEq.symm).continuousWithinAt

end

section
open Set CoulombCutoff
open scoped ContDiff

theorem joint_flow_window (ell k : ℕ) (hk : 1≤k) {T : ℝ} (hT : 0≤T)
    (s : Set (ParameterSpace ell)) (hs : IsOpen s) (hcv : Convex ℝ s)
    (E : ℝ→ParameterSpace ell×Pos→Pos)
    (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
    (hE : ∀ t,ContDiffOn ℝ k (E t) (s×ˢ univ))
    (hEc : ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Pos)=>iteratedFDeriv ℝ j (E q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hEb : ∃ K : ℝ,∀ j≤k,∀ t y,y∈s×ˢ univ→‖iteratedFDeriv ℝ j (E t) y‖≤K)
    (hφ : ∀ p∈s,IsTimeDepFlow (CoulombCutoff.vlasovField (fun t x=>E t (p,x))) (φ p)) :
    let Ψ := fun t r (q : ParameterSpace ell×Phase)=>(q.1,φ q.1 t r q.2)
    (∀ t∈Icc (-T) T,∀ r∈Icc (-T) T,ContDiffOn ℝ k (Ψ t r) (s×ˢ univ)) ∧
    (∀ r∈Icc (-T) T,∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ q.1 r) q.2)
      (Icc (-T) T×ˢ (s×ˢ univ))) ∧
    (∀ t,ContDiffOn ℝ k (Ψ 0 (clampLE T t)) (s×ˢ univ)) ∧
    ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ 0 (clampLE T q.1)) q.2)
      (univ×ˢ (s×ˢ univ)) := by
  dsimp only
  let J := Icc (-T) T
  let U := s×ˢ (univ : Set Phase)
  let S := J×ˢ J
  let Ψ := fun t r (q : ParameterSpace ell×Phase)=>(q.1,φ q.1 t r q.2)
  have hS : Bornology.IsBounded S := (isCompact_Icc.prod isCompact_Icc).isBounded
  obtain ⟨hreg,hcont⟩ := joint_flow_regularity ell k hk s hs hcv E φ hE hEc hEb hφ S hS
  have hclamp (t : ℝ) : clampLE T t∈J := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hce : Continuous (clampLE T) := continuous_const.max (continuous_const.min continuous_id)
  have h0 : (0:ℝ)∈J := ⟨by linarith,hT⟩
  refine ⟨fun t ht r hr=>hreg ⟨(t,r),ht,hr⟩,?_,fun t=>hreg ⟨(0,clampLE T t),h0,hclamp t⟩,?_⟩
  · intro r hr j hj
    let L : ℝ→S := fun t=>⟨(clampLE T t,r),hclamp t,hr⟩
    have hL : Continuous L := (hce.prodMk continuous_const).subtype_mk _
    have H : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ (clampLE T q.1) r) q.2)
        (univ×ˢ U) :=
      (hcont j hj).comp (hL.prodMap continuous_id).continuousOn (fun q hq=>⟨mem_univ _,hq.2⟩)
    have H' : ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (Ψ (clampLE T q.1) r) q.2) (J×ˢ U) := H.mono (fun q hq=>⟨mem_univ _,hq.2⟩)
    refine H'.congr ?_
    intro q hq
    have he : clampLE T q.1=q.1 := by
      unfold clampLE
      rw [min_eq_right hq.1.2,max_eq_right hq.1.1]
    simp only [Ψ,he]
  · intro j hj
    let L : ℝ→S := fun t=>⟨(0,clampLE T t),h0,hclamp t⟩
    have hL : Continuous L := (continuous_const.prodMk hce).subtype_mk _
    exact (hcont j hj).comp (hL.prodMap continuous_id).continuousOn (fun q hq=>⟨mem_univ _,hq.2⟩)

end

end RieszChaos.ProofsB.VarSupPicard
