module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.JointPicardField
public import RieszChaos.ProofsB.InfoData.PerturbSignedFirstJet
public import RieszChaos.ProofsB.InfoData.PerturbSignedTopJet
public import RieszChaos.ProofsB.InfoData.PerturbFlowProjectionWindow
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff Interval
namespace VariantJointPicard
variable {J ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)} (P : VariantJointPicard J ell T R K A s)

theorem signed_time_mem {t : ℝ} (ht : t ∈ Icc 0 T) {σ : ℝ} (hσ : |σ|=1) :
    σ*t ∈ Icc (-T) T := by
  apply abs_le.mp
  rw [abs_mul,hσ,one_mul,abs_of_nonneg ht.1]
  exact ht.2

theorem signed_clamp_abs {t : ℝ} (ht : t ∈ Icc 0 T) {σ : ℝ} (hσ : |σ|=1) :
    |clampLE T (σ*t)|=t := by
  have H := signed_time_mem ht hσ
  unfold clampLE
  rw [min_eq_right H.2,max_eq_right H.1,abs_mul,hσ,one_mul,abs_of_nonneg ht.1]

theorem first_path_bound (n : ℕ) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc 0 T)) (han : ∀ t ∈ Icc 0 T,0 ≤ a t)
    (hpath : P.PathReg n 1)
    (hF : ∀ t,ContDiffOn ℝ 1 (P.phaseField n t) (s×ˢ univ))
    (hFc : ∀ j ≤ 1,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.phaseField n q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hfb : ∀ t q,q.1 ∈ s → ‖iteratedFDeriv ℝ 1 (P.phaseField n t) q‖ ≤ a |clampLE T t|) :
    P.PathBound n 1 (fun t=>max 1 ((1+∫ u in 0..t,a u)*Real.exp ((1+K)*t))) := by
  intro t ht σ hσ r hr q hq
  let J := Icc (-t) t
  let U := s×ˢ (univ : Set Phase)
  let ψ := fun u (q : ParameterSpace ell×Phase)=>P.φ n q.1 u (σ*t) q.2
  have hsub : J⊆Icc (-T) T := Icc_subset_Icc (by linarith [ht.2]) ht.2
  have hterm := signed_time_mem ht hσ
  obtain ⟨hψ,hψc,hfull⟩ := w1_flow_projection_window 1 J s P.s_open ψ
    (fun u hu=>hpath.1 u (hsub hu) (σ*t) hterm)
    (fun j hj=>(hpath.2.1 (σ*t) hterm j hj).mono (fun p hp=>⟨hsub hp.1,hp.2⟩))
  have hK' : 0 ≤ 1+K := by linarith [P.K_nonneg]
  have H := w1_signed_actual_first_jet s P.s_open ht.1 hK' (P.phaseField n) ψ a σ hσ
    (ha.mono (Icc_subset_Icc le_rfl ht.2)) (fun u hu=>han u ⟨hu.1,hu.2.trans ht.2⟩)
    (fun u _=>hF u) (fun j hj=>(hFc j hj).mono (fun p hp=>⟨mem_univ _,hp.2⟩))
    hψ hψc (fun x hx=>(P.flow n x.1 hx).self _ _)
    (fun x hx u hu=>(P.flow n x.1 hx).deriv (σ*t) x.2 u)
    (fun u hu x hx=>by rw [←norm_iteratedFDeriv_one]; simpa only [signed_clamp_abs ⟨hu.1,hu.2.trans ht.2⟩ hσ] using hfb (σ*u) x hx)
    (fun u hu x hx=>(norm_fderiv_vlasovField_le (P.physical_deriv n x.1 hx (σ*u)) x.2).trans
      (add_le_add le_rfl (P.physical_bound n x.1 hx (σ*u) x.2.1)))
    r hr q hq
  have hrJ : σ*r ∈ J := signed_time_mem hr hσ
  refine (hfull (σ*r) hrJ q le_rfl hq).trans (max_le_max le_rfl (H.trans ?_))
  have hpos : 0 ≤ 1+∫ u in 0..t,a u :=
    add_nonneg zero_le_one (intervalIntegral.integral_nonneg ht.1 (fun u hu=>han u ⟨hu.1,hu.2.trans ht.2⟩))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hK')) hpos

theorem top_path_bound (n k : ℕ) (hk : 2 ≤ k) (D : ℝ) (hD : 1 ≤ D) (a : ℝ → ℝ)
    (ha : ContinuousOn a (Icc 0 T)) (han : ∀ t ∈ Icc 0 T,0 ≤ a t)
    (hpath : P.PathReg n k)
    (hF : ∀ t,ContDiffOn ℝ k (P.fullField n t) (s×ˢ univ))
    (hFc : ∀ j ≤ k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.fullField n q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hlo : ∀ j : ℕ,1 ≤ j → j<k → P.PathBound n j (fun _=>D))
    (hflo : ∀ j : ℕ,1 ≤ j → j<k → ∀ t q,q.1 ∈ s → ‖iteratedFDeriv ℝ j (P.fullField n t) q‖ ≤ D)
    (hfb : ∀ t q,q.1 ∈ s → ‖iteratedFDeriv ℝ k (P.fullField n t) q‖ ≤ a |clampLE T t|) :
    let L := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
    P.PathBound n k (fun t=>(∫ u in 0..t,L*(1+a u))*Real.exp (L*t)) := by
  dsimp only
  intro t ht σ hσ r hr q hq
  let L := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
  have hL : 0 ≤ L := by unfold L; positivity
  let J := Icc (-t) t
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have hsub : J⊆Icc (-T) T := Icc_subset_Icc (by linarith [ht.2]) ht.2
  have hterm := signed_time_mem ht hσ
  have H := w1_signed_actual_top_jet U hU ht.1 hD k hk (P.fullField n) (fun u=>P.path n u (σ*t)) a σ hσ
    (ha.mono (Icc_subset_Icc le_rfl ht.2)) (fun u hu=>han u ⟨hu.1,hu.2.trans ht.2⟩)
    (fun u _=>P.path_maps n u _) (fun u _=>hF u)
    (fun u hu=>hpath.1 u (hsub hu) _ hterm)
    (fun j hj=>(hFc j hj).mono (fun p hp=>⟨mem_univ _,hp.2⟩))
    (fun j hj=>(hpath.2.1 _ hterm j hj).mono (fun p hp=>⟨hsub hp.1,hp.2⟩))
    (fun x hx=>by change (x.1,P.φ n x.1 (σ*t) (σ*t) x.2)=x; rw [(P.flow n x.1 hx.1).self])
    (fun x hx u hu=> (hasDerivAt_const u x.1).prodMk ((P.flow n x.1 hx.1).deriv (σ*t) x.2 u))
    (fun u hu x hx j hj hjk=>⟨hlo j hj hjk t ht σ hσ u hu x hx.1,hflo j hj hjk (σ*u) x hx.1⟩)
    (fun u hu x hx=>by simpa only [signed_clamp_abs ⟨hu.1,hu.2.trans ht.2⟩ hσ] using hfb (σ*u) x hx.1)
    r hr q ⟨hq,mem_univ _⟩
  have hpos : 0 ≤ ∫ u in 0..t,L*(1+a u) := intervalIntegral.integral_nonneg ht.1
    (fun u hu=>mul_nonneg hL (by linarith [han u ⟨hu.1,hu.2.trans ht.2⟩]))
  exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hL)) hpos)

end VariantJointPicard
end RieszChaos.ProofsB
