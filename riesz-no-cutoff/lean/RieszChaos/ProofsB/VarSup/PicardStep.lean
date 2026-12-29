module

public import RieszChaos.ProofsB.VarSup.PicardIterations
public import RieszChaos.ProofsB.VarSup.PicardODEHigher

@[expose] public section

namespace RieszChaos.ProofsB.VarSupPicard.JointPicard

open Set MeasureTheory Finset CoulombCutoff
open scoped ContDiff Interval

set_option maxHeartbeats 350000 in
/-- Field-jet step of the actual Picard iteration. The constant
precedes the parameter dimension and every rank, and the estimate
can use a different continuous majorant at each order and time. -/
theorem field_step {α : ℝ} (hα : 2 < α ∧ α < 3) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {J ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)}
      (P : JointPicard J ell T R K A α s) (n : ℕ) (B : ℝ) (_hB : 0≤B),
      (hreg : P.DensityReg n k) →
      (∀ j≤k,P.DensityBound n j (fun _=>B)) →
      ∀ b : ℕ→ℝ→ℝ,(∀ j≤k,∀ t∈Icc 0 T,0≤b j t) →
      (∀ j≤k,P.DensityBound n j (b j)) →
      (∀ t,ContDiffOn ℝ k (P.phaseField n t) (s×ˢ univ)) ∧
      (∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.phaseField n q.1) q.2)
        (univ×ˢ (s×ˢ univ))) ∧
      (∀ t,ContDiffOn ℝ k (P.fullField n t) (s×ˢ univ)) ∧
      (∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.fullField n q.1) q.2)
        (univ×ˢ (s×ˢ univ))) ∧
      ∀ j≤k,1≤j→∀ t q,q.1∈s→
        ‖iteratedFDeriv ℝ j (P.phaseField n t) q‖≤1+C*b j |clampLE T t| ∧
        ‖iteratedFDeriv ℝ j (P.fullField n t) q‖≤1+C*b j |clampLE T t| := by
  obtain ⟨C,hC,H⟩ := uncut_selfField_each_time hα k
  obtain ⟨D,hD,H'⟩ := uncut_timed_selfField_jets hα k
  refine ⟨C,hC,?_⟩
  intro J ell T R K A s P n B hB hreg hbound b hnon hb
  obtain ⟨hE,hEc,_⟩ := H' s P.s_open (P.f n) (fun _=>B) hreg.1 hreg.2
    (fun _ _=>hB) (fun j hj t q hq=>hbound j hj t q hq)
  have hEbound (j : ℕ) (hj : j≤k) (t : ℝ) (q : ParameterSpace ell×Pos) (hq : q.1∈s) :
      ‖iteratedFDeriv ℝ j (P.force n t) q‖≤C*b j |clampLE T t| :=
    (H s P.s_open (P.f n) t (fun j=>b j |clampLE T t|) (hreg.1 t)
      (fun j hj=>hnon j hj _ (P.clamp_abs_mem t)) (fun j hj q hq=>hb j hj t q hq)).2 j hj q hq
  obtain ⟨hF,hFc,hFb⟩ := joint_vlasov_phase_jets k s P.s_open (P.force n) hE hEc
  obtain ⟨hG,hGc,hGb⟩ := augmented_field_jets k s P.s_open (P.phaseField n) hF hFc
  refine ⟨hF,hFc,hG,hGc,?_⟩
  intro j hj hj1 t q hq
  have H := (hFb j hj hj1 t q hq).trans (add_le_add le_rfl (hEbound j hj t (q.1,q.2.1) hq))
  exact ⟨H,(hGb j hj t q hq).trans H⟩

variable {J ell : ℕ} {T R K A α : ℝ} {s : Set (ParameterSpace ell)} (P : JointPicard J ell T R K A α s)

set_option maxHeartbeats 350000 in
theorem signed_time_mem {t : ℝ} (ht : t∈Icc 0 T) {σ : ℝ} (hσ : |σ|=1) :
    σ*t∈Icc (-T) T := by
  apply abs_le.mp
  rw [abs_mul,hσ,one_mul,abs_of_nonneg ht.1]
  exact ht.2

set_option maxHeartbeats 350000 in
theorem signed_clamp_abs {t : ℝ} (ht : t∈Icc 0 T) {σ : ℝ} (hσ : |σ|=1) :
    |clampLE T (σ*t)|=t := by
  have H := signed_time_mem ht hσ
  unfold clampLE
  rw [min_eq_right H.2,max_eq_right H.1,abs_mul,hσ,one_mul,abs_of_nonneg ht.1]

set_option maxHeartbeats 350000 in
theorem first_path_bound (n : ℕ) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 T)) (han : ∀ t∈Icc 0 T,0≤a t)
    (hpath : P.PathReg n 1)
    (hF : ∀ t,ContDiffOn ℝ 1 (P.phaseField n t) (s×ˢ univ))
    (hFc : ∀ j≤1,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.phaseField n q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hfb : ∀ t q,q.1∈s→‖iteratedFDeriv ℝ 1 (P.phaseField n t) q‖≤a |clampLE T t|) :
    P.PathBound n 1 (fun t=>max 1 ((1+∫ u in 0..t,a u)*Real.exp ((1+K)*t))) := by
  intro t ht σ hσ r hr q hq
  let J := Icc (-t) t
  let U := s×ˢ (univ : Set Phase)
  let ψ := fun u (q : ParameterSpace ell×Phase)=>P.φ n q.1 u (σ*t) q.2
  have hsub : J⊆Icc (-T) T := Icc_subset_Icc (by linarith [ht.2]) ht.2
  have hterm := signed_time_mem ht hσ
  obtain ⟨hψ,hψc,hfull⟩ := flow_projection_window 1 J s P.s_open ψ
    (fun u hu=>hpath.1 u (hsub hu) (σ*t) hterm)
    (fun j hj=>(hpath.2.1 (σ*t) hterm j hj).mono (fun p hp=>⟨hsub hp.1,hp.2⟩))
  have hK' : 0≤1+K := by linarith [P.K_nonneg]
  have H := signed_actual_first_jet s P.s_open ht.1 hK' (P.phaseField n) ψ a σ hσ
    (ha.mono (Icc_subset_Icc le_rfl ht.2)) (fun u hu=>han u ⟨hu.1,hu.2.trans ht.2⟩)
    (fun u _=>hF u) (fun j hj=>(hFc j hj).mono (fun p hp=>⟨mem_univ _,hp.2⟩))
    hψ hψc (fun x hx=>(P.flow n x.1 hx).self _ _)
    (fun x hx u hu=>(P.flow n x.1 hx).deriv (σ*t) x.2 u)
    (fun u hu x hx=>by rw [←norm_iteratedFDeriv_one]; simpa only [signed_clamp_abs ⟨hu.1,hu.2.trans ht.2⟩ hσ] using hfb (σ*u) x hx)
    (fun u hu x hx=>(norm_fderiv_vlasovField_le (P.physical_deriv n x.1 hx (σ*u)) x.2).trans
      (add_le_add le_rfl (P.physical_bound n x.1 hx (σ*u) x.2.1)))
    r hr q hq
  have hrJ : σ*r∈J := signed_time_mem hr hσ
  refine (hfull (σ*r) hrJ q le_rfl hq).trans (max_le_max le_rfl (H.trans ?_))
  have hpos : 0≤1+∫ u in 0..t,a u :=
    add_nonneg zero_le_one (intervalIntegral.integral_nonneg ht.1 (fun u hu=>han u ⟨hu.1,hu.2.trans ht.2⟩))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hK')) hpos

set_option maxHeartbeats 350000 in
theorem top_path_bound (n k : ℕ) (hk : 2≤k) (D : ℝ) (hD : 1≤D) (a : ℝ→ℝ)
    (ha : ContinuousOn a (Icc 0 T)) (han : ∀ t∈Icc 0 T,0≤a t)
    (hpath : P.PathReg n k)
    (hF : ∀ t,ContDiffOn ℝ k (P.fullField n t) (s×ˢ univ))
    (hFc : ∀ j≤k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.fullField n q.1) q.2)
      (univ×ˢ (s×ˢ univ)))
    (hlo : ∀ j : ℕ,1≤j→j<k→P.PathBound n j (fun _=>D))
    (hflo : ∀ j : ℕ,1≤j→j<k→∀ t q,q.1∈s→‖iteratedFDeriv ℝ j (P.fullField n t) q‖≤D)
    (hfb : ∀ t q,q.1∈s→‖iteratedFDeriv ℝ k (P.fullField n t) q‖≤a |clampLE T t|) :
    let L := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
    P.PathBound n k (fun t=>(∫ u in 0..t,L*(1+a u))*Real.exp (L*t)) := by
  dsimp only
  intro t ht σ hσ r hr q hq
  let L := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
  have hL : 0≤L := by unfold L; positivity
  let J := Icc (-t) t
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  have hsub : J⊆Icc (-T) T := Icc_subset_Icc (by linarith [ht.2]) ht.2
  have hterm := signed_time_mem ht hσ
  have H := signed_actual_top_jet U hU ht.1 hD k hk (P.fullField n) (fun u=>P.path n u (σ*t)) a σ hσ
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
  have hpos : 0≤∫ u in 0..t,L*(1+a u) := intervalIntegral.integral_nonneg ht.1
    (fun u hu=>mul_nonneg hL (by linarith [han u ⟨hu.1,hu.2.trans ht.2⟩]))
  exact H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1]) hL)) hpos)

set_option maxHeartbeats 350000 in
theorem abs_sign_rep (t : ℝ) : ∃ σ : ℝ,|σ|=1 ∧ σ*|t|=t := by
  by_cases ht : 0≤t
  · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg ht]⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_neg (lt_of_not_ge ht)]; ring⟩

set_option maxHeartbeats 350000 in
theorem path_bound_clamp (n j : ℕ) (a : ℝ→ℝ) (h : P.PathBound n j a) (t : ℝ)
    (q : ParameterSpace ell×Phase) (hq : q.1∈s) :
    ‖iteratedFDeriv ℝ j (P.path n 0 (clampLE T t)) q‖≤a |clampLE T t| := by
  obtain ⟨σ,hσ,he⟩ := abs_sign_rep (clampLE T t)
  have ht := P.clamp_abs_mem t
  simpa only [mul_zero,he] using h _ ht σ hσ 0 ⟨le_rfl,ht.1⟩ q hq

set_option maxHeartbeats 350000 in
/-- The uniform geometric bracket comparison gives a fixed transport
constant for all ranks and all parameters. -/
theorem transport_first (hT : 0≤T) (hR : 0≤R) (hJ : 1≤J) :
    ∃ B : ℝ,0≤B ∧ ∀ {ell : ℕ} {α : ℝ} {s : Set (ParameterSpace ell)} (P : JointPicard J ell T R K A α s) n (a : ℝ→ℝ),P.PathReg n 1→P.PathBound n 1 a→
      P.DensityBound (n+1) 1 (fun t=>B^10*A*a t) := by
  obtain ⟨B,hB,hbr⟩ := uniform_inverse_bracket hT hR
  refine ⟨B,by linarith,?_⟩
  intro ell α s P n a hreg hbound t q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  let Ψ := P.path n 0 (clampLE T t)
  have hmap := P.path_maps n 0 (clampLE T t)
  have hcomp (x : ParameterSpace ell×Phase) (hx : x.1∈s) :
      japaneseBracket x.2≤B*japaneseBracket (Ψ x).2 :=
    hbr (rieszField α (P.f n x.1)) (P.φ n x.1)
      (fun r _ y=>P.amplitude n x.1 hx r y) (P.flow n x.1 hx)
      _ (P.clamp_mem t) x.2
  have H := joint_transport_first s P.s_open P.datum Ψ
    (P.datum_reg.of_le (by exact_mod_cast hJ)) (hreg.2.2.1 t) hmap P.A_nonneg (by linarith)
    (fun x hx=>P.datum_bound 1 hJ x ⟨hx,mem_univ _⟩) hcomp q hq
  have he : EqOn (P.density (n+1) t) (P.datum ∘ Ψ) U := fun x hx=>P.next n x.1 hx.1 t x.2
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  rw [←iteratedFDerivWithin_of_isOpen 1 hU hq',iteratedFDerivWithin_congr he hq',iteratedFDerivWithin_of_isOpen 1 hU hq']
  exact H.trans (mul_le_mul_of_nonneg_left (P.path_bound_clamp n 1 a hbound t q hq)
    (mul_nonneg (pow_nonneg (by linarith) _) P.A_nonneg))

set_option maxHeartbeats 350000 in
/-- Higher-order weighted transport step, linear in the highest
path derivative and with fixed lower derivative bound D. -/
theorem transport_top (hT : 0≤T) (hR : 0≤R) (k : ℕ) (hk : 2≤k) (hk4 : k≤J) (D : ℝ) (hD : 1≤D) (hAD : A≤D) :
    ∃ B : ℝ,0≤B ∧ ∀ {ell : ℕ} {α : ℝ} {s : Set (ParameterSpace ell)} (P : JointPicard J ell T R K A α s) n (a : ℝ→ℝ),P.PathReg n k→
      (∀ j : ℕ,1≤j→j<k→P.PathBound n j (fun _=>D))→P.PathBound n k a→
      P.DensityBound (n+1) k (fun t=> B^10*((Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1))*(1+a t+A)) := by
  obtain ⟨B,hB,hbr⟩ := uniform_inverse_bracket hT hR
  refine ⟨B,by linarith,?_⟩
  intro ell α s P n a hreg hlo hbound t q hq
  let U := s×ˢ (univ : Set Phase)
  have hU : IsOpen U := P.s_open.prod isOpen_univ
  let Ψ := P.path n 0 (clampLE T t)
  have hmap := P.path_maps n 0 (clampLE T t)
  have hcomp (x : ParameterSpace ell×Phase) (hx : x.1∈s) :
      japaneseBracket x.2≤B*japaneseBracket (Ψ x).2 :=
    hbr (rieszField α (P.f n x.1)) (P.φ n x.1)
      (fun r _ y=>P.amplitude n x.1 hx r y) (P.flow n x.1 hx)
      _ (P.clamp_mem t) x.2
  have H := joint_transport_top k hk s P.s_open P.datum Ψ
    (P.datum_reg.of_le (by exact_mod_cast hk4)) (hreg.2.2.1 t) hmap P.A_nonneg hD hAD (by linarith)
    (fun j hj x hx=>P.datum_bound j (hj.trans hk4) x ⟨hx,mem_univ _⟩)
    (fun x hx j hj hjk=>P.path_bound_clamp n j (fun _=>D) (hlo j hj hjk) t x hx) hcomp q hq
  have he : EqOn (P.density (n+1) t) (P.datum ∘ Ψ) U := fun x hx=>P.next n x.1 hx.1 t x.2
  have hq' : q∈U := ⟨hq,mem_univ _⟩
  rw [←iteratedFDerivWithin_of_isOpen k hU hq',iteratedFDerivWithin_congr he hq',iteratedFDerivWithin_of_isOpen k hU hq']
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add (add_le_add le_rfl (P.path_bound_clamp n k a hbound t q hq)) le_rfl

set_option maxHeartbeats 350000 in
theorem density_bound_mono {n j : ℕ} {a b : ℝ→ℝ} (h : P.DensityBound n j a)
    (hab : ∀ t∈Icc 0 T,a t≤b t) : P.DensityBound n j b :=
  fun t q hq=>(h t q hq).trans (hab _ (P.clamp_abs_mem t))

set_option maxHeartbeats 350000 in
theorem path_bound_mono {n j : ℕ} {a b : ℝ→ℝ} (h : P.PathBound n j a)
    (hab : ∀ t∈Icc 0 T,a t≤b t) : P.PathBound n j b :=
  fun t ht σ hσ r hr q hq=>(h t ht σ hσ r hr q hq).trans (hab t ht)

end RieszChaos.ProofsB.VarSupPicard.JointPicard
