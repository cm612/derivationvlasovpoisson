module
public import ChaosF.Section5.Proofs.MidSplitParameters
public import ChaosF.Section3.Proofs.VisitTwo
public import RepulsiveChaos.Likelihood.ProductTestProof

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- Scalar multiplication commutes exactly with the centred score, including
both row projections and the double centring term. -/
lemma mid_centred_scale (f : ℝ → Phase → ℝ) (K : Pos → Pos) (a t : ℝ) (z z' : Phase) :
    centredScore f (fun x=>a • K x) t z z'=a*centredScore f K t z z' := by
  have h : pairScore f (fun x=>a • K x) t = fun z z'=>a*pairScore f K t z z' := by
    funext z z'
    unfold pairScore
    rw [inner_smul_right]
  unfold centredScore
  rw [h]
  unfold centreKernel
  simp only [integral_const_mul]
  ring

lemma mid_pcI_scale (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (K : Pos → Pos)
    (a t τ : ℝ) (w : ℝ → ℝ) (z z' : Phase) :
    pcI f φ (fun x=>a • K x) t τ w z z'=a*pcI f φ K t τ w z z' := by
  unfold pcI
  simp_rw [mid_centred_scale]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

/-- Transfer scalar moment data through a positive scalar factor. -/
theorem avg_scale_moments {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (H : α → α → ℝ) (M B τ r : ℝ) (hM : 0≤M) (hB : 0<B) (hr : 0<r)
    (hm : Measurable (Function.uncurry H)) (hs : ∀ z z',H z z'=H z' z)
    (hz : ∀ z,∫ z',H z z' ∂μ=0)
    (hpt : ∀ z z',|H z z'|≤M/r) (hrow : ∀ z,∫ z',|H z z'| ∂μ≤M*τ*r) :
    let G := fun z z'=>B*H z z'
    Measurable (Function.uncurry G) ∧ (∀ z z',G z z'=G z' z) ∧
      (∀ z,Integrable (G z) μ ∧ ∫ z',G z z' ∂μ=0) ∧
      (∀ z z',|G z z'|≤M*B/r) ∧
      ∀ z,∫ z',|G z z'| ∂μ≤M*B*τ*r := by
  let G := fun z z'=>B*H z z'
  have hmeas : Measurable (Function.uncurry G) := measurable_const.mul hm
  have hpb (z z' : α) : |G z z'|≤M*B/r := by
    unfold G
    rw [abs_mul,abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left (hpt z z') hB.le).trans_eq (by ring)
  refine ⟨hmeas,fun z z'=>by dsimp only [G]; rw [hs z z'],?_,hpb,?_⟩
  · intro z
    have hsec : Measurable (G z) := hmeas.comp (measurable_const.prodMk measurable_id)
    refine ⟨(integrable_const (M*B/r)).mono' hsec.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z'=>by simpa only [Real.norm_eq_abs] using hpb z z'),?_⟩
    dsimp only
    rw [integral_const_mul,hz,mul_zero]
  · intro z
    dsimp only
    simp only [abs_mul,abs_of_pos hB,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hrow z) hB.le).trans_eq (by ring)

set_option maxHeartbeats 700000 in
/-- Uniform shell moment estimates for arbitrary positive kernel amplitude.
The existing centred-pair estimate from Part D is applied on the half
padding, where the actual flow has checked transport of the mark law. -/
theorem avg_shell_moments (T pad C c : ℝ) :
    ∃ M : ℝ,0<M ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ t∈Icc 0 T,
      ∀ r : ℝ,0<r → r≤scTau N →
      ∀ K : Pos → Pos,Continuous K → (∀ x,K (-x)= -K x) →
      ∀ B : ℝ,0<B → (∀ x,‖K x‖≤B/r^2) →
      (∀ x,8*r<‖x‖ → K x=0) →
      ∀ w : ℝ → ℝ,Continuous w → (∀ u∈Icc 0 (scTau N),|w u|≤1) →
      let H := pcI E.f E.φ K t (scTau N) w
      Measurable (Function.uncurry H) ∧ (∀ z z',H z z'=H z' z) ∧
      (∀ z,Integrable (H z) (markLaw E.f t) ∧ ∫ z',H z z' ∂markLaw E.f t=0) ∧
      (∀ z z',|H z z'|≤M*B/r) ∧
      ∀ z,∫ z',|H z z'| ∂markLaw E.f t ≤ M*B*scTau N*r := by
  obtain ⟨Cv,hCv,Nv,hV⟩ := visit_time_proof T pad C c 8 (by norm_num)
  let M := pcB C c Cv
  have hM : 0<M := by
    unfold M pcB
    have hK := shellK2_nonneg (C:=C) (c:=c) (Cball:=8) (CK:=1) (by norm_num) (by norm_num)
    positivity
  by_cases hp : 0<pad
  · obtain ⟨Nw,hNw⟩ := visit_tau_small (min 1 (pad/4)) (lt_min one_pos (by positivity))
    refine ⟨M,hM,max Nv Nw,?_⟩
    intro E hE hT N hN h2 t ht r hr hrτ K hKc hKo B hB hKb hSupp w hw hw1
    let τ := scTau N
    have hτ : 0<τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    have hτm := hNw N (by omega)
    have hτ1 := hτm.trans (min_le_left _ _)
    have hτp := hτm.trans (min_le_right _ _)
    have hht : t∈Icc 0 E.T := by rwa [hT]
    have htW : t∈paddedWindow E.T (pad/2) := ⟨by linarith [hht.1],by linarith [hht.2]⟩
    have hcov : Icc t (t+τ) ⊆ paddedWindow E.T (pad/2) := by
      intro u hu
      exact ⟨by linarith [hht.1,hu.1],by linarith [hht.2,hu.2]⟩
    have hrep := vp_rep_half E.T pad C c hp E.f hE.data
    have hflow := vp_flow_half E.T pad hp E.f E.φ hE.flow
    have hmap (s : ℝ) (hs : s∈paddedWindow E.T (pad/2)) :
        (markLaw E.f t).map (E.φ s t)=markLaw E.f s :=
      (sp_flow_push E.T pad C c E.f hE.data E.φ hE.flow hp hE.data.T_pos s
        ⟨by linarith [hs.1],by linarith [hs.2]⟩ t ⟨by linarith [hht.1],by linarith [hht.2]⟩).2
    let P : Pos → Pos := fun x=>B⁻¹ • K x
    have hPc : Continuous P := by unfold P; exact (continuous_const (y:=B⁻¹)).smul hKc
    have hPo (x : Pos) : P (-x)= -P x := by unfold P; rw [hKo,smul_neg]
    have hPb (x : Pos) : ‖P x‖≤1/r^2 := by
      unfold P
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hKb x) (by positivity)).trans_eq (by field_simp)
    have hPs (x : Pos) (hx : 8*r<‖x‖) : P x=0 := by unfold P; rw [hSupp x hx,smul_zero]
    have hv (z z' : Phase) :
        (∫ u in Icc 0 τ,(if ‖(E.φ (t+u) t z).1-(E.φ (t+u) t z').1‖≤8*r then
          min 1 (r+‖(E.φ (t+u) t z).2-(E.φ (t+u) t z').2‖) else 0))≤Cv*r := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hτ.le]
      exact hV E hE hT N (by omega) h2 t ht r hr (by linarith) z z'
    obtain ⟨hm,hs,hz,hpt,hrow,_⟩ := pc_piece_bounds hrep hPc hPo hPb hPs hflow hmap htW hcov
      hτ hτ1 hr hrτ hCv hv N (by omega) hw hw1
    haveI : IsProbabilityMeasure (markLaw E.f t) := (markLaw_facts hrep t htW).1
    have hEq : pcI E.f E.φ K t τ w = fun z z'=>B*pcI E.f E.φ P t τ w z z' := by
      funext z z'
      rw [← mid_pcI_scale]
      congr 1
      funext x
      change K x=B • (B⁻¹ • K x)
      rw [smul_smul,mul_inv_cancel₀ hB.ne',one_smul]
    rw [hEq]
    exact avg_scale_moments (markLaw E.f t) (pcI E.f E.φ P t τ w) M B τ r hM.le hB hr hm hs hz hpt hrow
  · exact ⟨M,hM,0,fun E hE=>False.elim (hp hE.data.pad_pos)⟩

end ChaosF.Proofs
