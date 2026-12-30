module
public import RieszChaos.ProofsB.VariantSub.WeightedTransportUniform

public import RieszChaos.ProofsB.VariantSub.JointFamilyPhaseLimit
public import RieszChaos.ProofsB.VariantSub.PhysicalPicardLimit
public import RieszChaos.ProofsB.VariantSub.ClassicalTransport
public import RieszChaos.ProofsB.VariantSub.TransportedScoreCaps
public import RieszChaos.ProofsB.VariantSub.ShortFlowWeights
public import RieszChaos.ProofsB.VariantSub.PhysicalFieldJets

/-! # Finite-rank physical profiles from the actual joint Picard family -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

set_option maxHeartbeats 1600000 in
theorem variant_joint_finite_profiles {T R B B₁ A₀ : ℝ} {ell M : ℕ} (hM : 2≤M)
    {s : Set (ParameterSpace ell)} {g : ParameterSpace ell → Phase → ℝ}
    (hT : 0<T) (hT₁ : T ≤ 1) (hR : 0 ≤ R) (hTR : T*R ≤ 1)
    (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hA₀ : 0 ≤ A₀)
    (hs : IsOpen s) (hcv : Convex ℝ s)
    (hSmooth : ContDiffOn ℝ ((M+1:ℕ):ℕ∞) (fun q : ParameterSpace ell×Phase=>g q.1 q.2) (s×ˢ univ))
    (hWeighted : ∀ j : ℕ,j≤M+1→∃ A≥0,∀ q ∈ s×ˢ (univ : Set Phase),
      japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (fun p : ParameterSpace ell×Phase=>g p.1 p.2) q‖ ≤ A)
    (hRapid : ∀ j : ℕ,j≤M→∀ k : ℕ,∃ A≥0,∀ p ∈ s,∀ z,
      japaneseBracket z^k*‖iteratedFDeriv ℝ j (g p) z‖ ≤ A)
    (hG : ∀ p ∈ s,ContDiff ℝ (M:ℕ∞) (g p))
    (hPos : ∀ p ∈ s,∀ z,0<g p z) (hInt : ∀ p ∈ s,Integrable (g p))
    (hMass : ∀ p ∈ s,(∫ z,g p z)=1)
    (hVal : ∀ p ∈ s,∀ z,‖g p z‖ ≤ B*w1PhaseWeight z)
    (hDer : ∀ p ∈ s,∀ z,‖fderiv ℝ (g p) z‖ ≤ B₁*w1PhaseWeight z)
    (hLog : ∀ p ∈ s,∀ z,‖fderiv ℝ (fun z=>Real.log (g p z)) z‖ ≤ B₁)
    (hLogLip : ∀ p ∈ s,∀ z w,‖fderiv ℝ (fun z=>Real.log (g p z)) z-
      fderiv ℝ (fun z=>Real.log (g p z)) w‖ ≤ A₀*‖z-w‖) :
    (∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ (F : VariantPicardFamily ell T R α ρ χ s g),∀ p ∈ s,
      let f (t : ℝ) (z : Phase) := g p (F.inverse p t z)
      f 0=g p ∧ IsVariantClassicalVlasovOn α ρ χ T f ∧ (∀ t,ContDiff ℝ (M:ℕ∞) (f t)) ∧
      (∀ t ∈ fixedTimeInterval T,∀ z,0<f t z) ∧ (∀ t ∈ fixedTimeInterval T,∫ z,f t z=1) ∧
      FixedBoundedLipschitzOn T (velocityScore f) ∧
      FixedBoundedLipschitzOn T (fun t z=>variantRieszField α ρ χ f t z.1)) ∧
    ∀ j : ℕ,j≤M→∀ k : ℕ,∃ A≥0,
      ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ (F : VariantPicardFamily ell T R α ρ χ s g),∀ p ∈ s,∀ t ∈ fixedTimeInterval T,∀ z,
        japaneseBracket z^k*‖iteratedFDeriv ℝ j (fun z=>g p (F.inverse p t z)) z‖ ≤ A := by
  classical
  have hJ (k : ℕ) (hk : k≤M+1) : ∃ A≥0,∀ j ≤ k,∀ q ∈ s×ˢ (univ : Set Phase),
      japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (fun p : ParameterSpace ell×Phase=>g p.1 p.2) q‖ ≤ A := by
    choose R hR hR' using fun i : Fin (k+1)=>hWeighted i (by omega)
    refine ⟨∑ i,R i,Finset.sum_nonneg (fun i _=>hR i),?_⟩
    intro j hj q hq
    let i : Fin (k+1) := ⟨j,by omega⟩
    exact (hR' i q hq).trans (Finset.single_le_sum (fun i _=>hR i) (Finset.mem_univ i))
  have hLimit (k : ℕ) (hk : k≤M) : ∃ D : ℝ,1 ≤ D ∧
      ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ (F : VariantPicardFamily ell T R α ρ χ s g),∀ p ∈ s,
        (∀ t,ContDiff ℝ (k:ℕ∞) (F.inverse p t)) ∧
        (∀ j ≤ k,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (F.inverse p q.1) q.2)) ∧
        ∀ j,1 ≤ j→j ≤ k→∀ t z,‖iteratedFDeriv ℝ j (F.inverse p t) z‖ ≤ D := by
    obtain ⟨A,hA,hA'⟩ := hJ (k+1) (by omega)
    obtain ⟨D,hD,H⟩ := variant_joint_family_phase_limit (k:=k) hT.le hR hA
    exact ⟨D,hD,fun {α ρ χ} hχ hα hα₂ hρ F=>H F hχ hα hα₂ hρ hs hcv
      (hSmooth.of_le (by exact_mod_cast (show k+1≤M+1 by omega))) hA'⟩
  have hG₁ (p : ParameterSpace ell) (hp : p∈s) : ContDiff ℝ 1 (g p) := (hG p hp).of_le (by exact_mod_cast (show 1≤M by omega))
  have hPhysical {α ρ : ℝ} {χ : ℝ → ℝ}
      (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
      (F : VariantPicardFamily ell T R α ρ χ s g) (p : ParameterSpace ell) (hp : p ∈ s) := by
    exact variant_physical_picard_limit hT hT₁ hR hTR hB hB₁ hχ hα hα₂ hρ
      ((hG₁ p hp).differentiable one_ne_zero) (hVal p hp) (hDer p hp)
      (fun n=>F.f n p) (fun n=>F.φ n p) (F.inverse p)
      (fun n=>funext fun t=>funext (F.next n p hp t))
      (fun n=>F.flow n p hp)
      (fun n t=>(F.force_reg n p hp t).differentiable one_ne_zero)
      (fun n=>F.force_cap n p hp) (fun n=>F.force_cont n p hp)
      (by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        filter_upwards [Metric.tendstoUniformly_iff.mp F.uniform_inverse ε hε] with n hn q
        exact hn (⟨p,hp⟩,q.1,q.2))
  have hCmp {α ρ : ℝ} {χ : ℝ → ℝ}
      (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
      (F : VariantPicardFamily ell T R α ρ χ s g) (p : ParameterSpace ell) (hp : p ∈ s)
      (t : ℝ) (z : Phase) : japaneseBracket z ≤ 21*japaneseBracket (F.inverse p t z) := by
    obtain ⟨_,_,hAmp,φ,hφ,hΨ⟩ := hPhysical hχ hα hα₂ hρ F p hp
    have h := variant_short_flow_weights hT.le hT₁ hR hTR (fun t _ x=>hAmp t x) hφ
      (clampLE T t) ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩ z
    rw [←hΨ] at h
    unfold w1PhaseWeight at h
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀
      (pow_pos (japaneseBracket_pos _) _) (pow_pos (japaneseBracket_pos _) _),one_mul,←mul_pow] at h
    exact le_of_pow_le_pow_left₀ (by norm_num : 10≠0) (by positivity [japaneseBracket_pos (F.inverse p t z)]) h
  have hTransport {α ρ : ℝ} {χ : ℝ → ℝ}
      (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
      (F : VariantPicardFamily ell T R α ρ χ s g) (p : ParameterSpace ell) (hp : p ∈ s)
      (t : ℝ) (ht : t ∈ fixedTimeInterval T) (z : Phase)
      (φ : ℝ → ℝ → Phase → Phase)
      (hΨ : ∀ t z,F.inverse p t z=φ 0 (clampLE T t) z) :
      g p (F.inverse p t z)=g p (φ 0 t z) := by
    rw [hΨ]
    congr 2
    unfold clampLE
    rw [min_eq_right ht.2,max_eq_right (by linarith [ht.1,hT.le])]
  refine ⟨?_,?_⟩
  · intro α ρ χ hχ hα hα₂ hρ F p hp f
    obtain ⟨hEc,hEL,hAmp,φ,hφ,hΨ⟩ := hPhysical hχ hα hα₂ hρ F p hp
    obtain ⟨D,hD,HD⟩ := hLimit 2 hM
    obtain ⟨hΦ,hΦc,hΦb⟩ := HD hχ hα hα₂ hρ F p hp
    have hFcd (t : ℝ) : ContDiff ℝ 1 (f t) := (hG₁ p hp).comp ((hΦ t).of_le (by norm_num))
    have hΦc₀ : Continuous (fun q : ℝ×Phase=>F.inverse p q.1 q.2) := by
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ Phase Phase).continuous.comp (hΦc 0 (by omega)))
    have hΦc₁ : Continuous (fun q : ℝ×Phase=>fderiv ℝ (F.inverse p q.1) q.2) := by
      have H := (continuousMultilinearCurryFin1 ℝ Phase Phase).continuous.comp (hΦc 1 (by omega))
      refine H.congr ?_
      intro q
      let e := continuousMultilinearCurryFin1 ℝ Phase Phase
      change e (iteratedFDeriv ℝ 1 (F.inverse p q.1) q.2)=_
      have hEq : iteratedFDeriv ℝ 1 (F.inverse p q.1) q.2=e.symm (fderiv ℝ (F.inverse p q.1) q.2) := by
        apply ContinuousMultilinearMap.ext
        intro v
        simp [e,iteratedFDeriv_one_apply]
      rw [hEq,e.apply_symm_apply]
    have hFD (t : ℝ) (z : Phase) : fderiv ℝ (f t) z =
        (fderiv ℝ (g p) (F.inverse p t z)).comp (fderiv ℝ (F.inverse p t) z) :=
      fderiv_comp z ((hG₁ p hp).differentiable one_ne_zero _) ((hΦ t).differentiable (by norm_num) _)
    have hFcv : Continuous (fun q : ℝ×Phase=>f q.1 q.2) := (hG p hp).continuous.comp hΦc₀
    have hFDc : Continuous (fun q : ℝ×Phase=>fderiv ℝ (f q.1) q.2) := by
      simp_rw [hFD]
      exact Continuous.clm_comp (((hG₁ p hp).continuous_fderiv one_ne_zero).comp hΦc₀) hΦc₁
    let A := (21:ℝ)^10*(B+B₁*D)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hW (t : ℝ) (z : Phase) : w1PhaseWeight (F.inverse p t z) ≤ (21:ℝ)^10*w1PhaseWeight z := by
      obtain ⟨_,_,_,φ',hφ',hΨ'⟩ := hPhysical hχ hα hα₂ hρ F p hp
      rw [hΨ']
      exact variant_short_flow_weights hT.le hT₁ hR hTR (fun t _ x=>hAmp t x) hφ'
        (clampLE T t) ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩ z
    have hVal' (t : ℝ) (z : Phase) : ‖f t z‖ ≤ A*(japaneseBracket z^10)⁻¹ := by
      refine (hVal p hp _).trans ((mul_le_mul_of_nonneg_left (hW t z) hB).trans ?_)
      unfold A w1PhaseWeight
      nlinarith [show 0 ≤ B₁*D*(21:ℝ)^10*(japaneseBracket z^10)⁻¹ by positivity [japaneseBracket_pos z]]
    have hDer' (t : ℝ) (z : Phase) : ‖fderiv ℝ (f t) z‖ ≤ A*(japaneseBracket z^10)⁻¹ := by
      rw [hFD]
      have hh : ‖fderiv ℝ (F.inverse p t) z‖ ≤ D := by
        simpa only [norm_iteratedFDeriv_one] using hΦb 1 le_rfl (by omega) t z
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul ((hDer p hp _).trans (mul_le_mul_of_nonneg_left (hW t z) hB₁))
          hh (norm_nonneg _) (mul_nonneg hB₁ (mul_nonneg (by norm_num) (by unfold w1PhaseWeight; positivity [japaneseBracket_pos (F.inverse p t z)])))).trans ?_)
      unfold A w1PhaseWeight
      nlinarith [show 0 ≤ B*(21:ℝ)^10*(japaneseBracket z^10)⁻¹ by positivity [japaneseBracket_pos z]]
    obtain ⟨C,hC,HC⟩ := variant_physical_field_jets 1
    have hFjets (j : ℕ) (hj : j ≤ 1) :
        Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (f q.1) q.2) := by
      interval_cases j
      · simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def] using
          ((continuousMultilinearCurryFin0 ℝ Phase ℝ).symm.continuous.comp hFcv)
      · refine ((continuousMultilinearCurryFin1 ℝ Phase ℝ).symm.continuous.comp hFDc).congr ?_
        intro q
        ext v
        simp only [Function.comp_apply,continuousMultilinearCurryFin1_symm_apply,iteratedFDeriv_one_apply]
    have hFA (j : ℕ) (hj : j ≤ 1) (t : ℝ) (z : Phase) :
        japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖ ≤ A := by
      rw [mul_comm,←le_div_iff₀ (pow_pos (japaneseBracket_pos z) 10),div_eq_mul_inv]
      interval_cases j
      · simpa only [norm_iteratedFDeriv_zero] using hVal' t z
      · simpa only [norm_iteratedFDeriv_one] using hDer' t z
    obtain ⟨hED,hEDc,hEDb⟩ := HC hχ hα hα₂ hρ f (fun _=>A) hFcd hFjets (fun _ _=>hA) hFA
    have hE1 t x : ‖fderiv ℝ (variantRieszField α ρ χ f t) x‖ ≤ C*A := by
      simpa only [norm_iteratedFDeriv_one] using hEDb 1 le_rfl t x
    obtain ⟨h0,hClass,hPositive,hMass'⟩ := variant_classical_of_transport hT (mul_nonneg hC hA) hA
      hχ hα hα₂ hρ (hG₁ p hp) (hInt p hp) (hPos p hp) hφ
      (hTransport hχ hα hα₂ hρ F p hp · · · φ hΨ) (fun t _=>hVal' t) hEc
      (fun t=>(hED t).differentiable one_ne_zero)
      (by
        have hh := (continuousMultilinearCurryFin1 ℝ Pos Pos).continuous.comp (hEDc 1 le_rfl)
        refine hh.congr ?_
        intro q
        let e := continuousMultilinearCurryFin1 ℝ Pos Pos
        change e (iteratedFDeriv ℝ 1 (variantRieszField α ρ χ f q.1) q.2)=_
        have hEq : iteratedFDeriv ℝ 1 (variantRieszField α ρ χ f q.1) q.2=
            e.symm (fderiv ℝ (variantRieszField α ρ χ f q.1) q.2) := by
          apply ContinuousMultilinearMap.ext
          intro v
          simp [e,iteratedFDeriv_one_apply]
        rw [hEq,e.apply_symm_apply])
      hE1
    refine ⟨h0,hClass,?_,hPositive,fun t ht=>(hMass' t ht).trans (hMass p hp),?_,?_⟩
    · intro t
      obtain ⟨_,_,H⟩ := hLimit M le_rfl
      exact (hG p hp).comp ((H hχ hα hα₂ hρ F p hp).1 t)
    · exact variant_transported_score_caps hA₀ hB₁ (zero_le_one.trans hD) ((hG₁ p hp).differentiable one_ne_zero) (hPos p hp)
        (fun _ _ _=>rfl) (hLog p hp) (hLogLip p hp) (fun t _=>hΦ t)
        (fun t _ j hj hj' z=>hΦb j hj hj' t z)
    · refine ⟨⟨R,hR,fun t _ z=>hAmp t z.1⟩,⟨R,hR,?_⟩⟩
      intro t ht z w
      have hh := (hEL t).dist_le_mul z.1 w.1
      rw [dist_eq_norm,dist_eq_norm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (by
        unfold phaseDist phaseNorm phaseNormSq
        change ‖z.1-w.1‖ ≤ Real.sqrt (‖z.1-w.1‖^2+‖z.2-w.2‖^2)
        exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))) hR)
  · intro j hjM k
    obtain ⟨D,hD,HD⟩ := hLimit j hjM
    choose C hC hC' using fun i : Fin (j+1)=>hRapid (i:ℕ) (by omega) k
    let A := ∑ i,C i
    have hA : 0  ≤  A := Finset.sum_nonneg (fun i _=>hC i)
    refine ⟨21^k*((j.factorial:ℝ)*A*D^j),by positivity,?_⟩
    intro α ρ χ hχ hα hα₂ hρ F p hp t ht z
    obtain ⟨hΦ,_,hΦb⟩ := HD hχ hα hα₂ hρ F p hp
    have hgRaw (i : ℕ) (hi : i  ≤  j) (z : Phase) :
        japaneseBracket z^k*‖iteratedFDeriv ℝ i (g p) z‖  ≤  A := by
      let l : Fin (j+1) := ⟨i,by omega⟩
      exact (hC' l p hp z).trans (Finset.single_le_sum (fun l _=>hC l) (Finset.mem_univ l))
    exact variant_weighted_transport_uniform (M:=j) (j:=j) (k:=k) le_rfl
      ((hG p hp).of_le (by exact_mod_cast hjM)) (hΦ t) hD (by norm_num) hA hgRaw
      (fun z i hi hij=>(hΦb i hi hij t z).trans (le_self_pow₀ hD (by omega)))
      (hCmp hχ hα hα₂ hρ F p hp t) z

end RieszChaos.ProofsB
