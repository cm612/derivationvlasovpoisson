module
public import RieszChaos.ProofsB.InfoData.VariantFieldContraction
public import RieszChaos.ProofsB.InfoData.PerturbRelativeLog

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff NNReal

/-- The same actual short-time variant solution is selected by every
active-block description of its initial density. More generally the
initial log-distance controls the log-distance of the transported
solution; the bound is uniform over all cutoffs and α≤2. -/
theorem w1_variant_nonlinear_stability :
    ∃ C : ℝ,0≤C ∧
    ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
    ∀ T R A B P : ℝ,0≤T→0≤R→0≤A→0≤B→0≤P→
    ∀ (f g : ℝ→Phase→ℝ) (φ ψ : ℝ→ℝ→Phase→Phase) (f₀ g₀ : Phase→ℝ) (K : NNReal),
    IsTimeDepFlow (vlasovField (variantRieszField α ρ χ f)) φ →
    IsTimeDepFlow (vlasovField (variantRieszField α ρ χ g)) ψ →
    (∀ t,LipschitzWith K (vlasovField (variantRieszField α ρ χ f) t)) →
    (∀ t∈fixedTimeInterval T,Continuous (f t) ∧ Continuous (g t)) →
    (∀ t∈fixedTimeInterval T,∀ z,0<f t z ∧ 0<g t z) →
    (∀ t∈fixedTimeInterval T,∀ z,‖f t z‖≤A*w1PhaseWeight z ∧ ‖g t z‖≤A*w1PhaseWeight z) →
    (∀ t∈fixedTimeInterval T,∀ z,f t z=f₀ (φ 0 t z) ∧ g t z=g₀ (ψ 0 t z)) →
    (∀ t∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f t x‖≤R ∧ ‖variantRieszField α ρ χ g t x‖≤R) →
    (∀ z w,|Real.log (f₀ z)-Real.log (f₀ w)|≤B*‖z-w‖) →
    (∀ z,|Real.log (f₀ z)-Real.log (g₀ z)|≤P) →
    C*A*B*Real.exp (K*T)*T≤1/2 →
    (∀ t∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f t x-variantRieszField α ρ χ g t x‖≤2*C*A*P) ∧
    (∀ t∈fixedTimeInterval T,∀ z,‖φ 0 t z-ψ 0 t z‖≤Real.exp (K*T)*T*(2*C*A*P)) ∧
    ∀ t∈fixedTimeInterval T,∀ z,|Real.log (f t z)-Real.log (g t z)|≤2*P := by
  obtain ⟨C₀,hC₀,HC⟩ := w1_variant_weighted_field_difference
  let C := 2*C₀
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hρ T R A B P hT hR hA hB hP f g φ ψ f₀ g₀ K hφ hψ hLip hc hp hb htr hE hlogf₀ hlog₀ hsmall
  let E := variantRieszField α ρ χ
  let S : Set ℝ := {d | ∃ t∈fixedTimeInterval T,∃ x : Pos,d=‖E f t x-E g t x‖}
  let D := sSup S
  have hS : S.Nonempty := ⟨_,0,⟨le_rfl,hT⟩,0,rfl⟩
  have hSb : BddAbove S := by
    refine ⟨2*R,?_⟩
    intro d hd
    obtain ⟨t,ht,x,rfl⟩ := hd
    exact (norm_sub_le _ _).trans (by linarith [(hE t ht x).1,(hE t ht x).2])
  have hDb (t : ℝ) (ht : t∈fixedTimeInterval T) (x : Pos) : ‖E f t x-E g t x‖≤D :=
    le_csSup hSb ⟨t,ht,x,rfl⟩
  have hD : 0≤D := (norm_nonneg _).trans (hDb 0 ⟨le_rfl,hT⟩ 0)
  have hflow (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      ‖φ 0 t z-ψ 0 t z‖≤Real.exp (K*T)*T*D := by
    have h := timedepFlow_sub_le hLip hφ hψ (e:=fun _=>D) continuous_const (s:=0) (t:=t)
      (fun r hr y=>by
        rw [uIcc_of_le ht.1] at hr
        rw [norm_vlasovField_sub]
        exact hDb r ⟨hr.1,hr.2.trans ht.2⟩ y.1) z
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1,intervalIntegral.integral_const,
      zero_sub,smul_eq_mul,abs_mul,abs_of_nonneg hD] at h
    rw [abs_neg,abs_of_nonneg ht.1] at h
    calc
      _≤Real.exp (K*t)*(t*D) := h
      _≤_ := by
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
        exact (mul_le_mul he (mul_le_mul_of_nonneg_right ht.2 hD) (mul_nonneg ht.1 hD) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm
  let Q := P+B*(Real.exp (K*T)*T*D)
  have hQ : 0≤Q := by unfold Q; positivity
  have hlog (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) : |Real.log (f t z)-Real.log (g t z)|≤Q := by
    rw [(htr t ht z).1,(htr t ht z).2]
    have H := abs_sub_le (Real.log (f₀ (φ 0 t z))) (Real.log (f₀ (ψ 0 t z))) (Real.log (g₀ (ψ 0 t z)))
    have H' := (hlogf₀ (φ 0 t z) (ψ 0 t z)).trans (mul_le_mul_of_nonneg_left (hflow t ht z) hB)
    exact H.trans (by unfold Q; linarith [hlog₀ (ψ 0 t z),H'])
  have hDineq : D≤C*A*Q := by
    apply csSup_le hS
    intro d hd
    obtain ⟨t,ht,x,rfl⟩ := hd
    have hdiff (z : Phase) : ‖f t z-g t z‖≤(2*A*Q)*w1PhaseWeight z := by
      rw [Real.norm_eq_abs]
      have h₁ := (w1_abs_sub_le_log_mul_sum (hp t ht z).1 (hp t ht z).2).trans
        (mul_le_mul_of_nonneg_left (hlog t ht z) (by linarith [(hp t ht z).1,(hp t ht z).2]))
      have h₂ := (hb t ht z).1
      have h₃ := (hb t ht z).2
      rw [Real.norm_eq_abs,abs_of_pos (hp t ht z).1] at h₂
      rw [Real.norm_eq_abs,abs_of_pos (hp t ht z).2] at h₃
      exact h₁.trans ((mul_le_mul_of_nonneg_right (add_le_add h₂ h₃) hQ).trans_eq (by ring))
    have H := HC α ρ χ hχ hα hρ (f t) (g t) A A (2*A*Q) hA hA (by positivity)
      (hc t ht).1 (hc t ht).2 (fun z=>(hb t ht z).1) (fun z=>(hb t ht z).2) hdiff x
    exact H.trans_eq (by unfold C; ring)
  have hD' : D≤2*C*A*P := by
    unfold Q at hDineq
    nlinarith only [hDineq,mul_le_mul_of_nonneg_right hsmall hD]
  refine ⟨fun t ht x=>(hDb t ht x).trans hD',
    fun t ht z=>(hflow t ht z).trans (mul_le_mul_of_nonneg_left hD' (by positivity)),?_⟩
  intro t ht z
  refine (hlog t ht z).trans ?_
  unfold Q
  have H₁ := mul_le_mul_of_nonneg_left hD' (show 0≤B*(Real.exp (K*T)*T) by positivity)
  have H₂ := mul_le_mul_of_nonneg_right hsmall (show 0≤2*P by positivity)
  nlinarith only [H₁,H₂]

end RieszChaos.ProofsB
