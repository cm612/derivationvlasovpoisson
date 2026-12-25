module
public import RieszChaos.ProofsB.InfoData.PerturbParamFieldStability

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

/-- Uniform short-window nonlinear parameter stability. The field
supremum is taken over the whole time window, avoiding any claim
about continuity of a spatial supremum on unbounded phase space. -/
theorem w1_nonlinear_log_stability {T R B P : ℝ}
    (hT : 0≤T) (hR : 0≤R) (hB : 0≤B) (hP : 0≤P)
    {f g : ℝ→Phase→ℝ} {φ ψ : ℝ→ℝ→Phase→Phase}
    {f₀ g₀ : Phase→ℝ} {K : NNReal}
    (hf : IsFixedClassicalVlasovOn 2 T f) (hg : IsFixedClassicalVlasovOn 2 T g)
    (hφ : IsVlasovCharacteristic 1 f φ) (hψ : IsVlasovCharacteristic 1 g ψ)
    (hLip : ∀ t,LipschitzWith K (vlasovField (selfField 1 f) t))
    (hfp : ∀ t∈fixedTimeInterval T,∀ z,0<f t z)
    (hgp : ∀ t∈fixedTimeInterval T,∀ z,0<g t z)
    (hfm : ∀ t∈fixedTimeInterval T,∫ z,f t z=1)
    (hgm : ∀ t∈fixedTimeInterval T,∫ z,g t z=1)
    (hftr : ∀ t∈fixedTimeInterval T,∀ z,f t z=f₀ (φ 0 t z))
    (hgtr : ∀ t∈fixedTimeInterval T,∀ z,g t z=g₀ (ψ 0 t z))
    (hρf : ∀ t∈fixedTimeInterval T,∀ x,|RieszChaos.spatialDensity f t x|≤R)
    (hρg : ∀ t∈fixedTimeInterval T,∀ x,|RieszChaos.spatialDensity g t x|≤R)
    (hEf : ∀ t∈fixedTimeInterval T,∀ x,‖rieszField 2 f t x‖≤R)
    (hEg : ∀ t∈fixedTimeInterval T,∀ x,‖rieszField 2 g t x‖≤R)
    (hlogf₀ : ∀ z w,|Real.log (f₀ z)-Real.log (f₀ w)|≤B*‖z-w‖)
    (hlog₀ : ∀ z,|Real.log (f₀ z)-Real.log (g₀ z)|≤P)
    (hsmall : (8*Real.pi*R+2)*B*Real.exp (K*T)*T≤1/2) :
    (∀ t∈fixedTimeInterval T,∀ x,‖rieszField 2 f t x-rieszField 2 g t x‖≤2*(8*Real.pi*R+2)*P) ∧
    (∀ t∈fixedTimeInterval T,∀ z,‖φ 0 t z-ψ 0 t z‖≤
      Real.exp (K*T)*T*(2*(8*Real.pi*R+2)*P)) ∧
    ∀ t∈fixedTimeInterval T,∀ z,|Real.log (f t z)-Real.log (g t z)|≤2*P := by
  let C := 8*Real.pi*R+2
  have hC : 0≤C := by unfold C; positivity
  let S : Set ℝ := {d | ∃ t∈fixedTimeInterval T,∃ x : Pos,d=
    ‖rieszField 2 f t x-rieszField 2 g t x‖}
  let D := sSup S
  have hS : S.Nonempty := ⟨_,0,⟨le_rfl,hT⟩,0,rfl⟩
  have hSb : BddAbove S := by
    refine ⟨2*R,?_⟩
    intro d hd
    obtain ⟨t,ht,x,rfl⟩ := hd
    exact (norm_sub_le _ _).trans (by linarith [hEf t ht x,hEg t ht x])
  have hDb (t : ℝ) (ht : t∈fixedTimeInterval T) (x : Pos) :
      ‖rieszField 2 f t x-rieszField 2 g t x‖≤D :=
    le_csSup hSb ⟨t,ht,x,rfl⟩
  have hD : 0≤D := (norm_nonneg _).trans (hDb 0 ⟨le_rfl,hT⟩ 0)
  have hφ' : IsTimeDepFlow (vlasovField (selfField 1 f)) φ :=
    (isVlasovCharacteristic_iff 1 f φ).mp hφ
  have hψ' : IsTimeDepFlow (vlasovField (selfField 1 g)) ψ :=
    (isVlasovCharacteristic_iff 1 g ψ).mp hψ
  have hflow (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      ‖φ 0 t z-ψ 0 t z‖≤Real.exp (K*T)*T*D := by
    have h := timedepFlow_sub_le hLip hφ' hψ' (e:=fun _=>D) continuous_const
      (s:=0) (t:=t)
      (fun r hr y=>by
        rw [uIcc_of_le ht.1] at hr
        rw [norm_vlasovField_sub,←w1_riesz_coulomb_field,←w1_riesz_coulomb_field]
        exact hDb r ⟨hr.1,hr.2.trans ht.2⟩ y.1) z
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1,intervalIntegral.integral_const,
      zero_sub,smul_eq_mul,abs_mul,abs_of_nonneg hD] at h
    rw [abs_neg,abs_of_nonneg ht.1] at h
    calc
      _ ≤ Real.exp (K*t)*(t*D) := h
      _ ≤ _ := by
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
        exact (mul_le_mul he (mul_le_mul_of_nonneg_right ht.2 hD) (mul_nonneg ht.1 hD) (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _).symm
  have hlog (t : ℝ) (ht : t∈fixedTimeInterval T) (z : Phase) :
      |Real.log (f t z)-Real.log (g t z)|≤P+B*(Real.exp (K*T)*T*D) := by
    rw [hftr t ht z,hgtr t ht z]
    have hs := abs_sub_le (Real.log (f₀ (φ 0 t z))) (Real.log (f₀ (ψ 0 t z)))
      (Real.log (g₀ (ψ 0 t z)))
    exact hs.trans (by
      linarith [hlog₀ (ψ 0 t z),(hlogf₀ (φ 0 t z) (ψ 0 t z)).trans
        (mul_le_mul_of_nonneg_left (hflow t ht z) hB)])
  have hDineq : D≤C*(P+B*(Real.exp (K*T)*T*D)) := by
    apply csSup_le hS
    intro d hd
    obtain ⟨t,ht,x,rfl⟩ := hd
    exact w1_field_log_stability ht hR (by positivity) hf hg (hfp t ht) (hgp t ht)
      (hfm t ht) (hgm t ht) (hρf t ht) (hρg t ht) (hlog t ht) x
  have hsmall' : C*B*Real.exp (K*T)*T≤1/2 := hsmall
  have hD' : D≤2*C*P := by nlinarith [mul_le_mul_of_nonneg_right hsmall' hD]
  refine ⟨fun t ht x=>(hDb t ht x).trans hD',
    fun t ht z=>(hflow t ht z).trans (mul_le_mul_of_nonneg_left hD' (by positivity)),?_⟩
  intro t ht z
  refine (hlog t ht z).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hD' (show 0≤B*(Real.exp (K*T)*T) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hsmall' (show 0≤2*P by positivity)
  nlinarith only [h1,h2]

end RieszChaos.ProofsB
