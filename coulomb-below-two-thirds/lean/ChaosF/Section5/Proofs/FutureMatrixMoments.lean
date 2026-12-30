module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureMatrixPointwise

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

theorem future_matrix_log_absorb (C₂ L K : ℝ) (hC₂ : 1≤C₂) (hL : 1≤L) (hK : 0≤K) (hKL : K≤5*L) :
    1+8*C₂*K≤(2304*C₂+40*C₂+1)*L ∧
    64*C₂*(K+1)^2≤(2304*C₂+40*C₂+1)*L^2 := by
  have hc : 0≤C₂ := zero_le_one.trans hC₂
  have hl : 0≤L := zero_le_one.trans hL
  refine ⟨?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hKL (show 0≤8*C₂ by positivity)
    nlinarith only [h,hL,mul_nonneg hc hl]
  · have hk : K+1≤6*L := by linarith
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤K+1) hk 2) (show 0≤64*C₂ by positivity)
    refine hh.trans ?_
    nlinarith only [show 0≤(40*C₂+1)*L^2 by positivity]

set_option maxHeartbeats 700000 in
/-- Uniform conditional row moments for the full past interval:
mean O(q log(1/d)), second moment O(q²/(h d²) log²(1/d)). -/
theorem future_matrix_moments (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C h₀ : ℝ,0<C ∧ 0<h₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ h d q : ℝ,0<h → h≤h₀ → 0<d → d≤1 → 0≤q →
        (∀ t∈Icc 0 h,t₀-t∈paddedWindow T (pad/2)) → ∀ x : Phase,
      (∫ y,futureMatrixKernel E t₀ h d q x y ∂markLaw E.f t₀)≤C*q*(1+|Real.log d|) ∧
      (∫ y,(futureMatrixKernel E t₀ h d q x y)^2 ∂markLaw E.f t₀)≤
        C*(1+|Real.log d|)^2*q^2/(h*d^2) := by
  obtain ⟨C₁,d₀,hC₁,hd₀,hpair⟩ := future_matrix_ball T pad Cf cf hp hT hcf
  obtain ⟨M,hM,hvel⟩ := vp_vel_lint cf hcf
  let C₂ := C₁+|Cf| * M*sp_C0+1
  have hC₂ : 1≤C₂ := by unfold C₂; linarith only [hC₁,show 0≤|Cf| * M*sp_C0 by positivity [sp_C0_nonneg]]
  have hC₂pos : 0<C₂ := zero_lt_one.trans_le hC₂
  let C := 2304*C₂+40*C₂+1
  have hC : 0<C := by unfold C; linarith only [hC₂]
  refine ⟨C,min 1 d₀,hC,lt_min one_pos hd₀,?_⟩
  intro E hE hET t₀ ht₀ h d q hh hhd hd hd1 hq hW x
  have hf : BaseData T pad Cf cf E.f := by rw [← hET]; exact hE.data
  have hφ : ReferenceFlow T pad E.f E.φ := by rw [← hET]; exact hE.flow
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hW t ht).1],by linarith [(hW t ht).2]⟩
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  obtain ⟨K,hK1,hK,hK',hKlog⟩ := future_matrix_dyadic d hd hd1
  let A := fun p : ℝ×Phase=>futureMatrixIntegrand E t₀ h d x p.2 p.1
  have hmp : Measurable (fun p : ℝ×Phase=>((x,p.2),p.1)) := (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have hAm : Measurable A := by
    have hG := future_matrix_integrand_meas hE ht₀W hh.le hW' d
    change Measurable ((fun p : (Phase×Phase)×ℝ=>futureMatrixIntegrand E t₀ h d p.1.1 p.1.2 p.2) ∘
      (fun p : ℝ×Phase=>((x,p.2),p.1)))
    exact hG.comp hmp
  have hAb (p : ℝ×Phase) := future_matrix_integrand_bounds E t₀ h d hd x p.2 p.1
  have hCfM : Cf*M*sp_C0≤C₂ := by unfold C₂; rw [abs_of_nonneg hf.C_pos.le]; linarith only [hC₁]
  have hC₁₂ : C₁≤C₂ := by unfold C₂; linarith only [show 0≤|Cf| * M*sp_C0 by positivity [sp_C0_nonneg]]
  have hmom (t s : ℝ) (ht : t∈Ioc 0 h) (hs : s∈Ioc 0 h) :
      (∫ y,A (t,y) ∂μ)≤1+8*C₂*K ∧
      (∫ y,A (t,y)*A (s,y) ∂μ)≤64*C₂*((K:ℝ)+1)^2*((d+|t-s|)^3)⁻¹ := by
    exact future_matrix_pointwise_moments (C₁:=C₁) (C₂:=C₂) (d₀:=d₀) (d:=d) (M:=M) hE hET hp hT ht₀ hh hhd hd hd1 hM hvel hC₂ hC₁₂ hCfM hW
      (fun t s ht hs hsep x Y R hY hR=>hpair E hE hET t₀ ht₀ t s ht hs hsep x Y R d hd hY hR) K hK hK' x t s ht hs
  have ⟨h₁,h₂⟩ := future_matrix_integrate_moments μ h d q (1+8*C₂*K) (64*C₂*((K:ℝ)+1)^2) (d^3)⁻¹
    hh hd hq (by positivity) (by positivity) (by positivity) A hAm hAb
    (fun t ht=>(hmom t t ht ht).1) (fun t ht s hs=>(hmom t s ht hs).2)
  have hL : 1≤1+|Real.log d| := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨hCk,hCk₂⟩ := future_matrix_log_absorb C₂ (1+|Real.log d|) K hC₂ hL (Nat.cast_nonneg K) hKlog
  refine ⟨h₁.trans ?_,h₂.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left hCk hq).trans_eq (by ring)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCk₂ (sq_nonneg q)) (by positivity)
end ChaosF.Proofs
