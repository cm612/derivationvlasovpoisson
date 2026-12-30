module

public import RieszChaos.ProofsB.VariantSub.ShortFlowWeights
public import RieszChaos.ProofsB.VariantSub.WeightedTransportDifference
public import RieszChaos.ProofsB.VariantSub.VariantFieldStability
public import CoulombCutoff.Infra.VP.LocalFlow

/-! # The uniform Picard limit is an actual characteristic solution -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory CoulombCutoff
open scoped NNReal Topology

set_option maxHeartbeats 1200000 in
theorem variant_physical_picard_limit {T R B B₁ α ρ : ℝ} {χ : ℝ → ℝ}
    (hT : 0<T) (hT₁ : T ≤ 1) (hR : 0 ≤ R) (hTR : T*R ≤ 1)
    (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁)
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
    {g : Phase → ℝ} (hg : Differentiable ℝ g)
    (hg₀ : ∀ z,‖g z‖ ≤ B*w1PhaseWeight z) (hg₁ : ∀ z,‖fderiv ℝ g z‖ ≤ B₁*w1PhaseWeight z)
    (f : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase) (Ψ : ℝ → Phase → Phase)
    (hf : ∀ n,f (n+1)=fun t z=>g (Φ n 0 (clampLE T t) z))
    (hΦ : ∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ (f n))) (Φ n))
    (hDiff : ∀ n t,Differentiable ℝ (variantRieszField α ρ χ (f n) t))
    (hCap : ∀ n t x,‖variantRieszField α ρ χ (f n) t x‖ ≤ R ∧
      ‖fderiv ℝ (variantRieszField α ρ χ (f n) t) x‖ ≤ R)
    (hCont : ∀ n,Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ (f n) p.1 p.2))
    (hConv : TendstoUniformly (fun n (p : ℝ×Phase)=>Φ n 0 (clampLE T p.1) p.2)
      (fun p=>Ψ p.1 p.2) atTop) :
    let fLim (t : ℝ) (z : Phase) := g (Ψ t z)
    let E := variantRieszField α ρ χ fLim
    let L : NNReal := ⟨R,hR⟩
    Continuous (fun p : ℝ×Pos=>E p.1 p.2) ∧
    (∀ t,LipschitzWith L (E t)) ∧
    (∀ t x,‖E t x‖ ≤ R) ∧
    ∃ φ : ℝ → ℝ → Phase → Phase,IsTimeDepFlow (CoulombCutoff.vlasovField E) φ ∧
      ∀ t z,Ψ t z=φ 0 (clampLE T t) z := by
  intro fLim E L
  obtain ⟨K,hK,hStab⟩ := variant_weighted_field_stability
  let ψ (n : ℕ) (p : ℝ×Phase) := Φ n 0 (clampLE T p.1) p.2
  let ψLim (p : ℝ×Phase) := Ψ p.1 p.2
  let F (n : ℕ) (p : ℝ×Pos) := variantRieszField α ρ χ (f (n+1)) p.1 p.2
  let FLim (p : ℝ×Pos) := E p.1 p.2
  have hLip (n : ℕ) (t : ℝ) : LipschitzWith L (variantRieszField α ρ χ (f n) t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (hDiff n t)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    exact (hCap n t x).2
  have hψ (n : ℕ) : Continuous (ψ n) := by
    have hh := (hΦ n).continuous_joint (lipschitzWith_vlasovField (hLip n))
    exact hh.comp (continuous_const.prodMk
      (((continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst).prodMk continuous_snd))
  have hψLim : Continuous ψLim := hConv.continuous (Filter.Eventually.of_forall hψ).frequently
  have hJ (s : ℝ) : clampLE T s ∈ Icc (-T) T :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let W := (21:ℝ)^10
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWt (n : ℕ) (p : ℝ×Phase) : w1PhaseWeight (ψ n p) ≤ W*w1PhaseWeight p.2 :=
    variant_short_flow_weights hT.le hT₁ hR hTR (fun t _ x=>(hCap n t x).1) (hΦ n)
      (clampLE T p.1) (hJ p.1) p.2
  have hWc : Continuous w1PhaseWeight := by
    unfold w1PhaseWeight
    exact (japaneseBracket_continuous.pow _).inv₀ (fun z=>pow_ne_zero _ (japaneseBracket_pos z).ne')
  have hWLim (p : ℝ×Phase) : w1PhaseWeight (ψLim p) ≤ W*w1PhaseWeight p.2 :=
    le_of_tendsto (hWc.continuousAt.tendsto.comp (hConv.tendsto_at p))
      (Filter.Eventually.of_forall fun n=>hWt n p)
  have hFconv : TendstoUniformly F FLim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let Z := K*(2*B+B₁*3^10)*W
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    let d := ε/(2*(1+Z))
    have hd : 0<d := by dsimp [d]; positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hConv d hd] with n hh p
    have hStep (t : ℝ) (z : Phase) : ‖ψ n (t,z)-Ψ t z‖ ≤ d := by
      have H := hh (t,z)
      rw [dist_comm,dist_eq_norm] at H
      exact H.le
    have hTn (z : Phase) : ‖f (n+1) p.1 z‖ ≤ (B*W)*(japaneseBracket z^10)⁻¹ := by
      rw [hf]
      exact (hg₀ _).trans ((mul_le_mul_of_nonneg_left (hWt n (p.1,z)) hB).trans_eq
        (by unfold w1PhaseWeight; ring))
    have hTf (z : Phase) : ‖fLim p.1 z‖ ≤ (B*W)*(japaneseBracket z^10)⁻¹ :=
      (hg₀ _).trans ((mul_le_mul_of_nonneg_left (hWLim (p.1,z)) hB).trans_eq
        (by unfold w1PhaseWeight; ring))
    have hTf' (z : Phase) :
        ‖f (n+1) p.1 z-fLim p.1 z‖ ≤ ((2*B+B₁*3^10)*W*d)*(japaneseBracket z^10)⁻¹ := by
      rw [hf]
      exact (variant_weighted_transport_difference hg hB hB₁ hg₀ hg₁ (fun z=>ψ n (p.1,z)) (Ψ p.1)
        hW hd.le (fun z=>hWt n (p.1,z)) (fun z=>hWLim (p.1,z)) (hStep p.1) z).trans_eq
        (by unfold w1PhaseWeight; ring)
    have hcs (n : ℕ) (t : ℝ) : Continuous (f (n+1) t) := by
      rw [hf]
      exact hg.continuous.comp ((hψ n).comp (continuous_const.prodMk continuous_id))
    have hcs' (t : ℝ) : Continuous (fLim t) :=
      hg.continuous.comp (hψLim.comp (continuous_const.prodMk continuous_id))
    have H := hStab hχ hα hα₂ hρ (f (n+1) p.1) (fLim p.1) (hcs n p.1) (hcs' p.1)
      (mul_nonneg hB hW) (mul_nonneg hB hW)
      (show 0 ≤ (2*B+B₁*3^10)*W*d by positivity) hTn hTf hTf' p.2
    rw [dist_comm,dist_eq_norm]
    refine H.trans_lt ?_
    change K*((2*B+B₁*3^10)*W*d)<ε
    rw [←mul_assoc,←mul_assoc]
    change Z*d<ε
    have hl : d*(2*(1+Z))=ε := by dsimp [d]; field_simp [show 1+Z ≠ 0 by positivity]
    nlinarith
  have hEcont : Continuous FLim := hFconv.continuous (Filter.Eventually.of_forall fun n=>hCont (n+1)).frequently
  have hELip (t : ℝ) : LipschitzWith L (E t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply le_of_tendsto ((hFconv.tendsto_at (t,x)).dist (hFconv.tendsto_at (t,y)))
    exact Filter.Eventually.of_forall fun n=>(hLip (n+1) t).dist_le_mul x y
  have hEbound (t : ℝ) (x : Pos) : ‖E t x‖ ≤ R :=
    le_of_tendsto (hFconv.tendsto_at (t,x)).norm (Filter.Eventually.of_forall fun n=>(hCap (n+1) t x).1)
  have hEv : Continuous (Function.uncurry (CoulombCutoff.vlasovField E)) :=
    continuous_snd.snd.prodMk (hEcont.comp (continuous_fst.prodMk continuous_snd.fst))
  obtain ⟨φ,hφ⟩ := exists_flow_of_lipschitz_timedep hEv (lipschitzWith_vlasovField hELip)
  refine ⟨hEcont,hELip,hEbound,φ,hφ,?_⟩
  have hCv : TendstoUniformly (fun n p=>ψ (n+1) p)
      (fun p=>φ 0 (clampLE T p.1) p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let M := Real.exp ((max (1:NNReal) L:ℝ)*T)
    let d := ε/(2*(1+M*T))
    have hd : 0<d := by dsimp [d,M]; positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hFconv d hd] with n hh p
    have hClose (s : ℝ) (x : Pos) : ‖F n (s,x)-FLim (s,x)‖ ≤ d := by
      have H := hh (s,x)
      rw [dist_comm,dist_eq_norm] at H
      exact H.le
    have H' := timedepFlow_sub_le (lipschitzWith_vlasovField (hLip (n+1)))
      (hΦ (n+1)) hφ (continuous_const (y:=d)) (s:=(0:ℝ)) (t:=clampLE T p.1)
      (fun s _ y=>by rw [norm_vlasovField_sub]; exact hClose s y.1) p.2
    rw [zero_sub,abs_neg,intervalIntegral.integral_const,smul_eq_mul,zero_sub,abs_mul,abs_neg,
      abs_of_pos hd] at H'
    rw [dist_comm,dist_eq_norm]
    have hcap : Real.exp ((max (1:NNReal) L:ℝ)*|clampLE T p.1|) ≤ M :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr (hJ p.1)) (by positivity))
    refine (H'.trans (mul_le_mul hcap (mul_le_mul_of_nonneg_right (abs_le.mpr (hJ p.1)) hd.le)
      (by positivity) (Real.exp_pos _).le)).trans_lt ?_
    have hdd : d*(2*(1+M*T))=ε := by dsimp [d]; field_simp [show 1+M*T ≠ 0 by dsimp [M]; positivity]
    change M*(T*d)<ε
    nlinarith [show 0≤M*T*d by dsimp [M]; positivity]
  intro t z
  apply tendsto_nhds_unique ?_ (hCv.tendsto_at (t,z))
  exact (hConv.tendsto_at (t,z)).comp (tendsto_add_atTop_nat 1)

end RieszChaos.ProofsB
