module

public import RieszChaos.ProofsB.VariantSub.JointPicardFamily
public import RieszChaos.ProofsB.VariantSub.InverseKernelStability

/-! # A common horizon allowing a prescribed additional stability budget -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory CoulombCutoff
open scoped NNReal Topology

set_option maxHeartbeats 1400000 in
private theorem short_physical_picard_sequence (B₀ K₀ : ℝ) (hB₀ : 0 ≤ B₀) (hK₀ : 0 ≤ K₀) :
    ∃ T R D : ℝ,0<T ∧ T ≤ 1 ∧ 0 ≤ R ∧ T*R ≤ 1 ∧ 0 ≤ D ∧
    (Real.exp ((max 1 R)*T)*T*K₀*(2*B₀+B₀*3^10)*(21:ℝ)^10) ≤ 1/2 ∧
    ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
    ∀ g : Phase → ℝ,ContDiff ℝ 1 g →
      (∀ z,‖g z‖ ≤ B₀*w1PhaseWeight z) →
      (∀ z,‖fderiv ℝ g z‖ ≤ B₀*w1PhaseWeight z) →
    ∃ (f : ℕ → ℝ → Phase → ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase)
      (Ψ : ℝ → Phase → Phase),
      f 0=(fun _=>g) ∧
      (∀ n,f (n+1)=fun t z=>g (Φ n 0 (clampLE T t) z)) ∧
      (∀ n,IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ (f n))) (Φ n)) ∧
      (∀ n t,ContDiff ℝ 1 (variantRieszField α ρ χ (f n) t)) ∧
      (∀ n t x,‖variantRieszField α ρ χ (f n) t x‖ ≤ R ∧
        ‖fderiv ℝ (variantRieszField α ρ χ (f n) t) x‖ ≤ R) ∧
      (∀ n,Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ (f n) p.1 p.2)) ∧
      (∀ n (p : ℝ×Phase),‖Φ (n+1) 0 (clampLE T p.1) p.2-Φ n 0 (clampLE T p.1) p.2‖ ≤ D*((1:ℝ)/2)^n) ∧
      TendstoUniformly (fun n (p : ℝ×Phase)=>Φ n 0 (clampLE T p.1) p.2)
        (fun p=>Ψ p.1 p.2) atTop := by
  obtain ⟨C,hC,H⟩ := variant_picard_physical_step
  obtain ⟨K,hK,hDiff⟩ := variant_picard_inverse_step
  let B := 2*(21:ℝ)^10*B₀
  let R := C*B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := mul_nonneg hC hB
  let P := (K+K₀)*(2*B₀+B₀*3^10)*(21:ℝ)^10
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let T := min 1 (min (Real.log 2/(1+R)) (min (1/(1+R)) (1/(4*(1+P)))))
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hT : 0<T := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hBound : T ≤ 1 ∧ T ≤ Real.log 2/(1+R) ∧ T ≤ 1/(1+R) ∧ T ≤ 1/(4*(1+P)) := by
    simpa only [le_min_iff] using (show T ≤ min 1
      (min (Real.log 2/(1+R)) (min (1/(1+R)) (1/(4*(1+P))))) from le_rfl)
  have hTR : T*R ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0<1+R)).mp hBound.2.2.1
    nlinarith
  have hExp : Real.exp ((1+R)*T) ≤ 2 := by
    rw [←Real.exp_log (by norm_num : 0<(2:ℝ)),Real.exp_le_exp]
    have hh := (le_div_iff₀ (by positivity : 0<1+R)).mp hBound.2.1
    linarith
  let L : NNReal := ⟨R,hR⟩
  have hKL : (max (1:NNReal) L:ℝ) ≤ 1+R := by
    change max 1 R ≤ 1+R
    exact max_le (by linarith) (by linarith)
  have hExp' : Real.exp ((max (1:NNReal) L:ℝ)*T) ≤ 2 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKL hT.le)).trans hExp
  have hQall : Real.exp ((max (1:NNReal) L:ℝ)*T)*T*P ≤ 1/2 := by
    have hh := (le_div_iff₀ (show 0<4*(1+P) by positivity)).mp hBound.2.2.2
    have hv : 2*T*P ≤ 1/2 := by nlinarith
    calc
      _ = Real.exp ((max (1:NNReal) L:ℝ)*T)*(T*P) := by ring
      _ ≤ 2*(T*P) := mul_le_mul_of_nonneg_right hExp' (by positivity)
      _ ≤ _ := by linarith
  have hmono (k : ℝ) (hk : k ≤ K+K₀) :
      Real.exp ((max (1:NNReal) L:ℝ)*T)*T*k*(2*B₀+B₀*3^10)*(21:ℝ)^10 ≤ 1/2 := by
    refine (le_trans ?_ hQall)
    have hh := mul_le_mul_of_nonneg_right hk
      (show 0 ≤ Real.exp ((max (1:NNReal) L:ℝ)*T)*T*(2*B₀+B₀*3^10)*(21:ℝ)^10 by positivity)
    dsimp only [P]
    linarith only [hh]
  have hQ := hmono K (le_add_of_nonneg_right hK₀)
  have hQ₀ : (Real.exp ((max 1 R)*T)*T*K₀*(2*B₀+B₀*3^10)*(21:ℝ)^10) ≤ 1/2 :=
    hmono K₀ (le_add_of_nonneg_left hK)
  let D := 2*(T*(2*R))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨T,R,D,hT,hBound.1,hR,hTR,hD,hQ₀,?_⟩
  intro α ρ χ hχ hα hα₂ hρ g hg hg₀ hg₁
  classical
  let X := {f : ℝ → Phase → ℝ // VariantPicardPhaseClass B f}
  have h₀ : VariantPicardPhaseClass B (fun _=>g) := by
    have hle : B₀ ≤ B := le_mul_of_one_le_left hB₀ (by norm_num)
    exact ⟨fun _=>hg,hg.continuous.comp continuous_snd,
      (hg.continuous_fderiv (by norm_num)).comp continuous_snd,
      fun t z=>(hg₀ z).trans (mul_le_mul_of_nonneg_right hle (w1_phase_weight_slow.1 z)),
      fun t z=>(hg₁ z).trans (mul_le_mul_of_nonneg_right hle (w1_phase_weight_slow.1 z))⟩
  have hs (p : X) := H hχ hα hα₂ hρ hT hBound.1 hB₀ hTR hExp g hg hg₀ hg₁ p.1 p.2
  choose φ hφ hd hcap hc hnext using hs
  let f' : ℕ → X := fun n=>Nat.rec ⟨fun _=>g,h₀⟩
    (fun _ q=>⟨fun t z=>g (φ q 0 (clampLE T t) z),hnext q⟩) n
  let f (n : ℕ) := (f' n).1
  let Φ (n : ℕ) := φ (f' n)
  have hf₀ : f 0=(fun _=>g) := rfl
  have hfS (n : ℕ) : f (n+1)=fun t z=>g (Φ n 0 (clampLE T t) z) := rfl
  let ψ (n : ℕ) (p : ℝ×Phase) := Φ n 0 (clampLE T p.1) p.2
  have hLip (n : ℕ) (s : ℝ) : LipschitzWith L (variantRieszField α ρ χ (f n) s) := by
    apply lipschitzWith_of_nnNorm_fderiv_le ((hd (f' n) s).differentiable one_ne_zero)
    intro z
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    exact (hcap (f' n) s z).2
  have hJ (s : ℝ) : clampLE T s ∈ Icc (-T) T :=
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hBase (p : ℝ×Phase) : ‖ψ 1 p-ψ 0 p‖ ≤ D := by
    have hh := timedepFlow_sub_le (lipschitzWith_vlasovField (hLip 1))
      (hφ (f' 1)) (hφ (f' 0)) (continuous_const (y:=2*R))
      (s:=(0:ℝ)) (t:=clampLE T p.1)
      (fun s _ y=>by
        rw [norm_vlasovField_sub]
        exact (norm_sub_le _ _).trans (by linarith [(hcap (f' 1) s y.1).1,(hcap (f' 0) s y.1).1])) p.2
    rw [zero_sub,abs_neg,intervalIntegral.integral_const,smul_eq_mul,zero_sub,abs_mul,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2*R)] at hh
    refine hh.trans (mul_le_mul ?_ ?_ (by positivity) (by norm_num))
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr (hJ p.1)) (by positivity))).trans hExp'
    · exact mul_le_mul_of_nonneg_right (abs_le.mpr (hJ p.1)) (by positivity)
  have hψC (n : ℕ) (t : ℝ) : Continuous (fun z=>ψ n (t,z)) := by
    let K' : NNReal := ⟨Real.exp ((max (1:NNReal) L:ℝ)*T),Real.exp_nonneg _⟩
    refine (show LipschitzWith K' (fun z=>ψ n (t,z)) from LipschitzWith.of_dist_le_mul fun x y=>?_).continuous
    have he := timedep_dist_le (lipschitzWith_vlasovField (hLip n)) ((hφ (f' n)).deriv (clampLE T t) x) ((hφ (f' n)).deriv (clampLE T t) y)
      (clampLE T t) 0
    rw [(hφ (f' n)).self,(hφ (f' n)).self,zero_sub,abs_neg] at he
    exact he.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr (hJ t)) (by positivity))) dist_nonneg).trans_eq (mul_comm _ _))
  have hW (n : ℕ) (t : ℝ) (z : Phase) : w1PhaseWeight (ψ n (t,z)) ≤ (21:ℝ)^10*w1PhaseWeight z :=
    variant_short_flow_weights hT.le hBound.1 hR hTR
      (fun s _ x=>(hcap (f' n) s x).1) (hφ (f' n)) _ (hJ t) z
  have hInc (n : ℕ) (p : ℝ×Phase) : ‖ψ (n+1) p-ψ n p‖ ≤ D*((1:ℝ)/2)^n := by
    induction n generalizing p with
    | zero => simpa using hBase p
    | succ n ih =>
      have ih' (r : ℝ) (z : Phase) := ih (r,z)
      have hh := hDiff hχ hα hα₂ hρ hT.le hB₀ hB₀ (by positivity : 0 ≤ (21:ℝ)^10)
        (by positivity : 0 ≤ D*((1:ℝ)/2)^n) (hg.differentiable one_ne_zero) hg₀ hg₁
        (fun s z=>ψ (n+1) (s,z)) (fun s z=>ψ n (s,z)) (hψC (n+1)) (hψC n)
        (hW (n+1)) (hW n) ih' L (by simpa only [←hfS] using hLip (n+2))
        (by simpa only [←hfS] using hφ (f' (n+2))) (by simpa only [←hfS] using hφ (f' (n+1)))
        (clampLE T p.1) (hJ p.1) p.2
      exact hh.trans ((mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ D*((1:ℝ)/2)^n)).trans_eq
        (by rw [pow_succ]; ring))
  let Ψ (p : ℝ×Phase) := ψ 0 p+(∑' n,(ψ (n+1) p-ψ n p))
  have hSum : Summable (fun n : ℕ=>D*((1:ℝ)/2)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2<1)).mul_left D
  have hCv : TendstoUniformly ψ Ψ atTop := by
    have h := tendstoUniformly_tsum_nat hSum hInc
    rw [Metric.tendstoUniformly_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with N hN x
    have e : ψ N x = ψ 0 x+∑ n ∈ Finset.range N,(ψ (n+1) x-ψ n x) := by
      rw [Finset.sum_range_sub (fun n=>ψ n x) N]; abel
    rw [e]
    dsimp [Ψ]
    rw [dist_add_left]
    exact hN x
  refine ⟨f,Φ,fun t z=>Ψ (t,z),hf₀,hfS,fun n=>hφ (f' n),fun n=>hd (f' n),
    fun n=>hcap (f' n),fun n=>hc (f' n),hInc,?_⟩
  exact hCv

set_option maxHeartbeats 800000 in
theorem variant_short_joint_family (B K₀ : ℝ) (hB : 0 ≤ B) (hK₀ : 0 ≤ K₀) :
    ∃ T R : ℝ,0<T ∧ T ≤ 1 ∧ 0 ≤ R ∧ T*R ≤ 1 ∧
      (Real.exp ((max 1 R)*T)*T*K₀*(2*B+B*3^10)*(21:ℝ)^10) ≤ 1/2 ∧
      ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ {ell : ℕ} (s : Set (ParameterSpace ell)) (g : ParameterSpace ell → Phase → ℝ),
      (∀ p ∈ s,ContDiff ℝ 1 (g p)) →
      (∀ p ∈ s,∀ z,‖g p z‖ ≤ B*w1PhaseWeight z) →
      (∀ p ∈ s,∀ z,‖fderiv ℝ (g p) z‖ ≤ B*w1PhaseWeight z) →
      Nonempty (VariantPicardFamily ell T R α ρ χ s g) := by
  obtain ⟨T,R,D,hT,hT₁,hR,hTR,hD,hSmall,H⟩ := short_physical_picard_sequence B K₀ hB hK₀
  refine ⟨T,R,hT,hT₁,hR,hTR,hSmall,?_⟩
  intro α ρ χ hχ hα hα₂ hρ ell s g hReg hVal hDer
  classical
  have hData (p : s) := H hχ hα hα₂ hρ (g p) (hReg p p.2) (hVal p p.2) (hDer p p.2)
  choose F Φ Ψ h₀ hNext hΦ hRegF hCapF hContF hInc hConv using hData
  let f (n : ℕ) (p : ParameterSpace ell) := if hp : p ∈ s then F ⟨p,hp⟩ n else fun _ _=>0
  let φ (n : ℕ) (p : ParameterSpace ell) := if hp : p ∈ s then Φ ⟨p,hp⟩ n else fun _ _ z=>z
  let ψ (p : ParameterSpace ell) := if hp : p ∈ s then Ψ ⟨p,hp⟩ else fun _ z=>z
  refine ⟨⟨f,φ,ψ,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hp t z
    simp only [f,dif_pos hp,h₀]
  · intro n p hp t z
    simp only [f,φ,dif_pos hp,hNext]
  · intro n p hp
    simpa only [f,φ,dif_pos hp] using hΦ ⟨p,hp⟩ n
  · intro n p hp
    simpa only [f,dif_pos hp] using hRegF ⟨p,hp⟩ n
  · intro n p hp
    simpa only [f,dif_pos hp] using hCapF ⟨p,hp⟩ n
  · intro n p hp
    simpa only [f,dif_pos hp] using hContF ⟨p,hp⟩ n
  · refine w1_uniform_from_summable_increments _ _ (fun n=>D*((1:ℝ)/2)^n)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2<1)).mul_left D) ?_ ?_
    · intro n p
      simpa only [φ,dif_pos p.1.2,Subtype.coe_eta] using hInc p.1 n p.2
    · intro p
      simpa only [φ,ψ,dif_pos p.1.2,Subtype.coe_eta] using (hConv p.1).tendsto_at p.2

end RieszChaos.ProofsB
