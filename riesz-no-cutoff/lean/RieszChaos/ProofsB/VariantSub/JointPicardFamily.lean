module

public import RieszChaos.ProofsB.VariantSub.PhysicalPicardSequence
public import RieszChaos.ProofsB.VariantSub.JointPicardDefinitions
public import RieszChaos.ProofsB.InfoData.PerturbParamPicard

/-! # Actual joint Picard families with a uniform convergence majorant -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter CoulombCutoff
open scoped Topology

structure VariantPicardFamily (ell : ℕ) (T R α ρ : ℝ) (χ : ℝ → ℝ)
    (s : Set (ParameterSpace ell)) (g : ParameterSpace ell → Phase → ℝ) where
  f : ℕ → ParameterSpace ell → ℝ → Phase → ℝ
  φ : ℕ → ParameterSpace ell → ℝ → ℝ → Phase → Phase
  inverse : ParameterSpace ell → ℝ → Phase → Phase
  initial : ∀ p ∈ s,∀ t z,f 0 p t z=g p z
  next : ∀ n p,p ∈ s→∀ t z,f (n+1) p t z=g p (φ n p 0 (clampLE T t) z)
  flow : ∀ n p,p ∈ s→IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField α ρ χ (f n p))) (φ n p)
  force_reg : ∀ n p,p ∈ s→∀ t,ContDiff ℝ 1 (variantRieszField α ρ χ (f n p) t)
  force_cap : ∀ n p,p ∈ s→∀ t x,‖variantRieszField α ρ χ (f n p) t x‖ ≤ R ∧
    ‖fderiv ℝ (variantRieszField α ρ χ (f n p) t) x‖ ≤ R
  force_cont : ∀ n p,p ∈ s→Continuous (fun q : ℝ×Pos=>variantRieszField α ρ χ (f n p) q.1 q.2)
  uniform_inverse : TendstoUniformly (fun n (q : s×ℝ×Phase)=>φ n q.1 0 (clampLE T q.2.1) q.2.2)
    (fun q=>inverse q.1 q.2.1 q.2.2) atTop

set_option maxHeartbeats 800000 in
theorem variant_joint_picard_family (B : ℝ) (hB : 0 ≤ B) :
    ∃ T R : ℝ,0<T ∧ T ≤ 1 ∧ 0 ≤ R ∧ T*R ≤ 1 ∧
      ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ →
      ∀ {ell : ℕ} (s : Set (ParameterSpace ell)) (g : ParameterSpace ell → Phase → ℝ),
      (∀ p ∈ s,ContDiff ℝ 1 (g p)) →
      (∀ p ∈ s,∀ z,‖g p z‖ ≤ B*w1PhaseWeight z) →
      (∀ p ∈ s,∀ z,‖fderiv ℝ (g p) z‖ ≤ B*w1PhaseWeight z) →
      Nonempty (VariantPicardFamily ell T R α ρ χ s g) := by
  obtain ⟨T,R,D,hT,hT₁,hR,hTR,hD,H⟩ := variant_physical_picard_sequence B hB
  refine ⟨T,R,hT,hT₁,hR,hTR,?_⟩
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

def VariantPicardFamily.jointData {T R α ρ A : ℝ} {χ : ℝ → ℝ} {ell J : ℕ} {s : Set (ParameterSpace ell)}
    {g : ParameterSpace ell → Phase → ℝ}
    (B : VariantPicardFamily ell T R α ρ χ s g)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hA : 0 ≤ A) (hχ : VariantTailCutoff χ) (hα : 1<α) (hα₂ : α ≤ 2) (hρ : 0 ≤ ρ)
    (hs : IsOpen s) (hcv : Convex ℝ s)
    (hg : ContDiffOn ℝ J (fun p : ParameterSpace ell×Phase=>g p.1 p.2) (s×ˢ univ))
    (hgb : ∀ j ≤ J,∀ p ∈ s×ˢ (univ : Set Phase),japaneseBracket p.2^10*
      ‖iteratedFDeriv ℝ j (fun q : ParameterSpace ell×Phase=>g q.1 q.2) p‖ ≤ A) :
    VariantJointPicard J ell T R R A s :=
  { alpha := α
    rho := ρ
    cutoff := χ
    cutoff_tail := hχ
    alpha_lower := hα
    alpha_upper := hα₂
    rho_nonneg := hρ
    datum := fun p=>g p.1 p.2
    f := B.f
    φ := B.φ
    T_nonneg := hT
    R_nonneg := hR
    K_nonneg := hR
    A_nonneg := hA
    s_open := hs
    s_convex := hcv
    datum_reg := hg
    datum_bound := hgb
    initial := B.initial
    next := B.next
    flow := B.flow
    amplitude := fun n p hp t x=>(B.force_cap n p hp t x).1
    physical_deriv := fun n p hp t=>(B.force_reg n p hp t).differentiable one_ne_zero
    physical_bound := fun n p hp t x=>(B.force_cap n p hp t x).2 }

end RieszChaos.ProofsB
