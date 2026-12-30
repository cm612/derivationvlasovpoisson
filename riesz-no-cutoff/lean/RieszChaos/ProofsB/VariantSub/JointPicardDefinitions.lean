module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.Information.VariantPowerDefs
public import RieszChaos.ProofsB.InfoData.PerturbJointInitial
public import RieszChaos.ProofsB.InfoData.PerturbUniformBracket

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff

/-- Actual Picard data on an open convex rescaled parameter domain.
All force constants are independent of the rank and parameter. -/
structure VariantJointPicard (J ell : ℕ) (T R K A : ℝ) (s : Set (ParameterSpace ell)) where
  alpha : ℝ
  rho : ℝ
  cutoff : ℝ  →  ℝ
  cutoff_tail : VariantTailCutoff cutoff
  alpha_lower : 1 < alpha
  alpha_upper : alpha  ≤  2
  rho_nonneg : 0  ≤  rho
  datum : ParameterSpace ell×Phase → ℝ
  f : ℕ → ParameterSpace ell → ℝ → Phase → ℝ
  φ : ℕ → ParameterSpace ell → ℝ → ℝ → Phase → Phase
  T_nonneg : 0 ≤ T
  R_nonneg : 0 ≤ R
  K_nonneg : 0 ≤ K
  A_nonneg : 0 ≤ A
  s_open : IsOpen s
  s_convex : Convex ℝ s
  datum_reg : ContDiffOn ℝ J datum (s×ˢ univ)
  datum_bound : ∀ j ≤ J,∀ q ∈ s×ˢ univ,japaneseBracket q.2^10*‖iteratedFDeriv ℝ j datum q‖ ≤ A
  initial : ∀ p ∈ s,∀ t z,f 0 p t z=datum (p,z)
  next : ∀ n p,p ∈ s → ∀ t z,f (n+1) p t z=datum (p,φ n p 0 (clampLE T t) z)
  flow : ∀ n p,p ∈ s → CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField alpha rho cutoff (f n p))) (φ n p)
  amplitude : ∀ n p,p ∈ s → ∀ t x,‖variantRieszField alpha rho cutoff (f n p) t x‖ ≤ R
  physical_deriv : ∀ n p,p ∈ s → ∀ t,Differentiable ℝ (variantRieszField alpha rho cutoff (f n p) t)
  physical_bound : ∀ n p,p ∈ s → ∀ t x,‖fderiv ℝ (variantRieszField alpha rho cutoff (f n p) t) x‖ ≤ K

namespace VariantJointPicard
variable {J ell : ℕ} {T R K A : ℝ} {s : Set (ParameterSpace ell)}
variable (P : VariantJointPicard J ell T R K A s)

def density (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Phase) : ℝ := P.f n q.1 t q.2

noncomputable def force (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Pos) : Pos := variantRieszField P.alpha P.rho P.cutoff (P.f n q.1) t q.2

def path (n : ℕ) (t r : ℝ) (q : ParameterSpace ell×Phase) : ParameterSpace ell×Phase :=
  (q.1,P.φ n q.1 t r q.2)

noncomputable def phaseField (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Phase) : Phase :=
  (q.2.2,P.force n t (q.1,q.2.1))

noncomputable def fullField (n : ℕ) (t : ℝ) (q : ParameterSpace ell×Phase) : ParameterSpace ell×Phase :=
  (0,P.phaseField n t q)

/-- Smoothness and time-continuity of density jets through order k. -/
def DensityReg (n k : ℕ) : Prop :=
  (∀ t,ContDiffOn ℝ k (P.density n t) (s×ˢ univ)) ∧
    ∀ j ≤ k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.density n q.1) q.2)
      (univ×ˢ (s×ˢ univ))

/-- Same for actual path jets on the whole bounded time square. -/
def PathReg (n k : ℕ) : Prop :=
  (∀ t ∈ Icc (-T) T,∀ r ∈ Icc (-T) T,ContDiffOn ℝ k (P.path n t r) (s×ˢ univ)) ∧
  (∀ r ∈ Icc (-T) T,∀ j ≤ k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.path n q.1 r) q.2)
    (Icc (-T) T×ˢ (s×ˢ univ))) ∧
  (∀ t,ContDiffOn ℝ k (P.path n 0 (clampLE T t)) (s×ˢ univ)) ∧
  ∀ j ≤ k,ContinuousOn (fun q : ℝ×(ParameterSpace ell×Phase)=>iteratedFDeriv ℝ j (P.path n 0 (clampLE T q.1)) q.2)
    (univ×ˢ (s×ˢ univ))

/-- Continuous Volterra majorants are functions of distance from zero
in the symmetric clamped time window, not supremum functions. -/
def DensityBound (n j : ℕ) (a : ℝ → ℝ) : Prop :=
  ∀ t q,q.1 ∈ s → japaneseBracket q.2^10*‖iteratedFDeriv ℝ j (P.density n t) q‖ ≤ a |clampLE T t|

/-- Uniform path bounds are needed only between zero and the chosen
signed terminal time. There is no need to bound crossing paths. -/
def PathBound (n j : ℕ) (a : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,∀ σ : ℝ,|σ|=1 → ∀ r ∈ Icc 0 t,∀ q,q.1 ∈ s → 
    ‖iteratedFDeriv ℝ j (P.path n (σ*r) (σ*t)) q‖ ≤ a t

end VariantJointPicard
end RieszChaos.ProofsB
