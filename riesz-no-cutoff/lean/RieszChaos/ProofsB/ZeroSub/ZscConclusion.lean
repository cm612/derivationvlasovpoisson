module

public import RieszChaos.ProofsB.ZeroSub.ZscModulus
public import RieszChaos.ProofsB.ZeroSub.ZscGridPolynomial

/-! # Joint law from the reference covariance and the particle grid comparison -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

/-- The finite-grid approximation needed on the particle side. The
Gaussian approximation and the joint limit of the finite polynomials are
separate theorems. The likelihood is tested only on its stopped prefix. -/
def ZscStoppedGridPolynomial (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) : Prop :=
  ∀ {m : ℕ} (φ : Fin m → ProcessTest f T) (M : ℝ), 0 < M →
    ∀ {d : ℕ} (g : Fin d → processTimeInterval T) (ε : ℝ), 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, initialProductLaw (F n 0) n
      {z | ∃ i, VarSupPrefix Prod.snd M (zsc_sample hf H S hS D φ n z) (g i) ∧
        ε < dist
          ((fun j => varSupProcSum (adjointTestClass D (φ j) (g i)) z),
            zsc_polynomial D rs (g i) k (fun x => varSupProcSum x z))
          (zsc_sample hf H S hS D φ n z (g i))} ≤ δ

theorem zsc_clt_of_particle_grid (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hcov : ZscCovarianceModulus D)
    (hgrid : ZsbKernelLimit D F → ZsbBackward D F → ZsbApprox D F S → ZsbStoppedField D F S →
      ∃ rs, ZscStoppedGridPolynomial hf H S hS D rs) :
    ZsbCLT hf H S hS D W := by
  classical
  intro hk hb ha he
  obtain ⟨rs,hp⟩ := hgrid hk hb ha he
  refine zsc_joint_of_stopped hf H S hS D W rs hcov ?_ ?_
  · intro m φ
    let ψ (i : Fin m) : AdjointRepresentative D (φ i) :=
      Classical.choice (I1.exists_adjointRepresentative_flat_I1 hα1 hαmax hf D (φ i))
    exact zsc_stopped_modulus hf H S hS D φ ψ ha hb hk he
  · let _ := W.mΩ
    let _ := W.prob
    let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
      fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
    intro m φ Y hY M hM d g ε hε δ hδ
    obtain ⟨k,hp',hY'⟩ := ((hp φ M hM g ε hε δ hδ).and
      (zsc_gaussian_grid_limit D W rs hY g hε hδ)).exists
    exact ⟨_,_, zsc_grid_polynomial hf H D W rs φ g k, hY', hp'⟩

#print axioms zsc_clt_of_particle_grid

end RieszChaos.ProofsB
