module
public import ChaosF.Section5.Proofs.FutureOneHit

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set

/-- If the same-label future dwell interval exceeds the observation
horizon, the single past test is enough for the joint estimate. -/
theorem future_joint_short (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ H : ℝ,0≤H →
        (∀ w∈Icc (-H) H,t₀+w∈paddedWindow T (pad/2)) →
        ∀ (y r u : ℝ),0<y → 0<r → 0<u → y≤r → H*u≤r → ∀ x,
        (∫ z,futureOneKernel E t₀ H y u true true x z ∂markLaw E.f t₀)≤
          C*(min y r)^2*max y r*u^3 := by
  obtain ⟨C,hC,h⟩ := future_one_mean T pad Cf cf hp hT hcf
  refine ⟨C,hC,?_⟩
  intro E hE hET t₀ ht₀ H hH hW y r u hy hr hu hyr hHur x
  have hh := h E hE hET t₀ ht₀ H hH hW y u hy hu true true x
  rw [min_eq_left hyr,max_eq_right hyr]
  refine hh.trans ?_
  simp only [if_true]
  calc
    _ = C*y^2*(H*u)*u^3 := by ring
    _ ≤ _ := by gcongr

end ChaosF.Proofs
