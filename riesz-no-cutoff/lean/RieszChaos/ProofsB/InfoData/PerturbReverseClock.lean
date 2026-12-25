module
public import RieszChaos.ProofsB.InfoData.PerturbTimeReflection
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- A signed time reindexing of a path leaves its parameter jets
unchanged but multiplies its ODE right-hand side by the clock sign. -/
theorem w1_reverse_clock {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) {T : ℝ} (hT : 0≤T)
    (Φ : ℝ→E→F) (Ψ : ℝ→E→V) (G : ℝ→V→F)
    (hc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (Φ q.1) q.2) (Icc (-T) T×ˢ U))
    (hderiv : ∀ x∈U,∀ t∈Icc (-T) T,HasDerivAt (fun r=>Φ r x) (G t (Ψ t x)) t)
    (σ : ℝ) (hσ : |σ|=1) :
    (∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (Φ (σ*q.1)) q.2) (Icc 0 T×ˢ U)) ∧
    ∀ x∈U,∀ t∈Icc 0 T,HasDerivAt (fun r=>Φ (σ*r) x) (σ • G (σ*t) (Ψ (σ*t) x)) t := by
  have hmap (t : ℝ) (ht : t∈Icc 0 T) : σ*t∈Icc (-T) T := by
    apply abs_le.mp
    rw [abs_mul,hσ,one_mul,abs_of_nonneg ht.1]
    exact ht.2
  refine ⟨?_,?_⟩
  · intro j hj
    exact (hc j hj).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq=>⟨hmap q.1 hq.1,hq.2⟩)
  · intro x hx t ht
    have hlin : HasDerivAt (fun r : ℝ=>σ*r) σ t := by
      simpa using (hasDerivAt_id t).const_mul σ
    exact (hderiv x hx (σ*t) (hmap t ht)).scomp t hlin

end RieszChaos.ProofsB
