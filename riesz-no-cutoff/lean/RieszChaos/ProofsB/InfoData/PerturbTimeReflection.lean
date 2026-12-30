module
public import RieszChaos.ProofsB.InfoData.PerturbTimedCompositionJet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff Interval

/-- Reverse the clock without changing any positive jet norm. Both
halves of the actual symmetric Picard window are therefore treated
with the same scalar majorants. -/
theorem w1_reflect_timed_jets {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (U : Set E) (hU : IsOpen U)
    {T : ℝ} (ht : 0≤T) (G : ℝ→E→F)
    (hG : ∀ t∈Icc (-T) T,ContDiffOn ℝ k (G t) U)
    (hGc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G q.1) q.2) (Icc (-T) T×ˢ U))
    (σ : ℝ) (hσ : |σ|=1) :
    let G' := fun t x=>σ • G (σ*t) x
    (∀ t∈Icc 0 T,ContDiffOn ℝ k (G' t) U) ∧
    (∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G' q.1) q.2) (Icc 0 T×ˢ U)) ∧
    ∀ j≤k,∀ t∈Icc 0 T,∀ x∈U,‖iteratedFDeriv ℝ j (G' t) x‖=‖iteratedFDeriv ℝ j (G (σ*t)) x‖ := by
  dsimp only
  have hmap (t : ℝ) (ht' : t∈Icc 0 T) : σ*t∈Icc (-T) T := by
    apply abs_le.mp
    rw [abs_mul,hσ,one_mul,abs_of_nonneg ht'.1]
    exact ht'.2
  have he (j : ℕ) (hj : j≤k) (t : ℝ) (ht' : t∈Icc 0 T) (x : E) (hx : x∈U) :
      iteratedFDeriv ℝ j (fun x=>σ • G (σ*t) x) x=σ • iteratedFDeriv ℝ j (G (σ*t)) x :=
    iteratedFDeriv_const_smul_apply' (((hG (σ*t) (hmap t ht')).of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds hx))
  refine ⟨fun t ht'=>contDiffOn_const.smul (hG _ (hmap t ht')),?_,?_⟩
  · intro j hj
    have H : ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G (σ*q.1)) q.2) (Icc 0 T×ˢ U) :=
      (hGc j hj).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
        (fun q hq=>⟨hmap q.1 hq.1,hq.2⟩)
    have H' : ContinuousOn (fun q : ℝ×E=>σ • iteratedFDeriv ℝ j (G (σ*q.1)) q.2) (Icc 0 T×ˢ U) := (continuous_const_smul σ).comp_continuousOn H
    exact H'.congr (fun q hq=>he j hj q.1 hq.1 q.2 hq.2)
  · intro j hj t ht' x hx
    rw [he j hj t ht' x hx,norm_smul,Real.norm_eq_abs,hσ,one_mul]

end RieszChaos.ProofsB
