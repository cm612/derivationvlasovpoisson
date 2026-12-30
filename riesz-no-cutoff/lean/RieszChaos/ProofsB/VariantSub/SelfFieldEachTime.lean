module

/- Kernel-independent adaptation of W1’s weighted Picard estimates. -/
public import RieszChaos.ProofsB.VariantSub.TimedSelfField

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

/-- The quantitative field estimate at a single time may be applied
with a time-dependent majorant A_j(t). This is essential in the
Volterra recursion, where replacing A_j(t) by its supremum would
incorrectly require contraction in the highest norm. -/
theorem variant_selfField_each_time (r : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ {α ρ : ℝ} {χ : ℝ → ℝ},VariantTailCutoff χ → 1<α → α ≤ 2 → 0 ≤ ρ → ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (s : Set P) (hs : IsOpen s) (f : P → ℝ → Phase → ℝ) (t : ℝ) (A : ℕ → ℝ),
      ContDiffOn ℝ r (fun q : P×Phase=>f q.1 t q.2) (s×ˢ univ)  → 
      (∀ j ≤ r,0 ≤ A j)  → 
      (∀ j ≤ r,∀ p : P×Phase,p.1 ∈ s → japaneseBracket p.2^10*‖iteratedFDeriv ℝ j
        (fun q : P×Phase=>f q.1 t q.2) p‖ ≤ A j)  → 
      (ContDiffOn ℝ r (fun p : P×Pos=>variantRieszField α ρ χ (f p.1) t p.2) (s×ˢ univ)) ∧
      ∀ j ≤ r,∀ p : P×Pos,p.1 ∈ s → ‖iteratedFDeriv ℝ j
        (fun q : P×Pos=>variantRieszField α ρ χ (f q.1) t q.2) p‖ ≤ C*A j := by
  obtain ⟨C,hC,H⟩ := variant_timed_selfField_jets r
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hα₂ hρ P _ _ s hs f t A hf hA hb
  let g := fun (p : P) (_ : ℝ)=>f p t
  have hc (j : ℕ) (hj : j ≤ r) : ContinuousOn (fun q : ℝ×(P×Phase)=>iteratedFDeriv ℝ j
      (fun p : P×Phase=>g p.1 q.1 p.2) q.2) (univ×ˢ (s×ˢ univ)) := by
    have hc' : ContinuousOn (iteratedFDeriv ℝ j (fun p : P×Phase=>f p.1 t p.2)) (s×ˢ univ) :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) (hs.prod isOpen_univ).uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen j (hs.prod isOpen_univ)).symm
    exact hc'.comp continuous_snd.continuousOn (fun _ hq=>hq.2)
  have H' := H hχ hα hα₂ hρ s hs g A (fun _=>hf) hc hA (fun j hj _ p hp=>hb j hj p hp)
  have he : (fun p : P×Pos=>variantRieszField α ρ χ (g p.1) t p.2)=(fun p : P×Pos=>variantRieszField α ρ χ (f p.1) t p.2) := by
    funext p
    rfl
  refine ⟨he ▸ H'.1 t,?_⟩
  intro j hj p hp
  exact he ▸ H'.2.2 j hj t p hp

end RieszChaos.ProofsB
