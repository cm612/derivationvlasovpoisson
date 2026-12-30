module
public import RieszChaos.ProofsB.InfoData.VariantTimedSelfField
public import RieszChaos.ProofsB.InfoData.PerturbTimedLinearJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- Variant field regularity in the physical phase alone, obtained
as a norm-one projection of the joint estimate. The same statement
covers alpha=2 and every cutoff. -/
theorem w1_variant_phase_field (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ α ρ : ℝ,∀ χ : ℝ→ℝ,VariantTailCutoff χ→(1<α ∧ α≤2)→0≤ρ→
      ∀ (f : ℝ→Phase→ℝ) (A : ℕ→ℝ),
      (∀ t,ContDiff ℝ r (f t)) →
      (∀ j≤r,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (f q.1) q.2)) →
      (∀ j≤r,0≤A j) →
      (∀ j≤r,∀ t z,japaneseBracket z^10*‖iteratedFDeriv ℝ j (f t) z‖≤A j) →
      (∀ t,ContDiff ℝ r (variantRieszField α ρ χ f t)) ∧
      (∀ j≤r,Continuous (fun q : ℝ×Pos=>iteratedFDeriv ℝ j (variantRieszField α ρ χ f q.1) q.2)) ∧
      ∀ j≤r,∀ t x,‖iteratedFDeriv ℝ j (variantRieszField α ρ χ f t) x‖≤C*A j := by
  obtain ⟨C,hC,H⟩ := w1_variant_timed_selfField_jets r
  refine ⟨C,hC,?_⟩
  intro α ρ χ hχ hα hρ f A hf hfc hA hb
  let L := ContinuousLinearMap.snd ℝ ℝ Phase
  let M := ContinuousLinearMap.id ℝ ℝ
  let g := fun (_ : ℝ)=>f
  have hL : ‖L‖≤1 := ContinuousLinearMap.norm_snd_le _ _ _
  have hM : ‖M‖≤1 := by rw [ContinuousLinearMap.norm_id]
  have hg := w1_timed_linear_jets r univ isOpen_univ f (fun t=>(hf t).contDiffOn)
    (fun j hj=>(hfc j hj).continuousOn) L M hL hM
  dsimp only at hg
  simp only [Set.preimage_univ,univ_prod_univ] at hg
  have hgreg (t : ℝ) : ContDiffOn ℝ r (fun p : ℝ×Phase=>g p.1 t p.2) (univ×ˢ univ) := by
    simpa [g,L,M] using hg.1 t
  have hgc (j : ℕ) (hj : j≤r) : ContinuousOn (fun q : ℝ×(ℝ×Phase)=>iteratedFDeriv ℝ j
      (fun p : ℝ×Phase=>g p.1 q.1 p.2) q.2) (univ×ˢ (univ×ˢ univ)) := by
    simpa [g,L,M] using hg.2.1 j hj
  have hgb (j : ℕ) (hj : j≤r) (t : ℝ) (p : ℝ×Phase) (_ : p.1∈univ) :
      japaneseBracket p.2^10*‖iteratedFDeriv ℝ j (fun q : ℝ×Phase=>g q.1 t q.2) p‖≤A j := by
    have H' : ‖iteratedFDeriv ℝ j (fun q : ℝ×Phase=>g q.1 t q.2) p‖≤‖iteratedFDeriv ℝ j (f t) p.2‖ := by
      simpa [g,L,M] using hg.2.2 j hj t p (mem_univ _)
    exact (mul_le_mul_of_nonneg_left H' (by positivity)).trans (hb j hj t p.2)
  obtain ⟨hG,hGc,hGb⟩ := H α ρ χ hχ hα hρ (univ : Set ℝ) isOpen_univ g A hgreg hgc hA hgb
  let L' := ContinuousLinearMap.inr ℝ ℝ Pos
  let M' := ContinuousLinearMap.id ℝ Pos
  have hL' : ‖L'‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; change ‖((0:ℝ),x)‖≤1*‖x‖; simp [Prod.norm_def]
  have hM' : ‖M'‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; change ‖x‖≤1*‖x‖; rw [one_mul]
  have H' := w1_timed_linear_jets r (univ×ˢ (univ : Set Pos)) (isOpen_univ.prod isOpen_univ)
    (fun t (p : ℝ×Pos)=>variantRieszField α ρ χ (g p.1) t p.2) hG hGc L' M' hL' hM'
  dsimp only at H'
  simp only [univ_prod_univ,Set.preimage_univ] at H'
  refine ⟨?_,?_,?_⟩
  · intro t
    apply contDiffOn_univ.mp
    simpa [g,L',M'] using H'.1 t
  · intro j hj
    apply continuousOn_univ.mp
    simpa [g,L',M'] using H'.2.1 j hj
  · intro j hj t x
    have h1 := H'.2.2 j hj t x (mem_univ _)
    exact (by simpa [g,L',M'] using h1 : ‖iteratedFDeriv ℝ j (variantRieszField α ρ χ f t) x‖≤
      ‖iteratedFDeriv ℝ j (fun p : ℝ×Pos=>variantRieszField α ρ χ (g p.1) t p.2) (0,x)‖).trans
      (hGb j hj t (0,x) (mem_univ _))

end RieszChaos.ProofsB
