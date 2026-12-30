module

public import RieszChaos.Proofs.TbGrid4

/-! # Cubes from separated geometric scales are disjoint -/

@[expose] public section
namespace RieszChaos
open Set

/-- Even after assigning crossing pairs to nearby lattice centres, the
center-pair sets at scales separated by a factor greater than eight do
not overlap if the crossing geometry holds at the centres. -/
theorem infoGram_encounter_disjoint {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (C : Finset Phase) {m : ℕ} {t r r' : ℝ}
    (hr : 8*r < r') {U V : Set (Phase × Phase)}
    (hU : ∀ p ∈ U, ∃ σ ∈ Icc 0 t, ∀ q : Phase × Phase,
      dist p.1 q.1 ≤ 1/(m:ℝ) → dist p.2 q.2 ≤ 1/(m:ℝ) →
      ‖(D.Φ σ 0 q.1).1-(D.Φ σ 0 q.2).1‖ ≤ 2*r)
    (hV : ∀ p ∈ V, ∃ σ' : ℝ, ∀ q : Phase × Phase,
      dist p.1 q.1 ≤ 1/(m:ℝ) → dist p.2 q.2 ≤ 1/(m:ℝ) →
      ∀ s ∈ Icc 0 t, (r'+|s-σ'|)/4 ≤ ‖(D.Φ s 0 q.1).1-(D.Φ s 0 q.2).1‖) :
    Disjoint (tbCountSet C U m) (tbCountSet C V m) := by
  classical
  rw [Finset.disjoint_left]
  intro q hq hq'
  obtain ⟨_,p,hp,ha,hb⟩ := Finset.mem_filter.mp hq
  obtain ⟨_,p',hp',ha',hb'⟩ := Finset.mem_filter.mp hq'
  obtain ⟨σ,hσ,H⟩ := hU p hp
  obtain ⟨σ',H'⟩ := hV p' hp'
  have h₁ := H q ha hb
  have h₂ := H' q ha' hb' σ hσ
  linarith [abs_nonneg (σ-σ')]

end RieszChaos
