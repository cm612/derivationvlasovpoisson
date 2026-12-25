module

public import RieszChaos.ProofsB.InfoData.VariantEncounterCount

/-! # Cubes from separated geometric scales are disjoint -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Even after assigning crossing pairs to nearby lattice centres, the
center-pair sets at scales separated by a factor greater than eight do
not overlap if the crossing geometry holds at the centres. -/
theorem w1_variant_encounter_disjoint
    (Φ : ℝ  →  ℝ  →  Phase  →  Phase) (C : Finset Phase) {m : ℕ} {t r r' : ℝ}
    (hr : 8*r < r') {U V : Set (Phase × Phase)}
    (hU : ∀ p ∈ U, ∃ σ ∈ Icc 0 t, ∀ q : Phase × Phase,
      dist p.1 q.1  ≤  1/(m:ℝ)  →  dist p.2 q.2  ≤  1/(m:ℝ)  → 
      ‖(Φ σ 0 q.1).1-(Φ σ 0 q.2).1‖  ≤  2*r)
    (hV : ∀ p ∈ V, ∃ σ' : ℝ, ∀ q : Phase × Phase,
      dist p.1 q.1  ≤  1/(m:ℝ)  →  dist p.2 q.2  ≤  1/(m:ℝ)  → 
      ∀ s ∈ Icc 0 t, (r'+|s-σ'|)/4  ≤  ‖(Φ s 0 q.1).1-(Φ s 0 q.2).1‖) :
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


/-- Summation across decreasing geometric scales, with the sharp
r^(4−2α) contribution on each independent center-pair set. -/
theorem w1_variant_encounter_aggregate {f : ℝ  →  Phase  →  ℝ}
    (Φ : ℝ  →  ℝ  →  Phase  →  Phase) (J : Phase  →  Phase  →  ℝ)
    (C : Finset Phase) (m : ℕ) (S : Finset ℕ) (α t L c : ℝ)
    (hc : 0 ≤ c) (U : ℝ  →  Set (Phase×Phase))
    (hscale : ∀ j∈S,let r := Real.exp (-(j:ℝ)*Real.log 16)
      c*(L^2*t*r^(4-2*α))  ≤  ∑ q ∈ tbCountSet C (U r) m,(w1_variantEntry f J m q.1 q.2)^2)
    (hGeom : ∀ j∈S,let r := Real.exp (-(j:ℝ)*Real.log 16)
      ∀ p∈U r,∃ σ∈Icc 0 t,∀ q : Phase×Phase,
        dist p.1 q.1 ≤ 1/(m:ℝ) → dist p.2 q.2 ≤ 1/(m:ℝ) → 
        (∀ s∈Icc 0 t,(r+|s-σ|)/4 ≤ ‖(Φ s 0 q.1).1-(Φ s 0 q.2).1‖) ∧
        ‖(Φ σ 0 q.1).1-(Φ σ 0 q.2).1‖ ≤ 2*r) :
    c*(∑ j∈S,L^2*t*(Real.exp (-(j:ℝ)*Real.log 16))^(4-2*α)) ≤ 
      ∑ a∈C,∑ b∈C,(w1_variantEntry f J m a b)^2 := by
  classical
  let R (j : ℕ) := Real.exp (-(j:ℝ)*Real.log 16)
  let Q (j : ℕ) := tbCountSet C (U (R j)) m
  let w (q : Phase×Phase) := (w1_variantEntry f J m q.1 q.2)^2
  have hD {j k : ℕ} (hj : j∈S) (hk : k∈S) (hjk : j<k) : Disjoint (Q k) (Q j) := by
    have H : 16*R k ≤ R j := by
      unfold R
      conv_lhs => rw [show (16:ℝ)=Real.exp (Real.log 16) from (Real.exp_log (by norm_num)).symm]
      rw [←Real.exp_add]
      simp only [Real.log_exp]
      apply Real.exp_le_exp.mpr
      have hcast : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right hcast (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))]
    have hp : 0<R k := Real.exp_pos _
    apply w1_variant_encounter_disjoint Φ C (show 8*R k<R j by linarith)
    · intro p hp
      obtain ⟨σ,hσ,H'⟩ := hGeom k hk p hp
      exact ⟨σ,hσ,fun q ha hb=>(H' q ha hb).2⟩
    · intro p hp
      obtain ⟨σ,hσ,H'⟩ := hGeom j hj p hp
      exact ⟨σ,fun q ha hb=>(H' q ha hb).1⟩
  have hd : (↑S : Set ℕ).PairwiseDisjoint Q := by
    intro j hj k hk hjk
    rcases lt_or_gt_of_ne hjk with h|h
    · exact (hD hj hk h).symm
    · exact hD hk hj h
  have hsub : S.biUnion Q⊆C×ˢ C := by
    intro q hq
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hj).1
  calc
    _=∑ j∈S,c*(L^2*t*(R j)^(4-2*α)) := by rw [Finset.mul_sum]
    _ ≤ ∑ j∈S,∑ q∈Q j,w q := Finset.sum_le_sum fun j hj=>hscale j hj
    _=∑ q∈S.biUnion Q,w q := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ q∈C×ˢ C,w q := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>sq_nonneg _)
    _=_ := Finset.sum_product ..

end RieszChaos.ProofsB
