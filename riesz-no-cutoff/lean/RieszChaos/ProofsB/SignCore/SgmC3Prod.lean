module

public import RieszChaos.ProofsB.SignCore.SgmC3Kind

/-! # Products over the seed and over the edges of a forest -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The product over the seed: one potential per block, and one visit per triple. -/
theorem sgmc3_seed_prod {r : ℕ} (D : CutTrial) (n : ℕ) (s : ℝ) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) (hd : SignBlocksDisjoint blocks) :
    ∏ x ∈ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x =
      ∏ e, (ENNReal.ofReal |predictionPotential D.α D.χ D.row N
          (cut_tree_position D n N s (sgaLeft (blocks e)) (sgaRight (blocks e)) (u e) Z)| *
        (if (blocks e).isTriple then
          ENNReal.ofReal (switchS D.row N (Z (sgaLeft (blocks e))) (Z (sgmc3_third (blocks e))))
          else 1)) := by
  classical
  rw [sgmc3_seed, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [sgmc3_blockEdges_prod (blocks e) (sgmc3_val D n s blocks u Z)]
    rw [sgmc3_val_pot D n s blocks u Z hd e]
    by_cases hB : (blocks e).isTriple = true
    · rw [if_pos hB, if_pos hB, sgmc3_val_vis D n s blocks u Z hd e hB]
    · rw [if_neg hB, if_neg hB, mul_one]
  · intro e _ e' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    refine Sym2.ind (fun a b hx hx' => ?_) x hx hx'
    exact Finset.disjoint_left.1 (hd hne) (sgmc3_blockEdges_mem _ _ hx a (Sym2.mem_mk_left a b))
      (sgmc3_blockEdges_mem _ _ hx' a (Sym2.mem_mk_left a b))

/-- A product over the edges `edge a` of an indexed family equals the product over the
finite set of edges, when the map is a bijection onto it. -/
theorem sgmc3_prod_image {ι : Type} [Fintype ι] (F : Finset (Sym2 (Fin N)))
    (edge : ι → Sym2 (Fin N)) (hF : ∀ a, edge a ∈ F) (hcov : ∀ x ∈ F, ∃ a, edge a = x)
    (hinj : ∀ a b, edge a = edge b → a = b) (f : Sym2 (Fin N) → ℝ≥0∞) :
    ∏ a, f (edge a) = ∏ x ∈ F, f x := by
  classical
  have himg : Finset.univ.image edge = F := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      exact hF a
    · intro hx
      exact hcov x hx
  rw [← himg, Finset.prod_image (by intro a _ b _ h; exact hinj a b h)]

end RieszChaos.ProofsB
