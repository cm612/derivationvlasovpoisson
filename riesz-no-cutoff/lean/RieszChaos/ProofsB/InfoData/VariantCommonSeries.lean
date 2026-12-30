module
public import RieszChaos.ProofsB.InfoData.VariantBackgroundSeries
public import RieszChaos.ProofsB.InfoGram.ProductBlocks
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable def w1VariantClip (a x : ℝ) : ℝ := max (-2*a) (min (2*a) x)

noncomputable def w1VariantBlock {ell : ℕ} (a : ℝ) (h : Fin ell→BoundedContinuousFunction Phase ℝ)
    (p : ParameterSpace ell) : BoundedContinuousFunction Phase ℝ :=
  ∑ i,w1VariantClip a (p i) • h i

theorem w1_variant_block_continuous {ell : ℕ} (a : ℝ) (h : Fin ell→BoundedContinuousFunction Phase ℝ) :
    Continuous (w1VariantBlock a h) := by
  unfold w1VariantBlock
  exact continuous_finsetSum _ fun i _=>
    (continuous_const.max (continuous_const.min (PiLp.continuous_apply 2 (fun _=>ℝ) i))).smul continuous_const

theorem w1_variant_block_bound {ell : ℕ} {a C : ℝ} (ha : 0≤a) (hC : 0≤C)
    (h : Fin ell→BoundedContinuousFunction Phase ℝ)
    (hb : ∀ z,∑ i,‖h i z‖≤C) (p : ParameterSpace ell) :
    ‖w1VariantBlock a h p‖≤2*a*C := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  simp only [w1VariantBlock,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply]
  have hh (i : Fin ell) : |w1VariantClip a (p i)|≤2*a := by
    unfold w1VariantClip
    apply abs_le.mpr
    constructor
    · linarith [le_max_left (-2*a) (min (2*a) (p i))]
    · exact max_le (by linarith) (min_le_left _ _)
  calc
    _≤∑ i,‖w1VariantClip a (p i) • h i z‖ := norm_sum_le _ _
    _≤∑ i,(2*a)*‖h i z‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hh i) (norm_nonneg _)
    _≤_ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hb z) (by positivity)

noncomputable def w1VariantSeries {ell : ℕ→ℕ} (a : ℕ→ℝ)
    (h : ∀ j,Fin (ell j)→BoundedContinuousFunction Phase ℝ)
    (p : ∀ j,ParameterSpace (ell j)) : BoundedContinuousFunction Phase ℝ :=
  ∑' j,w1VariantBlock (a j) (h j) (p j)

theorem w1_variant_series_continuous {ell : ℕ→ℕ} (a C : ℕ→ℝ)
    (h : ∀ j,Fin (ell j)→BoundedContinuousFunction Phase ℝ)
    (ha : ∀ j,0≤a j) (hC : ∀ j,0≤C j)
    (hb : ∀ j z,∑ i,‖h j i z‖≤C j)
    (hs : Summable (fun j=>2*a j*C j)) :
    Continuous (w1VariantSeries a h) := by
  unfold w1VariantSeries
  exact continuous_tsum (fun j=>(w1_variant_block_continuous (a j) (h j)).comp (continuous_apply j))
    hs (fun j p=>w1_variant_block_bound (ha j) (hC j) (h j) (hb j) (p j))

/-- The same total series agrees on each doubled active box with the
corresponding finite parameter block and a frozen background. -/
theorem w1_variant_series_active {ell : ℕ→ℕ} (a C : ℕ→ℝ)
    (h : ∀ j,Fin (ell j)→BoundedContinuousFunction Phase ℝ)
    (ha : ∀ j,0≤a j) (hC : ∀ j,0≤C j)
    (hb : ∀ j z,∑ i,‖h j i z‖≤C j)
    (hs : Summable (fun j=>2*a j*C j)) (j : ℕ)
    (p : (k : {k : ℕ // k≠j})→ParameterSpace (ell k.1))
    (η : ParameterSpace (ell j)) (hη : η∈doubledParameterBox (a j) (ell j)) :
    w1VariantSeries a h (infoGram_patch_block j (p,η)) =
      (∑' k : {k : ℕ // k≠j},w1VariantBlock (a k.1) (h k.1) (p k))+
      ∑ i,η i • h j i := by
  classical
  let f (k : ℕ) := w1VariantBlock (a k) (h k) (infoGram_patch_block
    (X:=fun l=>ParameterSpace (ell l)) j (p,η) k)
  have hS : Summable f := Summable.of_norm
    (hs.of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>w1_variant_block_bound (ha k) (hC k) (h k) (hb k) _))
  have hsplit := hS.sum_add_tsum_compl (s:=({j}:Finset ℕ))
  simp only [Finset.sum_singleton,Finset.mem_singleton] at hsplit
  have he : (∑' k : {k : ℕ // k≠j}, f k) =
      ∑' k : {k : ℕ // k≠j},w1VariantBlock (a k.1) (h k.1) (p k) := by
    apply tsum_congr
    intro k
    simp only [f,infoGram_patch_block,dif_neg k.2]
  have hf : f j=∑ i,η i • h j i := by
    dsimp [f,infoGram_patch_block]
    rw [dif_pos rfl]
    unfold w1VariantBlock
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨h1,h2⟩ := abs_le.mp (hη i)
    unfold w1VariantClip
    rw [min_eq_right h2,max_eq_right (by linarith)]
  change (∑' k,f k)=_
  calc
    _ = f j+(∑' k : {k : ℕ // k≠j},f k) := by
      rw [←hsplit]
      congr 1
      let e : ((↑({j} : Finset ℕ) : Set ℕ)ᶜ : Set ℕ) ≃ {k : ℕ // k≠j} :=
        Equiv.subtypeEquivRight (fun k=>by simp)
      exact e.tsum_eq (fun k : {k : ℕ // k≠j}=>f k)
    _ = _ := by rw [hf,he,add_comm]

end RieszChaos.ProofsB
