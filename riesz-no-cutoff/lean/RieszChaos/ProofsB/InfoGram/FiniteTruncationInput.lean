module

public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundTruncations
public import RieszChaos.ProofsB.InfoGram.FiniteUniformBackgroundInput

/-! # The smooth truncations retain each chosen active block exactly -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

set_option maxHeartbeats 1250000 in
theorem fixed_finite_truncation_w1_input (M : ℕ) (hM : 6≤M) (R : ℝ)
    (m : ℕ→ℕ) (hm : ∀ j,2^(j+1)≤m j) :
    let hm' (j : ℕ) : 2 ≤ m j :=
      (Nat.pow_le_pow_right (by norm_num) (show 1≤j+1 by omega)).trans (hm j)
    let a (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
    let b (p : DenseGridParams R m) (n : ℕ) := finiteGridTruncation R m hm' a p n
    (∀ p n,W1PerturbInput M 2 0 ((2:ℝ)^(-(M+25:ℝ))) finiteGridBounds (b p n) (fun _ _=>0)) ∧
    ∀ (j n : ℕ),j < n→∀ (bg : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (m l.1)})),
      let ell := Fintype.card {z // z∈tbCentres R (m j)}
      let v := b (infoGram_patch_block j (bg,(0:ParameterSpace ell))) n
      let h (i : Fin ell) := bumpAt (m j) (tbCen R (m j) i)
      W1PerturbInput M (m j) ell (a j) finiteGridBounds v h ∧
      ∀ (L : ℝ) (η : ParameterSpace ell),η∈doubledParameterBox (a j) ell →
        w1PerturbDatum L v h η=
          w1PerturbDatum L (b (infoGram_patch_block j (bg,η)) n) (fun _ _=>0) (0:ParameterSpace 0) := by
  classical
  intro hm' a b
  have ha (j : ℕ) : 0<a j := by
    have h : 0<(m j:ℝ) := by exact_mod_cast (show 0 < m j from zero_lt_two.trans_le (hm' j))
    unfold a
    positivity
  have hC d : 0≤finiteGridBounds d := by unfold finiteGridBounds; positivity [dense_grid_bump_bound_nonneg d]
  have hb (p : DenseGridParams R m) (n d : ℕ) (hd : d≤M+10) (z : Phase) :
      ‖iteratedFDeriv ℝ d (b p n : Phase→ℝ) z‖ ≤ finiteGridBounds d := by
    let f (j : ℕ) := denseClippedGridBlock R (m j) (by have := hm' j; omega) (a j) (p j)
    let W (j : ℕ) := 2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)
    have hz := BoundedContinuousFunction.norm_coe_le_norm (dense_profile_jets (b p n) d) z
    refine hz.trans ?_
    change ‖dense_profile_jet_hom d (∑ j∈Finset.range n,f j)‖≤_
    rw [map_sum]
    refine ((norm_sum_le (Finset.range n) (fun j=>dense_profile_jet_hom d (f j))).trans (Finset.sum_le_sum (g:=W) fun j _=>?_)).trans ?_
    · exact dense_clipped_grid_jet R (m j) (by have := hm' j; omega) (ha j).le (p j) d
    · have hh : Summable W := finite_dyadic_amplitudes_summable M m hm d hd
      exact (hh.sum_le_tsum (Finset.range n) (fun j _=>(show 0≤W j by unfold W; positivity [ha j,dense_grid_bump_bound_nonneg d]))).trans (finite_dyadic_envelope_sum M m hm d hd)
  refine ⟨?_,?_⟩
  · intro p n
    refine ⟨hM,le_rfl,by positivity,le_rfl,hC,(b p n).2.1.of_le (by simp),fun i=>Fin.elim0 i,hb p n,?_⟩
    intro d hd z
    simp only [Fin.sum_univ_zero]
    exact mul_nonneg (hC d) (by positivity)
  · intro j n hj bg ell v h
    refine ⟨⟨hM,hm' j,ha j,le_rfl,hC,v.2.1.of_le (by simp),
      fun i=>(bumpAt_contDiff _ _).of_le (by simp),hb _ _,?_⟩,?_⟩
    · intro d hd z
      have hb := (dense_grid_bump_jets d).choose_spec.2 (R:=R)
        (show 0 < m j from zero_lt_two.trans_le (hm' j)) d le_rfl z
      exact (show _ ≤ denseGridBumpBound d*(m j:ℝ)^(3+d) from hb).trans
        (mul_le_mul_of_nonneg_right (by unfold finiteGridBounds; linarith [dense_grid_bump_bound_nonneg d]) (by positivity))
    · intro L η hη
      let q (p : ParameterSpace ell) : DenseGridParams R m := infoGram_patch_block j (bg,p)
      let f (p : ParameterSpace ell) (l : ℕ) :=
        denseClippedGridBlock R (m l) (by have := hm' l; omega) (a l) (q p l)
      have he (p : ParameterSpace ell) : b (q p) n=∑ l∈Finset.range n,f p l := rfl
      have hMem : j∈Finset.range n := Finset.mem_range.mpr hj
      have hEq : b (q η) n = v+denseActiveBumpSum R (m j) (by have := hm' j; omega) η := by
        have hE : ∑ l∈(Finset.range n).erase j,f η l=∑ l∈(Finset.range n).erase j,f 0 l := by
          apply Finset.sum_congr rfl
          intro l hl
          have hlj := (Finset.mem_erase.mp hl).1
          simp [f,q,infoGram_patch_block,hlj]
        have hja : f η j=denseActiveBumpSum R (m j) (by have := hm' j; omega) η := by
          simp only [f,q,infoGram_patch_block,dif_pos rfl]
          exact dense_clipped_grid_block_agree R (m j) _ (a j) η hη
        have hjz : f 0 j=0 := by
          have hz : (0:ParameterSpace ell)∈doubledParameterBox (a j) ell := by
            intro i
            change |(0:ℝ)|≤2*a j
            simp [ha j |>.le]
          simpa [f,q,infoGram_patch_block,denseActiveBumpSum] using
            (dense_clipped_grid_block_agree R (m j) (by have := hm' j; omega) (a j) (0:ParameterSpace ell) hz)
        change b (q η) n=b (q 0) n+_
        rw [he,he,←Finset.sum_erase_add _ _ hMem,←Finset.sum_erase_add _ _ hMem,hE,hja,hjz,add_zero]
      have hf (z : Phase) : (b (q η) n : Phase→ℝ) z=(v : Phase→ℝ) z+∑ i,η i*h i z := by
        have hsum (I : Finset (Fin ell)) :
            (↑(∑ i∈I,η i • denseGridBumpProfile (m j) (by have := hm' j; omega) (tbCen R (m j) i)) : Phase→ℝ) z =
              ∑ i∈I,η i*h i z := by
          induction I using Finset.induction_on with
          | empty=>rfl
          | @insert i I hi ih =>
            rw [Finset.sum_insert hi,Finset.sum_insert hi]
            change η i*h i z+
              (↑(∑ i∈I,η i • denseGridBumpProfile (m j) (by have := hm' j; omega) (tbCen R (m j) i)) : Phase→ℝ) z=_
            rw [ih]
        rw [hEq]
        exact congrArg (fun x : ℝ=>(v : Phase→ℝ) z+x) (hsum Finset.univ)
      have hW : w1PerturbWeight L v h η =
          w1PerturbWeight L (b (q η) n) (fun _ _=>0) (0:ParameterSpace 0) := by
        funext z
        unfold w1PerturbWeight
        rw [hf,Fin.sum_univ_zero,add_zero]
        congr 1
        ring
      unfold w1PerturbDatum
      rw [hW]

end RieszChaos.ProofsB
