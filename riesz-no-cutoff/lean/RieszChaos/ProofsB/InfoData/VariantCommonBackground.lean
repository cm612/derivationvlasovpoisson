module
public import RieszChaos.ProofsB.InfoData.VariantCommonSeries
public import RieszChaos.ProofsB.InfoData.VariantGeometricBackground

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology

noncomputable def w1VariantFrozenParam {ell : ℕ} (a : ℝ) (p : ParameterSpace ell) : ParameterSpace ell :=
  WithLp.toLp 2 (fun i=>w1VariantClip (a/2) (p i))

theorem w1_variant_frozen_param_bound {ell : ℕ} {a : ℝ} (ha : 0≤a) (p : ParameterSpace ell) :
    ∀ i,|w1VariantFrozenParam a p i|≤a := by
  intro i
  change |max (-2*(a/2)) (min (2*(a/2)) (p i))|≤a
  exact abs_le.mpr ⟨by linarith [le_max_left (-2*(a/2)) (min (2*(a/2)) (p i))],
    max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩

/-- One continuous countable bounded perturbation gives the exact
admissible frozen backgrounds of every active block. The total clip
is wide enough to contain the posterior doubled cube, and every
frozen background retains the same finite-order derivative budget. -/
theorem w1_variant_common_background (M : ℕ) (hM : 6≤M)
    (m ell : ℕ→ℕ) (a C : ℕ→ℝ)
    (h : ∀ j,Fin (ell j)→BoundedContinuousFunction Phase ℝ)
    (hm : ∀ j,2≤m j) (ha : ∀ j,0<a j)
    (hsmall : ∀ j,a j≤(m j:ℝ)^(-(M+25:ℝ)))
    (hC : ∀ r,0≤C r)
    (hr : ∀ j i,ContDiff ℝ (M+10:ℕ) (h j i : Phase→ℝ))
    (hb : ∀ j r,r≤M+10→∀ z,∑ i,‖iteratedFDeriv ℝ r (h j i : Phase→ℝ) z‖≤C r*(m j:ℝ)^(3+r))
    (hsum : ∀ r≤M+10,Summable (fun j=>a j*(C r*(m j:ℝ)^(3+r)))) :
    ∃ C' : ℕ→ℝ,(∀ r,0≤C' r) ∧
      Continuous (w1VariantSeries (fun j=>a j/2) h) ∧
      ∀ j,∀ p : (k : {k : ℕ // k≠j})→ParameterSpace (ell k.1),
      ∃ B : Phase→ℝ,
        W1PerturbInput M (m j) (ell j) (a j) C' B (fun i=>h j i) ∧
        ∀ η∈doubledParameterBox (a j/2) (ell j),∀ z,
          w1VariantSeries (fun k=>a k/2) h (infoGram_patch_block j (p,η)) z =
          B z+∑ i,η i*h j i z := by
  let c (j : ℕ) := C 0*(m j:ℝ)^3
  have hc (j : ℕ) : 0≤c j := mul_nonneg (hC 0) (by positivity)
  have hb0 (j : ℕ) (z : Phase) : ∑ i,‖h j i z‖≤c j := by
    have H := hb j 0 (by omega) z
    simpa only [norm_iteratedFDeriv_zero,add_zero,c] using H
  have hs : Summable (fun j=>2*(a j/2)*c j) := by
    convert hsum 0 (by omega) using 1
    funext j; unfold c; rw [add_zero]; ring
  have hhalf (j : ℕ) : 0≤a j/2 := div_nonneg (ha j).le (by norm_num)
  obtain ⟨C',hC',HC⟩ := w1_variant_background_series M hM m ell a C
    (fun j i=>h j i) hm ha hsmall hC hr hb hsum
  refine ⟨C',hC',w1_variant_series_continuous _ c h hhalf hc hb0 hs,?_⟩
  intro j p
  let P (k : {k : ℕ // k≠j}) := w1VariantFrozenParam (a k.1) (p k)
  let B (z : Phase) := ∑' k : {k : ℕ // k≠j},∑ i,P k i*h k.1 i z
  refine ⟨B,HC j P (fun k=>w1_variant_frozen_param_bound (ha k.1).le (p k)),?_⟩
  intro η hη z
  have H := w1_variant_series_active (fun k=>a k/2) c h hhalf hc hb0 hs j p η hη
  change (w1VariantSeries _ h (infoGram_patch_block j (p,η))) z=_
  rw [H,BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sum_apply]
  let F (k : {k : ℕ // k≠j}) := w1VariantBlock (a k.1/2) (h k.1) (p k)
  have hsumF : Summable F := Summable.of_norm ((hs.subtype _).of_nonneg_of_le (fun k=>norm_nonneg _)
    (fun k=>w1_variant_block_bound (hhalf k.1) (hc k.1) (h k.1) (hb0 k.1) (p k)))
  have hEval := (BoundedContinuousFunction.evalCLM ℝ z).hasSum hsumF.hasSum
  have he : (∑' k,F k) z = B z := by
    change (BoundedContinuousFunction.evalCLM ℝ z) (∑' k,F k)=_
    rw [←hEval.tsum_eq]
    unfold B
    apply tsum_congr
    intro k
    change F k z=_
    simp only [F,w1VariantBlock,BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul]
    rfl
  rw [he]
  simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul]

end RieszChaos.ProofsB
