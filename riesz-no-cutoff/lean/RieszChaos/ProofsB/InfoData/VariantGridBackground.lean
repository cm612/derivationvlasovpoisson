module
public import RieszChaos.ProofsB.InfoData.VariantCommonBackgroundUniform
public import RieszChaos.ProofsB.Dense.GridBumpJets

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric

noncomputable def w1VariantGridBump (m : ℕ) (z : Phase) : BoundedContinuousFunction Phase ℝ := by
  let C := Classical.choose (bumpAt_isSmoothBounded m z).bounded
  have hb := (Classical.choose_spec (bumpAt_isSmoothBounded m z).bounded).2
  exact BoundedContinuousFunction.mkOfBound ⟨bumpAt m z,(bumpAt_contDiff m z).continuous⟩ (2*C) (fun x y=>by
    have H := norm_sub_le (bumpAt m z x) (bumpAt m z y)
    rw [dist_eq_norm]
    change ‖bumpAt m z x-bumpAt m z y‖ ≤ 2*C
    refine H.trans ?_
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (hb x) (hb y)).trans_eq (by unfold C; ring))

theorem w1_variant_grid_bump_eq (m : ℕ) (z : Phase) :
    (w1VariantGridBump m z : Phase→ℝ)=bumpAt m z := rfl

/-- The entire dyadic lattice ensemble has one derivative budget,
chosen before the common compact radius. -/
theorem w1_variant_grid_background (M : ℕ) (hM : 6≤M)
    (m : ℕ→ℕ) (hm : ∀ j,2^(j+1)≤m j) :
    ∃ C' : ℕ→ℝ,(∀ i,0≤C' i) ∧ ∀ R : ℝ,0≤R→
      let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (m j)}
      let a (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
      let h (j : ℕ) (i : Fin (ell j)) := w1VariantGridBump (m j) (tbCen R (m j) i)
      Continuous (w1VariantSeries (fun j=>a j/2) h) ∧
      (∀ j,(ell j:ℝ)≤(2*R+5)^6*(m j:ℝ)^6) ∧
      ∀ j,∀ p : (k : {k : ℕ // k≠j})→ParameterSpace (ell k.1),
      ∃ B : Phase→ℝ,
        W1PerturbInput M (m j) (ell j) (a j) C' B (fun i=>bumpAt (m j) (tbCen R (m j) i)) ∧
        ∀ η∈doubledParameterBox (a j/2) (ell j),∀ z,
          w1VariantSeries (fun k=>a k/2) h (infoGram_patch_block j (p,η)) z =
          B z+∑ i,η i*bumpAt (m j) (tbCen R (m j) i) z := by
  obtain ⟨C,hC,HB⟩ := dense_grid_bump_jets (M+10)
  let b (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
  have hm2 (j : ℕ) : 2≤m j := by
    have hpow : 2 ≤ (2:ℕ)^(j+1) := by rw [pow_succ]; have H : 1≤(2:ℕ)^j := one_le_pow₀ (by decide); omega
    exact hpow.trans (hm j)
  have ha (j : ℕ) : 0<b j := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<m j by have:=hm2 j; omega)) _
  have hs := w1_variant_geometric_background M (fun _=>C) (fun _=>hC) m b hm (fun j=>(ha j).le) (fun _=>le_rfl)
  let C' (r : ℕ) := C+∑' j,b j*(C*(m j:ℝ)^(3+r))
  have hC' (r : ℕ) : 0≤C' r := by
    unfold C'
    exact add_nonneg hC (tsum_nonneg fun j=>mul_nonneg (ha j).le (mul_nonneg hC (by positivity)))
  refine ⟨C',hC',?_⟩
  intro R hR ell a h
  have hreg (j : ℕ) (i : Fin (ell j)) : ContDiff ℝ (M+10:ℕ) (h j i : Phase→ℝ) := by
    unfold h
    rw [w1_variant_grid_bump_eq]
    exact (bumpAt_contDiff _ _).of_le (by simp)
  have hb (j r : ℕ) (hr : r≤M+10) (z : Phase) :
      ∑ i,‖iteratedFDeriv ℝ r (h j i : Phase→ℝ) z‖≤C*(m j:ℝ)^(3+r) := by
    have H := HB (R:=R) (m:=m j) (show 0<m j by have:=hm2 j; omega) r hr z
    simpa only [h,w1_variant_grid_bump_eq] using H
  obtain ⟨_,hc,H⟩ := w1_variant_common_background_uniform M hM m ell a (fun _=>C) h hm2 ha
    (fun _=>le_rfl) (fun _=>hC) hreg hb hs
  refine ⟨hc,?_ ,?_⟩
  · intro j
    rw [card_tbCen]
    exact tb_centres_card hR (by have:=hm2 j; omega)
  · intro j p
    obtain ⟨B,hB,hEq⟩ := H j p
    refine ⟨B,?_,?_⟩
    · simpa only [h,w1_variant_grid_bump_eq] using hB
    · simpa only [h,w1_variant_grid_bump_eq] using hEq

end RieszChaos.ProofsB
