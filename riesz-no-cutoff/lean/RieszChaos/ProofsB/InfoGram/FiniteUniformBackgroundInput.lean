module

public import RieszChaos.ProofsB.InfoGram.FiniteAmplitudeEnvelope
public import RieszChaos.ProofsB.InfoGram.FiniteDyadicAmplitudes
public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundInput

/-! # Uniform perturbation budgets independent of the short-time mesh choice -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

noncomputable def finiteGridBounds (d : ℕ) : ℝ := 2*denseGridBumpBound d

theorem finite_dyadic_background_input (M : ℕ) (hM : 6≤M) (R : ℝ)
    (m : ℕ→ℕ) (hm : ∀ j,2^(j+1)≤m j) :
    let hm' (j : ℕ) : 2≤m j := (Nat.pow_le_pow_right (by norm_num) (show 1≤j+1 by omega)).trans (hm j)
    let a (j : ℕ) := (m j:ℝ)^(-(M+25:ℝ))
    (∀ p,W1PerturbInput M 2 0 ((2:ℝ)^(-(M+25:ℝ))) finiteGridBounds
      (finiteGridBackground R m hm' a p) (fun _ _=>0)) ∧
    ∀ (j : ℕ) (bg : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (m l.1)})),
      let ell := Fintype.card {z // z∈tbCentres R (m j)}
      let g := finiteGridBackgroundExcept R m hm' a j bg
      let h (i : Fin ell) := bumpAt (m j) (tbCen R (m j) i)
      W1PerturbInput M (m j) ell (a j) finiteGridBounds g h ∧
      ∀ (L : ℝ) (η : ParameterSpace ell),η∈doubledParameterBox (a j) ell →
        w1PerturbDatum L g h η=
          w1PerturbDatum L (finiteGridBackground R m hm' a (infoGram_patch_block j (bg,η)))
            (fun _ _=>0) (0:ParameterSpace 0) := by
  intro hm' a
  have ha (j : ℕ) : 0<a j := by
    have h : 0<(m j:ℝ) := by exact_mod_cast (show 0<m j from zero_lt_two.trans_le (hm' j))
    unfold a
    positivity
  have hSum : ∀ d≤M+10,Summable (fun j=>2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)) :=
    finite_dyadic_amplitudes_summable M m hm
  obtain ⟨hB,hA,hF,hSplit⟩ := finite_grid_background_series (M+10) R m hm' a
    (fun j=>(ha j).le) hSum
  have hb (d : ℕ) (hd : d≤M+10) := finite_dyadic_envelope_sum M m hm d hd
  have hc (j : ℕ) : 0≤finiteGridBounds j := by unfold finiteGridBounds; positivity [dense_grid_bump_bound_nonneg j]
  refine ⟨?_,?_⟩
  · intro p
    refine ⟨hM,le_rfl,by positivity,le_rfl,hc,(hA p).1,fun i=>Fin.elim0 i,?_,?_⟩
    · intro d hd z
      exact ((hA p).2 d hd z).trans (hb d hd)
    · intro d hd z
      simp only [Fin.sum_univ_zero]
      exact mul_nonneg (hc d) (by positivity)
  · intro j bg ell g h
    refine ⟨⟨hM,hm' j,ha j,le_rfl,hc,(hF j bg).1,
      fun i=>(bumpAt_contDiff _ _).of_le (by simp),?_,?_⟩,?_⟩
    · intro d hd z
      exact ((hF j bg).2 d hd z).trans (hb d hd)
    · intro d hd z
      have hb := (dense_grid_bump_jets d).choose_spec.2 (R:=R)
        (show 0<m j from zero_lt_two.trans_le (hm' j)) d le_rfl z
      exact (show _ ≤ denseGridBumpBound d*(m j:ℝ)^(3+d) from hb).trans
        (mul_le_mul_of_nonneg_right (by unfold finiteGridBounds; linarith [dense_grid_bump_bound_nonneg d]) (by positivity))
    · intro L η hη
      have he := hSplit j bg η hη
      have hW : w1PerturbWeight L g h η =
          w1PerturbWeight L (finiteGridBackground R m hm' a (infoGram_patch_block j (bg,η)))
            (fun _ _=>0) (0:ParameterSpace 0) := by
        funext z
        unfold w1PerturbWeight
        rw [he,Fin.sum_univ_zero,add_zero]
        congr 1
        change -japaneseBracket z+Real.sin (L*(velocity z) 0)+g z+(∑ i,η i*h i z)=_
        ring
      unfold w1PerturbDatum
      rw [hW]

end RieszChaos.ProofsB
