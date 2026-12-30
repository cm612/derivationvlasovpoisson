module

public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundSeries
public import RieszChaos.ProofsB.Dense.ActivePicardInput
public import RieszChaos.ProofsB.InfoData.PerturbInterface

/-! # A fixed finite-regularity ensemble supplies every W1 active chart -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

theorem finite_grid_background_input (M : ℕ) (hM : 6≤M) (R : ℝ)
    (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (ha : ∀ j,0<a j) (haSmall : ∀ j,a j ≤ (m j:ℝ)^(-(M+25:ℝ)))
    (hSum : ∀ d≤M+10,Summable (fun j=>2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d))) :
    ∃ C : ℕ→ℝ,
      (∀ p,W1PerturbInput M 2 0 ((2:ℝ)^(-(M+25:ℝ))) C
        (finiteGridBackground R m hm a p) (fun _ _=>0)) ∧
      ∀ (j : ℕ) (bg : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (m l.1)})),
      let ell := Fintype.card {z // z∈tbCentres R (m j)}
      let g := finiteGridBackgroundExcept R m hm a j bg
      let h (i : Fin ell) := bumpAt (m j) (tbCen R (m j) i)
      W1PerturbInput M (m j) ell (a j) C g h ∧
      ∀ (L : ℝ) (η : ParameterSpace ell),η∈doubledParameterBox (a j) ell →
        w1PerturbDatum L g h η=
          w1PerturbDatum L (finiteGridBackground R m hm a (infoGram_patch_block j (bg,η)))
          (fun _ _=>0) (0:ParameterSpace 0) := by
  obtain ⟨hB,hF,hExcept,hSplit⟩ := finite_grid_background_series (M+10) R m hm a
    (fun j=>(ha j).le) hSum
  let C (d : ℕ) := max (∑' j,2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)) (denseGridBumpBound d)
  have hC (d : ℕ) : 0≤C d := (hB d).trans (le_max_left _ _)
  refine ⟨C,?_,?_⟩
  · intro p
    refine ⟨hM,le_rfl,by positivity,le_rfl,hC,(hF p).1,fun i=>Fin.elim0 i,?_,?_⟩
    · intro d hd z
      exact ((hF p).2 d hd z).trans (le_max_left _ _)
    · intro d hd z
      simp only [Fin.sum_univ_zero]
      exact mul_nonneg (hC d) (by positivity)
  · intro j bg ell g h
    refine ⟨⟨hM,hm j,ha j,haSmall j,hC,(hExcept j bg).1,
      fun i=>(bumpAt_contDiff _ _).of_le (by simp),?_,?_⟩,?_⟩
    · intro d hd z
      exact ((hExcept j bg).2 d hd z).trans (le_max_left _ _)
    · intro d hd z
      have hb := (dense_grid_bump_jets d).choose_spec.2 (R:=R) (show 0<m j from zero_lt_two.trans_le (hm j)) d le_rfl z
      exact (show _ ≤ denseGridBumpBound d*(m j:ℝ)^(3+d) from hb).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · intro L η hη
      have he := hSplit j bg η hη
      have hW : w1PerturbWeight L g h η =
          w1PerturbWeight L (finiteGridBackground R m hm a (infoGram_patch_block j (bg,η)))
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
