module

public import RieszChaos.ProofsB.Dense.ContinuousGridSeries
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Finite-rank clipped perturbations with an exact active block -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology
open scoped ContDiff

noncomputable def finiteGridBackground (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (p : DenseGridParams R m) (z : Phase) : ℝ :=
  ∑' j,(denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) (p j) : Phase→ℝ) z

noncomputable def finiteGridBackgroundExcept (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (j₀ : ℕ) (p : (j : {j : ℕ // j≠j₀})→ParameterSpace (Fintype.card {x // x∈tbCentres R (m j.1)}))
    (z : Phase) : ℝ :=
  ∑' j : {j : ℕ // j≠j₀},
    (denseClippedGridBlock R (m j.1) (by have := hm j.1; omega) (a j.1) (p j) : Phase→ℝ) z

set_option maxHeartbeats 1200000 in
theorem finite_grid_background_series (D : ℕ) (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (ha : ∀ j,0≤a j)
    (hSum : ∀ d≤D,Summable (fun j=>2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d))) :
    let B (d : ℕ) := ∑' j,2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)
    (∀ d,0≤B d) ∧
    (∀ p,ContDiff ℝ (D:ℕ∞) (finiteGridBackground R m hm a p) ∧
      ∀ d≤D,∀ z,‖iteratedFDeriv ℝ d (finiteGridBackground R m hm a p) z‖≤B d) ∧
    (∀ j₀ p,ContDiff ℝ (D:ℕ∞) (finiteGridBackgroundExcept R m hm a j₀ p) ∧
      ∀ d≤D,∀ z,‖iteratedFDeriv ℝ d (finiteGridBackgroundExcept R m hm a j₀ p) z‖≤B d) ∧
    (∀ j₀ p η,η∈doubledParameterBox (a j₀) (Fintype.card {x // x∈tbCentres R (m j₀)}) →
      finiteGridBackground R m hm a (infoGram_patch_block j₀ (p,η)) =
        fun z=>finiteGridBackgroundExcept R m hm a j₀ p z+
          ∑ i,η i*bumpAt (m j₀) (tbCen R (m j₀) i) z) := by
  intro B
  let W (d j : ℕ) := 2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)
  have hW (d j : ℕ) : 0≤W d j := by unfold W; positivity [ha j,dense_grid_bump_bound_nonneg d]
  let C (j : ℕ) (η : ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)})) :=
    denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) η
  have hJet (d j : ℕ) (η : ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)})) (z : Phase) :
      ‖iteratedFDeriv ℝ d (C j η : Phase→ℝ) z‖≤W d j :=
    (BoundedContinuousFunction.norm_coe_le_norm (dense_profile_jets (C j η) d) z).trans (dense_clipped_grid_jet
      R (m j) (by have := hm j; omega) (ha j) η d)
  refine ⟨fun d=>tsum_nonneg (hW d),?_,?_,?_⟩
  · intro p
    let f (j : ℕ) := (C j (p j):Phase→ℝ)
    have hcd (j : ℕ) : ContDiff ℝ (D:ℕ∞) (f j) := (C j (p j)).2.1.of_le (by simp)
    have hs (d : ℕ) (hd : (d:ℕ∞)≤D) := hSum d (by exact_mod_cast hd)
    have hb (d j : ℕ) (z : Phase) (_ : (d:ℕ∞)≤D) := hJet d j (p j) z
    refine ⟨contDiff_tsum hcd hs hb,?_⟩
    intro d hd z
    change ‖iteratedFDeriv ℝ d (fun z=>∑' j,f j z) z‖≤B d
    rw [iteratedFDeriv_tsum_apply hcd hs hb (by exact_mod_cast hd)]
    exact norm_tsum_le_tsum_norm ((hSum d hd).of_nonneg_of_le
      (fun _=>norm_nonneg _) (fun j=>hJet d j (p j) z)) |>.trans
      (Summable.tsum_le_tsum (fun j=>hJet d j (p j) z)
        ((hSum d hd).of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>hJet d j (p j) z)) (hSum d hd))
  · intro j₀ p
    let f (j : {j : ℕ // j≠j₀}) := (C j.1 (p j):Phase→ℝ)
    have hcd (j : {j : ℕ // j≠j₀}) : ContDiff ℝ (D:ℕ∞) (f j) := (C j.1 (p j)).2.1.of_le (by simp)
    have hs (d : ℕ) (hd : (d:ℕ∞)≤D) : Summable (fun j : {j : ℕ // j≠j₀}=>W d j.1) :=
      (hSum d (by exact_mod_cast hd)).subtype _
    have hb (d : ℕ) (j : {j : ℕ // j≠j₀}) (z : Phase) (_ : (d:ℕ∞)≤D) := hJet d j.1 (p j) z
    refine ⟨contDiff_tsum hcd hs hb,?_⟩
    intro d hd z
    change ‖iteratedFDeriv ℝ d (fun z=>∑' j,f j z) z‖≤B d
    rw [iteratedFDeriv_tsum_apply hcd hs hb (by exact_mod_cast hd)]
    have hd' : (d:ℕ∞)≤D := by exact_mod_cast hd
    have H : Summable (fun j : {j : ℕ // j≠j₀}=>‖iteratedFDeriv ℝ d (f j) z‖) :=
      (hs d hd').of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>hb d j z hd')
    refine (norm_tsum_le_tsum_norm H).trans ((H.tsum_le_tsum (fun j=>hb d j z hd')
      (hs d hd')).trans ?_)
    exact (hs d hd').tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _=>hW d _) (fun _=>le_rfl) (hSum d hd)
  · intro j₀ p η hη
    funext z
    let q : DenseGridParams R m := infoGram_patch_block j₀ (p,η)
    let f (j : ℕ) := (C j (q j):Phase→ℝ) z
    have hnorm (j : ℕ) : ‖f j‖≤W 0 j := by simpa only [norm_iteratedFDeriv_zero] using hJet 0 j (q j) z
    have hf : Summable f := ((hSum 0 (Nat.zero_le D)).of_nonneg_of_le (fun _=>norm_nonneg _) hnorm).of_norm
    have he (j : {j : ℕ // j≠j₀}) : f j.1=(C j.1 (p j):Phase→ℝ) z := by simp [f,q,infoGram_patch_block,j.2]
    have hterm : f j₀=∑ i,η i*bumpAt (m j₀) (tbCen R (m j₀) i) z := by
      dsimp only [f,q,infoGram_patch_block,C]
      rw [dif_pos rfl,dense_clipped_grid_block_agree R (m j₀) _ (a j₀) η hη]
      unfold denseActiveBumpSum
      have H (I : Finset (Fin (Fintype.card {x // x∈tbCentres R (m j₀)}))) :
          (↑(∑ i∈I,η i • denseGridBumpProfile (m j₀) (by have := hm j₀; omega) (tbCen R (m j₀) i)) : Phase→ℝ) z =
            ∑ i∈I,η i*bumpAt (m j₀) (tbCen R (m j₀) i) z := by
        induction I using Finset.induction_on with
        | empty => rfl
        | @insert i I hi ih =>
          rw [Finset.sum_insert hi,Finset.sum_insert hi]
          change η i*bumpAt (m j₀) (tbCen R (m j₀) i) z +
            (↑(∑ i∈I,η i • denseGridBumpProfile (m j₀) (by have := hm j₀; omega) (tbCen R (m j₀) i)) : Phase→ℝ) z=_
          rw [ih]
      exact H Finset.univ
    classical
    have Hsplit := hf.sum_add_tsum_compl (s:=({j₀}:Finset ℕ))
    simp only [Finset.sum_singleton,Finset.mem_singleton] at Hsplit
    let e : ((↑({j₀}:Finset ℕ):Set ℕ)ᶜ : Set ℕ) ≃ {j : ℕ // j≠j₀} :=
      Equiv.subtypeEquivRight (fun j=>by simp)
    change (∑' j,f j)=finiteGridBackgroundExcept R m hm a j₀ p z+_
    calc
      _ = f j₀+(∑' j : {j : ℕ // j≠j₀},f j) := by
        rw [←Hsplit]
        congr 1
        exact e.tsum_eq (fun j : {j : ℕ // j≠j₀}=>f j)
      _ = _ := by
        rw [hterm,add_comm]
        exact congrArg (fun y : ℝ=>y+_) (tsum_congr he)

end RieszChaos.ProofsB
