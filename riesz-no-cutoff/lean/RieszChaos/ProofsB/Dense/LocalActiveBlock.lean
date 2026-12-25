module

public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # Every active block has a genuine uniform Picard input -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

set_option maxHeartbeats 650000 in
/-- Freezing all other blocks of the true infinite perturbation series
leaves a background in the same original open ball. On the entire
doubled parameter cube the profile is exactly the required active
regularity family, with no surrogate normalization. -/
theorem dense_local_active_block {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (hA : 0≤A) (hD : 31≤D) (j : ℕ)
    (b : (l : {l : ℕ // l≠j}) → ParameterSpace (Fintype.card {x // x∈tbCentres R (G.m l.1)})) :
    let m := G.m j
    let a := G.a j
    let n := Fintype.card {x // x∈tbCentres R m}
    let bumps := fun i : Fin n => bumpAt m (tbCen R m i)
    ∃ w : CbSmoothProfile, w∈profileOA A ∧
      W1PerturbInput 6 m n a (denseActivePicardBounds A) (densePicardBackground w) bumps ∧
      ∀ η∈doubledParameterBox a n,
        w1PerturbDatum 1 (densePicardBackground w) bumps η =
          normalizedExpDensity (u+G.perturb (infoGram_patch_block j (b,η))) := by
  classical
  dsimp only
  have hD0 : 0≤D := by linarith
  have hm1 (j : ℕ) : 1≤G.m j := (by omega : 1≤2).trans (G.hm j)
  have hmp (j : ℕ) : (1:ℝ)≤G.m j := by exact_mod_cast hm1 j
  have hsm (j : ℕ) : G.a j≤(G.m j:ℝ)^(-(D+j)) :=
    (G.asmall j).trans (Real.rpow_le_rpow_of_exponent_le (hmp j) (by linarith))
  let W : CbSmoothProfile := ∑' l : {l : ℕ // l≠j},
    denseClippedGridBlock R (G.m l.1) (hm1 l.1) (G.a l.1) (b l)
  have he (η : ParameterSpace (Fintype.card {x // x∈tbCentres R (G.m j)}))
      (hη : η∈doubledParameterBox (G.a j) _) :
      G.perturb (infoGram_patch_block j (b,η)) =
        W+denseActiveBumpSum R (G.m j) (hm1 j) η := by
    rw [G.perturb_eq]
    exact dense_grid_series_active R G.m G.hm G.a (fun i=>(G.apos i).le) hD0 hsm j b η hη
  have hz : (0:ParameterSpace (Fintype.card {x // x∈tbCentres R (G.m j)})) ∈
      doubledParameterBox (G.a j) _ := by
    intro i
    change |(0:ℝ)|≤2*G.a j
    rw [abs_zero]
    positivity [G.apos j]
  have hw : u+W∈profileOA A := by
    have h0 := he 0 hz
    have hs : denseActiveBumpSum R (G.m j) (hm1 j) 0=0 := by
      simp [denseActiveBumpSum]
    rw [hs,add_zero] at h0
    rw [← h0]
    exact G.stays _ (G.perturb_mem _)
  refine ⟨u+W,hw,?_,?_⟩
  · have hw' : u+W∈profileOA (A+1) :=
      (show cbNorm16 (u+W)<A from hw).trans (by linarith)
    exact dense_active_picard_input hA hw' (G.hm j) (G.apos j)
      ((G.asmall j).trans (Real.rpow_le_rpow_of_exponent_le (hmp j)
        (by linarith [Nat.cast_nonneg (α:=ℝ) j])))
  · intro η hη
    rw [dense_active_picard_initial (u+W) R (G.m j) (hm1 j) η,he η hη,add_assoc]

end RieszChaos.ProofsB
