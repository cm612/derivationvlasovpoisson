module

public import RieszChaos.ProofsB.Dense.GridAmplitudeSeries
public import RieszChaos.ProofsB.InfoGram.ProductBlocks

/-! # One total smooth perturbation series and its exact active blocks -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology

abbrev DenseGridParams (R : ℝ) (m : ℕ→ℕ) :=
  (j : ℕ)→ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)})

noncomputable def denseGridSeries (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (p : DenseGridParams R m) : CbSmoothProfile :=
  ∑' j,denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) (p j)

theorem dense_grid_series_jet_summable (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (ha0 : ∀ j,0≤a j) {D : ℝ} (hD : 0≤D)
    (ha : ∀ j,a j≤(m j:ℝ)^(-(D+j))) (d : ℕ) :
    Summable (fun j=>2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d)) := by
  have H := (dense_grid_amplitude_summable m a hm ha0 hD ha d).mul_left (2*denseGridBumpBound d)
  convert H using 1
  funext j
  ring

theorem dense_grid_series_continuous (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (ha0 : ∀ j,0≤a j) {D : ℝ} (hD : 0≤D)
    (ha : ∀ j,a j≤(m j:ℝ)^(-(D+j))) :
    Continuous (denseGridSeries R m hm a) := by
  unfold denseGridSeries
  exact dense_profile_series_continuous _ _
    (fun d=>dense_grid_series_jet_summable R m hm a ha0 hD ha d)
    (fun d j p=>dense_clipped_grid_jet R (m j) (by have := hm j; omega) (ha0 j) (p j) d)
    (fun j=>(dense_clipped_grid_block_continuous R (m j) (by have := hm j; omega) (a j)).comp
      (continuous_apply j))

set_option maxHeartbeats 500000 in
theorem dense_grid_series_small_tail (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (ha0 : ∀ j,0≤a j) {D : ℝ} (hD : 0≤D)
    (ha : ∀ j,a j≤(m j:ℝ)^(-(D+j))) {V : Set CbSmoothProfile}
    (hV : IsOpen V) (h0 : (0:CbSmoothProfile)∈V) :
    ∀ᶠ n in atTop,∀ p : DenseGridParams R m,
      ∑' j,denseClippedGridBlock R (m (j+n)) (by have := hm (j+n); omega) (a (j+n)) (p (j+n)) ∈ V := by
  let f (j : ℕ) (p : DenseGridParams R m) :=
    denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) (p j)
  exact dense_profile_series_tail_neighbourhood f (fun d j=>2*a j*denseGridBumpBound d*(m j:ℝ)^(3+d))
    (fun d=>dense_grid_series_jet_summable R m hm a ha0 hD ha d)
    (fun d j p=>dense_clipped_grid_jet R (m j) (by have := hm j; omega) (ha0 j) (p j) d) V hV h0

set_option maxHeartbeats 500000 in
/-- Patch the actual active block in the infinite series. On the doubled
cube the patch is exactly affine over a smooth frozen background. -/
theorem dense_grid_series_active (R : ℝ) (m : ℕ→ℕ) (hm : ∀ j,2≤m j) (a : ℕ→ℝ)
    (ha0 : ∀ j,0≤a j) {D : ℝ} (hD : 0≤D)
    (ha : ∀ j,a j≤(m j:ℝ)^(-(D+j))) (j : ℕ)
    (b : (l : {l : ℕ // l≠j}) → ParameterSpace (Fintype.card {x // x∈tbCentres R (m l.1)}))
    (η : ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)}))
    (hη : η∈doubledParameterBox (a j) _) :
    denseGridSeries R m hm a (infoGram_patch_block j (b,η)) =
      (∑' l : {l : ℕ // l≠j},
        denseClippedGridBlock R (m l.1) (by have := hm l.1; omega) (a l.1) (b l))+
        denseActiveBumpSum R (m j) (by have := hm j; omega) η := by
  classical
  let p : DenseGridParams R m := infoGram_patch_block
    (X:=fun l=>ParameterSpace (Fintype.card {x // x∈tbCentres R (m l)})) j (b,η)
  let f (l : ℕ) := denseClippedGridBlock R (m l) (by have := hm l; omega) (a l) (p l)
  have hs : Summable f := by
    apply dense_profile_series_summable
    intro d
    exact (dense_grid_series_jet_summable R m hm a ha0 hD ha d).of_nonneg_of_le
      (fun l=>by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg)
      (fun l=>dense_clipped_grid_jet R (m l)
        (by have := hm l; omega) (ha0 l) (p l) d)
  have hsplit := hs.sum_add_tsum_compl (s := ({j} : Finset ℕ))
  simp only [Finset.sum_singleton,Finset.mem_singleton] at hsplit
  let g (l : {l : ℕ // l≠j}) :=
    denseClippedGridBlock R (m l.1) (by have := hm l.1; omega) (a l.1) (b l)
  have hg (l : {l : ℕ // l≠j}) : f l=g l := by simp only [f,p,infoGram_patch_block,dif_neg l.2,g]
  have hsum : (∑' l : {l : ℕ // l≠j},f l) = ∑' l,g l := tsum_congr hg
  have ha' : f j=denseActiveBumpSum R (m j) (by have := hm j; omega) η := by
    dsimp only [f,p,infoGram_patch_block]
    rw [dif_pos rfl]
    exact dense_clipped_grid_block_agree R (m j) (by have := hm j; omega) (a j) η hη
  change (∑' l,f l)=(∑' l,g l)+_
  calc
    _ = f j+(∑' l : {l : ℕ // l≠j},f l) := by
      rw [← hsplit]
      congr 1
      let e : ((↑({j} : Finset ℕ) : Set ℕ)ᶜ : Set ℕ) ≃ {l : ℕ // l≠j} :=
        Equiv.subtypeEquivRight (fun l=>by simp)
      exact e.tsum_eq (fun l : {l : ℕ // l≠j}=>f l)
    _ = _ := by rw [ha',hsum,add_comm]

end RieszChaos.ProofsB
