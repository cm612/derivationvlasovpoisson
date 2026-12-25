module
public import RieszChaos.ProofsB.InfoData.PerturbReserveBox
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter Finset
open scoped ContDiff Topology

/-- Smooth map into a convex parameter neighbourhood, equal to the
identity near a prescribed point; all positive jets are bounded. This
map is used only to establish local flow regularity, not to price
the actual derivatives (so its constants need not be dimension-free). -/
theorem w1_parameter_saturation (ell k : ℕ) (s : Set (ParameterSpace ell))
    (hs : IsOpen s) (hcv : Convex ℝ s) (p : ParameterSpace ell) (hp : p∈s) :
    ∃ σ : ParameterSpace ell→ParameterSpace ell,
      (∀ q,σ q∈s) ∧ ContDiff ℝ k σ ∧
      (σ =ᶠ[𝓝 p] id) ∧
      ∃ R : ℝ,∀ j≤k,1≤j→∀ q,‖iteratedFDeriv ℝ j σ q‖≤R := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hp)
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  have hsupport : tsupport (χ : ParameterSpace ell→ℝ)⊆s := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hball
  let q : ParameterSpace ell→ParameterSpace ell := fun x=>χ x • (x-p)
  let σ := fun x=>p+q x
  have hχ : ContDiff ℝ k (χ : ParameterSpace ell→ℝ) := χ.contDiff
  have hqc : ContDiff ℝ k q := hχ.smul (contDiff_id.sub contDiff_const)
  have hσc : ContDiff ℝ k σ := contDiff_const.add hqc
  have hqcomp : HasCompactSupport q := χ.hasCompactSupport.smul_right
  refine ⟨σ,?_,hσc,?_,?_⟩
  · intro x
    by_cases hx : χ x=0
    · simpa [σ,q,hx] using hp
    have hx' : x∈s := hsupport (subset_tsupport _ (show x∈Function.support (χ : ParameterSpace ell→ℝ) from hx))
    have hc0 : 0≤χ x := χ.nonneg
    have hc1 : χ x≤1 := χ.le_one
    have H := hcv hp hx' (sub_nonneg.mpr hc1) hc0 (by ring : (1-χ x)+χ x=1)
    have he : σ x=(1-χ x) • p+χ x • x := by unfold σ q; module
    rwa [he]
  · have hnear : closedBall p χ.rIn∈𝓝 p := closedBall_mem_nhds p χ.rIn_pos
    filter_upwards [hnear] with x hx
    have hc := χ.one_of_mem_closedBall hx
    simp [σ,q,hc]
  · have H (j : ℕ) (hj : j≤k) : ∃ R : ℝ,0≤R ∧ ∀ x,‖iteratedFDeriv ℝ j q x‖≤R := by
      have hcc : Continuous (iteratedFDeriv ℝ j q) := hqc.continuous_iteratedFDeriv (by exact_mod_cast hj)
      have hcpt := hqcomp.iteratedFDeriv (𝕜:=ℝ) j
      obtain ⟨R,hR⟩ := hcpt.isCompact.exists_bound_of_continuousOn hcc.continuousOn
      refine ⟨max R 0,le_max_right _ _,fun x=>?_⟩
      by_cases hx : x∈tsupport (iteratedFDeriv ℝ j q)
      · exact (hR x hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
        exact le_max_right _ _
    choose R hR hRbd using H
    let D := ∑ j∈Finset.range (k+1),max (if hj : j≤k then R j hj else 0) 0
    refine ⟨D,?_⟩
    intro j hj h1 x
    unfold σ
    rw [show (fun x=>p+q x)=(fun x=>q x+p) by funext x; exact add_comm _ _,iteratedFDeriv_add_const_apply h1 p]
    exact (hRbd j hj x).trans (by
      have H := Finset.single_le_sum (f:=fun j=>max (if hj : j≤k then R j hj else 0) 0)
        (fun j _=>le_max_right _ _) (Finset.mem_range.mpr (by omega : j<k+1))
      simp only [dif_pos hj] at H
      exact (le_max_left _ _).trans H)

end RieszChaos.ProofsB
