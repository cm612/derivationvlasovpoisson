module
public import ChaosF.Section4.Proofs.ContactActivation

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Topology MeasureTheory Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

theorem contact_weighted_path_deriv (θ : ℝ→ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (γ : Pos→ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (X V : ℝ→Pos) (A : Pos)
    (u r t : ℝ) (y : Pos) (hx : HasDerivAt X (V u) u) (hv : HasDerivAt V A u) :
    HasDerivAt (fun w=>θ w*contact_factor γ r t y w (X w,V w))
      (Work.Ag (fun w z=>θ w*contact_factor γ r t y w z) u (X u) (V u) A +
        deriv θ u*contact_factor γ r t y u (X u,V u)) u := by
  have h := contact_factor_path_deriv γ hγ X V A u r t y hx hv
  change HasDerivAt (fun w=>contact_factor γ r t y w (X w,V w))
    (Work.Ag (contact_factor γ r t y) u (X u) (V u) A) u at h
  have hθ' := ((hθ.differentiable (by simp)) u).hasDerivAt
  rw [contact_Ag_time_mul θ (contact_factor γ r t y)]
  convert hθ'.mul h using 1 <;> simp [smul_eq_mul,add_comm,mul_comm]

theorem contact_weighted_ftc (θ : ℝ→ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (γ : Pos→ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (X V A : ℝ→Pos) (r t p q tf : ℝ) (y : Pos)
    (hp : 0≤p) (hpq : p≤q) (hq : q≤tf)
    (hX : ∀ w∈Icc 0 tf,HasDerivWithinAt X (V w) (Icc 0 tf) w)
    (hV : ∀ w∈Icc 0 tf,HasDerivWithinAt V (A w) (Icc 0 tf) w)
    (hA : ContinuousOn A (Icc 0 tf)) :
    θ q*contact_factor γ r t y q (X q,V q)-θ p*contact_factor γ r t y p (X p,V p) =
      ∫ u in p..q,Work.Ag (fun w z=>θ w*contact_factor γ r t y w z) u (X u) (V u) (A u)
        +deriv θ u*contact_factor γ r t y u (X u,V u) := by
  have hx : ContinuousOn X (Icc 0 tf) := fun w hw=>(hX w hw).continuousWithinAt
  have hv : ContinuousOn V (Icc 0 tf) := fun w hw=>(hV w hw).continuousWithinAt
  have hpath : ContinuousOn (fun w=>(w,(X w,V w))) (Icc 0 tf) :=
    continuousOn_id.prodMk (hx.prodMk hv)
  let F : ℝ×Phase→ℝ := fun p=>contact_factor γ r t y p.1 p.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contact_factor_smooth γ hγ r t y
  have hF' : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ×Phase=>θ p.1*F p) :=
    (hθ.comp contDiff_fst).mul hF
  have hsub : Icc p q⊆Icc 0 tf := fun w hw=>⟨hp.trans hw.1,hw.2.trans hq⟩
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun w=>θ w*contact_factor γ r t y w (X w,V w))
    (f':=fun u=>Work.Ag (fun w z=>θ w*contact_factor γ r t y w z) u (X u) (V u) (A u)
      +deriv θ u*contact_factor γ r t y u (X u,V u)) hpq ?_ ?_ ?_).symm
  · exact (hF'.continuous.comp_continuousOn hpath).mono hsub
  · intro w hw
    have hw' := hsub (Ioo_subset_Icc_self hw)
    have hN : Icc 0 tf ∈ 𝓝 w := Icc_mem_nhds (hp.trans_lt hw.1) (hw.2.trans_le hq)
    exact contact_weighted_path_deriv θ hθ γ hγ X V (A w) w r t y
      ((hX w hw').hasDerivAt hN) ((hV w hw').hasDerivAt hN)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    have h1 := contact_Ag_along_continuous (fun p : ℝ×Phase=>θ p.1*F p) hF' X V A (Icc 0 tf) hx hv hA
    have h2 : ContinuousOn (fun w=>deriv θ w * F (w,(X w,V w))) (Icc 0 tf) :=
      (hθ.continuous_deriv (by simp)).continuousOn.mul (hF.continuous.comp_continuousOn hpath)
    exact (h1.add h2).mono hsub

theorem contact_windows_integral {ι κ : Type*} [Fintype ι] (U : Finset κ)
    (s t : ι→ℝ) (f : ι→κ→ℝ→ℝ) (tf : ℝ) (htf : 0≤tf)
    (hwin : ∀ j,0≤s j ∧ s j≤t j ∧ t j≤tf)
    (hc : ∀ j,∀ i∈U,ContinuousOn (f j i) (Icc 0 tf)) :
    ∑ j : ι,∑ i∈U,∫ u in s j..t j,f j i u =
      ∫ u in (0:ℝ)..tf,∑ i∈U,∑ j : ι,(Ico (s j) (t j)).indicator (f j i) u := by
  have hint (j : ι) (i : κ) (hi : i∈U) : IntervalIntegrable ((Ico (s j) (t j)).indicator (f j i)) volume 0 tf :=
    contact_window_integrable _ htf (hc j i hi)
  have hSum (j : ι) : IntervalIntegrable (fun u=>∑ i∈U,(Ico (s j) (t j)).indicator (f j i) u) volume 0 tf := by
    convert IntervalIntegrable.sum U (fun i hi=>hint j i hi) using 1
    funext u; simp
  calc
    _ = ∑ j : ι,∑ i∈U,∫ u in (0:ℝ)..tf,(Ico (s j) (t j)).indicator (f j i) u := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      exact (contact_window_integral _ (hwin j).1 (hwin j).2.1 (hwin j).2.2).symm
    _ = ∑ j : ι,∫ u in (0:ℝ)..tf,∑ i∈U,(Ico (s j) (t j)).indicator (f j i) u := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (intervalIntegral.integral_finsetSum (fun i hi=>hint j i hi)).symm
    _ = ∫ u in (0:ℝ)..tf,∑ j : ι,∑ i∈U,(Ico (s j) (t j)).indicator (f j i) u :=
      (intervalIntegral.integral_finsetSum (fun j hj=>hSum j)).symm
    _ = _ := by apply intervalIntegral.integral_congr; intro u hu; exact Finset.sum_comm

end ChaosF.Proofs
