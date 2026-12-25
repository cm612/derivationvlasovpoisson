module

public import RieszChaos.ProofsB.VariantSub.ParamDerivativeLimit

/-! # Uniform phase-jet convergence with a remaining observation parameter -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

universe u

set_option maxHeartbeats 800000 in
theorem variant_uniform_phase_rank_limit (k : ℕ) :
    ∀ {ι E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → ι → E → F) (g : ι → E → F)
    (hReg : ∀ n i,ContDiff ℝ ((k+1:ℕ):ℕ∞) (f n i))
    (B : ℕ → ℝ) (hB : ∀ j,0  ≤  B j)
    (hBound : ∀ n i j,1  ≤  j → j  ≤  k+1 → ∀ x,‖iteratedFDeriv ℝ j (f n i) x‖ ≤ B j)
    (hConv : TendstoUniformly (fun n (p : ι×E)=>f n p.1 p.2) (fun p=>g p.1 p.2) atTop),
    (∀ i,ContDiff ℝ (k:ℕ∞) (g i)) ∧
      ∀ j ≤ k,TendstoUniformly (fun n (p : ι×E)=>iteratedFDeriv ℝ j (f n p.1) p.2)
        (fun p=>iteratedFDeriv ℝ j (g p.1) p.2) atTop := by
  induction k with
  | zero =>
    intro ι E F _ _ _ _ _ f g hReg B hB hBound hConv
    refine ⟨fun i=>contDiff_zero.mpr ?_,?_⟩
    · have hCv : TendstoUniformly (fun n x=>f n i x) (g i) atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        filter_upwards [Metric.tendstoUniformly_iff.mp hConv ε hε] with n hn x
        exact hn (i,x)
      exact hCv.continuous (Filter.Eventually.of_forall fun n=>(hReg n i).continuous).frequently
    · intro j hj
      have he : j=0 := by omega
      subst j
      simp_rw [iteratedFDeriv_zero_eq_comp,Function.comp_def]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.uniformContinuous.comp_tendstoUniformly hConv
  | succ k ih =>
    intro ι E F _ _ _ _ _ f g hReg B hB hBound hConv
    have hD (n : ℕ) (i : ι) (x : E) (_ : x ∈ (univ : Set E)) : DifferentiableAt ℝ (f n i) x :=
      (hReg n i).differentiable (by norm_cast) x
    have hLip (n : ℕ) (i : ι) (x y : E) (_ : x ∈ (univ : Set E)) (_ : y ∈ (univ : Set E)) :
        ‖fderiv ℝ (f n i) y-fderiv ℝ (f n i) x‖ ≤ B 2*‖y-x‖ := by
      apply (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=fderiv ℝ (f n i)) _ _ (mem_univ x) (mem_univ y)
      · have hc₀ : ContDiff ℝ ((2:ℕ):ℕ∞) (f n i) :=
          (hReg n i).of_le (WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega)))
        have hc : ContDiff ℝ 1 (fderiv ℝ (f n i)) := hc₀.fderiv_right (by norm_num)
        exact fun z _=>hc.differentiable one_ne_zero z
      · intro z _
        rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hBound n i 2 (by omega) (by omega) z
    have hConv' : TendstoUniformlyOn (fun n (p : ι×E)=>f n p.1 p.2) (fun p=>g p.1 p.2)
        atTop ((univ : Set ι)×ˢ (univ : Set E)) := hConv.tendstoUniformlyOn
    obtain ⟨hG,hG'⟩ := variant_param_derivative_limit f g univ univ isOpen_univ
      one_pos (hB 2) (fun _ _=>subset_univ _) hD hLip hConv'
    have hGD : TendstoUniformly (fun n (p : ι×E)=>fderiv ℝ (f n p.1) p.2)
        (fun p=>fderiv ℝ (g p.1) p.2) atTop := by
      simpa only [univ_prod_univ,tendstoUniformlyOn_univ] using hG'
    obtain ⟨hGReg,hJets⟩ := ih (fun n i=>fderiv ℝ (f n i)) (fun i=>fderiv ℝ (g i))
      (fun n i=>show ContDiff ℝ ((k+1:ℕ):ℕ∞) (fderiv ℝ (f n i)) from
        (hReg n i).fderiv_right (by exact_mod_cast (show (k+1)+1 ≤ (k+1)+1 by omega)))
      (fun j=>B (j+1)) (fun _=>hB _)
      (fun n i j hj hj' x=>by rw [norm_iteratedFDeriv_fderiv]; exact hBound n i (j+1) (by omega) (by omega) x)
      hGD
    refine ⟨fun i=>?_,?_⟩
    · have hh : ContDiff ℝ ((k:ℕ∞)+1) (g i) :=
        contDiff_succ_iff_fderiv.mpr ⟨fun x=>hG i x (mem_univ x),by simp,hGReg i⟩
      exact_mod_cast hh
    · intro j hj
      cases j with
      | zero =>
        simp_rw [iteratedFDeriv_zero_eq_comp,Function.comp_def]
        exact (continuousMultilinearCurryFin0 ℝ E F).symm.isometry.uniformContinuous.comp_tendstoUniformly hConv
      | succ j =>
        have H := hJets j (by omega)
        simp_rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_def]
        exact (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.isometry.uniformContinuous.comp_tendstoUniformly H

end RieszChaos.ProofsB
