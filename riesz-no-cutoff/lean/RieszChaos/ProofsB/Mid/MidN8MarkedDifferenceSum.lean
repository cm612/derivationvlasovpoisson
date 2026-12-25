module
public import RieszChaos.ProofsB.Mid.MidN8WeightedDifferenceRow
public import RieszChaos.ProofsB.Mid.MidTripleLIntegralNormalized
public import RieszChaos.ProofsB.Mid.MidMarkedTripleLaw
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- N8 missing means and j-force contributions. The force may depend
on all three marks. A uniform weighted first row of the true chord
derivative gives the sharp R_A M_1 estimate after normalization. -/
theorem mid_N8_marked_difference_sum {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (A : Phase→Phase→Pos) (U : Phase→Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (hAm : Measurable (Function.uncurry A))
    (hUm : Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.1 q.2.2))
    (hgm : Measurable (Function.uncurry g))
    (hgd : ∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {C : ℝ} (hC : 0≤C) (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤C)
    (R M : ℝ≥0∞)
    (hArow : ∀ i,∫⁻ k,ENNReal.ofReal ‖A i k‖ ∂μ≤R)
    (hrow : ∀ (i k z : Phase),∫⁻ j,ENNReal.ofReal (‖U i j k‖*‖fderiv ℝ (fun v : Pos=>g (z.1,v) j) z.2‖) ∂μ≤M) :
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      (g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j)) (U (Z i) (Z j) (Z k)))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤R*M := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i j k)
  have hmap : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hAm.comp (measurable_fst.prodMk measurable_snd.snd))))
  have hm1 : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2) q.2.1) :=
    hgm.comp (hmap.prodMk measurable_snd.fst)
  have hm0 : Measurable (fun q : Phase×Phase×Phase=>g q.1 q.2.1) :=
    hgm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hm1.sub hm0).prodMk hUm)
  have hVrow (i k : Phase) : (∫⁻ j,ENNReal.ofReal |V i j k| ∂μ)≤(N:ℝ≥0∞)⁻¹*ENNReal.ofReal ‖A i k‖*M := by
    let W (j : Phase) := ‖U i j k‖
    have hWm : Measurable W := (hUm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).norm
    have H := mid_N8_weighted_difference_row g hgd hDgm hC hDb W hWm (fun j=>norm_nonneg _) M
      (hrow i k) i ((N:ℝ)⁻¹•A i k)
    refine ((lintegral_mono (fun j=>ENNReal.ofReal_le_ofReal ((g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j).le_opNorm (U i j k)))).trans H).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),ENNReal.ofReal_inv_of_pos hn,ENNReal.ofReal_natCast]
  let K (q : Phase×Phase×Phase) := ENNReal.ofReal |V q.1 q.2.2 q.2.1|
  have hKm : Measurable K := (hVm.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))).abs.ennreal_ofReal
  have hKr : ∫⁻ q,K q ∂(μ.prod (μ.prod μ))≤(N:ℝ≥0∞)⁻¹*(R*M) := by
    rw [lintegral_prod _ hKm.aemeasurable]
    have hp (i : Phase) : ∫⁻ q : Phase×Phase,K (i,q) ∂(μ.prod μ)≤(N:ℝ≥0∞)⁻¹*(R*M) := by
      have hm : Measurable (fun q : Phase×Phase=>K (i,q)) := hKm.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm.aemeasurable]
      refine (lintegral_mono (hVrow i)).trans ?_
      have ham : Measurable (fun k=>ENNReal.ofReal ‖A i k‖) := (hAm.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
      have he (k : Phase) : (N:ℝ≥0∞)⁻¹*ENNReal.ofReal ‖A i k‖*M=ENNReal.ofReal ‖A i k‖*((N:ℝ≥0∞)⁻¹*M) := by ac_rfl
      simp_rw [he]
      rw [lintegral_mul_const _ ham]
      exact (mul_le_mul_of_nonneg_right (hArow i) bot_le).trans_eq (by ac_rfl)
    exact (lintegral_mono hp).trans_eq (by simp)
  let H (i j k : Fin N) (Z : Config N) := V (Z i) (Z j) (Z k)
  have hHm (i j k : Fin N) : Measurable (H i j k) := by
    change Measurable ((fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∘ (fun Z : Config N=>(Z i,Z j,Z k)))
    exact hVm.comp ((measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k)))
  have hHr (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      ∫⁻ Z,ENNReal.ofReal |H i j k Z| ∂(Measure.pi fun _ : Fin N=>μ)≤(N:ℝ≥0∞)⁻¹*(R*M) := by
    rw [show (∫⁻ Z : Config N,ENNReal.ofReal |H i j k Z| ∂(Measure.pi fun _ : Fin N=>μ))=
      ∫⁻ q,K q ∂(μ.prod (μ.prod μ)) from mid_marked_triple_law i k j hik hij hjk.symm K hKm]
    exact hKr
  refine (mid_triple_lintegral_normalized hN H hHm _ hHr).trans_eq ?_
  rw [←mul_assoc,ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]
end RieszChaos.ProofsB
