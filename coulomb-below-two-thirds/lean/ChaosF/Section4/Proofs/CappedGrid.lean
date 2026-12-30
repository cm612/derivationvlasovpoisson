module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.CappedMean
public import ChaosF.Section4.Proofs.TubeHit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Short-step Lipschitz bound for both launch directions. -/
theorem capped_reference_lip {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hsmall : (1+Cf)*I.h ≤ 1/2) (back : Bool) (z z' : Phase) (v : ℝ)
    (hv : v∈Set.Icc I.a I.b) :
    ‖I.path E back v z-I.path E back v z'‖ ≤ 2*‖z-z'‖ := by
  let X := fun t => I.path E back t z-I.path E back t z'
  have hX := (ratio_path_cont I E hE ht back z).sub (ratio_path_cont I E hE ht back z')
  obtain ⟨t₀,ht₀,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨I.a,le_rfl,ht.order⟩ hX.norm
  let M := ‖X t₀‖
  have hM (t : ℝ) (ht₁ : t∈Set.Icc I.a I.b) : ‖X t‖≤M := hmax ht₁
  have hs := miss_from_mem ht back
  have hwin := miss_padded hE ht
  have hD (t : ℝ) (ht₁ : t∈Set.Icc I.a I.b) : HasDerivWithinAt X
      ((I.path E back t z).2-(I.path E back t z').2,
        RepulsiveChaos.E E.f t (I.path E back t z).1-RepulsiveChaos.E E.f t (I.path E back t z').1)
      (Set.Icc I.a I.b) t :=
    ((hE.flow.deriv _ (hwin hs) t (hwin ht₁) z).sub (hE.flow.deriv _ (hwin hs) t (hwin ht₁) z')).hasDerivWithinAt
  have hDnorm (t : ℝ) (ht₁ : t∈Set.Icc I.a I.b) :
      ‖((I.path E back t z).2-(I.path E back t z').2,
        RepulsiveChaos.E E.f t (I.path E back t z).1-RepulsiveChaos.E E.f t (I.path E back t z').1)‖ ≤ (1+Cf)*M := by
    have hF := (dns_reference_field_lip hE.data t (hwin ht₁)).dist_le_mul (I.path E back t z).1 (I.path E back t z').1
    rw [dist_eq_norm,dist_eq_norm] at hF
    have h1 : ‖(I.path E back t z).1-(I.path E back t z').1‖≤M := (norm_fst_le (X t)).trans (hM t ht₁)
    have h2 : ‖(I.path E back t z).2-(I.path E back t z').2‖≤M := (norm_snd_le (X t)).trans (hM t ht₁)
    rw [Prod.norm_def]
    exact max_le (h2.trans (by nlinarith [hE.data.C_pos,norm_nonneg (X t₀)]))
      (hF.trans ((mul_le_mul_of_nonneg_left h1 hE.data.C_pos.le).trans (by nlinarith [norm_nonneg (X t₀)])))
  have hdiff := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hD hDnorm hs ht₀
  have hlag : ‖t₀-I.from' back‖≤I.h := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [ht₀.1,hs.2,ht.length],by linarith [ht₀.2,hs.1,ht.length]⟩
  have hself : X (I.from' back)=z-z' := by unfold X Step.path; rw [hE.flow.self _ (hwin hs),hE.flow.self _ (hwin hs)]
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hlag (by exact mul_nonneg (by linarith [hE.data.C_pos]) (norm_nonneg _): 0≤(1+Cf)*M))
  rw [hself] at hdiff'
  have htri := norm_sub_norm_le (X t₀) (z-z')
  have hM' : M≤2*‖z-z'‖ := by
    have hp := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (X t₀))
    change M-‖z-z'‖≤_ at htri
    nlinarith
  exact (hM v hv).trans hM'

/-- Reference paths from neighbouring grid marks differ by at most d, hence
the capped true row is dominated by eight times the corresponding grid row. -/
theorem capped_grid_compare {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hI : I.Scales)
    (hsmall : (1+Cf)*I.h≤1/2) (back : Bool) (z : Phase) (hz : ‖z‖≤(N:ℝ)^3) :
    ∃ g∈tubeGrid N, ∀ z' : Phase, cappedB I E back z z' ≤
      8*cappedB I E back (tubeIntercept N g,tubeVelocity N g) z' := by
  classical
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hz1 := (norm_fst_le z).trans hz
  have hz2 := (norm_snd_le z).trans hz
  obtain ⟨i,hi,hi'⟩ := tube_round_vec N hN z.1 (hz1.trans (by nlinarith [show 0≤(N:ℝ)^3 by positivity]))
  obtain ⟨j,hj,hj'⟩ := tube_round_vec N hN z.2 (hz2.trans (by nlinarith [show 0≤(N:ℝ)^3 by positivity]))
  let g : TubeIndex := ((i,j),0)
  have hg : g∈tubeGrid N := by unfold g tubeGrid; exact mem_product.mpr ⟨mem_product.mpr ⟨hi,hj⟩,Finset.mem_Icc.mpr (by constructor <;> omega)⟩
  let w : Phase := (tubeIntercept N g,tubeVelocity N g)
  have hw : ‖z-w‖≤tubeMesh N := by rw [Prod.norm_def]; exact max_le hi' hj'
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN hI
  have hdN := capped_d_ge_inv I hN hI
  have hmesh := (tube_mesh_bounds N hN I.d I.d hdN le_rfl).1
  have hδ : 2*tubeMesh N≤I.d := by linarith [tube_mesh_pos N hN]
  have hdist (v : ℝ) (hv : v∈Set.Icc I.a I.b) : ‖(I.path E back v z).1-(I.path E back v w).1‖≤I.d :=
    ((norm_fst_le (I.path E back v z-I.path E back v w)).trans
      ((capped_reference_lip I E hE ht hsmall back z w v hv).trans (mul_le_mul_of_nonneg_left hw (by norm_num)))).trans hδ
  refine ⟨g,hg,?_⟩
  intro z'
  have hpoint (v : ℝ) (hv : v∈Set.Icc I.a I.b) :
      (max I.d ‖(I.path E back v z).1-(I.path E back v z').1‖^3)⁻¹ ≤
      8*(max I.d ‖(I.path E back v w).1-(I.path E back v z').1‖^3)⁻¹ := by
    let A := max I.d ‖(I.path E back v z).1-(I.path E back v z').1‖
    let B := max I.d ‖(I.path E back v w).1-(I.path E back v z').1‖
    have hA : 0<A := hd.trans_le (le_max_left _ _)
    have hB : 0<B := hd.trans_le (le_max_left _ _)
    have htri := norm_sub_le ((I.path E back v w).1-(I.path E back v z).1) ((I.path E back v z').1-(I.path E back v z).1)
    have he : (I.path E back v w).1-(I.path E back v z).1-((I.path E back v z').1-(I.path E back v z).1) =
        (I.path E back v w).1-(I.path E back v z').1 := by abel
    rw [he,norm_sub_rev (I.path E back v w).1 (I.path E back v z).1,norm_sub_rev (I.path E back v z').1 (I.path E back v z).1] at htri
    have hBA : B≤2*A := by
      unfold B
      apply max_le
      · linarith [le_max_left I.d ‖(I.path E back v z).1-(I.path E back v z').1‖]
      · have h1 := hdist v hv
        have h2 : ‖(I.path E back v z).1-(I.path E back v z').1‖≤A := le_max_right _ _
        have h3 : I.d≤A := le_max_left _ _
        linarith
    change (A^3)⁻¹≤8*(B^3)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hB 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hA 3)).2
    have h := pow_le_pow_left₀ hB.le hBA 3
    nlinarith
  let F := fun zz : Phase => fun v => (max I.d ‖(I.path E back v zz).1-(I.path E back v z').1‖^3)⁻¹
  have hF (zz : Phase) : ContinuousOn (F zz) (Set.Icc I.a I.b) :=
    ((continuousOn_const.sup' ((ratio_path_cont I E hE ht back zz).fst.sub (ratio_path_cont I E hE ht back z').fst).norm).pow 3).inv₀
      (fun v _ => pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne')
  have hB : I.Bker E back I.d z z'≤8*I.Bker E back I.d w z' := by
    unfold Step.Bker
    change charge N/I.h*(∫ v in I.a..I.b,F z v)≤8*(charge N/I.h*(∫ v in I.a..I.b,F w v))
    rw [show 8*(charge N/I.h*(∫ v in I.a..I.b,F w v))=charge N/I.h*(∫ v in I.a..I.b,8*F w v) by rw [intervalIntegral.integral_const_mul]; ring]
    apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
    apply intervalIntegral.integral_mono_on ht.order
      ((hF z).intervalIntegrable_of_Icc ht.order) ((hF w).const_mul 8 |>.intervalIntegrable_of_Icc ht.order)
    exact hpoint
  have hB0 : 0≤I.Bker E back I.d w z' := by
    unfold Step.Bker
    exact mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg ht.order fun v _ => by positivity)
  change min 1 (I.Bker E back I.d z z')≤8*min 1 (I.Bker E back I.d w z')
  by_cases h : I.Bker E back I.d w z'≤1
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hB
  · rw [min_eq_left (le_of_not_ge h)]
    exact (min_le_left _ _).trans (by norm_num)
end ChaosF.Proofs
