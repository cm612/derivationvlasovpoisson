module
public import ChaosF.Section4.Proofs.CappedGrid
public import ChaosF.Section4.Proofs.PriceImpulseMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem price_grid_compare {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hI : I.Scales)
    (hsmall : (1+Cf)*I.h≤1/2) (back : Bool) (z : Phase) (hz : ‖z‖≤(N:ℝ)^3) :
    ∃ g∈tubeGrid N, ∀ z' : Phase, priceImpulseCap I E back z z' ≤
      8*priceImpulseCap I E back (tubeIntercept N g,tubeVelocity N g) z' := by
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
  obtain ⟨hh,_,_,_,_⟩ := miss_step_scales I hN hI
  obtain ⟨hd,_,hdN⟩ := price_core_range E hE hN
  have hmesh := (tube_mesh_bounds N hN (E.ε N) (E.ε N) hdN le_rfl).1
  have hδ : 2*tubeMesh N≤(E.ε N) := by linarith [tube_mesh_pos N hN]
  have hdist (v : ℝ) (hv : v∈Set.Icc I.a I.b) : ‖(I.path E back v z).1-(I.path E back v w).1‖≤(E.ε N) :=
    ((norm_fst_le (I.path E back v z-I.path E back v w)).trans
      ((capped_reference_lip I E hE ht hsmall back z w v hv).trans (mul_le_mul_of_nonneg_left hw (by norm_num)))).trans hδ
  refine ⟨g,hg,?_⟩
  intro z'
  have hpoint (v : ℝ) (hv : v∈Set.Icc I.a I.b) :
      (max (E.ε N) ‖(I.path E back v z).1-(I.path E back v z').1‖^3)⁻¹ ≤
      8*(max (E.ε N) ‖(I.path E back v w).1-(I.path E back v z').1‖^3)⁻¹ := by
    let A := max (E.ε N) ‖(I.path E back v z).1-(I.path E back v z').1‖
    let B := max (E.ε N) ‖(I.path E back v w).1-(I.path E back v z').1‖
    have hA : 0<A := hd.trans_le (le_max_left _ _)
    have hB : 0<B := hd.trans_le (le_max_left _ _)
    have htri := norm_sub_le ((I.path E back v w).1-(I.path E back v z).1) ((I.path E back v z').1-(I.path E back v z).1)
    have he : (I.path E back v w).1-(I.path E back v z).1-((I.path E back v z').1-(I.path E back v z).1) =
        (I.path E back v w).1-(I.path E back v z').1 := by abel
    rw [he,norm_sub_rev (I.path E back v w).1 (I.path E back v z).1,norm_sub_rev (I.path E back v z').1 (I.path E back v z).1] at htri
    have hBA : B≤2*A := by
      unfold B
      apply max_le
      · linarith [le_max_left (E.ε N) ‖(I.path E back v z).1-(I.path E back v z').1‖]
      · have h1 := hdist v hv
        have h2 : ‖(I.path E back v z).1-(I.path E back v z').1‖≤A := le_max_right _ _
        have h3 : (E.ε N)≤A := le_max_left _ _
        linarith
    change (A^3)⁻¹≤8*(B^3)⁻¹
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hB 3)).2
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (pow_pos hA 3)).2
    have h := pow_le_pow_left₀ hB.le hBA 3
    nlinarith
  let F := fun zz : Phase => fun v => (max (E.ε N) ‖(I.path E back v zz).1-(I.path E back v z').1‖^3)⁻¹
  have hF (zz : Phase) : ContinuousOn (F zz) (Set.Icc I.a I.b) :=
    ((continuousOn_const.sup' ((ratio_path_cont I E hE ht back zz).fst.sub (ratio_path_cont I E hE ht back z').fst).norm).pow 3).inv₀
      (fun v _ => pow_ne_zero _ (hd.trans_le (le_max_left _ _)).ne')
  have hB : I.Bker E back (E.ε N) z z'≤8*I.Bker E back (E.ε N) w z' := by
    unfold Step.Bker
    change charge N/I.h*(∫ v in I.a..I.b,F z v)≤8*(charge N/I.h*(∫ v in I.a..I.b,F w v))
    rw [show 8*(charge N/I.h*(∫ v in I.a..I.b,F w v))=charge N/I.h*(∫ v in I.a..I.b,8*F w v) by rw [intervalIntegral.integral_const_mul]; ring]
    apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
    apply intervalIntegral.integral_mono_on ht.order
      ((hF z).intervalIntegrable_of_Icc ht.order) ((hF w).const_mul 8 |>.intervalIntegrable_of_Icc ht.order)
    exact hpoint

  have hstat : charge N/(max (E.ε N) ‖z.1-z'.1‖)^3≤8*(charge N/(max (E.ε N) ‖w.1-z'.1‖)^3) := by
    let A := max (E.ε N) ‖z.1-z'.1‖
    let B := max (E.ε N) ‖w.1-z'.1‖
    have hA : 0<A := hd.trans_le (le_max_left _ _)
    have hB' : 0<B := hd.trans_le (le_max_left _ _)
    have htri := norm_sub_le (w.1-z.1) (z'.1-z.1)
    have he : w.1-z.1-(z'.1-z.1)=w.1-z'.1 := by abel
    rw [he,norm_sub_rev w.1 z.1,norm_sub_rev z'.1 z.1] at htri
    have h1 : ‖z.1-w.1‖≤tubeMesh N := (norm_fst_le (z-w)).trans hw
    have hBA : B≤2*A := by
      unfold B
      apply max_le
      · have h := le_max_left (E.ε N) ‖z.1-z'.1‖
        linarith
      · have h2 : ‖z.1-z'.1‖≤A := le_max_right _ _
        have h3 : E.ε N≤A := le_max_left _ _
        linarith [tube_mesh_pos N hN]
    have hinv : (A^3)⁻¹≤8*(B^3)⁻¹ := by
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos hB' 3)).2
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (pow_pos hA 3)).2
      have h := pow_le_pow_left₀ hB'.le hBA 3
      nlinarith
    change charge N/A^3≤8*(charge N/B^3)
    simp only [div_eq_mul_inv]
    convert mul_le_mul_of_nonneg_left hinv (show 0≤charge N by unfold charge; positivity) using 1 <;> ring
  let Ω := Omega (E.ε N) I.h N
  have hΩ : 0≤Ω := by unfold Ω Omega; exact add_nonneg zero_le_one (Real.rpow_nonneg (by unfold charge likelihoodScale; positivity) _)
  have hmaj : priceImpulseMajor I E back z z'≤8*priceImpulseMajor I E back w z' := by
    unfold priceImpulseMajor
    have h := mul_le_mul_of_nonneg_left (add_le_add hB hstat) (show 0≤64*I.h^2 by positivity)
    convert h using 1 <;> ring
  change min Ω (priceImpulseMajor I E back z z')≤8*min Ω (priceImpulseMajor I E back w z')
  by_cases h : priceImpulseMajor I E back w z'≤Ω
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hmaj
  · rw [min_eq_left (le_of_not_ge h)]
    exact (min_le_left _ _).trans (by linarith)

end ChaosF.Proofs
