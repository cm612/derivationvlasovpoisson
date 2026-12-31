module

public import RieszChaos.ProofsB.Cut.PathTreePairGood
public import RieszChaos.ProofsB.Cut.PathInputs
public import RieszChaos.ProofsB.Cut.PathTail
public import RieszChaos.ProofsB.Cut.TreeCases

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_path_pair_tree (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) (hamp : cut_path_amplitude_at D) (ht : cut_path_tail_at D) :
    cut_uniform D (fun N => (signH D.row N * signRstar D.row N ^ (1+(D.row.d:ℝ)))^2)
      fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
        ∀ i j k l : Fin N, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
        let p := cut_pair_term D n N s w
        |∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N| ≤ B := by
  unfold cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  obtain ⟨δ,hδ,C,hC,HG⟩ := cut_path_pair_good D henv hloc hη
  let d : ℝ := D.row.d
  let c := 2*((D.row.h:ℝ)+(D.row.Rstar:ℝ)*(1+d))
  obtain ⟨K,hK,HT⟩ := cut_path_impulse_tail D hamp ht hδ 1 c
  refine ⟨C+2*K,by positivity,?_⟩
  filter_upwards [HG,HT,eventually_ge_atTop (1:ℕ)] with N HG HT hN
  intro s hs w hw hw'
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  let p := cut_pair_term D n N s w
  let P := cut_triple_abs_visit D n N s
  let R := (signH D.row N * signRstar D.row N^(1+d))^2
  have hG : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hR : R = (N:ℝ)^(-c) := by
    dsimp [R,c,signH,signRstar,lengthScale]
    rw [← Real.rpow_mul hn0.le,← Real.rpow_add hn0,← Real.rpow_mul_natCast hn0.le]
    congr 1
    ring
  have hp (a b : Fin N) : Measurable (p a b) := by
    have hm : Measurable (Function.uncurry (fun (Z : Config N) u =>
        w u * cut_raw D n N s a b u Z)) :=
      (hw.comp measurable_snd).mul (cut_triple_raw_measurable D n N s hN
        (cut_triple_symbol_continuous D N hN).measurable a b)
    have he : p a b = fun Z => ∫ u in Ioc 0 (signH D.row N), w u * cut_raw D n N s a b u Z := rfl
    rw [he]
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict
      (Ioc 0 (signH D.row N)))).measurable
  have hP (a b : Fin N) (Z : Config N) : 0 ≤ P a b Z :=
    intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
  have hle (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) (Z : Config N) :
      ‖p i j Z * p k l Z‖ ≤ P i j Z * P k l Z := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (cut_tree_pair_term_le D n N s hN hs w hw' i j hij Z)
      (cut_tree_pair_term_le D n N s hN hs w hw' k l hkl Z) (abs_nonneg _) (hP i j Z)
  have hdom (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) (Z : Config N) :
      ‖p i j Z * p k l Z‖ ≤ P i j Z^2 + P k l Z^2 := by
    exact (hle i j k l hij hkl Z).trans
      (by nlinarith only [sq_nonneg (P i j Z-P k l Z),sq_nonneg (P i j Z),sq_nonneg (P k l Z)])
  have htail (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) :
      Integrable (fun Z => p i j Z * p k l Z) μ ∧
        |∫ Z in Gᶜ, p i j Z * p k l Z ∂μ| ≤ 2*K*R := by
    obtain ⟨hi,hi'⟩ := HT s hs n hn i j hij
    obtain ⟨hj,hj'⟩ := HT s hs n hn k l hkl
    have hi : Integrable (fun Z => P i j Z^2) μ := hi
    have hj : Integrable (fun Z => P k l Z^2) μ := hj
    have hI := (hi.add hj).mono' ((hp i j).mul (hp k l)).aestronglyMeasurable
      (ae_of_all _ (hdom i j k l hij hkl))
    refine ⟨hI,?_⟩
    calc
      _ ≤ ∫ Z in Gᶜ, ‖p i j Z * p k l Z‖ ∂μ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ (∫ Z in Gᶜ, P i j Z^2 ∂μ) + ∫ Z in Gᶜ, P k l Z^2 ∂μ := by
        rw [← integral_add hi.integrableOn hj.integrableOn]
        exact integral_mono hI.integrableOn.norm (hi.add hj).integrableOn (hdom i j k l hij hkl)
      _ ≤ _ := (add_le_add hi' hj').trans_eq (by rw [hR]; ring)
  have hstar (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      |∫ Z in G, p i j Z * p i k Z ∂μ| ≤ C*(N:ℝ)^η*R := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans
      (ENNReal.toReal_le_of_le_ofReal (by dsimp [R]; positivity) ?_)
    exact (lintegral_mono fun Z => ENNReal.ofReal_le_ofReal (hle i j i k hij hik Z)).trans
      (HG s hs n hn i j k hij hik hjk)
  have hgood (i j k l : Fin N) (hi : i < j) (hk : k < l) (hne : (i,j) ≠ (k,l))
      (hdis : ¬cut_pair_disjoint (i,j) (k,l)) :
      |∫ Z in G, p i j Z * p k l Z ∂μ| ≤ C*(N:ℝ)^η*R := by
    have hsym (a b : Fin N) : p a b = p b a := by
      funext Z
      simp only [p,cut_pair_term,cut_triple_raw_symm D n N s a b]
    exact cut_tree_incident_labels (fun a b c d => |∫ Z in G, p a b Z * p c d Z ∂μ| ≤ C*(N:ℝ)^η*R)
      (fun a b c d h => by simpa only [← hsym a b] using h)
      (fun a b c d h => by simpa only [← hsym c d] using h) hstar hi hk hne hdis
  intro i j k l hij hkl hne hdis
  obtain ⟨hi,htail⟩ := htail i j k l hij.ne hkl.ne
  calc
    _ ≤ |∫ Z in G, p i j Z * p k l Z ∂μ| + |∫ Z in Gᶜ, p i j Z * p k l Z ∂μ| := by
      rw [← integral_add_compl hG hi]
      exact abs_add_le _ _
    _ ≤ C*(N:ℝ)^η*R + 2*K*R := add_le_add (hgood i j k l hij hkl hne hdis) htail
    _ ≤ C*(N:ℝ)^η*R + 2*K*(N:ℝ)^η*R := by
      have hNη := Real.one_le_rpow hN1 hη.le
      have hKR : 0 ≤ 2*K := by positivity
      have hle' : 2*K ≤ 2*K*(N:ℝ)^η := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hNη hKR
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle' (show 0 ≤ R from sq_nonneg _))
    _ = _ := by change _ = (C+2*K)*(N:ℝ)^η*R; ring

theorem cut_path_pair_tree_mixture (hg : ∀ D, cut_mix_good_at D)
    (hb : cut_forest_mixture cut_path_score_at) : cut_pair_tree_mixture := by
  intro D hm ha
  obtain ⟨henv,hloc,_,hamp,ht⟩ := cut_path_inputs D hm (hg D) (hb D hm ha)
  have H := cut_path_pair_tree D henv hloc hamp ht
  unfold cut_uniform at H ⊢
  filter_upwards [H] with n H
  intro η hη
  obtain ⟨C,hC,H⟩ := H η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N H
  intro s hs w hw hw' i j k l hij hkl hne hdis
  exact (le_abs_self _).trans (H s hs w hw hw' i j k l hij hkl hne hdis)

end RieszChaos.ProofsB
