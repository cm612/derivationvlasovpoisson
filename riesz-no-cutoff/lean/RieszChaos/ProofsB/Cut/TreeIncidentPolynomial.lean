module

public import RieszChaos.ProofsB.Cut.TreeIncidentTruncated
public import RieszChaos.ProofsB.Cut.TreeIncidentLabels
public import RieszChaos.ProofsB.Cut.TreeIncidentPolyTail
public import RieszChaos.ProofsB.Cut.ForestSymbolLocal
public import RieszChaos.ProofsB.Cut.RepSymTrial
public import RieszChaos.ProofsB.Cut.TriOrdinaryTail

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- E6a for the ordinary law and a uniformly polynomial phase symbol. -/
theorem cut_tree_incident_polynomial (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a) :
    cut_uniform D (fun N => (signH D.row N * signRstar D.row N ^ (1 + (D.row.d:ℝ)))^2)
      fun n N s B => ∀ w : ℝ → ℝ, Measurable w → (∀ t, |w t| ≤ 1) →
        ∀ i j k l : Fin N, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
        let p := cut_pair_term D n N s w
        |∫ Z, p i j Z * p k l Z ∂productLaw (D.F N) s N| ≤ B := by
  have H1 : cut_tree_E1_at D := cut_repeat_polynomial_trial D hf hF ha heq
  obtain ⟨Q,hQ,hchart⟩ := cut_tree_incident_truncated D hf hF H1
  obtain ⟨A,e,hA,hfourth⟩ := cut_repeat_sym_fourth D hf hF (fun N => (heq N).symm ▸ ha) ⟨a,heq⟩
  let d : ℝ := D.row.d
  let c := 2*((D.row.h : ℝ) + (D.row.Rstar : ℝ)*(1+d))
  let K := 4 * Real.pi * (2:ℝ)^(1+d) / (1+d)
  have hK : 0 ≤ K := by dsimp [K]; positivity [Real.pi_pos,row_d_nonneg_of_isSignScaleRow D.hrow]
  unfold cut_uniform
  filter_upwards [hchart,H1,eventually_ge_atTop (1:ℕ)] with n hchart hE hn
  intro η hη
  obtain ⟨δ,hδ,_,C,hC,hlocal⟩ := cut_visit_symbol_radial D hf ha heq (show 0 < η/2 by positivity)
  obtain ⟨_,_,hE⟩ := hE 1 (by norm_num)
  let U := Q*(C*K)^2
  let V := 2*A^(1/2:ℝ)
  refine ⟨U+V,by dsimp [U,V]; positivity,?_⟩
  filter_upwards [hchart,hE,hlocal,cut_tri_ordinary_tail_probability D hf hF hδ (e+2*c),
    eventually_ge_atTop (1:ℕ)] with N hchart hE hlocal hprob hN
  intro s hs w hw hw'
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  let p := cut_pair_term D n N s w
  let S := (signH D.row N * signRstar D.row N ^ (1+d))^2
  let P := fun i j (Z : Config N) => ∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : IsFiniteMeasure μ := by unfold μ productLaw productMeasure; infer_instance
  have hG : MeasurableSet G := cut_tri_good_marks_measurable D hf s hs N δ
  have hsub : G ⊆ cut_chart_good D s N := fun _ hz => hz.1
  have hbad : μ.real Gᶜ ≤ (N:ℝ)^(-(e+2*c)) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hprob s hs)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hS : S = (N:ℝ)^(-c) := by
    dsimp [S,c,signH,signRstar,lengthScale]
    rw [← Real.rpow_mul hNp.le, ← Real.rpow_add hNp, ← Real.rpow_mul_natCast hNp.le]
    congr 1
    ring
  have htail (i j k l : Fin N) (hij : i ≠ j) (hkl : k ≠ l) :
      |∫ Z in Gᶜ, p i j Z * p k l Z ∂μ| ≤ V*S := by
    have hi := hfourth N hN s hs n hn i j hij
    have hj := hfourth N hN s hs n hn k l hkl
    rw [hS]
    exact cut_tree_poly_pair_tail (P := P i j) (Q := P k l) hG.compl
      (cut_tree_pair_term_le D n N s hN hs w hw' i j hij)
      (cut_tree_pair_term_le D n N s hN hs w hw' k l hkl)
      hi.2.1 hj.2.1 hNp hA hi.2.2 hj.2.2 hbad
  have hrad (i j : Fin N) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Icc 0 (signH D.row N)) :
      ∀ᵐ Z ∂μ.restrict G, ENNReal.ofReal |cut_raw D n N s i j t Z| ≤
        ENNReal.ofReal (C*(N:ℝ)^(η/2)) *
          cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j t Z) :=
    (ae_restrict_mem hG).mono fun Z hZ => hlocal s hs n hn i j Z hij hZ t ht
  have hstar (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      |∫ Z in G, p i j Z * p i k Z ∂μ| ≤ U*(N:ℝ)^η*S := by
    have H := (hchart s hs G hG hsub (C*(N:ℝ)^(η/2)) (by positivity) hrad w hw hw' i j k hij
      (mem_predictionIndexSet.mpr ⟨hik.symm,hjk.symm⟩)).2
    refine H.trans_eq ?_
    change Q * (C*(N:ℝ)^(η/2)*K)^2*S = _
    rw [show (N:ℝ)^η = ((N:ℝ)^(η/2))^2 by
      rw [pow_two, ← Real.rpow_add hNp]; congr 1; ring]
    dsimp [U]
    ring
  have hgood (i j k l : Fin N) (hi : i<j) (hk : k<l) (hne : (i,j) ≠ (k,l))
      (hdis : ¬cut_pair_disjoint (i,j) (k,l)) :
      |∫ Z in G, p i j Z * p k l Z ∂μ| ≤ U*(N:ℝ)^η*S := by
    have hp (a b : Fin N) : p a b = p b a := by
      funext Z
      simp only [p,cut_pair_term,cut_triple_raw_symm D n N s a b]
    exact cut_tree_incident_labels (fun a b c d => |∫ Z in G, p a b Z * p c d Z ∂μ| ≤ U*(N:ℝ)^η*S)
      (fun a b c d h => by simpa only [← hp a b] using h)
      (fun a b c d h => by simpa only [← hp c d] using h) hstar hi hk hne hdis
  intro i j k l hij hkl hne hdis
  have hi := (cut_pair_repeat D n N s hN hs w hw hw' i j hij (hE s hs i j hij.ne)).1
  have hj := (cut_pair_repeat D n N s hN hs w hw hw' k l hkl (hE s hs k l hkl.ne)).1
  have hint : Integrable (fun Z => p i j Z * p k l Z) μ := hi.integrable_mul hj
  calc
    _ ≤ |∫ Z in G, p i j Z * p k l Z ∂μ| + |∫ Z in Gᶜ, p i j Z * p k l Z ∂μ| := by
      rw [← integral_add_compl hG hint]
      exact abs_add_le _ _
    _ ≤ U*(N:ℝ)^η*S + V*S := add_le_add (hgood i j k l hij hkl hne hdis) (htail i j k l hij.ne hkl.ne)
    _ ≤ U*(N:ℝ)^η*S + V*(N:ℝ)^η*S := by
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.one_le_rpow hN1 hη.le) (by dsimp [V]; positivity : 0 ≤ V))
        (show 0 ≤ S from sq_nonneg _)
      exact add_le_add le_rfl (by simpa only [mul_one] using hle)
    _ = _ := by change _ = (U+V)*(N:ℝ)^η*S; ring

end RieszChaos.ProofsB
