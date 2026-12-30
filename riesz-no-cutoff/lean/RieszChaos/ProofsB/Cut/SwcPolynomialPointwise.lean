module

public import RieszChaos.ProofsB.Cut.SwcWeightedEdge
public import RieszChaos.ProofsB.Cut.SwcRetainedFull
public import RieszChaos.ProofsB.Cut.SwcPolynomialFiber
public import RieszChaos.ProofsB.Cut.SwcPolynomialMoments

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter S11
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Polynomial-score switch-edge first moment, with separate losses for
the localized symbol and the retained shell mean. -/
theorem cut_swc_polynomial_pointwise (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ e ∈ cut_twoVisitFactors i j, ∀ u ∈ Ioc 0 (signH D.row N),
      let d : ℝ := D.row.d
      let R := signRstar D.row N
      let a := signA D.row N
      let b := signB D.row N
      let S := signm D.row N / b * signM D.row N
      let L := R^(1+d)*(S*(N : ℝ)^(-(1+d)/3) + b/(N : ℝ))
      let Q := S*R^d/(N : ℝ)
      (∫⁻ Z, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C*(N : ℝ)^η*(L+Q*(a+u)^(-1+d))) := by
  have hη₂ := half_pos hη
  obtain ⟨δ,hδ,hδη,A,B,hA,hB,Hgood⟩ := cut_swc_omitted_polynomial D hf hF ha heq hη₂
  obtain ⟨C,hC,HC⟩ := cut_swc_retained_full D hf hF hη₂
  obtain ⟨E,hE,HE⟩ := cut_swc_polynomial_tail D hf hF ha heq hδ 6
  let M := A*C+2*B*C+E
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),Hgood,HC,HE] with N hN Hgood HC HE
  intro s hs n hn i j hij e he u hu d R a b S L Q
  let μ := productLaw (D.F N) s N
  let E₀ := cut_tri_good_marks D s N δ
  let K (Z : Config N) := ENNReal.ofReal (cut_swc_edge D n s i j e u Z)
  let l := cut_twoVisitMark i j e.2
  let k := e.1
  let q := cut_swc_omitted i j e
  let w := (N : ℝ)^η
  let w₀ := (N : ℝ)^(η/2)
  let p := (N : ℝ)^(-(1+d)/3)
  let v := (a+u)^(-1+d)
  have hw : 1 ≤ w := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hw₀ : w₀ ≤ w := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) (by linarith)
  have hw2 : w₀*w₀ = w := by
    dsimp [w₀,w]
    rw [← Real.rpow_add hN',add_halves]
  have hR : 0 < R := signRstar_pos D.row hN
  have ha' : 0 < a := signA_pos D.row hN
  have hb : 0 < b := signB_pos D.row hN
  have hv : 0 ≤ v := by dsimp [v]; positivity [hu.1]
  have hS : 0 ≤ S := by unfold S signM; positivity [signm_pos D.row hN,signB_pos D.row hN]
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hE₀ : MeasurableSet E₀ := cut_tri_good_marks_measurable D hf s hs N δ
  obtain ⟨hlq,hlk,hqk⟩ := cut_swc_edge_distinct hij he
  obtain ⟨hmean,hsoft⟩ := HC s hs l k q hlk hlq hqk.symm
  have hbGood : (∫⁻ Z in E₀, K Z ∂μ) ≤ ENNReal.ofReal
      (A*C*w*L + 2*B*C*w₀*Q*v) := by
    refine (cut_swc_weighted_edge_of_fibers D hf n hN s hs hij he u E₀ hE₀ _ _
      (Hgood s hs n hn i j hij e u hu)).trans ?_
    refine (add_le_add (mul_le_mul' le_rfl hsoft)
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl hmean))).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN',
      show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hgoodA : 0 ≤ A*w₀*R^(1+d) := by positivity
    have hgoodB : 0 ≤ 2*(B*w₀*R^d*v) := by positivity
    change ENNReal.ofReal (A*w₀*R^(1+d)) * ENNReal.ofReal (C*w₀*(S*p+b/(N:ℝ))) +
      ENNReal.ofReal ((N:ℝ)⁻¹) * (ENNReal.ofReal (2*(B*w₀*R^d*v))*ENNReal.ofReal (C*S)) = _
    rw [← ENNReal.ofReal_mul hgoodA, ← ENNReal.ofReal_mul hgoodB,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hN'.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold L Q
    linear_combination (A*C*R^(1+d)*(S*p+b/(N:ℝ)))*hw2
  have hbBad : (∫⁻ Z in E₀ᶜ, K Z ∂μ) ≤ ENNReal.ofReal (E*L) := by
    refine (HE s hs n hn i j hij e u ⟨hu.1.le,hu.2⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE
    calc
      _ ≤ R^(1+d)*(b/(N:ℝ)) :=
        cut_swc_polynomial_tail_scale D.row D.hrow hN
      _ ≤ L := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  change (∫⁻ Z, K Z ∂μ) ≤ ENNReal.ofReal (M*w*(L+Q*v))
  rw [← lintegral_add_compl _ hE₀]
  refine (add_le_add hbGood hbBad).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hw' : 0 ≤ w := zero_le_one.trans hw
  have hT := mul_le_mul_of_nonneg_left hw (show 0 ≤ E*L by positivity)
  have hV := mul_le_mul_of_nonneg_left hw₀ (show 0 ≤ 2*B*C*Q*v by positivity)
  have hExtra : 0 ≤ (2*B*C)*w*L + E*w*Q*v + (A*C)*w*Q*v := by positivity
  dsimp only [M]
  nlinarith only [hT,hV,hExtra]

end RieszChaos.ProofsB
