module

public import RieszChaos.ProofsB.Cut.SwcWeighted
public import RieszChaos.ProofsB.Cut.SwcSplit
public import RieszChaos.ProofsB.Cut.ForestSymbolEnvelope
public import RieszChaos.ProofsB.S11.GoodComplement.Moments
public import RieszChaos.ProofsB.S10.OneRow.M1UniformDeltaMoment

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S11

set_option maxHeartbeats 650000 in
/-- An offset-independent polynomial envelope for each switch edge. -/
theorem cut_swc_polynomial_envelope (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a) :
    ∃ k : ℕ, ∃ A p : ℝ, 0 ≤ A ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ e : Fin N × Bool, ∀ u ∈ Icc 0 (signH D.row N), ∀ Z,
      cut_swc_edge D n s i j e u Z ≤
        A*(signm D.row N/signB D.row N)*(N : ℝ)^p *
          ((japaneseBracket (Z i)^k+japaneseBracket (Z j)^k)*crudeH D.α Z) := by
  obtain ⟨k,C,p,hC,HC⟩ := cut_forest_symbol_envelope D hf
    (fun N => by rw [heq N]; exact ha) ⟨a,heq⟩
  obtain ⟨A,hA,HA⟩ := cut_swc_velocity_support D.hχ D.row D.hrow
  obtain ⟨E,hE,HE⟩ := indd_field_bound_uniform D.hα hf D.frame
  refine ⟨k,2*C*A*(1+E),p,by positivity,?_⟩
  intro N hN s hs n hn i j hij e u hu Z
  have hs' : s ∈ profileTimeInterval D.T := profileTimeInterval_subset hs
  let l := cut_twoVisitMark i j e.2
  let H := crudeH D.α Z
  let G := ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z e.1)) (Z l).2‖
  let P := japaneseBracket (Z i)^k+japaneseBracket (Z j)^k
  let m := signm D.row N
  let b := signB D.row N
  have hratio : 0 ≤ u / (20 * signm D.row N) := div_nonneg hu.1 (by positivity [signm_pos D.row hN])
  have hη₀ : 0 ≤ cutEta D.χ D.row N u := sub_nonneg.mpr (D.hχ.le_one hratio)
  have hη₁ : |cutEta D.χ D.row N u| ≤ 1 := by
    rw [abs_of_nonneg hη₀]
    exact sub_le_self _ (D.hχ.nonneg hratio)
  have hG : G ≤ A*(m/b) := (HA N hN (Z l) (Z e.1)).trans
    (mul_le_of_le_one_right (by positivity [signm_pos D.row hN,signB_pos D.row hN])
      (by unfold switchS; split <;> norm_num))
  have hH : 1 ≤ H := by unfold H crudeH; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hacc (k' : Fin N) : ‖S10.predictionDelta D.α D.g s N Z k'‖ ≤ (1+E)*H := by
    have hNewton : ‖S10.newtonAccel D.α N Z k'‖ ≤ H := by
      unfold H crudeH
      have hh := Finset.single_le_sum
        (f := fun p : Fin N => ‖velocity (Z p)‖+‖S10.newtonAccel D.α N Z p‖)
        (fun p _ => by positivity) (Finset.mem_univ k')
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans
        (hh.trans (le_add_of_nonneg_left zero_le_one))
    exact (norm_sub_le _ _).trans ((add_le_add hNewton (HE s hs' _)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hH hE]))
  have hmark : 0 ≤ P := add_nonneg (pow_nonneg (japaneseBracket_pos _).le _)
    (pow_nonneg (japaneseBracket_pos _).le _)
  have hP : |cutEta D.χ D.row N u*cut_raw D n N s i j u Z| ≤ C*(N : ℝ)^p*P := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hη₁).trans (HC N hN s hs n hn i j hij u hu Z)
  rw [cut_swc_edge_eq]
  change (|cutEta D.χ D.row N u*cut_raw D n N s i j u Z| * G) *
    (‖S10.predictionDelta D.α D.g s N Z l‖ + ‖S10.predictionDelta D.α D.g s N Z e.1‖) ≤ _
  exact (mul_le_mul (mul_le_mul hP hG (norm_nonneg _)
    (by positivity [signm_pos D.row hN,signB_pos D.row hN])) (add_le_add (hacc l) (hacc e.1))
      (by positivity) (by positivity [signm_pos D.row hN,signB_pos D.row hN])).trans_eq (by ring)

end RieszChaos.ProofsB
