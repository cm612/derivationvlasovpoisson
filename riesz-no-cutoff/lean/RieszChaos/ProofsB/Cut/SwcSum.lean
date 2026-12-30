module

public import RieszChaos.ProofsB.Cut.SwcDerivative
public import RieszChaos.ProofsB.S11Aux

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped BigOperators

/-- The absolute coefficient and the two velocity derivative terms for a
particular visit edge in the Newton–Vlasov direction. -/
noncomputable def cut_swc_edge (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (i j : Fin N) (e : Fin N × Bool) (u : ℝ) (Z : Config N) : ℝ :=
  let l := cut_twoVisitMark i j e.2
  let A (p : Fin N) := S10.newtonAccel D.α N Z p - rieszField D.α D.g s (position (Z p))
  |cutEta D.χ D.row N u * cut_raw D n N s i j u Z| *
    (‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z e.1)) (Z l).2‖ * ‖A l‖ +
      ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N (Z l) ((Z e.1).1,v)) (Z e.1).2‖ * ‖A e.1‖)

/-- The scale for one of the at most two visit edges for each label k. -/
noncomputable def cut_swc_edge_scale (r : ScalesRow) (N : ℕ) : ℝ :=
  let d : ℝ := r.d
  let M := signM r N
  let h := signH r N
  let R := signRstar r N
  let b := signB r N
  let m := signm r N
  h * R ^ (1 + d) * (m / b * M * (N : ℝ) ^ (-(1 + d) / 3) + b / N) +
    (m / b) * M * R ^ d * h ^ d / N

theorem cut_swc_scale_eq_edge (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    cut_swc_scale r N = (N : ℝ) ^ 2 * cut_swc_edge_scale r N := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  unfold cut_swc_scale cut_swc_edge_scale
  field_simp

set_option maxHeartbeats 500000 in
/-- Finite-sum assembly of E3 from one uniform single-edge integral bound.
No probability law, score identity, or good-event transfer is used at this step. -/
theorem cut_swc_sum_edges (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ)
    {B : ℝ} (hB : 0 ≤ B) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let Δ := fun (Z : Config N) (i : Fin N) =>
      ((0 : Pos), S10.newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i)))
    let X := fun i j u Z =>
      |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
          fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)|
    (∀ i j : Fin N, i < j → IntervalIntegrable (fun u => ∫ Z, X i j u Z ∂μ) volume 0 h) →
    (∀ i j : Fin N, i < j → ∀ e ∈ cut_twoVisitFactors i j,
      (∀ u ∈ Icc 0 h, Integrable (cut_swc_edge D n s i j e u) μ) ∧
      IntervalIntegrable (fun u => ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) volume 0 h ∧
      (∫ u in (0 : ℝ)..h, ∫ Z, cut_swc_edge D n s i j e u Z ∂μ) ≤ B) →
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in (0 : ℝ)..h, ∫ Z : Config N, X i j u Z ∂μ) ≤ 2 * (N : ℝ) ^ 2 * B := by
  classical
  intro h μ Δ X hX hEdge
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hpair (i j : Fin N) (hij : i < j) :
      (∫ u in (0 : ℝ)..h, ∫ Z, X i j u Z ∂μ) ≤ (2 * (N : ℝ)) * B := by
    let E := cut_twoVisitFactors i j
    let G (e : Fin N × Bool) (u : ℝ) := ∫ Z, cut_swc_edge D n s i j e u Z ∂μ
    have hG (e : Fin N × Bool) (he : e ∈ E) : IntervalIntegrable (G e) volume 0 h :=
      (hEdge i j hij e he).2.1
    calc
      _ ≤ ∫ u in (0 : ℝ)..h, ∑ e ∈ E, G e u := by
        have hsum : IntervalIntegrable (fun u => ∑ e ∈ E, G e u) volume 0 h := by
          rw [show (fun u => ∑ e ∈ E, G e u) = ∑ e ∈ E, G e by
            funext u
            simp only [Finset.sum_apply]]
          exact IntervalIntegrable.sum E hG
        apply intervalIntegral.integral_mono_on hh (hX i j hij) hsum
        intro u hu
        rw [← integral_finsetSum E fun e he => (hEdge i j hij e he).1 u hu]
        apply S11.integral_le_of_pointwise_le
        · intro Z
          dsimp only [X]
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left (cut_swc_newton_derivative D hN s i j Z)
            (abs_nonneg _)).trans_eq ?_
          rw [Finset.mul_sum]
          rfl
        · intro Z
          exact Finset.sum_nonneg fun e he => by unfold cut_swc_edge; positivity
        · exact integrable_finsetSum E fun e he => (hEdge i j hij e he).1 u hu
      _ = ∑ e ∈ E, ∫ u in (0 : ℝ)..h, G e u := intervalIntegral.integral_finsetSum hG
      _ ≤ ∑ _e ∈ E, B := Finset.sum_le_sum fun e he => (hEdge i j hij e he).2.2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hB
        have hcard : E.card ≤ N * 2 := by
          unfold E cut_twoVisitFactors
          rw [Finset.card_product]
          have hsubset := (predictionIndexSet i j).card_le_univ
          simpa using Nat.mul_le_mul_right 2 hsubset
        exact_mod_cast (show E.card ≤ 2 * N by simpa only [mul_comm 2 N] using hcard)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hrow (i : Fin N) :
      (∑ j ∈ Finset.univ.filter (i < ·), ∫ u in (0 : ℝ)..h, ∫ Z, X i j u Z ∂μ) ≤
        (N : ℝ) * ((2 * (N : ℝ)) * B) := by
    refine (Finset.sum_le_sum fun j hj => hpair i j (Finset.mem_filter.mp hj).2).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast ((Finset.univ.filter (i < ·)).card_le_univ.trans_eq (Fintype.card_fin N))
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (N : ℝ) * ((2 * (N : ℝ)) * B) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

end RieszChaos.ProofsB
