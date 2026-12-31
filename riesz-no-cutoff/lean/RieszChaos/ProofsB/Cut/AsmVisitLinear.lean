module

public import RieszChaos.ProofsB.Cut.AsmVisitError
public import RieszChaos.ProofsB.Cut.AsmVisitSupport
public import RieszChaos.ProofsB.Cut.AsmVisitMultiplier
public import RieszChaos.ProofsB.Cut.AsmTripleReindex
public import RieszChaos.ProofsB.Cut.AsmResidualPieces

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

theorem cut_asm_linear_visit_point (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) :
    let m := signm D.row N
    let L := cut_raw D n N s i j u Z
    m*cut_asm_linear_visit D n s i j u Z =
      (∑ e ∈ cut_twoVisitFactors i j, (m*deriv (cut_asm_eta_smooth D N) u) * L *
        cut_twoVisitC D.χ D.row i j Z e) -
      (∑ e ∈ cut_twoVisitFactors i j, cutEta D.χ D.row N u * L *
        cut_asm_visit_multiplier D N s (Z (cut_twoVisitMark i j e.2)) (Z e.1)) := by
  intro m L
  simp_rw [cut_asm_visit_multiplier_eq D hN s, ← Finset.mul_sum]
  unfold cut_asm_linear_visit
  dsimp only [m,L,cut_twoVisitC]
  ring

/-- The linear reference visit vanishes over the same early offsets as
the exact visit. -/
theorem cut_asm_linear_visit_early (D : CutTrial) (n : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N)
    (hu : u ∈ Icc 0 (20*signm D.row N)) :
    cut_asm_linear_visit D n s i j u Z = 0 := by
  obtain ⟨he,hd⟩ := cut_asm_early_gate D hN hu
  simp [cut_asm_linear_visit,he,hd]

set_option maxHeartbeats 650000 in
/-- The reference visit's linearization is the difference of the two
ordered triple statistics, one for the gate derivative and one for the
characteristic switch derivative. -/
theorem cut_asm_linear_visit_triple (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (Z : Config N) :
    let m := signm D.row N
    let h := signH D.row N
    let l := 20*m
    let β (u : ℝ) := (1-u/h)*(m*deriv (cut_asm_eta_smooth D N) u)
    let γ (u : ℝ) := (1-u/h)*cutEta D.χ D.row N u
    let Θ := cut_asm_visit_multiplier D N s
    l ≤ h →
    (∀ i j : Fin N, IntervalIntegrable
      (fun u => (1-u/h)*cut_asm_linear_visit D n s i j u Z) volume 0 h) →
    (∀ i j : Fin N, ∀ e ∈ cut_twoVisitFactors i j, IntervalIntegrable
        (fun u => β u*cut_raw D n N s i j u Z*cut_twoVisitC D.χ D.row i j Z e) volume l h ∧
      IntervalIntegrable (fun u => γ u*cut_raw D n N s i j u Z*
        Θ (Z (cut_twoVisitMark i j e.2)) (Z e.1)) volume l h) →
    cut_asm_taper_sum D.row (cut_asm_linear_visit D n s) Z =
      cut_triple D n N s β (switchC D.χ D.row N) Z - cut_triple D n N s γ Θ Z := by
  intro m h l β γ Θ hlh hi hEdge
  have hm : 0 < m := swi_m_pos D.row hN
  have hl : 0 ≤ l := mul_nonneg (by norm_num) hm.le
  let W (i j : Fin N) (u : ℝ) := (1-u/h)*cut_asm_linear_visit D n s i j u Z
  let A (i j : Fin N) (e : Fin N × Bool) (u : ℝ) :=
    β u*cut_raw D n N s i j u Z*cut_twoVisitC D.χ D.row i j Z e
  let B (i j : Fin N) (e : Fin N × Bool) (u : ℝ) :=
    γ u*cut_raw D n N s i j u Z*Θ (Z (cut_twoVisitMark i j e.2)) (Z e.1)
  have hpair (i j : Fin N) :
      m*(∫ u in (0:ℝ)..h, W i j u) =
        (∑ e ∈ cut_twoVisitFactors i j, ∫ u in l..h, A i j e u) -
          ∑ e ∈ cut_twoVisitFactors i j, ∫ u in l..h, B i j e u := by
    have hz : (∫ u in (0:ℝ)..l, W i j u) = 0 := by
      calc
        _ = ∫ _ in (0:ℝ)..l, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hl]
          intro u hu
          unfold W
          rw [cut_asm_linear_visit_early D n hN s i j u Z hu,mul_zero]
        _ = _ := intervalIntegral.integral_zero
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hi i j).mono_set (by rw [uIcc_of_le hl,uIcc_of_le (hl.trans hlh)]; exact Icc_subset_Icc_right hlh))
      ((hi i j).mono_set (by rw [uIcc_of_le hlh,uIcc_of_le (hl.trans hlh)]; exact Icc_subset_Icc_left hl))
    rw [hz,zero_add] at hsplit
    have hAi := fun e he => (hEdge i j e he).1
    have hBi := fun e he => (hEdge i j e he).2
    have hAs : IntervalIntegrable (fun u => ∑ e ∈ cut_twoVisitFactors i j, A i j e u) volume l h := by
      have hEq : (fun u => ∑ e ∈ cut_twoVisitFactors i j, A i j e u) =
          ∑ e ∈ cut_twoVisitFactors i j, A i j e := by
        funext u
        rw [Finset.sum_apply]
      exact hEq.symm ▸ IntervalIntegrable.sum (cut_twoVisitFactors i j) hAi
    have hBs : IntervalIntegrable (fun u => ∑ e ∈ cut_twoVisitFactors i j, B i j e u) volume l h := by
      have hEq : (fun u => ∑ e ∈ cut_twoVisitFactors i j, B i j e u) =
          ∑ e ∈ cut_twoVisitFactors i j, B i j e := by
        funext u
        rw [Finset.sum_apply]
      exact hEq.symm ▸ IntervalIntegrable.sum (cut_twoVisitFactors i j) hBi
    rw [← hsplit,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum hAi,← intervalIntegral.integral_finsetSum hBi]
    calc
      _ = ∫ u in l..h, (∑ e ∈ cut_twoVisitFactors i j, A i j e u) -
          ∑ e ∈ cut_twoVisitFactors i j, B i j e u := by
        congr 1
        funext u
        calc
          m * W i j u = (1-u/h)*(m*cut_asm_linear_visit D n s i j u Z) := by unfold W; ring
          _ = _ := by
            rw [cut_asm_linear_visit_point D n hN s i j u Z,mul_sub,Finset.mul_sum,Finset.mul_sum]
            congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> dsimp [A,B,β,γ,Θ] <;> ring
      _ = _ := intervalIntegral.integral_sub hAs hBs
  rw [cut_asm_triple_factors,cut_asm_triple_factors]
  unfold cut_asm_taper_sum
  change (N:ℝ)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in (0:ℝ)..h, W i j u) =
    ((N:ℝ)*m)⁻¹*(_) - ((N:ℝ)*m)⁻¹*(_)
  rw [← mul_sub]
  have hNm : (N:ℝ)⁻¹ = ((N:ℝ)*m)⁻¹*m := by
    have hNp : (0:ℝ) < N := by exact_mod_cast hN
    field_simp [hNp.ne',hm.ne']
  nth_rw 1 [hNm]
  rw [mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa only [A,B,cut_twoVisitC,Finset.sum_sub_distrib] using hpair i j

end RieszChaos.ProofsB
