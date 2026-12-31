module

public import RieszChaos.ProofsB.Cut.AsmRefClipError
public import RieszChaos.ProofsB.Cut.AsmVisitSupport
public import RieszChaos.ProofsB.Cut.AsmResidualPieces
public import RieszChaos.ProofsB.Cut.AsmTripleReindex

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

noncomputable def cut_asm_reference_remainder (D : CutTrial) (n : ℕ) {N : ℕ}
    (s R : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) :=
  (1-u/signH D.row N) * (signm D.row N*cut_asm_visit_jet D n s i j u Z -
    cut_asm_normalized_visit_clip D n s R i j u Z)

noncomputable def cut_asm_ref_coefficient₀ (D : CutTrial) (N : ℕ) (u : ℝ) :=
  (1-u/signH D.row N)*(signm D.row N*deriv (cut_asm_eta_smooth D N) u)

noncomputable def cut_asm_ref_coefficient₁ (D : CutTrial) (N : ℕ) (u : ℝ) :=
  (1-u/signH D.row N)*cutEta D.χ D.row N u

/-- The integrated reference term is the difference of the gate and
clipped characteristic triple statistics, plus the exact late remainder. -/
theorem cut_asm_ref_clip_identity (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s R : ℝ) (Z : Config N) :
    let m := signm D.row N
    let h := signH D.row N
    let l := 20*m
    l ≤ h →
    (∀ i j : Fin N, IntervalIntegrable
      (fun u => (1-u/h)*cut_asm_visit_jet D n s i j u Z) volume 0 h) →
    (∀ i j : Fin N, ∀ e ∈ cut_twoVisitFactors i j,
      IntervalIntegrable (fun u => cut_asm_ref_coefficient₀ D N u*cut_raw D n N s i j u Z*
        cut_twoVisitC D.χ D.row i j Z e) volume l h ∧
      IntervalIntegrable (fun u => cut_asm_ref_coefficient₁ D N u*cut_raw D n N s i j u Z*
        cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)) volume l h) →
    cut_asm_taper_sum D.row (cut_asm_visit_jet D n s) Z =
      cut_triple D n N s (cut_asm_ref_coefficient₀ D N) (switchC D.χ D.row N) Z -
        cut_triple D n N s (cut_asm_ref_coefficient₁ D N) (cut_asm_visit_clip D N s R) Z +
        ((N:ℝ)*m)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ u in l..h, cut_asm_reference_remainder D n s R i j u Z := by
  intro m h l hlh hi hb
  have hm : 0 < m := signm_pos D.row hN
  have hl : 0 ≤ l := mul_nonneg (by norm_num) hm.le
  let W (i j : Fin N) (u : ℝ) := (1-u/h)*cut_asm_visit_jet D n s i j u Z
  let E (i j : Fin N) := cut_twoVisitFactors i j
  let A (i j : Fin N) (e : Fin N × Bool) (u : ℝ) :=
    cut_asm_ref_coefficient₀ D N u*cut_raw D n N s i j u Z*cut_twoVisitC D.χ D.row i j Z e
  let B (i j : Fin N) (e : Fin N × Bool) (u : ℝ) :=
    cut_asm_ref_coefficient₁ D N u*cut_raw D n N s i j u Z*
      cut_asm_visit_clip D N s R (Z (cut_twoVisitMark i j e.2)) (Z e.1)
  let Q (i j : Fin N) (u : ℝ) := cut_asm_reference_remainder D n s R i j u Z
  have hp (i j : Fin N) :
      m*(∫ u in (0:ℝ)..h, W i j u) =
        (∑ e ∈ E i j, ∫ u in l..h, A i j e u) -
        (∑ e ∈ E i j, ∫ u in l..h, B i j e u) + (∫ u in l..h, Q i j u) := by
    have hz : (∫ u in (0:ℝ)..l, W i j u) = 0 := by
      calc
        _ = ∫ _ in (0:ℝ)..l, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hl]
          intro u hu
          unfold W
          rw [cut_asm_early_visit D n hN s i j Z hu,mul_zero]
        _ = _ := intervalIntegral.integral_zero
    have hW : IntervalIntegrable (W i j) volume l h :=
      (hi i j).mono_set (by rw [uIcc_of_le hlh,uIcc_of_le (hl.trans hlh)]; exact Icc_subset_Icc_left hl)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hi i j).mono_set (by rw [uIcc_of_le hl,uIcc_of_le (hl.trans hlh)]; exact Icc_subset_Icc_right hlh)) hW
    rw [hz,zero_add] at hsplit
    have hAi := fun e he => (hb i j e he).1
    have hBi := fun e he => (hb i j e he).2
    have hAs : IntervalIntegrable (fun u => ∑ e ∈ E i j, A i j e u) volume l h := by
      have he : (fun u => ∑ e ∈ E i j, A i j e u) = ∑ e ∈ E i j, A i j e :=
        by funext u; rw [Finset.sum_apply]
      exact he.symm ▸ IntervalIntegrable.sum (E i j) hAi
    have hBs : IntervalIntegrable (fun u => ∑ e ∈ E i j, B i j e u) volume l h := by
      have he : (fun u => ∑ e ∈ E i j, B i j e u) = ∑ e ∈ E i j, B i j e :=
        by funext u; rw [Finset.sum_apply]
      exact he.symm ▸ IntervalIntegrable.sum (E i j) hBi
    have hEq (u : ℝ) : m*W i j u =
      (∑ e ∈ E i j, A i j e u) - (∑ e ∈ E i j, B i j e u) + Q i j u := by
      unfold A B Q W E cut_asm_ref_coefficient₀ cut_asm_ref_coefficient₁ cut_asm_reference_remainder
        cut_asm_normalized_visit_clip m h
      simp_rw [← Finset.mul_sum]
      ring
    have hQi : IntervalIntegrable (Q i j) volume l h := by
      have he : Q i j = fun u => m*W i j u -
          ((∑ e ∈ E i j, A i j e u)-(∑ e ∈ E i j, B i j e u)) := by
        funext u
        linarith only [hEq u]
      rw [he]
      exact (hW.const_mul _).sub (hAs.sub hBs)
    rw [← hsplit,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum hAi,← intervalIntegral.integral_finsetSum hBi]
    calc
      _ = ∫ u in l..h, (∑ e ∈ E i j, A i j e u) -
          (∑ e ∈ E i j, B i j e u) + Q i j u := by
        congr 1
        exact funext hEq
      _ = _ := by
        rw [intervalIntegral.integral_add (hAs.sub hBs) hQi,
          intervalIntegral.integral_sub hAs hBs]
  rw [cut_asm_triple_factors,cut_asm_triple_factors]
  unfold cut_asm_taper_sum
  change (N:ℝ)⁻¹*(∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ∫ u in (0:ℝ)..h, W i j u) =
    ((N:ℝ)*m)⁻¹*(_) - ((N:ℝ)*m)⁻¹*(_) + ((N:ℝ)*m)⁻¹*(_)
  rw [← mul_sub,← mul_add]
  have hNm : (N:ℝ)⁻¹ = ((N:ℝ)*m)⁻¹*m := by
    have hNp : (0:ℝ) < N := by exact_mod_cast hN
    field_simp [hNp.ne',hm.ne']
  nth_rw 1 [hNm]
  rw [mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa only [A,B,cut_twoVisitC,Finset.sum_sub_distrib] using hp i j

end RieszChaos.ProofsB
