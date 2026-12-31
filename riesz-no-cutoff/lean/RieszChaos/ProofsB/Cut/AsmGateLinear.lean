module

public import RieszChaos.ProofsB.Cut.AsmGateCorrection
public import RieszChaos.ProofsB.Cut.AsmVisitSupport
public import RieszChaos.ProofsB.Cut.AsmTripleReindex

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

/-- The pairwise remainder from linearizing the gate correction. -/
noncomputable def cut_asm_gate_error (D : CutTrial) (n N : ℕ) (s : ℝ)
    (γ : ℝ → ℝ) (Z : Config N) :=
  (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (20*signm D.row N)..signH D.row N, γ u * cut_raw D n N s i j u Z *
      (cutSwitch D.χ D.row i j Z - ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e)

set_option maxHeartbeats 700000 in
/-- The cutoff correction is the exact linear triple term, with the
original factor of m, and a signed two-visit remainder. -/
theorem cut_asm_gate_linear (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (hlh : 20*signm D.row N ≤ signH D.row N) (s : ℝ) (Z : Config N)
    (β : ℝ → ℝ) (hβ : Continuous β) :
    let γ := fun u => β u*cut_asm_eta_smooth D N u
    cut_asm_gate_correction D n N s β Z =
      signm D.row N * cut_triple D n N s γ (switchC D.χ D.row N) Z +
        cut_asm_gate_error D n N s γ Z := by
  intro γ
  let h := signH D.row N
  let l := 20*signm D.row N
  let m := signm D.row N
  have hm : 0 < m := swi_m_pos D.row hN
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hγ : Continuous γ := hβ.mul
    (continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp (continuous_id.div_const _)))
  have hraw (i j : Fin N) : Continuous (fun u => cut_raw D n N s i j u Z) := by
    have hc := (cut_moving_raw_regular D hf n hN ha i j).cont.comp
      ((continuous_const.add continuous_id).prodMk continuous_const :
        Continuous (fun u : ℝ => (s+u,(s,Z))))
    exact hc.congr (fun u => cut_moving_raw_eq D n N i j s u Z)
  let L (i j : Fin N) := fun u => γ u*cut_raw D n N s i j u Z
  let T (i j : Fin N) := ∑ e ∈ cut_twoVisitFactors i j, cut_twoVisitC D.χ D.row i j Z e
  let R (i j : Fin N) := cutSwitch D.χ D.row i j Z-T i j
  have hL (i j : Fin N) : Continuous (L i j) := hγ.mul (hraw i j)
  have hpair (i j : Fin N) :
      (∫ u in (0:ℝ)..h, β u*cutEta D.χ D.row N u*cutSwitch D.χ D.row i j Z*cut_raw D n N s i j u Z) =
        (∑ e ∈ cut_twoVisitFactors i j, ∫ u in l..h, L i j u*cut_twoVisitC D.χ D.row i j Z e) +
          ∫ u in l..h, L i j u*R i j := by
    have h₀ : (∫ u in (0:ℝ)..h, β u*cutEta D.χ D.row N u*
        cutSwitch D.χ D.row i j Z*cut_raw D n N s i j u Z) =
          ∫ u in (0:ℝ)..h, L i j u*cutSwitch D.χ D.row i j Z := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (signH_pos D.row hN).le]
      intro u hu
      dsimp only [L,γ,cut_asm_eta_smooth,cutEta]
      rw [smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu.1 (mul_nonneg (by norm_num) hm.le))]
      ring
    have hsmall : (∫ u in (0:ℝ)..l, L i j u*cutSwitch D.χ D.row i j Z) = 0 := by
      calc
        _ = ∫ _ in (0:ℝ)..l, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hl]
          intro u hu
          have he := (cut_asm_early_gate D hN hu).1
          dsimp only [L,γ,cut_asm_eta_smooth]
          rw [smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu.1 (mul_nonneg (by norm_num) hm.le))]
          change β u*cutEta D.χ D.row N u*cut_raw D n N s i j u Z*cutSwitch D.χ D.row i j Z = 0
          rw [he]
          ring
        _ = _ := intervalIntegral.integral_zero
    have hcont : Continuous (fun u => L i j u*cutSwitch D.χ D.row i j Z) :=
      (hL i j).mul continuous_const
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 l) (hcont.intervalIntegrable l h)
    rw [hsmall,zero_add] at hsplit
    have hi (e : Fin N × Bool) (_ : e ∈ cut_twoVisitFactors i j) :
        IntervalIntegrable (fun u => L i j u*cut_twoVisitC D.χ D.row i j Z e) volume l h :=
      ((hL i j).mul continuous_const).intervalIntegrable l h
    have hir : IntervalIntegrable (fun u => L i j u*R i j) volume l h :=
      ((hL i j).mul continuous_const).intervalIntegrable l h
    have hfin : IntervalIntegrable (fun u => ∑ e ∈ cut_twoVisitFactors i j,
        L i j u*cut_twoVisitC D.χ D.row i j Z e) volume l h := by
      have hEq : (fun u => ∑ e ∈ cut_twoVisitFactors i j, L i j u*cut_twoVisitC D.χ D.row i j Z e) =
          ∑ e ∈ cut_twoVisitFactors i j, (fun u => L i j u*cut_twoVisitC D.χ D.row i j Z e) := by
        funext u
        rw [Finset.sum_apply]
      exact hEq.symm ▸ IntervalIntegrable.sum (cut_twoVisitFactors i j) hi
    rw [h₀,← hsplit,← intervalIntegral.integral_finsetSum hi]
    calc
      _ = ∫ u in l..h, (∑ e ∈ cut_twoVisitFactors i j, L i j u*cut_twoVisitC D.χ D.row i j Z e) +
          L i j u*R i j := by
        congr 1
        funext u
        rw [← Finset.mul_sum]
        unfold R T
        ring
      _ = _ := intervalIntegral.integral_add hfin hir
  rw [cut_asm_triple_factors]
  unfold cut_asm_gate_correction cut_asm_gate_error
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hscale : m * ((N:ℝ)*m)⁻¹ = (N:ℝ)⁻¹ := by field_simp [hN'.ne',hm.ne']
  change _ = m*(((N:ℝ)*m)⁻¹*_) + _
  rw [← mul_assoc,hscale,← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hpair i j

end RieszChaos.ProofsB
