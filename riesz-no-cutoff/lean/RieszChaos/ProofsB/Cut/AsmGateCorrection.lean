module

public import RieszChaos.ProofsB.Cut.AsmTaperJet

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

/-- The removed part of a pair statistic, with a deterministic taper or
the constant weight for time averaging. -/
noncomputable def cut_asm_gate_correction (D : CutTrial) (n N : ℕ) (s : ℝ)
    (β : ℝ → ℝ) (Z : Config N) :=
  (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (0:ℝ)..signH D.row N, β u * cutEta D.χ D.row N u *
      cutSwitch D.χ D.row i j Z * cut_raw D n N s i j u Z

set_option maxHeartbeats 550000 in
/-- The exact switched primitive and averaged statistic equal their
ungated values minus the corresponding gate corrections. -/
theorem cut_asm_gate_correct (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (Z : Config N) :
    let h := signH D.row N
    cut_primitive D n N s Z = cutP D.row (cut_raw D n N) s Z -
      cut_asm_gate_correction D n N s (fun u => 1-u/h) Z ∧
    h * cutA D.row (cutL D.χ D.row (cut_raw D n N)) s Z =
      h * cutA D.row (cut_raw D n N) s Z -
      cut_asm_gate_correction D n N s (fun _ => 1) Z := by
  intro h
  have hh : 0 < h := signH_pos D.row hN
  have hη : ContinuousOn (cutEta D.χ D.row N) (Icc 0 h) := by
    have hc : Continuous (cut_asm_eta_smooth D N) :=
      continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp (continuous_id.div_const _))
    refine hc.continuousOn.congr fun u hu => ?_
    unfold cut_asm_eta_smooth cutEta
    rw [smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu.1 (by positivity [signm_pos D.row hN]))]
  have hraw (i j : Fin N) : Continuous (fun u => cut_raw D n N s i j u Z) := by
    have hf' := (cut_moving_raw_regular D hf n hN ha i j).cont.comp
      ((continuous_const.add continuous_id).prodMk continuous_const :
        Continuous (fun u : ℝ => (s+u,(s,Z))))
    exact hf'.congr (fun u => cut_moving_raw_eq D n N i j s u Z)
  have hpair (β : ℝ → ℝ) (hb : Continuous β) (i j : Fin N) :
      (∫ u in (0:ℝ)..h, β u*cutL D.χ D.row (cut_raw D n N) s i j u Z) =
        (∫ u in (0:ℝ)..h, β u*cut_raw D n N s i j u Z) -
        (∫ u in (0:ℝ)..h, β u*cutEta D.χ D.row N u*cutSwitch D.χ D.row i j Z*cut_raw D n N s i j u Z) := by
    have h₀ : IntervalIntegrable (fun u => β u*cut_raw D n N s i j u Z) volume 0 h :=
      (hb.mul (hraw i j)).intervalIntegrable _ _
    have h₁ : IntervalIntegrable (fun u => β u*cutEta D.χ D.row N u*
        cutSwitch D.χ D.row i j Z*cut_raw D n N s i j u Z) volume 0 h := by
      rw [← uIcc_of_le hh.le] at hη
      exact (((hb.continuousOn.mul hη).mul continuousOn_const).mul (hraw i j).continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_sub h₀ h₁]
    congr 1
    funext u
    unfold cutL
    ring
  let S (F : Fin N → Fin N → ℝ) := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), F i j
  let P (β : ℝ → ℝ) := S fun i j => ∫ u in (0:ℝ)..h, β u*cut_raw D n N s i j u Z
  let C (β : ℝ → ℝ) := S fun i j => ∫ u in (0:ℝ)..h,
    β u*cutEta D.χ D.row N u*cutSwitch D.χ D.row i j Z*cut_raw D n N s i j u Z
  have hsum (β : ℝ → ℝ) (hb : Continuous β) :
      (S fun i j => ∫ u in (0:ℝ)..h, β u*cutL D.χ D.row (cut_raw D n N) s i j u Z) =
        P β-C β := by
    calc
      _ = S (fun i j => (∫ u in (0:ℝ)..h, β u*cut_raw D n N s i j u Z) -
          (∫ u in (0:ℝ)..h,
            β u*cutEta D.χ D.row N u*cutSwitch D.χ D.row i j Z*cut_raw D n N s i j u Z)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpair β hb i j
      _ = _ := by
        dsimp only [S,P,C]
        simp only [Finset.sum_sub_distrib]
  constructor
  · let β := fun u : ℝ => 1-u/h
    change (N:ℝ)⁻¹ *
      (S fun i j => ∫ u in (0:ℝ)..h, β u*cutL D.χ D.row (cut_raw D n N) s i j u Z) =
        (N:ℝ)⁻¹*P β-(N:ℝ)⁻¹*C β
    rw [hsum β (continuous_const.sub (continuous_id.div_const _)),mul_sub]
  · have he : h*((N:ℝ)*h)⁻¹ = (N:ℝ)⁻¹ := by
      have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp [hN',hh.ne']
    have hsum' : (S fun i j => ∫ u in (0:ℝ)..h, cutL D.χ D.row (cut_raw D n N) s i j u Z) =
        (S fun i j => ∫ u in (0:ℝ)..h, cut_raw D n N s i j u Z) - C (fun _ => 1) := by
      simpa only [P,one_mul] using hsum (fun _ => 1) continuous_const
    change h*(((N:ℝ)*h)⁻¹ *
      (S fun i j => ∫ u in (0:ℝ)..h, cutL D.χ D.row (cut_raw D n N) s i j u Z)) =
        h*(((N:ℝ)*h)⁻¹*(S fun i j => ∫ u in (0:ℝ)..h, cut_raw D n N s i j u Z)) -
          (N:ℝ)⁻¹*C (fun _ => 1)
    rw [← mul_assoc,← mul_assoc,he,hsum',mul_sub]

end RieszChaos.ProofsB
