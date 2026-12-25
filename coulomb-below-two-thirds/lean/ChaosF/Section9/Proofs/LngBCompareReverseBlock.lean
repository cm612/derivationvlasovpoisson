module

public import ChaosF.Section9.Proofs.LngBCompareOldInside
public import ChaosF.Section9.Proofs.LngBComparePoint
public import ChaosF.Section3.Proofs.HistoryLocal

/-! # Reverse comparison on a single old block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eb)
open S9 Set MeasureTheory Classical

theorem lngB_compare_reverse_block (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (A : ℝ) (ha : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z →
      ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ A * likelihoodScale N →
      (∫ u in startOf (blockLen T N) l..endOf (blockLen T N) te l,
        lngB_compare_reverse_row E (Z u) (R.U E Z te l) B) ≤
        (3 * (A * likelihoodScale N) * (N : ℝ) ^ (-(1 / 100 : ℝ)) +
          (N : ℝ) ^ (-c) * likelihoodScale N) * scBigH N := by
  obtain ⟨Ni, hInside⟩ := lngB_compare_old_inside T pad Cf cf r hr
  obtain ⟨c, hc, Nn, hNear⟩ := lngB_compare_old_near T pad Cf cf r hr A ha
  obtain ⟨Nf, hFar⟩ := lngB_compare_far_cap A
  refine ⟨c, hc, Ni + Nn + Nf, ?_⟩
  intro E hE hT N hN₀ hN Z hZ te hte R hR l hl B hB
  let D := R.block E Z te l
  let U := R.U E Z te l
  let M := (N : ℝ) ^ (-(1 / 100 : ℝ))
  let C := A * likelihoodScale N
  let F := fun v => lngB_compare_reverse_row E (Z v) U B
  let G := fun u => lngB_compare_cost E (D.γ u) (sc eb N) D.grp B U
  let H := fun u => ∑ i ∈ B \ U, lngB_compare_near E (D.γ u) (sc eb N) D.grp i
  have hl' : l < nSteps (blockLen E.T N) te := by simpa only [hT] using hl
  have hD := (hR l hl').1.physical
  have ht : 0 ≤ D.tf := hD.range.1
  have htH : D.tf ≤ scBigH N := omi_block_tf hE.data.T_pos hN te l
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < sc eb N := Real.rpow_pos_of_pos hp _
  have hxb : sc xb N ≤ sc eb N :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num [xb, eb, eta])
  have hcap : (B.card : ℝ) * (charge N * (sc eb N ^ 2)⁻¹) ≤ M :=
    (mul_le_mul_of_nonneg_right hB (by unfold charge; positivity)).trans
      (hFar N (by omega) hN (sc eb N) hxb)
  have hcont (i : Fin N) : Continuous (fun u => lngB_compare_inside E (D.γ u) (D.grp i)) :=
    (lngB_compare_inside_cont hN E hE.cut Z hZ (D.grp i)).comp (continuous_const.add continuous_id)
  have hG : IntervalIntegrable G volume 0 D.tf :=
    ((lngB_compare_cost_cont hN E hE.cut Z hZ (sc eb N) D.grp B U).comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hGc : (∫ u in (0 : ℝ)..D.tf, G u) ≤ 3 * C * M * scBigH N :=
    lngB_compare_cost_int E D.γ (sc eb N) D.grp B U 0 D.tf C M ht (by simpa using htH)
      (Real.rpow_nonneg hp.le _) hB hcap (fun i => (hcont i).continuousOn)
      (fun i hi => hInside E hE hT N (by omega) hN Z hZ te hte R hR l hl i (Finset.mem_sdiff.mp hi).2)
  obtain ⟨hH, hHc⟩ := hNear E hE hT N (by omega) hN Z hZ te hte R hR l hl B hB
  have hF : IntervalIntegrable (fun u => F (D.t₀ + u)) volume 0 D.tf :=
    ((lngB_compare_rev_cont hN E hE.cut Z hZ U B).comp
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hrows : (∫ u in (0 : ℝ)..D.tf, F (D.t₀ + u)) ≤
      (3 * C * M + (N : ℝ) ^ (-c) * likelihoodScale N) * scBigH N := by
    calc
      _ ≤ ∫ u in (0 : ℝ)..D.tf, G u + H u := by
        refine intervalIntegral.integral_mono_on ht hF (hG.add hH) fun u _ => ?_
        exact lngB_compare_cost_split hN E hE.cut (D.γ u) (sc eb N) hd D.grp
          (grp_self D) B U
      _ = (∫ u in (0 : ℝ)..D.tf, G u) + ∫ u in (0 : ℝ)..D.tf, H u :=
        intervalIntegral.integral_add hG hH
      _ ≤ _ := by linarith only [hGc, hHc]
  let a := startOf (blockLen E.T N) l
  let b := endOf (blockLen E.T N) te l
  change (∫ u in (0 : ℝ)..(b - a), F (a + u)) ≤ _ at hrows
  rw [intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring] at hrows
  simpa only [a, b, F, U, C, M, hT] using hrows

end ChaosF.Proofs
