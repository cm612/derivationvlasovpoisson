module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section9.Proofs.OmiMixedInt

/-! # Part F, Section 9: far exterior force on a block (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb)
open Set MeasureTheory Classical

theorem lngB_ext_far (pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) {N : ℕ} (_hN : 2 ≤ N)
    (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (_hE : E.Good pad Cf cf)
    (hR : R.Valid E Z te pad Cf cf r) (l : ℕ) (hl : l < nSteps (blockLen E.T N) te)
    (i : Fin N) :
    (∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l,
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < ‖(Z u j).1 - (Z u i).1‖),
        charge N * ‖E.K N ((Z u j).1 - (Z u i).1)‖) ≤
      r.CR * (blockLen E.T N + (N : ℝ) ^ (-10 : ℝ)) := by
  let D := R.block E Z te l
  let L := blockLen E.T N
  let a := startOf L l
  let b := endOf L te l
  let F := fun u => ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < ‖(Z u j).1 - (Z u i).1‖),
    charge N * ‖E.K N ((Z u j).1 - (Z u i).1)‖
  have hReady : D.Ready E.T pad Cf cf r.m₀ r.m₁ r.K r.CR E.f := (hR l hl).1
  have ht₀ : (0 : ℝ) ∈ Icc 0 D.tf := ⟨le_rfl, hReady.physical.range.1⟩
  have ht₁ : D.tf ∈ Icc 0 D.tf := ⟨hReady.physical.range.1, le_rfl⟩
  have h := hReady.force.absolute i 0 ht₀ D.tf ht₁
  change (∫ u in (0 : ℝ)..(b - a), F (a + u)) ≤
    r.CR * ((b - a) - 0 + (N : ℝ) ^ (-10 : ℝ)) at h
  rw [intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring, sub_zero] at h
  have ht : b - a ≤ L := by
    have hb : b ≤ ((l : ℝ) + 1) * L := min_le_left _ _
    change b - (l : ℝ) * L ≤ L
    linarith only [hb, show ((l : ℝ) + 1) * L = (l : ℝ) * L + L by ring]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (zero_le_one.trans hr.1))

theorem lngB_ext_far_integrable {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hsol : E.Solution Z) {te : ℝ} (hte : te ∈ Icc 0 E.T) (i : Fin N) :
    IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ sc eb N < ‖(Z u j).1 - (Z u i).1‖),
        charge N * ‖E.K N ((Z u j).1 - (Z u i).1)‖) volume 0 te := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hZ : Continuous Z :=
    continuous_iff_continuousAt.mpr fun u => (hsol.2 u).continuousAt
  have hpos (j : Fin N) : Continuous fun u => (Z u j).1 := ((continuous_apply j).comp hZ).fst
  let X := fun j u => (Z u j).1 - (Z u i).1
  have hX (j : Fin N) : Continuous (X j) := (hpos j).sub (hpos i)
  have hK (j : Fin N) : Continuous fun u => E.K N (X j u) := by
    by_cases hj : j = i
    · subst j
      simpa only [X, sub_self] using (continuous_const : Continuous fun _u : ℝ => E.K N 0)
    · refine continuous_iff_continuousAt.mpr fun u => ?_
      have hne : X j u ≠ 0 := sub_ne_zero.mpr (hsol.1 u j i hj)
      exact (coreForce_contAt hζ.smooth.continuousOn hε hne).comp (hX j).continuousAt
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hte.1).mpr ?_
  refine omi_filter_cont (fun u j => charge N * ‖E.K N (X j u)‖)
    (fun u j => j ≠ i ∧ sc eb N < ‖X j u‖)
    (fun j => (continuous_const.mul (hK j).norm).continuousOn) ?_
  intro j
  by_cases hj : j = i
  · simp [hj]
  · have he : {u : ℝ | j ≠ i ∧ sc eb N < ‖X j u‖} = {u : ℝ | sc eb N < ‖X j u‖} := by
      ext u
      exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
    rw [he]
    exact measurableSet_Icc.inter (isOpen_lt continuous_const (hX j).norm).measurableSet

#print axioms lngB_ext_far
#print axioms lngB_ext_far_integrable

end ChaosF.Proofs
