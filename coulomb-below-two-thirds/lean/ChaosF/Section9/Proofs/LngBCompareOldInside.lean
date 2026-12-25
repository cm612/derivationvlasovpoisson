module

public import ChaosF.Section9.Proofs.LngBCompareOldNear
public import ChaosF.Section9.Proofs.LngBCompareExterior
public import ChaosF.Section9.Proofs.LngBCompareFarCap
public import ChaosF.Section9.Proofs.OmiBounded
public import ChaosF.Section9.Proofs.OmiCrossCost

/-! # Same-group work of a regular label on an old block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb)
open S9 Set MeasureTheory Classical

theorem lngB_compare_old_inside (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (Z : ℝ → Config N), E.Solution Z → ∀ te ∈ Icc 0 T, ∀ R : Run N,
      R.Valid E Z te pad Cf cf r → ∀ l < nSteps (blockLen T N) te, ∀ i, i ∉ R.U E Z te l →
        let D := R.block E Z te l
        (∫ u in (0 : ℝ)..D.tf, lngB_compare_inside E (D.γ u) (D.grp i)) ≤
          (N : ℝ) ^ (-(1 / 100 : ℝ)) * scBigH N := by
  let A := (r.m₀ : ℝ) + 1
  let C' := 1 + 2 * (r.m₀ : ℝ) * r.CR
  have hr₀ : 0 ≤ r.CR := zero_le_one.trans hr.1
  have hC' : 0 < C' := by unfold C'; positivity
  obtain ⟨c, hc, Nn, hnear⟩ := lngB_compare_old_near T pad Cf cf r hr A (by unfold A; positivity)
  obtain ⟨C, hC, Ng, hgroup⟩ := omi_bounded_set r.m₀
  obtain ⟨Ns, hscale⟩ := lngB_compare_old_scale C C' hC hC'
  refine ⟨Nn + Ng + Ns, ?_⟩
  intro E hE hT N hN₀ hN Z hZ te hte R hR l hl i hi D
  have hl' : l < nSteps (blockLen E.T N) te := by simpa only [hT] using hl
  have hReady := (hR l hl').1
  have hD := hReady.physical
  let B := D.grp i
  have hiO : i ∉ D.O := fun h => hi (Finset.mem_union_left _ h)
  have hcard : B.card ≤ r.m₀ := hReady.ref.size i hiO
  have hs : B \ R.U E Z te l = B := Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_left.mpr fun _ hj => ChaosF.Proofs.grp_before_disj D (R.H l) hD.omitted hi hj)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hlp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn (by norm_num [eta])
  let M := likelihoodScale N * scBigH N
  have hH : 0 ≤ scBigH N := Real.rpow_nonneg hp.le _
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans hlp) hH
  have htH : D.tf ≤ scBigH N := omi_block_tf hE.data.T_pos hN te l
  have hH₁ : scBigH N ≤ 1 := by
    unfold scBigH powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hps : (N : ℝ) ^ (-10 : ℝ) ≤ scBigH N := by
    unfold scBigH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hfar : ∀ j, (∫ u in (0 : ℝ)..D.tf, lngB_compare_far D u j) ≤ 2 * r.CR * M := by
    intro j
    have h := hReady.force.absolute j 0 ⟨le_rfl, hD.range.1⟩ D.tf ⟨hD.range.1, le_rfl⟩
    change (∫ u in (0 : ℝ)..D.tf, lngB_compare_far D u j) ≤ _ at h
    refine h.trans ?_
    have hsum : D.tf - 0 + (N : ℝ) ^ (-10 : ℝ) ≤ 2 * scBigH N := by linarith
    have hm' : scBigH N ≤ M := le_mul_of_one_le_left hH hlp
    linarith [mul_le_mul_of_nonneg_left hsum hr₀,
      mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * r.CR by positivity)]
  have hB : (B.card : ℝ) ≤ A * likelihoodScale N := by
    have h : (B.card : ℝ) ≤ r.m₀ := by exact_mod_cast hcard
    exact (h.trans (by unfold A; linarith)).trans (le_mul_of_one_le_right (by unfold A; positivity) hlp)
  obtain ⟨hint, hbnd⟩ := hnear E hE hT N (by omega) hN Z hZ te hte R hR l hl B hB
  change IntervalIntegrable (fun u => ∑ j ∈ B \ R.U E Z te l,
    lngB_compare_near E (D.γ u) (sc eb N) D.grp j) volume 0 D.tf at hint
  change (∫ u in (0 : ℝ)..D.tf, ∑ j ∈ B \ R.U E Z te l,
    lngB_compare_near E (D.γ u) (sc eb N) D.grp j) ≤ _ at hbnd
  rw [hs] at hint hbnd
  let Fnear := fun u => ∑ j ∈ B, ∑ k ∈ Finset.univ.filter
    (fun k => k ∉ D.grp j ∧ D.r u j k ≤ sc eb N), D.F u j k
  have hnearEq : (fun u => ∑ j ∈ B, lngB_compare_near E (D.γ u) (sc eb N) D.grp j) = Fnear := by
    funext u
    dsimp only [Fnear]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold lngB_compare_near
    refine Finset.sum_congr ?_ fun _ _ => rfl
    apply Finset.filter_congr
    intro k _
    exact Iff.rfl
  rw [hnearEq] at hint hbnd
  have hnearM : (∫ u in (0 : ℝ)..D.tf, Fnear u) ≤ M := by
    refine hbnd.trans ?_
    exact mul_le_of_le_one_left hM (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hext := lngB_compare_ext_sum hN D hD i M (2 * r.CR * M) hfar ⟨hint, hnearM⟩
  have hcB : (B.card : ℝ) ≤ r.m₀ := by exact_mod_cast hcard
  have hext' := hext.trans (show M + (B.card : ℝ) * (2 * r.CR * M) ≤ C' * M from by
    unfold C'
    nlinarith [mul_le_mul_of_nonneg_right hcB (show 0 ≤ 2 * r.CR * M by positivity)])
  let fext := fun u : ℝ => ∑ j ∈ B, ‖charge N • ∑ k ∈ Finset.univ.filter (fun k => k ∉ B),
    E.K N ((Z u j).1 - (Z u k).1)‖
  have hshift (f : ℝ → ℝ) : (∫ u in (0 : ℝ)..D.tf, f (D.t₀ + u)) =
      ∫ u in D.t₀..D.t₀ + D.tf, f u := by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left
      (a := (0 : ℝ)) (b := D.tf) f D.t₀
  change (∫ u in (0 : ℝ)..D.tf, fext (D.t₀ + u)) ≤ _ at hext'
  rw [hshift] at hext'
  have hg := hgroup E hE.cut hE.beta N (by omega) hN Z hZ D.t₀ (D.t₀ + D.tf)
    (by linarith [hD.range.1]) (by linarith [htH.trans hH₁]) B hcard (C' * M) hext'
  rw [add_sub_cancel_left] at hg
  change (∫ u in (0 : ℝ)..D.tf, lngB_compare_inside E (Z (D.t₀ + u)) B) ≤ _
  rw [hshift (fun u => lngB_compare_inside E (Z u) B)]
  exact hg.trans (hscale N (by omega) hN E.β hE.beta D.tf ⟨hD.range.1, htH⟩)

end ChaosF.Proofs
