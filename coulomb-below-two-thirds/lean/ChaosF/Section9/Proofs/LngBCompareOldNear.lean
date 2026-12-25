module

public import ChaosF.Section9.Proofs.LngBCompareSplit
public import ChaosF.Section9.Proofs.LngBCompareCross
public import ChaosF.Section9.Proofs.OmiMixed
public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: near impulses in old blocks (L11163–11177) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb)
open MeasureTheory Set Classical

private lemma lngB_compare_filter_int {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (S : Finset (Fin N))
    (P : Fin N → Fin N → Prop) [decP : ∀ i j, Decidable (P i j)] :
    IntervalIntegrable (fun u => ∑ i ∈ S, ∑ j ∈ Finset.univ.filter
      (fun j => P i j ∧ D.r u i j ≤ sc eb N), D.F u i j) volume 0 D.tf := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
  refine integrable_finsetSum _ fun i _ =>
    omi_filter_cont (fun u j => D.F u i j) (fun u j => P i j ∧ D.r u i j ≤ sc eb N)
      (phys_F D hD hN i) ?_
  intro j
  by_cases h : P i j
  · simpa only [h, true_and] using (closed_r D hD hN i j (sc eb N)).measurableSet
  · simp [h]

private lemma lngB_compare_near_point {N : ℕ} (D : Block N) (S U : Finset (Fin N))
    (hs : Disjoint S U) (u : ℝ) :
    (∑ i ∈ S, ∑ j ∈ Finset.univ.filter (fun j => j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
      (∑ i ∈ S, ∑ j ∈ Finset.univ.filter
        (fun j => (j ∉ U ∧ j ∉ D.grp i) ∧ D.r u i j ≤ sc eb N), D.F u i j) +
      ∑ j ∈ U, ∑ i ∈ Finset.univ.filter (fun i => i ∉ U ∧ D.r u j i ≤ sc eb N), D.F u j i := by
  let K := fun i => Finset.univ.filter (fun j => j ∉ D.grp i ∧ D.r u i j ≤ sc eb N)
  let F := fun i j => if D.r u i j ≤ sc eb N then D.F u i j else 0
  have hsplit (i : Fin N) : ∑ j ∈ K i, D.F u i j =
      (∑ j ∈ Finset.univ.filter (fun j => (j ∉ U ∧ j ∉ D.grp i) ∧ D.r u i j ≤ sc eb N),
        D.F u i j) + ∑ j ∈ (K i).filter (fun j => ¬ j ∉ U), D.F u i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (K i) (fun j => j ∉ U)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  calc
    _ ≤ ∑ i ∈ S, ((∑ j ∈ Finset.univ.filter
        (fun j => (j ∉ U ∧ j ∉ D.grp i) ∧ D.r u i j ≤ sc eb N), D.F u i j) + ∑ j ∈ U, F i j) := by
      refine Finset.sum_le_sum fun i _ => (hsplit i).le.trans (add_le_add le_rfl ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => rg_F_nonneg D u i j)
      intro j hj
      obtain ⟨hj, hjU⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨not_not.mp hjU, (Finset.mem_filter.mp hj).2.2⟩
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      apply add_le_add le_rfl
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        _ = ∑ i ∈ S.filter (fun i => D.r u j i ≤ sc eb N), D.F u j i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hr : D.r u j i = D.r u i j := by simp only [Block.r, norm_sub_rev (D.γ u j).1]
          have hf : D.F u j i = D.F u i j := by
            unfold Block.F Sparse.pairF
            rw [← neg_sub (D.γ u i).1 (D.γ u j).1, coreForce_neg, norm_neg]
          simp only [F, hr, hf]
        _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => rg_F_nonneg D u j i)
          intro i hi
          obtain ⟨hiS, hiR⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hs hiS, hiR⟩

theorem lngB_compare_old_near (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (A : ℝ) (ha : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z →
      ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ A * likelihoodScale N →
        let D := R.block E Z te l
        let U := R.U E Z te l
        let F := fun u => ∑ i ∈ B \ U, lngB_compare_near E (D.γ u) (sc eb N) D.grp i
        IntervalIntegrable F volume 0 D.tf ∧
          (∫ u in (0 : ℝ)..D.tf, F u) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N) := by
  obtain ⟨cx, hcx, Nx, hNx⟩ := lngB_compare_cross T pad Cf cf r hr A ha
  obtain ⟨cm, hcm, Nm, hNm⟩ := omi_mixed_pairs T pad Cf cf r hr
  let c := min cx cm / 2
  have hc : 0 < c := half_pos (lt_min hcx hcm)
  obtain ⟨Na, hNa⟩ := S9.lp_absorb 2 c hc
  refine ⟨c, hc, Nx + Nm + Na, ?_⟩
  intro E hE hT N hN' hN Z hZ te hte R hR l hl B hB D U F
  let S := B \ U
  have hS : Disjoint S U := Finset.disjoint_left.mpr fun _ hi hiU => (Finset.mem_sdiff.mp hi).2 hiU
  have hD : D.Physical E.T pad E.f := ((hR l (by simpa only [hT] using hl)).1).physical
  have hF : IntervalIntegrable F volume 0 D.tf := by
    convert lngB_compare_filter_int D hD hN S (fun i j => j ∉ D.grp i)
      (decP := fun i j => inferInstance) using 1
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold lngB_compare_near
    refine Finset.sum_congr ?_ fun _ _ => rfl
    apply Finset.filter_congr
    intro j _
    exact Iff.rfl
  refine ⟨hF, ?_⟩
  let G := fun u => ∑ i ∈ S, ∑ j ∈ Finset.univ.filter
    (fun j => (j ∉ U ∧ j ∉ D.grp i) ∧ D.r u i j ≤ sc eb N), D.F u i j
  let J := fun u => ∑ j ∈ U, ∑ i ∈ Finset.univ.filter (fun i => i ∉ U ∧ D.r u j i ≤ sc eb N), D.F u j i
  have hG : IntervalIntegrable G volume 0 D.tf :=
    lngB_compare_filter_int D hD hN S (fun i j => j ∉ U ∧ j ∉ D.grp i) (decP := fun i j => inferInstance)
  have hJ : IntervalIntegrable J volume 0 D.tf :=
    lngB_compare_filter_int D hD hN U (fun _ i => i ∉ U) (decP := fun i j => inferInstance)
  let M := likelihoodScale N * scBigH N
  have hM : 0 ≤ M := by dsimp [M, likelihoodScale, scBigH, powScale]; positivity
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hx := hNx E hE hT N (by omega) hN Z hZ te hte R hR l hl B hB
  have hx' : (∫ u in (0 : ℝ)..D.tf, G u) ≤ (N : ℝ) ^ (-cx) * M := by
    convert hx using 1
    apply intervalIntegral.integral_congr
    intro u _
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [D, U, Finset.mem_filter, and_assoc]
  have hm := hNm E hE hT N (by omega) hN Z hZ te hte R hR l hl
  have hmin : min (scd N) (sc eb N) = sc eb N :=
    min_eq_right (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [scd, powScale, eb, eta]))
  rw [hmin, ← hT] at hm
  let a := startOf (blockLen E.T N) l
  let b := endOf (blockLen E.T N) te l
  have hm' : (∫ u in (0 : ℝ)..D.tf, J u) ≤ (N : ℝ) ^ (-cm) * M := by
    let K := fun u => ∑ j ∈ U, ∑ i ∈ Finset.univ.filter
      (fun i => i ∉ U ∧ ‖(Z u j).1 - (Z u i).1‖ ≤ sc eb N), charge N * ‖E.K N ((Z u j).1 - (Z u i).1)‖
    change (∫ u in (0 : ℝ)..(b - a), K (a + u)) ≤ _
    rw [intervalIntegral.integral_comp_add_left, add_zero, show a + (b - a) = b by ring]
    exact hm
  have hcx' : 2 * c ≤ cx := by dsimp [c]; linarith [min_le_left cx cm]
  have hcm' : 2 * c ≤ cm := by dsimp [c]; linarith [min_le_right cx cm]
  have hcap : (N : ℝ) ^ (-cx) + (N : ℝ) ^ (-cm) ≤ (N : ℝ) ^ (-c) := by
    calc
      _ ≤ (N : ℝ) ^ (-(2 * c)) + (N : ℝ) ^ (-(2 * c)) :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      _ = 2 * (N : ℝ) ^ (-(2 * c)) := by ring
      _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (-(2 * c)) :=
        mul_le_mul_of_nonneg_right (hNa N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
  calc
    _ ≤ ∫ u in (0 : ℝ)..D.tf, G u + J u :=
      intervalIntegral.integral_mono_on hD.range.1 hF (hG.add hJ) (fun u _ => lngB_compare_near_point D S U hS u)
    _ ≤ (N : ℝ) ^ (-cx) * M + (N : ℝ) ^ (-cm) * M := by
      rw [intervalIntegral.integral_add hG hJ]
      exact add_le_add hx' hm'
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hcap hM

end ChaosF.Proofs
