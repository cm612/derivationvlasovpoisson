module

public import ChaosF.Section9.Proofs.LngBExtCross
public import ChaosF.Section9.Proofs.OmiCrossCost
public import ChaosF.Section9.Proofs.OmiMixedScales

/-! # Part F, Section 9: cross-group impulse in the reverse comparison (L11163–11177) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eb eUm ehs)
open MeasureTheory Set Classical

theorem lngB_compare_cross (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (A : ℝ) (_ha : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (Z : ℝ → Config N), E.Solution Z →
      ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ A * likelihoodScale N →
        let D := R.block E Z te l
        let U := R.U E Z te l
        (∫ u in (0 : ℝ)..D.tf, ∑ i ∈ B \ U, ∑ j ∈ Finset.univ.filter
          (fun j => j ∉ U ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j) ≤
          (N : ℝ) ^ (-c) * (likelihoodScale N * scBigH N) := by
  let r' : RunConst := {r with CR := max A r.CR}
  have hr' : r'.Pos := ⟨hr.1.trans (le_max_right _ _), hr.2⟩
  obtain ⟨c, hc, N₀, hbudget⟩ := omi_mixed_budget r' hr'
  refine ⟨c, hc, N₀, ?_⟩
  intro E hE hT N hN' hN Z _ te _ R hR l hl B hB D U
  let H := R.H l
  let S := B \ U
  let k := max R.k (B.card : ℝ)
  let M := r.C * logScale N ^ r.m * (charge N / D.ε) * (1 / sc eUm N + scBigH N / sc ehs N)
  rw [← hT] at hl
  obtain ⟨hReady, hh, _, hY, hreg⟩ := hR l hl
  have hD : D.Physical E.T pad E.f := hReady.physical
  have htf : D.tf ≤ scBigH N := omi_block_tf hE.data.T_pos hN te l
  have hS : Disjoint S (H.before D H.len) :=
    Finset.disjoint_left.mpr fun i hi hiU => (Finset.mem_sdiff.mp hi).2 hiU
  have hk : 0 ≤ k := (Nat.cast_nonneg _).trans (le_max_right _ _)
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hku : k ≤ r'.CR * likelihoodScale N :=
    max_le (hReady.k_up.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))
      (hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
  have hY' : H.Y D D.tf ≤ (N : ℝ) ^ (-r'.c) * k * min (scBigH N) (scds N) := by
    refine hY.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)) ?_)
    exact le_min (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hY₀ : 0 ≤ H.Y D D.tf := by
    unfold S3.Entries.Y
    exact intervalIntegral.integral_nonneg_of_forall hD.range.1 (fun u =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j)
  have hM : 0 ≤ M := by
    have hC := hr.2.2.1
    have hl₀ := zero_le_one.trans (st_logScale_one hN)
    have hε : 0 < D.ε := block_eps_pos D hN
    dsimp only [M]
    unfold charge sc scBigH powScale
    positivity
  have hcard : (S.card : ℝ) ≤ k := by
    have h : (S.card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : S ⊆ B)
    exact h.trans (le_max_right _ _)
  have hcross : (∑ i ∈ S, H.crossI D 0 (min D.tf (H.entry D i)) i) ≤ k * M := by
    calc
      _ ≤ ∑ _i ∈ S, M :=
        Finset.sum_le_sum fun i _ => omi_cross_cost hN D hD H hh hr.2.2.1 hreg htf i
      _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM
  have hcost := hbudget N hN' hN E.β hE.beta k (H.Y D D.tf) hk hku hY'
  change (1 + r.C) * H.Y D D.tf + k * M ≤ _ at hcost
  refine (lngB_ext_cross hN D hD H hh S hS).trans ?_
  refine (add_le_add (hreg.displaced D.tf ⟨hD.range.1, le_rfl⟩) hcross).trans ?_
  exact (show r.C * H.Y D D.tf + k * M ≤ (1 + r.C) * H.Y D D.tf + k * M by linarith).trans hcost

end ChaosF.Proofs
