module

public import ChaosF.Section9.Proofs.OmiRegularGrid
public import ChaosF.Section4.Proofs.ContactCountFinal
public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section3.Proofs.WkFixedUnif

/-! # Tested total allowance of the canonical inner steps -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical

lemma omi_regular_ceil_bound {T te s x : ℝ} (hte : te ≤ T) (hte₀ : 0 ≤ te)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hx : s/2 ≤ x) :
    (nSteps x te : ℝ) ≤ (2*T+1)/s := by
  have hx₀ : 0 < x := (half_pos hs).trans_le hx
  have hceil := (Nat.ceil_lt_add_one (div_nonneg hte₀ hx₀.le)).le
  have hdiv : te / x ≤ T / (s/2) :=
    (div_le_div_of_nonneg_left hte₀ (half_pos hs) hx).trans
      (div_le_div_of_nonneg_right hte (half_pos hs).le)
  have he : T / (s/2) = (2*T)/s := by ring
  have hs' : 1 ≤ 1/s := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hs₁)
  change (⌈te/x⌉₊ : ℝ) ≤ _
  rw [add_div]
  exact hceil.trans (add_le_add (he ▸ hdiv) hs')

theorem omi_regular_count_tested (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0<C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → Tested (N:=N) E a mt fun Z te =>
        ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          (∑ j ∈ Finset.range (nSteps (innerLen T N) te), (R.inner E Z te j).P) ≤
            C * logScale N ^ m * (likelihoodScale N * (1/scH N + 1/hc' N)) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, m, mt, Nc, hcontact⟩ := contact_count_proof T pad Cf cf a ha r hr ws_signed_all fixed_unif
    obtain ⟨Ng, hgrid⟩ := omi_regular_grid T hT
    obtain ⟨Np, hpart⟩ := partition_lengths_proof T hT
    refine ⟨(2*T+1)*(C+1), by positivity, m, mt, Nc+Ng+Np, ?_⟩
    intro E hE hET N hn hN
    obtain ⟨S, G, hcard, hgood, hpass⟩ := hcontact E hE hET N (by omega) hN
    refine ⟨S, G, hcard, hgood, ?_⟩
    intro te hte Z hZ htests R hR
    let J := Finset.range (nSteps (innerLen T N) te)
    let L := Finset.range (nSteps (blockLen T N) te)
    let k (j : ℕ) := j / (nOuter T N * nInner T N)
    let p := likelihoodScale N
    let M := C * logScale N^m * (p * (1+scBigH N/hc' N))
    let F (j : ℕ) : ℝ := ((R.inner E Z te j).touched Z).card
    have hmap (j : ℕ) (hj : j ∈ J) : k j ∈ L :=
      Finset.mem_range.mpr (hgrid N (by omega) hN E hET R Z te j (Finset.mem_range.mp hj)).1
    have hsum : (∑ j ∈ J, F j) ≤ (L.card : ℝ) * M := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := J) (t := L) (g := k) hmap F]
      calc
        _ ≤ ∑ _l ∈ L, M := Finset.sum_le_sum fun l hl =>
          hpass te hte Z hZ htests R hR l (Finset.mem_range.mp hl)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hteT : te ≤ T := by
      obtain ⟨l, rfl⟩ := hte
      exact (min_le_left _ _).trans_eq hET
    have hte₀ : 0 ≤ te := by
      obtain ⟨l, rfl⟩ := hte
      rw [hET]
      positivity
    obtain ⟨_, _, _, hpB, _, hpH, _, _, _⟩ := hpart N (by omega)
    have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hB₀ : 0 < scBigH N := powScale_pos _ (by omega)
    have hH₀ : 0 < scH N := powScale_pos _ (by omega)
    have hB₁ : scBigH N ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [scBigH, powScale, eta])
    have hH₁ : scH N ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [scH, powScale, eta])
    have hH_B : scH N ≤ scBigH N :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [scH, scBigH, powScale, eta])
    have hJ : (J.card : ℝ) ≤ (2*T+1)/scH N := by
      simpa only [J, Finset.card_range] using omi_regular_ceil_bound hteT hte₀ hH₀ hH₁ hpH.1
    have hL : (L.card : ℝ) ≤ (2*T+1)/scBigH N := by
      simpa only [L, Finset.card_range] using omi_regular_ceil_bound hteT hte₀ hB₀ hB₁ hpB.1
    have hL₁ := ro_logScale_ge hN
    have hLm : 1 ≤ logScale N^m := one_le_pow₀ hL₁
    have hp₀ : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hhc := (contact_block_basic_scales N (by omega)).2.2.2.1
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    have hrecip : 1/scBigH N ≤ 1/scH N :=
      div_le_div_of_nonneg_left (by norm_num) hH₀ hH_B
    have hcoef : (L.card : ℝ) * M ≤
        (2*T+1)*C*logScale N^m*(p*(1/scH N+1/hc' N)) := by
      calc
        _ ≤ ((2*T+1)/scBigH N) * M := mul_le_mul_of_nonneg_right hL hM
        _ = (2*T+1)*C*logScale N^m*(p*(1/scBigH N+1/hc' N)) := by
          dsimp only [M]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add_left hrecip _) hp₀) (by positivity)
    have hconst : (J.card : ℝ) * p ≤
        (2*T+1)*logScale N^m*(p*(1/scH N+1/hc' N)) := by
      calc
        _ ≤ (2*T+1)/scH N*p := mul_le_mul_of_nonneg_right hJ hp₀
        _ = (2*T+1)*(p*(1/scH N)) := by ring
        _ ≤ (2*T+1)*(logScale N^m*(p*(1/scH N+1/hc' N))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (by positivity)) hp₀).trans
              (le_mul_of_one_le_left (by positivity) hLm)
        _ = _ := by ring
    change (∑ j ∈ J, (R.inner E Z te j).P) ≤ _
    have hP : ∀ j, (R.inner E Z te j).P = p + F j := fun _ => rfl
    simp only [hP, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine (add_le_add hconst (hsum.trans hcoef)).trans_eq ?_
    unfold p
    ring
  · refine ⟨1, by norm_num, 0, 0, 0, ?_⟩
    intro E hE hET
    exact False.elim (hT (hET ▸ hE.data.T_pos))

end ChaosF.Proofs
