module

public import ChaosF.Section7.Proofs.PthInnerTw

/-! # Transfer a small weighted sum to the inner suffix -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem pth_inner_transfer {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ K c' Λ Λ' c d D : ℝ)
    (hN : 2 ≤ N) (hi : L.InnerL) (hP : 0 ≤ L.I.P) (hΛ : Λ ≤ Λ') (hd : d ≤ c)
    (hD : 0 ≤ D) (hcost : D * tiny L c ≤ tiny L d)
    (herr : ∀ i ∈ S, err F L Z U i ≤ D * dvv F L Z i)
    (htw : ∀ back i k, 0 ≤ Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k ∧
        Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k ≤
        Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k)
    (hs : SmallUpTo F L Z U κ K c' Λ c S fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) +
       Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k))) :
    SmallUpTo F L Z U κ K c' Λ' d S fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) +
       Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)) := by
  obtain ⟨Q,hq,hcheap,hsum⟩ := hs
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hh : 0 ≤ L.I.h := hi.1.symm ▸ (show 0 ≤ scH N from Real.rpow_nonneg hp.le _)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hp _
  have htime : L.Ltime = L.ℓ ^ 2 / scTau N := by rw [Restart.Ltime,hi.2.2.1,sq]
  have hdev (i : Fin N) : 0 ≤ dvv F L Z i := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨p,_,rfl⟩
    exact norm_nonneg _
  refine ⟨Q,hq,?_,?_⟩
  · intro back
    refine (hcheap back).trans (add_le_add
      (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hP ?_)) ?_)
    · unfold sStar2 charge Env.ε coreRadius
      positivity
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hd))
        (by unfold likelihoodScale; positivity)
  · intro back z hz
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hsum back z hz) hD).trans hcost)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hiS => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjS := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).2
    rw [mul_left_comm D, htime, mul_left_comm D]
    have hW : 0 ≤ Ww F L back (Z (L.I.from' back)) (yv F L Z U back) κ z
        (Icc L.I.b L.T') i j := by
      have hz₀ : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hp _) hz.1
      unfold Ww charge
      split <;> positivity
    apply mul_le_mul_of_nonneg_left _ hW
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkS := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    have hedge (r : Fin N) (hr : r ∈ S) :
        Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') r k *
            (err F L Z U r + err F L Z U k) ≤
        D * (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) r k *
            (dvv F L Z r + dvv F L Z k)) := by
      rw [mul_left_comm D]
      have hsum' := add_le_add (herr r hr) (herr k hkS)
      rw [← mul_add] at hsum'
      refine (mul_le_mul_of_nonneg_left hsum' (htw back r k).1).trans ?_
      exact mul_le_mul_of_nonneg_right (htw back r k).2
        (mul_nonneg hD (add_nonneg (hdev r) (hdev k)))
    rw [mul_add D]
    exact add_le_add (hedge i hiS) (hedge j hjS)

end ChaosF.Proofs
