module

public import ChaosF.Section9.Proofs.LngCSlowBoth
public import ChaosF.Section9.Proofs.LngCSlowPool

/-! Summing the force-pair bounds over the current set. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ}

lemma lngC_slow_internal {L C C' a U σ u R : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD' : 0 ≤ C')
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ C' * ‖x-y‖)
    (ha : 0 < a) (hU : 0 < U) (hs : u-σ ∈ Icc 0 a) (hR : 10*U ≤ R)
    (D : Block N) (H : Entries N) (hN : 2 ≤ N) (hε : 0 < D.ε) (n : ℕ)
    (hζ : Cutoff D.ζ) (hE : U * (Real.exp (-L) / D.ε) ≤ 1/a)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (S : Finset cp_Lat)
    (hd : ∀ e ∈ S, ‖d e‖ = 1) (hx : ∀ e ∈ S, ∀ i, |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L)
    (hk : ∀ e ∈ S, ∀ i, ‖Sparse.mark a σ u (D.γ u i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) →
      lngC_slow_k D H n u i ≤ 10*U)
    {Cp : ℝ} (hp : 0 ≤ Cp)
    (hpack : ∀ z : Phase, ((S.filter (fun e => ‖z - (U/1000) • mx_pt e‖ ≤ 10*(U/1000))).card : ℝ) ≤ Cp)
    (hsub : cur D H u ⊆ before D H n) :
    |∑ e ∈ S, ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i,
      lngC_slow_f D j d L a U σ u e i (lngC_slow_v D u i l)| ≤
      lngC_slow_A C C' * L^3 * (400 * Cp *
        (∑ i ∈ before D H n, ∑ l ∈ before D H n, if i < l then lngB_inh_T D H n R u i l else 0) +
        2 * ∑ i ∈ cur D H u, ∑ l ∈ cur D H u, lngC_slow_p D H n j d L a U σ u Cp S i l) := by
  let M := lngC_slow_A C C' * L^3
  let f := lngC_slow_f D j d L a U σ u
  let v := lngC_slow_v D u
  let P := lngC_slow_p D H n j d L a U σ u Cp S
  let T := lngB_inh_T D H n R u
  let Y (i l : Fin N) := ∑ e ∈ S, (f e i (v i l) - f e l (v i l))
  have h0 := zero_le_one.trans hL
  have hA := lngC_slow_A_pos hC hD'
  have hm : 0 ≤ M := by unfold M; positivity
  have hP (i l) : 0 ≤ P i l := lngC_slow_pen_nonneg ha hp
    (Finset.sum_nonneg fun e _ => lngC_slow_Q_nonneg h0 hε _ _ _ _)
    (div_nonneg (ec_charge_nonneg N) hε.le) hU
  have hT (i l) : 0 ≤ T i l := lngC_slow_T_nonneg D H hN n R u i l
  have hpair (i l : Fin N) :
      |Y i l| ≤ M * (400 * Cp) * T i l + (M * P i l + M * P l i) := by
    apply (lngC_slow_both hL hC hD' h h' ha hU hs hR D H hN hε n hζ hE j d S hd hx hk hp hpack i l).trans
    unfold M P T
    exact le_of_eq (by ring)
  have hsumm := lngC_slow_pool hsub Y (fun i l => M * (400 * Cp) * T i l)
    (fun i l => M * P i l) (fun i l => mul_nonneg (by positivity) (hT i l))
    (fun i l => mul_nonneg hm (hP i l)) (fun i _ l _ => hpair i l)
  have hv (i l : Fin N) : v l i = -v i l := by
    unfold v lngC_slow_v
    rw [← smul_neg, ← coreForce_neg, neg_sub]
  have hsym (e : cp_Lat) :
      ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i, f e i (v i l) =
      ∑ i ∈ cur D H u, ∑ l ∈ cur D H u, if i < l then f e i (v i l) - f e l (v i l) else 0 := by
    have hh := ec_pair_sym (cur D H u) (f e) v
      (fun l x => lngC_slow_force_neg _ _ _ _ _ _ _ _ x) hv
    simp only [Finset.sum_filter] at hh
    exact hh
  have hleft : ∑ e ∈ S, ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i, f e i (v i l) =
      ∑ i ∈ cur D H u, ∑ l ∈ cur D H u, if i < l then Y i l else 0 := by
    rw [Finset.sum_congr rfl (fun e _ => hsym e), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : i < l <;> simp [hil,Y]
  rw [hleft]
  refine hsumm.trans (le_of_eq ?_)
  have he (i l : Fin N) : (if i < l then M * (400 * Cp) * T i l else 0) =
      M * (400 * Cp) * (if i < l then T i l else 0) := by split <;> simp
  simp only [he, ← Finset.mul_sum]
  unfold M T P
  ring

end ChaosF.Proofs
