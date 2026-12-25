module

public import ChaosF.Section9.Proofs.LngCSlowInternal

/-! Exterior impulse in the projected test. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ}

lemma lngC_slow_exterior {L C C' a U σ u : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD' : 0 ≤ C')
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (ha : 0 < a) (hU : 0 < U) (hs : u-σ ∈ Icc 0 a)
    (D : Block N) (H : Entries N)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (S : Finset cp_Lat)
    (hx : ∀ e ∈ S, ∀ i, |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L)
    {Cp : ℝ} (hp : 0 ≤ Cp)
    (hpack : ∀ z : Phase, ((S.filter (fun e => ‖z - (U/1000) • mx_pt e‖ ≤ 10*(U/1000))).card : ℝ) ≤ Cp)
    : |∑ e ∈ S, ∑ i ∈ cur D H u, ∑ l ∈ Finset.univ.filter (fun l => l ∉ cur D H u),
        lngC_slow_f D j d L a U σ u e i (lngC_slow_v D u i l)| ≤
      Cp * (lngC_slow_A C C' * L^3) / U *
        ∑ i ∈ cur D H u, ∑ l ∈ Finset.univ.filter (fun l => l ∉ cur D H u), D.F u i l := by
  let M := lngC_slow_A C C' * L^3
  let F (i l : Fin N) (e : cp_Lat) :=
    lngC_slow_f D j d L a U σ u e i (lngC_slow_v D u i l)
  have h0 := zero_le_one.trans hL
  have hA := lngC_slow_A_pos hC hD'
  have hrow (i l : Fin N) : |∑ e ∈ S, F i l e| ≤ Cp * M / U * D.F u i l := by
    let z := Sparse.mark a σ u (D.γ u i)
    let A := S.filter (fun e => ‖z - (U/1000) • mx_pt e‖ ≤ 10*(U/1000))
    have he : ∑ e ∈ S, F i l e = ∑ e ∈ A, F i l e := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro e he hn
      exact lngC_slow_f_zero D j d L a U σ u hU e i _
        (fun ht => hn (Finset.mem_filter.mpr ⟨he,ht⟩))
    rw [he]
    have hF : 0 ≤ D.F u i l := mul_nonneg (ec_charge_nonneg N) (norm_nonneg _)
    have hM : 0 ≤ M := by unfold M; positivity
    calc
      _ ≤ ∑ _e ∈ A, M * (D.F u i l / U) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
        have hv : ‖lngC_slow_v D u i l‖ = D.F u i l := by
          rw [lngC_slow_v, norm_smul, Real.norm_of_nonneg (ec_charge_nonneg N)]
          rfl
        rw [← hv]
        exact lngC_slow_force_bound hL hC hD' h ha hU hs _ _ (hx e (Finset.mem_filter.mp he).1 i) _
      _ = (A.card : ℝ) * (M * (D.F u i l / U)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ Cp * (M * (D.F u i l / U)) :=
        mul_le_mul_of_nonneg_right (hpack z) (by positivity)
      _ = _ := by ring
  rw [Finset.sum_comm,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_comm,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hrow i l)

end ChaosF.Proofs
