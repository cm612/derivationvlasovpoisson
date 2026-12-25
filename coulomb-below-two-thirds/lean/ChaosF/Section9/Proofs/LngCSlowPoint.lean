module

public import ChaosF.Section9.Proofs.LngCSlowExterior
public import ChaosF.Section9.Proofs.LngCSlowRows
public import ChaosF.Section9.Proofs.LngCSlowFTC
public import ChaosF.Section9.Proofs.LngBInhEncCount

/-! Pointwise absorption of slow errors on the current set. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ}

private lemma lngC_slow_absorb {M b G D X Y F U : ℝ}
    (hb : 2 * M * b ≤ 1/8) (hD : 0 ≤ D) (hx : 0 ≤ U*X)
    (hf : |F| ≤ M * (G + 2 * (b * (D + U*X))) + Y) :
    U/8 * X ≤ (U/4 * X + F) + (M * G + D + Y) := by
  have hs := mul_le_mul_of_nonneg_right hb (add_nonneg hD hx)
  linarith only [hs, hD, (abs_le.mp hf).1]

noncomputable def lngC_slow_ext (D : Block N) (H : Entries N) (u : ℝ) : ℝ :=
  ∑ i ∈ cur D H u, ∑ l ∈ Finset.univ.filter (fun l => l ∉ cur D H u), D.F u i l

lemma lngC_slow_point {L C C' a U σ u R : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD' : 0 ≤ C')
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
    {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : (par D).Admissible N c C₁ m)
    {Cs t : ℝ} (hH : IsHistory D H) (hpre : Prefix D H Cs n t) (ht : t ≤ 2 * (par D).H)
    (hu : u ∈ Ico 0 t) (hlo : (par D).Wr / 4 ≤ U) (hhi : 32*U ≤ (par D).R1 N)
    (hsmall : 2 * (lngC_slow_A C C' * L^3) * (2048 * C₁^4 * (N:ℝ)^(-(par D).ν)) ≤ 1/8) :
    U/8 * (∑ e ∈ S, ∑ i ∈ cur D H u, lngC_slow_q D j d L a U σ u e i) ≤
      (∑ e ∈ S, ∑ i ∈ cur D H u,
        (U/4 * lngC_slow_q D j d L a U σ u e i +
          lngC_slow_f D j d L a U σ u e i (lngC_slow_acc D u i))) +
      (lngC_slow_A C C' * L^3 * (400 * Cp * lngB_inh_enc_Xs D H n R u) +
        D.k * (Cp * (1/a)) + Cp * (lngC_slow_A C C' * L^3) / U * lngC_slow_ext D H u) := by
  have hsub := lngB_cur_subset D H hH hpre.1 hu.2
  have h0 := zero_le_one.trans hL
  have hM := lngC_slow_A_pos hC hD'
  have hdk : 0 ≤ D.k := (Nat.cast_nonneg _).trans hpre.2.1
  have hsum := lngC_slow_rows (σ := σ) D H hN j d S hc hA hH hpre ht hu hlo hhi ha hp h0
  have hi := lngC_slow_internal hL hC hD' h h' ha hU hs hR D H hN hε n hζ hE j d S hd hx hk hp hpack hsub
  have he := lngC_slow_exterior hL hC hD' h ha hU hs D H j d S hx hp hpack
  rw [lngB_inh_T_sum_eq] at hi
  let F (e : cp_Lat) (i l : Fin N) := lngC_slow_f D j d L a U σ u e i (lngC_slow_v D u i l)
  have hsplit : (∑ e ∈ S, ∑ i ∈ cur D H u,
      lngC_slow_f D j d L a U σ u e i (lngC_slow_acc D u i)) =
      (∑ e ∈ S, ∑ i ∈ cur D H u, ∑ l ∈ (cur D H u).erase i, F e i l) +
      (∑ e ∈ S, ∑ i ∈ cur D H u, ∑ l ∈ Finset.univ.filter (fun l => l ∉ cur D H u), F e i l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [lngC_slow_acc, lngC_slow_f, lngC_slow_force_sum]
    exact ec_split_erase2 hi (F e i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply lngC_slow_absorb hsmall (by positivity)
  · exact mul_nonneg hU.le (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun i _ =>
      lngC_slow_Q_nonneg h0 hε _ _ _ _)
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add (hi.trans ?_) he)
  gcongr

end ChaosF.Proofs
