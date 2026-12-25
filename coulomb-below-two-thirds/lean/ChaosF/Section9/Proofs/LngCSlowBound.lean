module

public import ChaosF.Section9.Proofs.LngCSlowIntegral
public import ChaosF.Section9.Proofs.LngCSlowSlab
public import ChaosF.Section9.Proofs.LngCSlowEndpoints

/-! The local weighted impulse bound on a slow slab. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 MeasureTheory Set Classical

lemma lngC_slow_bound {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {L C C' a U σ τ R : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD' : 0 ≤ C')
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ C' * ‖x-y‖)
    (ha : 0 < a) (hU : 0 < U) (hσ : 0 ≤ σ) (hst : σ ≤ τ) (hta : τ ≤ σ+a) (hR : 10*U ≤ R)
    (D : Block N) (H : Entries N) (hN : 2 ≤ N) (hε : 0 < D.ε) (n : ℕ)
    (hD : S9.Physical D T pad f) (hpad : D.tf < pad) (hE : U * (Real.exp (-L) / D.ε) ≤ 1/a)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (S : Finset cp_Lat)
    (hd : ∀ e ∈ S, ‖d e‖ = 1)
    (hx : ∀ e ∈ S, ∀ u ∈ Icc σ τ, ∀ i, |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L)
    (hproj : ∀ e ∈ S, ∀ u ∈ Ioo σ τ, u < entry D H (j e) → ∀ i,
      ‖Sparse.mark a σ u (D.γ u i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) →
      U/4 ≤ inner ℝ (d e) ((D.γ u i).2 - (D.γ u (j e)).2))
    (hk : ∀ e ∈ S, ∀ u ∈ Ioo σ τ, u < entry D H (j e) → ∀ i, ‖Sparse.mark a σ u (D.γ u i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) →
      lngC_slow_k D H n u i ≤ 10*U)
    {Cp : ℝ} (hp : 0 ≤ Cp)
    (hpack : ∀ z : Phase, ((S.filter (fun e => ‖z - (U/1000) • mx_pt e‖ ≤ 10*(U/1000))).card : ℝ) ≤ Cp)
    {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : (par D).Admissible N c C₁ m)
    {Cs t : ℝ} (hH : IsHistory D H) (hpre : Prefix D H Cs n t) (ht : t ≤ 2 * (par D).H)
    (hτ : τ ≤ t) (hL3 : 3 ≤ logScale N ^ 2) (hlo : (par D).Wr / 4 ≤ U) (hhi : 32*U ≤ (par D).R1 N)
    (hsmall : 2 * (lngC_slow_A C C' * L^3) * (2048 * C₁^4 * (N:ℝ)^(-(par D).ν)) ≤ 1/8) :
    U * (∑ e ∈ S, lngC_cap_om D H U (U/1000) a σ τ e (j e)) ≤
      128 * (charge N / D.ε) * (D.k * (Cp * (2*L)) +
        (lngC_slow_A C C' * L^3 * (400 * Cp *
          Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t R) +
          D.k * Cp + Cp * (lngC_slow_A C C' * L^3) / U * extB D H t)) := by
  let M := lngC_slow_A C C' * L^3
  have h0 := zero_le_one.trans hL
  have hM : 0 ≤ M := mul_nonneg (lngC_slow_A_pos hC hD').le (pow_nonneg h0 3)
  have htf := hpre.1.2.2.1
  have hdk := (Nat.cast_nonneg _).trans hpre.2.1
  let q (e : cp_Lat) (i : Fin N) (u : ℝ) := lngC_slow_q D j d L a U σ u e i
  let Q := lngC_slow_total D H n j S q
  let B := lngC_slow_total D H n j S (lngC_slow_der D j d L a U σ)
  have hsub : Icc σ τ ⊆ Icc 0 D.tf := Icc_subset_Icc hσ (hτ.trans htf)
  have hQ : IntervalIntegrable Q volume σ τ :=
    (lngC_slow_total_int D H n j S q hst (fun e i =>
      lngC_slow_q_cont D (fun k => (lngA_cont_gamma D hD k).mono hsub) hε j d L a U σ e i)).1
  obtain ⟨hB,hB'⟩ := lngC_slow_endpoints D H hD hN n hpre.2.1 j d S
    hσ hst (hτ.trans htf) hε hL hU hp hpack hx hproj
  obtain ⟨hX,hY,hx',hy'⟩ := lngC_slow_costs D H hD hN hA hL3 ⟨hpre.1.2.1,htf⟩ n R
  have hu' {u : ℝ} (hu : u ∈ Ioo σ τ) : u ∈ Ico 0 t :=
    ⟨hσ.trans hu.1.le,hu.2.trans_le hτ⟩
  have hI := lngC_slow_integral hσ hst hτ hta ha hdk hU hM hp Q B _ _ hQ hB hX hY hx' hy' (by
    intro u hu
    unfold Q B
    rw [lngC_slow_total_eq D H hH hpre.1 (hu' hu), lngC_slow_total_eq D H hH hpre.1 (hu' hu)]
    let S' := S.filter fun e => u < entry D H (j e)
    have hpack' (z : Phase) :
        ((S'.filter (fun e => ‖z - (U/1000) • mx_pt e‖ ≤ 10*(U/1000))).card : ℝ) ≤ Cp :=
      le_trans (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))) (hpack z)
    exact lngC_slow_point (σ := σ) (u := u) hL hC hD' h h' ha hU ⟨by linarith [hu.1], by linarith [hu.2]⟩
      hR D H hN hε n hD.cut hE j d S' (fun e he => hd e (Finset.mem_filter.mp he).1)
      (fun e he => hx e (Finset.mem_filter.mp he).1 u ⟨hu.1.le,hu.2.le⟩)
      (fun e he => hk e (Finset.mem_filter.mp he).1 u hu (Finset.mem_filter.mp he).2)
      hp hpack' hc hA hH hpre ht (hu' hu) hlo hhi hsmall)
  have hslab := lngC_slow_slab (U := U) D hD hN hpad H (by norm_num : (0:ℝ) ≤ 8) hε hL
    (coreForce_le_softened_proof D.ζ hD.cut hε) (by positivity : 0 < U/1000) ha hσ hst hτ htf S j d hd Q hQ
    (fun u hu => (lngC_slow_total_eq D H hH hpre.1 (hu' hu) j S q).symm.le)
  have hq := ec_charge_nonneg N
  refine (mul_le_mul_of_nonneg_left hslab hU.le).trans ?_
  rw [show U * (2 * 8 * (charge N / D.ε) * ∫ u in σ..τ, Q u) =
      128 * (charge N / D.ε) * (U/8 * ∫ u in σ..τ, Q u) by ring]
  exact mul_le_mul_of_nonneg_left (hI.trans (add_le_add hB' le_rfl)) (by positivity)

end ChaosF.Proofs
