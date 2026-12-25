module

public import ChaosF.Section9.Proofs.LngCSlowOne
public import ChaosF.Section9.Proofs.LngCSlowPenalty

/-! Packing and comparison with one sparse pair, including both endpoint costs. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

variable {N : ℕ}

lemma lngC_slow_T_symm (D : Block N) (H : Entries N) (n : ℕ) (R u : ℝ) (i l : Fin N) :
    lngB_inh_T D H n R u l i = lngB_inh_T D H n R u i l := by
  have hK : Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u l i =
      Sparse.pairLevel (par D) (before D H n) (entry D H) D.γ u i l := min_comm _ _
  have hF : Sparse.pairF D.ζ D.ε (D.γ u) l i = Sparse.pairF D.ζ D.ε (D.γ u) i l :=
    rbv_F_symm D u l i
  unfold lngB_inh_T
  rw [hK,hF,sd_relSize_comm (z := D.γ u l)]

noncomputable def lngC_slow_p (D : Block N) (H : Entries N) (n : ℕ) (j : cp_Lat → Fin N)
    (d : cp_Lat → Pos) (L a U σ u Cp : ℝ) (S : Finset cp_Lat) (i l : Fin N) : ℝ :=
  lngC_slow_pen U a Cp (charge N / D.ε) (Sparse.relSize (par D).H (D.γ u i) (D.γ u l))
    (lngC_slow_k D H n u i) (∑ e ∈ S, lngC_slow_q D j d L a U σ u e i)

lemma lngC_slow_f_zero (D : Block N) (j : cp_Lat → Fin N) (d : cp_Lat → Pos)
    (L a U σ u : ℝ) (hU : 0 < U) (e : cp_Lat) (i : Fin N) (v : Pos)
    (hz : ¬ ‖Sparse.mark a σ u (D.γ u i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000)) :
    lngC_slow_f D j d L a U σ u e i v = 0 := by
  rw [lngC_slow_f,lngC_slow_force,lngC_slow_G_zero (by positivity) (lt_of_not_ge hz),zero_mul]

lemma lngC_slow_both {L C C' a U σ u R : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD' : 0 ≤ C')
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
    (i l : Fin N) :
    |∑ e ∈ S, (lngC_slow_f D j d L a U σ u e i (lngC_slow_v D u i l) -
      lngC_slow_f D j d L a U σ u e l (lngC_slow_v D u i l))| ≤
      lngC_slow_A C C' * L^3 * (2 * Cp * (200 * lngB_inh_T D H n R u i l) +
        (lngC_slow_p D H n j d L a U σ u Cp S i l + lngC_slow_p D H n j d L a U σ u Cp S l i)) := by
  let v := lngC_slow_v D u i l
  have hv : ‖v‖ = D.F u i l := by
    unfold v
    rw [lngC_slow_v, norm_smul,
      Real.norm_of_nonneg (ec_charge_nonneg N)]
    rfl
  have hf : ‖v‖ * D.r u i l ≤ 8 * (charge N / D.ε) := lngC_slow_rF hζ hε _
  have hf' : ‖v‖ * D.r u l i ≤ 8 * (charge N / D.ε) := by
    unfold Block.r
    rw [norm_sub_rev]
    exact hf
  have h0 := zero_le_one.trans hL
  have hA := lngC_slow_A_pos hC hD'
  have hq := ec_charge_nonneg N
  let Q (k : Fin N) (e : cp_Lat) := U * lngC_slow_q D j d L a U σ u e k
  have hQ (k : Fin N) (e : cp_Lat) (_ : e ∈ S) : 0 ≤ Q k e :=
    mul_nonneg hU.le (lngC_slow_Q_nonneg h0 hε _ _ _ _)
  let P (k m : Fin N) := Sparse.relSize (par D).H (D.γ u k) (D.γ u m) ≤ U ∧
    lngC_slow_k D H n u k ≤ 10*U
  letI (k m : Fin N) : Decidable (P k m) := by unfold P; infer_instance
  have ht := lngC_slow_T_nonneg D H hN n R u i l
  have hh := lngC_slow_sum (A := 200 * lngB_inh_T D H n R u i l)
    (B := 16*(charge N / D.ε)/U^2) (R := 1/a) (M := lngC_slow_A C C'*L^3)
    (by positivity) (by positivity) hp (by positivity) (by positivity) _ _ (Q i) (Q l)
    (fun e => lngC_slow_f D j d L a U σ u e i v) (fun e => lngC_slow_f D j d L a U σ u e l v)
    (hQ i) (hQ l) (hpack (Sparse.mark a σ u (D.γ u i))) (hpack (Sparse.mark a σ u (D.γ u l)))
    (P i l) (P l i) (fun e _ => lngC_slow_f_zero D j d L a U σ u hU e i v)
    (fun e _ => lngC_slow_f_zero D j d L a U σ u hU e l v)
    (fun e he hact => lngC_slow_one hL hC hD' h h' ha hU hs hR D H hN hε n j d e
      (hd e he) (hx e he) hE i l v hv hf (hk e he i hact))
    (fun e he hact => by
      rw [← lngC_slow_T_symm D H n R u i l]
      exact lngC_slow_one hL hC hD' h h' ha hU hs hR D H hN hε n j d e
        (hd e he) (hx e he) hE l i v (hv.trans (rbv_F_symm D u i l)) hf' (hk e he l hact))
  simpa only [lngC_slow_p, lngC_slow_pen, Q, P, ← Finset.mul_sum] using hh

end ChaosF.Proofs
