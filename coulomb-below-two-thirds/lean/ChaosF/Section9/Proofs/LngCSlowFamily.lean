module

public import ChaosF.Section9.Proofs.LngCSlowExp
public import ChaosF.Section9.Proofs.LngCSlowWitness
public import ChaosF.Section9.Proofs.LngCSlowChain
public import ChaosF.Section9.Proofs.LngCSlowNum

/-! Weighted coverage in the slow regime using the actual growing family. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set Classical

theorem lngC_slow_family {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (H : Entries N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N)
    (hpad : D.tf < pad) (hH : IsHistory D H) {n : ℕ} {Cs t : ℝ} (hCs : 0 ≤ Cs)
    (hpre : Prefix D H Cs n t) (ht1 : t ≤ 1) (hH1 : 2 * sc xT N ≤ 1)
    {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : (par D).Admissible N c C₁ m)
    (hL : 2 ≤ logScale N) (hε' : (N:ℝ)⁻¹ ≤ D.ε) (M : ℕ) (hM : 7 ≤ M)
    {C C' Cp : ℝ} (hC : 0 ≤ C) (hD' : 0 ≤ C') (hp : 0 ≤ Cp)
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ C' * ‖x-y‖)
    (hpack : ∀ w : ℝ, 0 < w → ∀ z : Phase, ∀ S : Finset cp_Lat,
        ((S.filter (fun e => ‖z - w • mx_pt e‖ ≤ 10*w)).card : ℝ) ≤ Cp)
    {z U : ℝ} (hz : 0 ≤ z) (hlo : sc xr N / 4 ≤ U) (hU1 : U ≤ 1)
    (hslow : U < logScale N ^ 4 * sc eW N) (hcut : sc xb N ≤ lngC_width N z U)
    (hhi : 32*U ≤ (par D).R1 N) (hR : 10*U ≤ (par D).Rflat N)
    (hHU : sc xT N ≤ U)
    (hsmall : 2 * (lngC_slow_A C C' * (100*logScale N)^3) *
      (2048 * C₁^4 * (N:ℝ)^(-(par D).ν)) ≤ 1/8)
    (hsp : Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t ((par D).Rflat N) ≤ D.k)
    (hbox : ∀ u ∈ Icc 0 t, ∀ i, ‖D.γ u i‖ ≤ (N:ℝ)^3)
    (hvel : ∀ u ∈ Icc 0 t, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U)
    (hv : ∀ i u v, u ∈ Icc 0 t → v ∈ Icc 0 t → u < entry D H i →
      ‖(D.γ u i).2 - (D.bar v i).2‖ ≤ U/8)
    (hfree : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ sc xr N / 100)
    (hLv : 8 ≤ P.Lv N) (hbudget : 3 * (128 * (404+Cs) * Cp * lngC_slow_A C C' *
      (100 * logScale N)^3) ≤ P.Lv N) : lngC_Tubes P M D H t z U := by
  have hU : 0 < U := (div_pos (lngB_inh_enc_par_pos D hN).1 (by norm_num)).trans_le hlo
  have hε : 0 < D.ε := hA.pos.2.2.1
  have hdk : 0 ≤ D.k := zero_le_one.trans hA.pos.2.1
  have hL3 : 3 ≤ logScale N ^ 2 := by nlinarith
  have hL' : 1 ≤ 100*logScale N := by linarith
  have hA1 : 1 ≤ lngC_slow_A C C' := by unfold lngC_slow_A; nlinarith [sq_nonneg C]
  have hA0 := zero_lt_one.trans_le hA1
  let a := lngC_slabLen N z U
  have ha : 0 < a := lngC_slabLen_pos hN z U
  have hH0 : 0 < sc xT N := hA.pos.2.2.2.1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have haH : a ≤ sc xT N := (lngC_slabLen_le hN z U).trans
    (mul_le_of_le_one_left hH0.le (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hz)))
  have ha1 : a ≤ 1 := by linarith
  have hwidth : lngC_width N z U = a * U := by
    rw [lngC_width, ite_eq_right hslow.not_ge]
    unfold a lngC_slabLen
    ring
  have hw : 0 < U/1000 := by positivity
  have hsize : 4*a*(U/1000) ≤ P.Lv N * lngC_width N z U := by
    rw [hwidth]
    exact le_trans (by linarith [mul_pos ha hU]) (mul_le_mul_of_nonneg_right hLv (mul_pos ha hU).le)
  have ht : t ≤ D.tf := hpre.1.2.2.1
  have htH := ht.trans hD.range.2
  have hE := lngC_slow_exp hN hε' hU hU1 ha ha1
  apply lngC_slow_chain P D hD hN hpad H M hz hU ⟨hpre.1.2.1,ht⟩ hdk hε (by positivity) hbudget
  intro σ hσ
  let τ := min t (σ+a)
  have hστ : σ ≤ τ := le_min hσ.2 (by linarith)
  have hτ : τ ≤ t := min_le_left _ _
  have hta : τ ≤ σ+a := min_le_right _ _
  have hσT : σ + a ≤ 3 * sc xT N := by linarith [hσ.2]
  obtain ⟨S,j,hwit,_,hfam⟩ := lngC_cap_fam P D hD hN hpad H z U (U/1000) a σ τ M hM
    hLv hcut hU hw (by linarith) (by linarith) ha ha1 le_rfl hsize hσ.1 hστ
    (hτ.trans ht) (hτ.trans ht1) hta hσT
    (fun u hu => hbox u ⟨hu.1,hu.2.trans hτ⟩) (fun u hu => hvel u ⟨hu.1,hu.2.trans hτ⟩)
  choose! d hd hproj using fun e he => lngC_slow_witness D H hD hH hN hpre.1 hA hL3 hσ.1 hτ
    ha (by linarith) hlo (hcut.trans_eq hwidth) hv hfree e (j e) (hwit e he)
  have hbound := lngC_slow_bound hL' hC hD' h h' ha hU hσ.1 hστ hta hR D H hN hε n hD hpad
    hE j d S hd (fun e he u hu i => by
      have hu' : u ∈ Icc 0 t := ⟨hσ.1.trans hu.1,hu.2.trans hτ⟩
      exact lngC_slow_logs hN hε' _ _ _ (hbox u hu' i) (hbox u hu' (j e)) (hd e he))
    (fun e he u hu hj i hi => (hproj e he u hu hj i hi).1)
    (fun e he u hu hj i hi => (hproj e he u hu hj i hi).2)
    hp (fun x => hpack _ hw x S) hc hA hH hpre htH hτ hL3 hlo hhi hsmall
  have hY : extB D H t ≤ Cs * (D.k * U) := hpre.2.2.trans (by gcongr)
  exact lngC_cap_mono hfam (lngC_slow_num hA1 hL' hCs hp hdk
    (div_nonneg (ec_charge_nonneg N) hε.le) hU hsp hY hbound)

end ChaosF.Proofs
