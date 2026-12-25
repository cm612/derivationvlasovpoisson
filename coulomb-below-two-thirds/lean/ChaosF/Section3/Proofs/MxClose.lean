module

public import ChaosF.Section3.Proofs.MxFinal
public import ChaosF.Section3.Proofs.MkFree

/-! # Part F, Section 3: `mixed_impulse`, composition of the pieces of the permanent test (FILE MxClose, prefix `mxc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The permanent test from its three pieces. -/
theorem mxd_perm_of (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hA : mxd_PermAStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hB : mxd_PermBStmt ζ T pad Cf cf m₀ m₁ K CR) (hC : mxd_PermCStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxd_PermStmt ζ T pad Cf cf m₀ m₁ K CR := by
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨Ca, ca, hCa, -, pa, Na, ha⟩ := hA CE C₀ hCE hC₀ M hM
  obtain ⟨Cb, cb, -, hcb, pb, Nb, hb⟩ := hB CE C₀ hCE hC₀ M hM
  obtain ⟨Cc, cc, hCc, hcc, pc, Nc, hc⟩ := hC CE C₀ hCE hC₀ M hM
  set c : ℝ := min cb cc with hcdef
  have hc0 : 0 < c := lt_min hcb hcc
  obtain ⟨Nd, hd⟩ := mkf_absorb (2 * Ca) (c / 2) (by positivity)
  refine ⟨Ca + Ca * Cc + 2 * Ca, c / 2, by positivity, by positivity, pa + pc, max (max Na Nb) (max Nc Nd), ?_⟩
  intro f N hN hN2 x hx
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNa, hNb⟩, hNc, hNd⟩ := hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ logScale N := vc_L_ge_one hN2
  have hε : 0 < x.D.ε := block_eps_pos x.D hN2
  have hs2 : 0 ≤ x.s2 := div_nonneg (rg_charge_nonneg N) hε.le
  have hGam : ∀ v, 0 ≤ x.Gam M v := fun v => by
    unfold mx_Par.Gam mx_Gam; exact (inv_pos.2 (pow_pos (by positivity) M)).le
  have hk : 0 ≤ x.D.k := by
    have : 0 < likelihoodScale N := by
      unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
    linarith [hx.ready.k_low]
  have hhh : 0 ≤ x.hh := by
    show 0 ≤ mx_hh N x.κ
    cases x.κ <;> exact mx_sc_nonneg _ N
  have hZ : 0 ≤ x.Zz := div_nonneg (mul_nonneg (mul_nonneg hk (mx_sc_nonneg _ N)) hs2) hhh
  have hpw : ∀ v, 0 ≤ x.pwv v := fun v => by
    unfold mx_Par.pwv mx_pw
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hQ : 0 ≤ x.Qs M := by
    refine intervalIntegral.integral_nonneg hx.tpos.le fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold mx_Par.qs mx_c
    refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 (hGam _)) (sq_nonneg _))
      (inv_nonneg.2 (by positivity))) (add_nonneg hε.le (norm_nonneg _))) ?_
    split <;> norm_num
  have hAn : 0 ≤ x.Ann M := by
    refine intervalIntegral.integral_nonneg hx.tpos.le fun u _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold mx_Par.qa
    refine mul_nonneg (div_nonneg (mul_nonneg hs2 (hGam _)) (hpw _)) ?_
    split <;> norm_num
  have h1 := ha f N hNa hN2 x hx
  obtain ⟨hIs, h2⟩ := hb f N hNb hN2 x hx
  obtain ⟨hIv, h3⟩ := hc f N hNc hN2 x hx
  have hsum : (∫ u in (0 : ℝ)..x.t, x.pairDiff (x.gP M) u) =
      (∫ u in (0 : ℝ)..x.t, (x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u)) +
        ∫ u in (0 : ℝ)..x.t, x.spaceDiff (x.gP M) u := by
    rw [← intervalIntegral.integral_add hIv hIs]
    exact intervalIntegral.integral_congr fun u _ => by ring
  dsimp only at h1 h2 h3
  rw [hsum] at h1
  have h4 := (neg_le_abs _).trans h3
  set Iv := ∫ u in (0 : ℝ)..x.t, (x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u)
  set Is := ∫ u in (0 : ℝ)..x.t, x.spaceDiff (x.gP M) u
  have heb : (N : ℝ) ^ (-cb) ≤ (N : ℝ) ^ (-c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left cb cc])
  have hec : (N : ℝ) ^ (-cc) ≤ (N : ℝ) ^ (-c) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right cb cc])
  set e := (N : ℝ) ^ (-c) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hN0.le _
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hQZ : 0 ≤ x.Qs M + x.Zz := add_nonneg hQ hZ
  have h5 : -Is ≤ e * (x.Qs M + x.Zz) := h2.trans (mul_le_mul_of_nonneg_right heb hQZ)
  have h6 : -Iv ≤ Cc * logScale N ^ pc * x.Zz + e * (x.Qs M + x.Zz) :=
    h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hec hQZ))
  have h7 : x.Qs M ≤ Ca * logScale N ^ pa * (x.Zz + x.Ann M) +
      Ca * (Cc * logScale N ^ pc * x.Zz + 2 * e * (x.Qs M + x.Zz)) := by
    have := mul_le_mul_of_nonneg_left (show -(Iv + Is) ≤ Cc * logScale N ^ pc * x.Zz + 2 * e * (x.Qs M + x.Zz) by
      linarith) hCa.le
    linarith
  -- the small coefficient
  have hsmall : 2 * Ca * e ≤ (N : ℝ) ^ (-(c / 2)) := by
    have h8 := hd N hNd
    have e1 : e = (N : ℝ) ^ (-(c / 2)) * (N : ℝ) ^ (-(c / 2)) := by
      rw [he, ← Real.rpow_add hN0]; ring_nf
    have h9 : 2 * Ca * (N : ℝ) ^ (-(c / 2)) ≤ 1 := by
      rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN0 _)]
      exact h8
    rw [e1, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hN0.le _) h9
  set L := logScale N
  have hLa : L ^ pa ≤ L ^ (pa + pc) := pow_le_pow_right₀ hL (by omega)
  have hLc : L ^ pc ≤ L ^ (pa + pc) := pow_le_pow_right₀ hL (by omega)
  have hL1 : 1 ≤ L ^ (pa + pc) := one_le_pow₀ hL
  have hZA : 0 ≤ x.Zz + x.Ann M := add_nonneg hZ hAn
  have t1 : Ca * L ^ pa * (x.Zz + x.Ann M) ≤ Ca * L ^ (pa + pc) * (x.Zz + x.Ann M) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLa hCa.le) hZA
  have t2 : Ca * (Cc * L ^ pc * x.Zz) ≤ Ca * Cc * L ^ (pa + pc) * (x.Zz + x.Ann M) := by
    have e2 : Ca * (Cc * L ^ pc * x.Zz) = Ca * Cc * L ^ pc * x.Zz := by ring
    rw [e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hLc (by positivity)) (by linarith) hZ (by positivity)
  have t3 : 2 * Ca * e * x.Zz ≤ 2 * Ca * L ^ (pa + pc) * (x.Zz + x.Ann M) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (he1.trans hL1) (by positivity)) (by linarith) hZ (by positivity)
  have t4 : 2 * Ca * e * x.Qs M ≤ (N : ℝ) ^ (-(c / 2)) * x.Qs M := mul_le_mul_of_nonneg_right hsmall hQ
  have e3 : Ca * (Cc * L ^ pc * x.Zz + 2 * e * (x.Qs M + x.Zz)) =
      Ca * (Cc * L ^ pc * x.Zz) + 2 * Ca * e * x.Zz + 2 * Ca * e * x.Qs M := by ring
  have e4 : (Ca + Ca * Cc + 2 * Ca) * L ^ (pa + pc) * (x.Zz + x.Ann M) =
      Ca * L ^ (pa + pc) * (x.Zz + x.Ann M) + Ca * Cc * L ^ (pa + pc) * (x.Zz + x.Ann M) +
        2 * Ca * L ^ (pa + pc) * (x.Zz + x.Ann M) := by ring
  rw [e3] at h7
  rw [e4]
  linarith

end ChaosF.Proofs
