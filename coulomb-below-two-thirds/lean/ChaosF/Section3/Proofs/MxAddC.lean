module

public import ChaosF.Section3.Proofs.MxAddB

/-! # Part F, Section 3: `mixed_impulse`, the additional test (FILE MxAddC, piece P9)

`mxd_add_of`: `mxd_AddStmt` from the statement of piece P7 (the balance of the additional test, taken as a hypothesis) and `mxd_addB`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

/-- The statement of piece P7: the balance of the additional test. -/
def mxe_AddAStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C _c p =>
    IntervalIntegrable (x.pairDiff (mxe_gE x M)) volume 0 x.t ∧
    x.Qe M ≤ C * logScale N ^ p * x.Zz + C * (-(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_gE x M) u))

/-- **The additional test** from its balance (P7) and the internal forces (P8). -/
theorem mxd_add_of (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hA : mxe_AddAStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hocc : mxd_OccStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) (hS : SparsePartStmt) (hF : FixedStmt) (hζ : Cutoff ζ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) : mxd_AddStmt ζ T pad Cf cf m₀ m₁ K CR := by
  have hB := mxd_addB ζ T pad Cf cf m₀ m₁ K CR hsum hocc hint hS hF hζ hK hCR
  unfold mxd_AddStmt mxd_Forall
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨Ca, ca, hCa, _, pa, Na, hA'⟩ := hA CE C₀ hCE hC₀ M hM
  obtain ⟨Cb, cb, hCb, hcb, pb, Nb, hB'⟩ := hB CE C₀ hCE hC₀ M hM
  obtain ⟨Nab, hab⟩ := mx_absorb Ca (-cb) (-(cb / 2)) (by linarith)
  refine ⟨Ca + Ca * Cb, cb / 2, by positivity, by positivity, max pa pb, max Na (max Nb (max Nab 2)),
    fun f N hN hN2 x hx => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hNb, hNab, -⟩ := hN
  have h1 := (hA' f N hNa hN2 x hx).2
  have h2 := (hB' f N hNb hN2 x hx).2
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hk0 : 0 ≤ x.D.k := zero_le_one.trans hx.data.pos.2.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (sv_charge_nonneg N) hε.le
  have hhp : 0 < x.hh := (mxi_hh_facts N hNp x.κ).1
  have hW : 0 < sc eW N := mx_sc_pos _ N hNp
  have hWr : 0 < sc eWr N := mx_sc_pos _ N hNp
  have hWrW : sc eWr N ≤ sc eW N := mxe_sc_le hN1 (by norm_num [eWr, eW, eta])
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split_ifs
    · exact inv_nonneg.2 (mx_sc_nonneg _ N)
    · exact le_rfl
  have hG : ∀ v, 0 ≤ x.Gam M v := fun v => (mx_Gam_pos hW hvs M v).le
  have hZz : 0 ≤ x.Zz :=
    div_nonneg (mul_nonneg (mul_nonneg hk0 (mx_sc_nonneg _ N)) hs2) hhp.le
  have hqs : ∀ u i j, 0 ≤ x.qs M u i j := by
    intro u i j
    have := hG (x.vr u i j)
    have hc : 0 ≤ mx_c (sc eW N) (x.vr u i j) := by unfold mx_c; positivity
    unfold mx_Par.qs
    refine mul_nonneg (div_nonneg ?_ (by positivity)) (by split_ifs <;> norm_num)
    positivity
  have hqe : ∀ u i j, 0 ≤ x.qe M u i j := by
    intro u i j
    have hcc : mx_c (sc eW N) (x.vr u i j) ≤ mx_c (sc eWr N) (x.vr u i j) := by
      unfold mx_c
      refine inv_anti₀ (by positivity) ?_
      nlinarith [pow_le_pow_left₀ hWr.le hWrW 2]
    have hF2 : 0 ≤ x.F2 M (x.vr u i j) := by
      unfold mx_Par.F2
      exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (hG _)) (sub_nonneg.2 hcc)
    unfold mx_Par.qe
    split_ifs
    · positivity
    · simp
    · exact le_rfl
  have hQ : 0 ≤ x.Qs M + x.Qe M := by
    refine add_nonneg (intervalIntegral.integral_nonneg hx.tpos.le fun u _ => ?_)
      (intervalIntegral.integral_nonneg hx.tpos.le fun u _ => ?_)
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hqs u i j
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hqe u i j
  set P := logScale N ^ max pa pb with hP
  have hPa : logScale N ^ pa ≤ P := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hPb : logScale N ^ pb ≤ P := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have h3 : -(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_gE x M) u) ≤
      Cb * P * x.Zz + (N : ℝ) ^ (-cb) * (x.Qs M + x.Qe M) :=
    h2.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPb hCb.le) hZz) le_rfl)
  have h4 : Ca * logScale N ^ pa * x.Zz ≤ Ca * P * x.Zz :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPa hCa.le) hZz
  have h5 : Ca * (N : ℝ) ^ (-cb) * (x.Qs M + x.Qe M) ≤ (N : ℝ) ^ (-(cb / 2)) * (x.Qs M + x.Qe M) :=
    mul_le_mul_of_nonneg_right (hab N hNab) hQ
  have h6 := mul_le_mul_of_nonneg_left h3 hCa.le
  show x.Qe M ≤ (Ca + Ca * Cb) * P * x.Zz + (N : ℝ) ^ (-(cb / 2)) * (x.Qs M + x.Qe M)
  have e : (Ca + Ca * Cb) * P * x.Zz = Ca * P * x.Zz + Ca * (Cb * P * x.Zz) := by ring
  rw [e]
  linarith

end ChaosF.Proofs
