module

public import ChaosF.Section9.Proofs.LngBInhWork
public import ChaosF.Section9.Proofs.LngBInhAcc
public import ChaosF.Section9.Proofs.LngBSubsystem
public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.MkSmallC

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Classical
open S3 (Block Entries sc)
open S9

private theorem lngB_mark_exterior_eq {N : ℕ} (D : Block N) (A : Finset (Fin N))
    (u : ℝ) {i : Fin N} (hi : i ∈ A) :
    lngB_exterior D A u i = Work.acc D.ζ D.ε A (D.γ u) i := by
  have hfilter : Finset.univ.filter (fun j => j ∉ A) =
      Finset.univ.filter (fun j => j ∉ A ∧ j ≠ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
    rintro rfl
    exact h hi
  unfold lngB_exterior Work.acc
  rw [hfilter]

/-- The small-centre count on a long prefix using the inherited exterior estimate. -/
theorem lngB_inh_mark_small (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ V : ℝ, (par D).IsSize N V → V ≤ (par D).Rflat N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
          (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
            (par D).crowd N V ≤ ((Sparse.near (before D H n) (par D).H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ) ∧
            ∀ u, 0 ≤ u → u < τ c → Sparse.level (par D) (before D H n) (entry D H) D.γ u c ≤ 12 * V) →
        (𝒞.card : ℝ) * (par D).crowd N V ≤
          C * (D.k + Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t
            (logScale N * (par D).Rflat N)) := by
  obtain ⟨mw, κw, hκ, hwork⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  obtain ⟨L, L2, hL0, hL, hL20, hL2⟩ := ec_smooth_bounds_gen ec_theta_contDiff ec_theta_compact
  obtain ⟨NL, hNL⟩ := mks_log13
  refine ⟨mw, κw, hκ, ?_⟩
  intro P hP Cs hCs
  obtain ⟨C₀, hC₀, Nw, hw⟩ := hwork P hP Cs hCs
  obtain ⟨c_a, hc_a, m_a, Na, hAd⟩ := long_params_proof P.CR hP.pos.2.1
  have hK1 : 0 ≤ 43 ^ 6 * (1 + L * C₀) := mul_nonneg (by norm_num) (by nlinarith)
  have hK2 : 0 ≤ 507 * 43 ^ 6 * (L2 + 2 * L) := mul_nonneg (by norm_num) (by linarith)
  refine ⟨43 ^ 6 * (1 + L * C₀) + 507 * 43 ^ 6 * (L2 + 2 * L) + 1, by linarith,
    max Nw (max Na (max NL 4)), ?_⟩
  intro E hζE hTE N hN hN2 R Z te g D hov hReady H hH n t hPfx V hV hVR 𝒞 τ hc
  have hN4 : 4 ≤ N := by omega
  have hL3 : 3 ≤ logScale N ^ 2 := ss_L2 hN4
  have hL13 : 13 ≤ logScale N := hNL N (by omega)
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hcut : Cutoff D.ζ := hζD ▸ hζ
  have hζc : ContinuousOn D.ζ (Ici 0) := hcut.smooth.continuousOn
  have hcur := hPfx.1
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hcard : ((before D H n).card : ℝ) ≤ D.k := hPfx.2.1
  have hD := hReady.physical
  have hk0 : 0 ≤ D.k := (Nat.cast_nonneg _).trans hcard
  have htH : t ≤ 2 * (par D).H := htf.trans hD.range.2
  have hAdm := (hAd N (by omega) hN2 D hD.beta hReady.k_low hReady.k_up).1
  obtain ⟨_, _, hε, hHp, hWrp, hWp⟩ := hAdm.pos
  have hR1p : 0 < (par D).R1 N := R1_pos (par D) hN2 hWp
  have hVWr : (par D).Wr ≤ V := by
    obtain ⟨l, hl, -⟩ := hV
    have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
    rw [hl]
    nlinarith
  have hVpos : 0 < V := hWrp.trans_le hVWr
  have hHV : (par D).H ≤ V := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact (hAdm.H_Wr.trans (mul_le_of_le_one_left hWrp.le
      (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hc_a.le)))).trans hVWr
  set A := before D H n with hA
  let fx : ℝ → Fin N → Pos := lngB_exterior D A
  have hsys : Sparse.IsSystem D.ζ (par D).ε A 0 t D.γ fx :=
    lngB_subsystem hN2 D hD A ⟨ht0, htf⟩
  have hIntAcc := (lngB_inh_acc hN2 D hD H hH hcur).1
  have hU := (hw E hζE hTE N (by omega) hN2 R Z te g D hov hReady H hH n t hPfx).2
  have hEx : (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) ≤ C₀ * (D.k * sc xT N) := by
    have he : (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) =
      ∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖Work.acc D.ζ D.ε A (D.γ u) i‖ := by
      apply intervalIntegral.integral_congr
      intro u _
      exact Finset.sum_congr rfl (fun i hi => congrArg norm (lngB_mark_exterior_eq D A u hi))
    rw [he]
    exact hIntAcc.trans hU
  have hFc : ContinuousOn (fun u => ∑ i ∈ A, ‖fx u i‖) (Icc 0 t) :=
    continuousOn_finsetSum _ (fun i hi => (hsys.exterior i hi).norm)
  have hFi : IntervalIntegrable (fun u => ∑ i ∈ A, ‖fx u i‖) volume 0 t :=
    hFc.intervalIntegrable_of_Icc ht0
  have hSi : IntervalIntegrable (mks_Sint D.ζ (par D) A (entry D H) D.γ (logScale N * (par D).Rflat N)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    exact sm_D hcut (par D) A (entry D H) D.γ fx t c_a P.CR m_a hAdm hN2 hL3 ht0 htH hsys _
  have hRR : 13 * V ≤ logScale N * (par D).Rflat N := by
    have := mul_le_mul_of_nonneg_right hL13 (hVpos.le.trans hVR)
    linarith
  have hS0 : 0 ≤ Sparse.sparseSum D.ζ (par D) A (entry D H) D.γ t (logScale N * (par D).Rflat N) :=
    sparseSum_nonneg D.ζ (par D) A (entry D H) D.γ t _ hWrp hHp hR1p ht0
  set S := Sparse.sparseSum D.ζ (par D) A (entry D H) D.γ t (logScale N * (par D).Rflat N) with hSdef
  have hlatV : ∀ c ∈ 𝒞, Sparse.IsLattice V c := fun c hc' => (hc c hc').1
  have hτ : ∀ c ∈ 𝒞, τ c ∈ Icc 0 t := fun c hc' => (hc c hc').2.1
  -- the pointwise bound of the summed bump derivatives
  have hpt : ∀ u ∈ Icc 0 t, ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G (par D).H (2 * V) c
        (Sparse.mark (par D).H 0 u (D.γ u i)) u (mks_acc D.ζ (par D).ε A fx D.γ i u) else 0) ≤
      L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 + 507 * 43 ^ 6 * (L2 + 2 * L) *
        mks_Sint D.ζ (par D) A (entry D H) D.γ (logScale N * (par D).Rflat N) u := by
    intro u hu
    exact mks_pointwise (L := L) (L2 := L2) (V := V) (u := u) (R := logScale N * (par D).Rflat N) (A := A)
      D.ζ (par D).ε (par D) (entry D H) D.γ fx 𝒞 τ hL0 hL20 hL hL2 hHp hVpos hu.1 (hu.2.trans htH) hlatV
      (fun c hc' hu' => (hc c hc').2.2.2 u hu.1 hu')
      (fun w w' => sl_lip (par D) A (entry D H) D.γ c_a P.CR m_a hAdm hN2 hL3 u (hu.2.trans htH) w w')
      (fun w => lt_of_lt_of_le hWrp (sl_ge (par D) A (entry D H) D.γ u w hWrp hHp hR1p)) hRR
  -- the time integral of the summed bumps
  have hint : ∀ c ∈ 𝒞, IntervalIntegrable (fun u => if u < τ c then ∑ i ∈ A, ec_G (par D).H (2 * V) c
      (Sparse.mark (par D).H 0 u (D.γ u i)) u (mks_acc D.ζ (par D).ε A fx D.γ i u) else 0) volume 0 t :=
    fun c hc' => (mks_ite ht0 (hτ c hc').1 (hτ c hc').2 (mks_gc_cont hζc hε hsys)).1
  have hsplit : ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark (par D).H 0 (τ c) (D.γ (τ c) i) - c)) =
      ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark (par D).H 0 0 (D.γ 0 i) - c)) +
        ∑ c ∈ 𝒞, ∫ u in (0 : ℝ)..t, (if u < τ c then ∑ i ∈ A, ec_G (par D).H (2 * V) c
          (Sparse.mark (par D).H 0 u (D.γ u i)) u (mks_acc D.ζ (par D).ε A fx D.γ i u) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c hc' => ?_)
    exact mks_ite_fund hζc hε hsys (hτ c hc')
  have hIsum : ∑ c ∈ 𝒞, ∫ u in (0 : ℝ)..t, (if u < τ c then ∑ i ∈ A, ec_G (par D).H (2 * V) c
          (Sparse.mark (par D).H 0 u (D.γ u i)) u (mks_acc D.ζ (par D).ε A fx D.γ i u) else 0) =
      ∫ u in (0 : ℝ)..t, ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G (par D).H (2 * V) c
          (Sparse.mark (par D).H 0 u (D.γ u i)) u (mks_acc D.ζ (par D).ε A fx D.γ i u) else 0) :=
    (intervalIntegral.integral_finsetSum hint).symm
  have hGint : IntervalIntegrable (fun u => ∑ c ∈ 𝒞, (if u < τ c then ∑ i ∈ A, ec_G (par D).H (2 * V) c
          (Sparse.mark (par D).H 0 u (D.γ u i)) u (mks_acc D.ζ (par D).ε A fx D.γ i u) else 0)) volume 0 t :=
    by
      have h := IntervalIntegrable.sum 𝒞 hint
      convert h using 1
      funext u
      simp only [Finset.sum_apply]
  have hXi : IntervalIntegrable (fun u => L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6) volume 0 t :=
    (hFi.const_mul (L / V)).mul_const (43 ^ 6)
  have hYi : IntervalIntegrable (fun u => 507 * 43 ^ 6 * (L2 + 2 * L) *
      mks_Sint D.ζ (par D) A (entry D H) D.γ (logScale N * (par D).Rflat N) u) volume 0 t :=
    hSi.const_mul _
  have hmono := intervalIntegral.integral_mono_on ht0 hGint (hXi.add hYi) (fun u hu => hpt u hu)
  have hX_eq : ∫ u in (0 : ℝ)..t, L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 =
      L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hY_eq : ∫ u in (0 : ℝ)..t, 507 * 43 ^ 6 * (L2 + 2 * L) *
      mks_Sint D.ζ (par D) A (entry D H) D.γ (logScale N * (par D).Rflat N) u =
      507 * 43 ^ 6 * (L2 + 2 * L) * Sparse.sparseSum D.ζ (par D) A (entry D H) D.γ t
        (logScale N * (par D).Rflat N) := by
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hRHS : ∫ u in (0 : ℝ)..t, (L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 +
      507 * 43 ^ 6 * (L2 + 2 * L) * mks_Sint D.ζ (par D) A (entry D H) D.γ (logScale N * (par D).Rflat N) u) =
      (∫ u in (0 : ℝ)..t, L / V * (∑ i ∈ A, ‖fx u i‖) * 43 ^ 6) +
        ∫ u in (0 : ℝ)..t, 507 * 43 ^ 6 * (L2 + 2 * L) *
          mks_Sint D.ζ (par D) A (entry D H) D.γ (logScale N * (par D).Rflat N) u :=
    intervalIntegral.integral_add hXi hYi
  -- the exterior integral: `(L/V) H ≤ L`
  have hLVH : L / V * sc xT N ≤ L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hVpos]
    exact mul_le_mul_of_nonneg_left hHV hL0
  have hLV : L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) ≤ C₀ * D.k * L := by
    calc L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖)
        ≤ L / V * (C₀ * (D.k * sc xT N)) := mul_le_mul_of_nonneg_left hEx (div_nonneg hL0 hVpos.le)
      _ = (C₀ * D.k) * (L / V * sc xT N) := by ring
      _ ≤ (C₀ * D.k) * L := mul_le_mul_of_nonneg_left hLVH
          (mul_nonneg hC₀.le hk0)
      _ = C₀ * D.k * L := by ring
  have hXb : L / V * (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖fx u i‖) * 43 ^ 6 ≤ C₀ * D.k * L * 43 ^ 6 :=
    mul_le_mul_of_nonneg_right hLV (by norm_num)
  have hθ0 : ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark (par D).H 0 0 (D.γ 0 i) - c)) ≤ 43 ^ 6 * D.k :=
    (mks_sum_theta_le hVpos 𝒞 hlatV A (fun i => Sparse.mark (par D).H 0 0 (D.γ 0 i))).trans
      (mul_le_mul_of_nonneg_left hcard (by norm_num))
  have hθτ : (𝒞.card : ℝ) * (par D).crowd N V ≤
      ∑ c ∈ 𝒞, ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark (par D).H 0 (τ c) (D.γ (τ c) i) - c)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun c hc' => ?_)
    exact ((hc c hc').2.2.1).trans (mks_near_le hVpos A (D.γ (τ c)) c)
  rw [hIsum] at hsplit
  have hfin1 : (𝒞.card : ℝ) * (par D).crowd N V ≤ 43 ^ 6 * D.k + C₀ * D.k * L * 43 ^ 6 +
      507 * 43 ^ 6 * (L2 + 2 * L) * S := by
    have hA1 := add_le_add hθ0 hmono
    have hA3 := hθτ.trans (hsplit.le.trans hA1)
    rw [hRHS, hX_eq, hY_eq] at hA3
    linarith [hA3, hθ0, hXb]
  have hfin2 : (43 ^ 6 * (1 + L * C₀) + 507 * 43 ^ 6 * (L2 + 2 * L) + 1) * (D.k + S) =
      (43 ^ 6 * D.k + C₀ * D.k * L * 43 ^ 6 + 507 * 43 ^ 6 * (L2 + 2 * L) * S) +
        (43 ^ 6 * (1 + L * C₀) * S + 507 * 43 ^ 6 * (L2 + 2 * L) * D.k + D.k + S) := by ring
  have hfin3 : 0 ≤ 43 ^ 6 * (1 + L * C₀) * S + 507 * 43 ^ 6 * (L2 + 2 * L) * D.k + D.k + S :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hK1 hS0) (mul_nonneg hK2 hk0)) hk0) hS0
  rw [hfin2]
  linarith

end ChaosF.Proofs
