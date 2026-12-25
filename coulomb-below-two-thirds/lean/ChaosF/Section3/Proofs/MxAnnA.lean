module

public import ChaosF.Section3.Proofs.MxAnnA1
public import ChaosF.Section3.Proofs.MxAddA2
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxAnnD

/-! # Part F, Section 3: the annular level, `mxd_annLevel` (FILE MxAnnA, prefix `mxn_`)

The two halves `mxd_AnnAStmt` and `mxd_AnnBStmt` give `mxd_AnnLevelStmt` for `U ≤ N⁴`; for
`N⁴ < U ≤ N⁵` the integrand vanishes, since the reference velocities and the particle velocities are
at most `4 N³` there. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The reference velocity is at most `N³ + 2|CE|` on `[0, t]` (the proof of `mxa_speed`, sharper bound). -/
lemma mxn_vel (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ x : mx_Par N,
      mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ‖(x.D.bar u j).2‖ ≤ (N : ℝ) ^ 3 + 2 * |CE| := by
  obtain ⟨Np, hNp⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  refine ⟨Np, fun f N hN hN2 x hx j hj u hu => ?_⟩
  have hpad := (hNp f N hN hN2 x hx).1
  have htf := (hNp f N hN hN2 x hx).2
  have hD := hx.ready.physical
  have hNp0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hbar0 : x.D.bar 0 j = x.D.γ 0 j := rg_bar_zero x.D hD hpad j
  have hVd : ‖(x.D.bar u j).2 - (x.D.bar 0 j).2‖ ≤ CE * u := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => (x.D.bar r j).2)
      (f' := fun r => E f (x.D.t₀ + r) (x.D.bar r j).1) (a := 0) (b := u) (C := CE)
      (fun r hr => (mx_bar_snd_hasDeriv x.D hD hpad j ⟨hr.1, hr.2.trans (hu.2.trans htf)⟩).hasDerivWithinAt)
      (fun r hr => hx.acc_ref j r ⟨hr.1, hr.2.le.trans hu.2⟩) u ⟨hu.1, le_rfl⟩
    simpa using h
  have hγ0 : ‖(x.D.γ 0 j).2‖ ≤ (N : ℝ) ^ 3 := by
    have h := hx.data.box j 0 ⟨le_rfl, hx.tpos.le⟩
    rw [Real.rpow_natCast] at h
    exact (norm_snd_le _).trans h
  have hH1 : sc eH N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eH, eta])
  have hu2 : u ≤ 2 := by
    have h1 := hD.range.2
    have h2 : x.D.tf ≤ 2 * sc eH N := h1
    linarith [hu.2, htf]
  have hut : CE * u ≤ 2 * |CE| := by
    nlinarith [le_abs_self CE, abs_nonneg CE, hu.1]
  have hdist : ‖(x.D.bar u j).2‖ ≤ ‖(x.D.bar u j).2 - (x.D.bar 0 j).2‖ + ‖(x.D.bar 0 j).2‖ := by
    have := norm_add_le ((x.D.bar u j).2 - (x.D.bar 0 j).2) (x.D.bar 0 j).2
    simpa using this
  rw [hbar0] at hVd hdist
  linarith

/-- **The annular level** (`mxd_AnnLevelStmt`), from the two halves `mxd_AnnAStmt`, `mxd_AnnBStmt`. -/
theorem mxd_annLevel (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hA : mxd_AnnAStmt ζ T pad Cf cf m₀ m₁ K CR) (hB : mxd_AnnBStmt ζ T pad Cf cf m₀ m₁ K CR) :
    mxd_AnnLevelStmt ζ T pad Cf cf m₀ m₁ K CR := by
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨CA, cA, hCA, hcA, pA, NA, hAf⟩ := hA CE C₀ hCE hC₀ M hM
  obtain ⟨CB, cB, hCB, hcB, pB, NB, hBf⟩ := hB CE C₀ hCE hC₀ M hM
  obtain ⟨Nv, hv⟩ := mxn_vel ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨NC, hNC⟩ := exists_nat_gt (|CE| + 8)
  refine ⟨CA * (1 + CB), 1, mul_pos hCA (by linarith), one_pos, pA + pB,
    max (max (max NA NB) Nv) NC, ?_⟩
  intro f N hN hN2 x hx
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNA, hNB⟩, hNv⟩, hNC'⟩ := hN
  have hz := hx.zeta
  subst hz
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNC8 : |CE| + 8 < (N : ℝ) := lt_of_lt_of_le hNC (by exact_mod_cast hNC')
  have hL1 : 1 ≤ logScale N := mxa_L1 N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hε : 0 < x.D.ε := hx.data.pos.2.1
  have hs2 : 0 ≤ x.s2 := div_nonneg (by unfold charge; positivity) hε.le
  have hk1 : (1 : ℝ) ≤ x.D.k := hx.data.pos.2.2.1
  have hhpos : 0 < x.hh := (mxi_hh_facts N hN0 x.κ).1
  have hGt : 0 ≤ x.s2 / x.hh := div_nonneg hs2 hhpos.le
  have hsc0 : 0 ≤ sc eH N := mx_sc_nonneg _ N
  have hZ : x.Zz = x.D.k * sc eH N * (x.s2 / x.hh) := by unfold mx_Par.Zz; ring
  have hZ0 : 0 ≤ x.Zz := by
    rw [hZ]; exact mul_nonneg (mul_nonneg (by linarith) hsc0) hGt
  intro l
  dsimp only
  intro hUle hvs hw
  set U : ℝ := (2 : ℝ) ^ l * sc eWr N with hUdef
  by_cases h4 : U ≤ (N : ℝ) ^ 4
  · -- the bound of `mxd_AnnAStmt` and `mxd_AnnBStmt` combined
    have hAb := (hAf f N hNA hN2 x hx l h4 hvs hw).2
    have hBb := hBf f N hNB hN2 x hx l h4 hvs hw
    have hP1 : logScale N ^ pA ≤ logScale N ^ (pA + pB) := pow_le_pow_right₀ hL1 (by omega)
    have hP2 : logScale N ^ pB ≤ logScale N ^ (pA + pB) := pow_le_pow_right₀ hL1 (by omega)
    have t1 : CA * logScale N ^ pA * x.Zz ≤ CA * logScale N ^ (pA + pB) * x.Zz :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 hCA.le) hZ0
    have t2 : CA * (CB * logScale N ^ pB * x.Zz) ≤ CA * (CB * logScale N ^ (pA + pB) * x.Zz) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hP2 hCB.le) hZ0) hCA.le
    have t3 : CA * (-(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxn_gA x U) u)) ≤
        CA * (CB * logScale N ^ pB * x.Zz) := mul_le_mul_of_nonneg_left hBb hCA.le
    show (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) ≤ CA * (1 + CB) * logScale N ^ (pA + pB) * x.Zz
    linarith [hAb, t1, t2, t3]
  · -- for `N⁴ < U ≤ N⁵` every term vanishes
    have hUgt : (N : ℝ) ^ 4 < U := not_le.1 h4
    have h8 : (8 : ℝ) ≤ N := by linarith [abs_nonneg CE]
    have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by nlinarith [one_le_pow₀ (n := 2) hN1]
    have hCEN : |CE| ≤ (N : ℝ) ^ 3 := by linarith [abs_nonneg CE]
    have h84 : 8 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
      have e : (N : ℝ) ^ 4 = (N : ℝ) * (N : ℝ) ^ 3 := by ring
      rw [e]; nlinarith [pow_pos hN0 3]
    have hzero_vr : ∀ u ∈ Icc 0 x.t, ∀ i : Fin N, ∀ j ∈ x.J, ‖x.vr u i j‖ < U / 2 := by
      intro u hu i j hj
      have h1 : ‖x.vr u i j‖ ≤ ‖(x.D.γ u i).2‖ + ‖x.V j u‖ := by
        unfold mx_Par.vr; exact norm_sub_le _ _
      have h2 : ‖(x.D.γ u i).2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le _).trans (mxd7_box hx hu i)
      have hV : x.V j u = (x.D.bar u j).2 := by
        unfold mx_Par.V; rw [max_eq_left hu.1]
      have h3 : ‖x.V j u‖ ≤ (N : ℝ) ^ 3 + 2 * |CE| := by
        rw [hV]; exact hv f N hNv hN2 x hx j hj u hu
      linarith
    have hz : ∀ u ∈ Icc 0 x.t, x.Sm (mxn_ql x U) u = 0 := by
      intro u hu
      unfold mx_Par.Sm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      unfold mxn_ql
      split_ifs with hc
      · exact absurd hc.2.1 (not_le.2 (hzero_vr u hu i j hj))
      · simp
    have hint0 : ∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u = 0 := by
      have : ∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u = ∫ u in (0 : ℝ)..x.t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu => hz u (by rwa [Set.uIcc_of_le hx.tpos.le] at hu)
      rw [this, intervalIntegral.integral_zero]
    show (∫ u in (0 : ℝ)..x.t, x.Sm (mxn_ql x U) u) ≤ CA * (1 + CB) * logScale N ^ (pA + pB) * x.Zz
    rw [hint0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCA.le (by linarith)) (pow_nonneg hL0 _)) hZ0

end ChaosF.Proofs
