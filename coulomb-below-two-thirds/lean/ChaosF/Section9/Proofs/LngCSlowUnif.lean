module

public import ChaosF.Section9.Proofs.LngCTubes
public import ChaosF.Section9.Proofs.LngCSlowFamily
public import ChaosF.Section9.Proofs.LngCSlowScale
public import ChaosF.Section9.Proofs.LngCSlowPack
public import ChaosF.Section9.Proofs.LngCSlowSmall
public import ChaosF.Section9.Proofs.LngBInhEncBound

/-! Uniform coverage of slow encounters, with constants independent of the block. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

private lemma lngC_slow_budget {Cs C A L R : ℝ} (hs : 0 ≤ Cs) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (hl : 2 ≤ L) (hr : (8 + 3 * (128 * (404+Cs) * C * A * 100^3)) * L^3 ≤ R) :
    8 ≤ R ∧ 3 * (128 * (404+Cs) * C * A * (100*L)^3) ≤ R := by
  have hl' := one_le_pow₀ (show 1 ≤ L by linarith) (n := 3)
  rw [add_mul] at hr
  constructor
  · exact le_trans (by linarith) ((le_add_of_nonneg_right (by positivity)).trans hr)
  · calc
      _ = 3 * (128 * (404+Cs) * C * A * 100^3) * L^3 := by ring
      _ ≤ R := (le_add_of_nonneg_left (show 0 ≤ 8 * L^3 by positivity)).trans hr

theorem lngC_slow_unif : lngC_SlowUnif := by
  intro ζ hζ T pad Cf cf r hr z₀ hz₀
  obtain ⟨md, κd, hκd, hd⟩ := lngC_cap_data ζ hζ T pad Cf cf r hr
  obtain ⟨ms, κs, hκs, hs⟩ := lngB_inh_sparse Work.fixed_bounds_unif ζ hζ T pad Cf cf r hr 0
  obtain ⟨mf, κf, hκf, hf⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨max md (max ms mf), min κd (min κs κf), lt_min hκd (lt_min hκs hκf), ?_⟩
  intro P hP Cs hCs
  obtain ⟨_, _, _, _, Nd, hNd⟩ := hd P (lngB_inh_big hP (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨cs, hcs, Ns, hNs⟩ := hs P (lngB_inh_big hP ((le_max_left _ _).trans
    (le_max_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))) Cs hCs
  obtain ⟨Nf, hNf⟩ := hf P (lngB_inh_big hP ((le_max_right _ _).trans
    (le_max_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ca, hca, ma, Na, hNa⟩ := long_params_proof P.CR hP.pos.2.1
  obtain ⟨C, C', hC, h, hD', h'⟩ := ec_smooth_bounds_gen ec_theta_contDiff ec_theta_compact
  obtain ⟨Cp, hp, hpack⟩ := lngC_slow_pack
  have hA := lngC_slow_A_pos hC hD'
  obtain ⟨Nm, hNm⟩ := lngC_slow_small _ P.CR hA
  obtain ⟨Nc, hNc⟩ := lngC_shell_cutoff
  refine ⟨8 + 3 * (128 * (404+Cs) * Cp * lngC_slow_A C C' * 100^3), by positivity, 3, ?_⟩
  by_cases hpad0 : 0 < pad
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ hR => absurd hR.data.pad_pos hpad0⟩
  obtain ⟨Nl, hNl⟩ := lngC_slow_scale Cf pad hpad0
  refine ⟨Nd + Ns + Nf + Na + Nm + Nc + Nl + 4, ?_⟩
  intro E hζE hTE N hn hN R Z te g D hov hR H hh n t hpre Q hb M hM z hz U hu hslow _
  have hL := ec_logScale_two (N := N) (by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hU : 0 < U := (div_pos (lngB_inh_enc_par_pos D hN).1 (by norm_num)).trans_le hu
  obtain ⟨hD, _, hvel⟩ := hNd E hζE hTE N (by omega) hN R Z te g D hov hR H hh n t hpre
  obtain ⟨hU1, hhi, hR', hsmall⟩ := hNm N (by omega) hN D U hU hslow.le
  obtain ⟨_, _, hpad', hH1, hl⟩ := hNl N (by omega) hN hL
  obtain ⟨hCU, hxf, hHU⟩ := hl U hu
  obtain ⟨hLv, hbudget⟩ := lngC_slow_budget hCs.le hp.le hA.le hL hb
  have hpad := hR.physical.range.2.trans_lt hpad'
  have ht : t ≤ D.tf := hpre.1.2.2.1
  have htH := ht.trans hR.physical.range.2
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hAdm := (hNa N (by omega) hN D hR.physical.beta hR.k_low hR.k_up).1
  have hε : (N:ℝ)⁻¹ ≤ D.ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hR.physical.beta.2] : (-1:ℝ) ≤ -D.β)
  have hsp := hNs E hζE hTE N (by omega) hN R Z te g D hov hR H hh n t hpre
  rw [pow_zero, one_mul] at hsp
  have hfree := hNf E.f N (by omega) hN D hζD hR H hh
  have hCf := hR.data.C_pos.le
  refine lngC_slow_family Q D H hR.physical hN hpad hh hCs.le hpre (htH.trans hH1)
    hH1 hca.le hAdm hL hε M hM hC hD' hp.le h h' hpack (hz₀.trans_le hz.1).le hu hU1
    hslow (hNc N (by omega) hN z U hz.2 hu) hhi hR' hHU hsmall ?_ ?_ ?_ ?_ hfree hLv hbudget
  · exact hsp.trans (mul_le_of_le_one_left (zero_le_one.trans hD.pos.2.2.1)
      (Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hcs.le)))
  · exact fun u hu i => (hD.box i u hu).trans (le_of_eq (Real.rpow_natCast _ _))
  · exact fun u hu i hi => (hvel u hu i hi).trans (by linarith)
  · refine lngC_slow_source D H hR.physical hpad ht hU hCf
      ((mul_le_mul_of_nonneg_left htH hCf).trans hCU) ?_ (fun u hu i hi => (hvel u hu i hi).trans hxf)
    intro i u htu
    have hF := hR.data.field_score_derivatives _ (lngB_shift_mem D hR.physical hpad
      ⟨htu.1,htu.2.trans ht⟩) (D.bar u i) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hF
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hF

end ChaosF.Proofs
