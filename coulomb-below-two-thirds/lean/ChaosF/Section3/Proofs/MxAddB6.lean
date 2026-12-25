module

public import ChaosF.Section3.Proofs.MxAddB5
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxOccA

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test (FILE MxAddB6, prefix `mxe_`)

`mxe_addB_of`: for an abstract test of one source satisfying `mxe_TestStmt`,
`-∫ pairDiff ≤ C L^p Zz + N^(-c) (Qs + Qe)`.  The instance for `mx_ge` is `mxd_addB` in `MxAddB`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

/-- The final arithmetic after the integration. -/
lemma mxe_arith {I A1 s0 s1 Q t k s2 hh Wr H ISp Zz K Lp nc : ℝ}
    (hI : I ≤ A1 * s0 * Q + t * (A1 * s0 * (k * s2 / hh)) + A1 * (s2 / Wr) * ISp)
    (hZz : Zz = k * H * s2 / hh) (hA1 : 0 ≤ A1) (hs0 : 0 ≤ s0) (hs01 : s0 ≤ 1) (hs11 : s1 ≤ 1) (hQ : 0 ≤ Q)
    (ht0 : 0 ≤ t) (ht : t ≤ 2 * H) (hISp : ISp ≤ s1 * k) (hk : 0 < k) (hs2 : 0 ≤ s2) (hhp : 0 < hh)
    (hWr : 0 < Wr) (hH : 0 < H) (hhW : hh ≤ H * Wr) (hK : 0 ≤ K) (hLp : 0 ≤ Lp) (hA : A1 ≤ K * Lp)
    (hAs : A1 * s0 ≤ nc) :
    I ≤ (3 * K + 1) * Lp * Zz + nc * Q := by
  have hZz0 : 0 ≤ Zz := by
    rw [hZz]; exact div_nonneg (mul_nonneg (mul_nonneg hk.le hH.le) hs2) hhp.le
  have h2 : t * (A1 * s0 * (k * s2 / hh)) ≤ 2 * A1 * Zz := by
    have hZ : 0 ≤ k * s2 / hh := div_nonneg (mul_nonneg hk.le hs2) hhp.le
    have h4 : A1 * s0 * (k * s2 / hh) ≤ A1 * (k * s2 / hh) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA1 hs01) hZ
    refine (mul_le_mul ht h4 (mul_nonneg (mul_nonneg hA1 hs0) hZ) (by positivity)).trans (le_of_eq ?_)
    rw [hZz]; ring
  have h3 : A1 * (s2 / Wr) * ISp ≤ A1 * Zz := by
    have hsw : 0 ≤ s2 / Wr := div_nonneg hs2 hWr.le
    have h4 : ISp ≤ k := hISp.trans (mul_le_of_le_one_left hk.le hs11)
    refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg hA1 hsw)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA1
    rw [hZz, div_mul_eq_mul_div, div_le_div_iff₀ hWr hhp]
    have := mul_le_mul_of_nonneg_left hhW (mul_nonneg hs2 hk.le)
    nlinarith
  have h5 : A1 * s0 * Q ≤ nc * Q := mul_le_mul_of_nonneg_right hAs hQ
  have h6 : 3 * A1 * Zz ≤ (3 * K + 1) * Lp * Zz := by
    refine mul_le_mul_of_nonneg_right ?_ hZz0
    nlinarith
  linarith

set_option maxHeartbeats 700000 in
theorem mxe_addB_of (G : ℕ → mxe_Fun) (hT : ∀ M, mxe_TestStmt M (G M)) (ζ : ℝ → ℝ) (T pad Cf cf : ℝ)
    (m₀ m₁ : ℕ) (K CR : ℝ) (hsum : mxd_SumStmt ζ T pad Cf cf m₀ m₁ K CR) (hocc : mxd_OccStmt ζ T pad Cf cf m₀ m₁ K CR)
    (hint : mxd_IntStmt ζ T pad Cf cf m₀ m₁ K CR) (hS : SparsePartStmt) (hF : FixedStmt) (hζ : Cutoff ζ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x M C c p =>
      IntervalIntegrable (x.pairDiff (mxe_fam (G M) x)) volume 0 x.t ∧
      -(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_fam (G M) x) u) ≤
        C * logScale N ^ p * x.Zz + (N : ℝ) ^ (-c) * (x.Qs M + x.Qe M) := by
  obtain ⟨cs', hcs', Nsp, hsp⟩ := mk_sparse hS hF ζ hζ T pad Cf cf m₀ m₁ 0 K CR hK hCR
  obtain ⟨Cg, hCg, mg, Ng, hGiv⟩ := mk_given ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR hF
  obtain ⟨c_a, hc_a, m_a, Na, hAd⟩ := params_admissible_proof CR hCR
  obtain ⟨Np, hNp'⟩ := mk_pad' pad
  obtain ⟨N3, h3⟩ := mx_c3
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  unfold mxd_Forall
  intro CE C₀ hCE hC₀ M hM
  obtain ⟨C1, C5, C2, hC1, hC5, hC2, hTM⟩ := hT M
  obtain ⟨Cs, _, hCs, _, ps, Ns, hsum'⟩ := hsum CE C₀ hCE hC₀ M hM
  obtain ⟨Co, _, hCo, _, po, No, hocc'⟩ := hocc CE C₀ hCE hC₀ M hM
  obtain ⟨_, _, _, _, _, Ni, hint'⟩ := hint CE C₀ hCE hC₀ M hM
  set C0 : ℝ := max 1 Co with hC0def
  have hC01 : 1 ≤ C0 := le_max_left _ _
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  set Cq : ℝ := 100 * C0 ^ 2 * (C1 + 8 * C5) with hCqdef
  have hCq0 : 0 ≤ Cq := by rw [hCqdef]; positivity
  set n1 : ℝ := (6 : ℝ) ^ M * Cs with hn1
  have hn10 : 0 ≤ n1 := by rw [hn1]; positivity
  set K1 : ℝ := mxe_K1 C1 C5 C2 C0 n1 with hK1d
  have hK1def : K1 = 16 * C2 * C0 * (n1 + 1) + 2 * Cq * n1 := by
    rw [hCqdef]; rfl
  have hK10 : 0 ≤ K1 := by rw [hK1def]; positivity
  set c0 : ℝ := mxe_c0 with hc0d
  have hc0def : c0 = -(3 * (6 * eta) + 100315 * eta / 2 + (739 / 1000 - 1) - 2 * eW) := rfl
  have hc0 : 0 < c0 := by rw [hc0def]; linarith [mx_exps2.2.2.2]
  obtain ⟨Nab, hab⟩ := mx_logabs (K1 * CL) (po + ps + pL) (-c0) (-(c0 / 2)) (by linarith)
  obtain ⟨N2, h2W⟩ := mx_absorb 2 0 (6 * eta) (by unfold eta; norm_num)
  obtain ⟨NR, hNR'⟩ := mx_absorb (2 * C0) 0 (3 * (6 * eta) / 4) (by unfold eta; norm_num)
  have hhh : ∀ κ : Cls, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 8 * sc (mx_ehh κ) N ≤ sc (eH + eWr) N := by
    intro κ
    exact mx_absorb 8 (mx_ehh κ) (eH + eWr) (by linarith [(mx_exps κ).2.2.2.1])
  obtain ⟨Nh1, hh1⟩ := hhh .primary
  obtain ⟨Nh2, hh2⟩ := hhh .medium
  obtain ⟨Nh3, hh3⟩ := hhh .secondary
  refine ⟨3 * (K1 * CL) + 1, c0 / 2, by positivity, by positivity, po + ps + pL,
    max (max (max Nsp Ng) (max Na Np)) (max (max (max N3 Ns) (max No Ni)) (max (max Nab N2) (max NR
      (max Nh1 (max Nh2 (max Nh3 4)))))), fun f N hN hN2 x hx => ?_⟩
  dsimp only
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNsp, hNg⟩, hNa, hNp⟩, ⟨⟨hN3, hNs⟩, hNo, hNi⟩, ⟨hNab, hN2W⟩, hNR, hNh1, hNh2, hNh3, hN4⟩ := hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  -- the scales
  set W : ℝ := sc eW N with hWdef
  set Wr : ℝ := sc eWr N with hWrdef
  set H : ℝ := sc eH N with hHdef
  have hW : 0 < W := mx_sc_pos _ N hNpos
  have hWr : 0 < Wr := mx_sc_pos _ N hNpos
  have hH : 0 < H := mx_sc_pos _ N hNpos
  have hW1 : W ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eW, eta])
  have hWrW : Wr ≤ W := mxe_sc_le hN1 (by norm_num [eWr, eW, eta])
  have hε : 0 < x.D.ε := block_eps_pos x.D hN2
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have hD : x.D.Physical T pad f := hx.ready.physical
  have hpad : x.D.tf < pad := lt_of_le_of_lt hD.range.2 (hNp' N hNp hN2 hx.ready.data.pad_pos)
  have htf : x.t ≤ x.D.tf := hx.pref.1.2.2.1
  have ht2 : x.t ≤ 2 * H := htf.trans hD.range.2
  obtain ⟨hhp, hA0, hbp⟩ := mxi_hh_facts N hNpos x.κ
  have hhp' : 0 < x.hh := hhp
  have hA0' : 0 ≤ x.A0 := hA0
  have hbp' : 0 < x.bb := hbp
  have hs2 : x.s2 = charge N / x.D.ε := rfl
  have hs20 : 0 ≤ x.s2 := div_nonneg (sv_charge_nonneg N) hε.le
  have hvs : 0 ≤ x.vs := by
    unfold mx_Par.vs
    split_ifs
    · exact inv_nonneg.2 (mx_sc_nonneg _ N)
    · exact le_rfl
  have hvsW : x.vs * W ≤ 1 := by
    unfold mx_Par.vs
    split_ifs with h
    · have hg1 : cStar ≤ x.g := hx.level.2
      have hg2 : x.g ≤ EStar := hx.level.1.1.2
      have he := (mx_exps_res x.g hg1 hg2).2.2.2
      have hWU : W ≤ Entries.Uc N false x.g := by
        have e : Entries.Uc N false x.g = sc (-(v2 x.g) * eP) N := rfl
        rw [e]; exact mxe_sc_le hN1 he.le
      have hUc : 0 < Entries.Uc N false x.g := mx_sc_pos _ N hNpos
      rw [inv_mul_le_iff₀ hUc, mul_one]; exact hWU
    · simp
  have hhhH : 8 * x.hh ≤ H * Wr := by
    have e : x.hh = sc (mx_ehh x.κ) N := mx_hh_eq N x.κ
    have e2 : H * Wr = sc (eH + eWr) N := mx_sc_add _ _ N hNpos
    rw [e, e2]
    cases x.κ
    · exact hh1 N hNh1
    · exact hh2 N hNh2
    · exact hh3 N hNh3
  -- the weight function on active points
  have hpw2 : ∀ v : Pos, ‖v‖ ≤ 2 * W → 2 * x.hh ≤ x.pwv v := by
    intro v hv
    exact mx_pw_ge_two x.hh x.A0 x.bb W v hhp' hA0' hbp' hW hW1 (h3 N hN3 x.κ).1 (hv.trans (by linarith))
  have hpw4 : ∀ v : Pos, x.pwv v ≤ 4 * x.hh := fun v => mx_pw_le_hh hhp' hA0' hbp' hW v
  -- the logarithm
  set Lg : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hLgdef
  have hLg1 : 1 ≤ Lg := by
    have := mx_log_nonneg hε (ρ := 8 * x.hh) (by positivity)
    rw [hLgdef]; linarith
  have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg1
  have hLgL : Lg ≤ CL * logScale N ^ pL := by
    refine hLg N hN2 x.hh x.D.ε hhp' ?_ ?_ hε
    · have h1 : sc (eH + eWr) N ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eH, eWr, eta])
      have e2 : H * Wr = sc (eH + eWr) N := mx_sc_add _ _ N hNpos
      linarith
    · have e : x.D.ε = (N : ℝ) ^ (-x.D.β) := rfl
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hD.beta.2])
  -- the particle data
  have hk1 := hx.ready.k_low
  have hk2 := hx.ready.k_up
  have hA : x.D.par.Admissible N c_a CR m_a := (hAd N hNa hN2 x.D.β hD.beta x.D.k hk1 hk2).1
  have hp : 0 < x.D.par.p := Real.rpow_pos_of_pos hNpos _
  have hpk : x.D.par.p ≤ x.D.par.k := hk1
  have hk0 : 0 < x.D.k := hp.trans_le hpk
  have hGv := hGiv f N hNg hN2 x.D hx.zeta hx.ready x.H hx.hist x.n x.t hx.pref
  have hzeta : x.D.ζ = ζ := hx.zeta
  have hζD : Cutoff x.D.ζ := hzeta ▸ hζ
  have hcardA : (x.A.card : ℝ) ≤ x.D.k := hx.data.card
  have hBA : ∀ u, x.B u ⊆ x.A := fun u => Finset.filter_subset _ _
  have hBk : ∀ u, ((x.B u).card : ℝ) ≤ x.D.k := fun u =>
    le_trans (by exact_mod_cast Finset.card_le_card (hBA u)) hcardA
  have hD_beta := hD.beta
  have hk1 := hx.ready.k_low
  have hk2 := hx.ready.k_up
  have hA : x.D.par.Admissible N c_a CR m_a := (hAd N hNa hN2 x.D.β hD.beta x.D.k hk1 hk2).1
  have hp : 0 < x.D.par.p := Real.rpow_pos_of_pos hNpos _
  have hpk : x.D.par.p ≤ x.D.k := hk1
  have hk0 : 0 < x.D.k := hp.trans_le hpk
  have hGv := hGiv f N hNg hN2 x.D hx.zeta hx.ready x.H hx.hist x.n x.t hx.pref
  have hzeta : x.D.ζ = ζ := hx.zeta
  have hζD : Cutoff x.D.ζ := hzeta ▸ hζ
  have hcardA : (x.A.card : ℝ) ≤ x.D.k := hx.data.card
  have hL3 : 3 ≤ logScale N ^ 2 := by
    have := mxo_L2 hN4
    nlinarith
  set R0 : ℝ := logScale N ^ 0 * x.D.par.Rflat N with hR0def
  set Sp : ℝ → ℝ := mxe_Sp x R0 with hSp
  have hSpint : IntervalIntegrable Sp volume 0 x.t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht0]
    exact sm_D hζD x.D.par x.A (x.H.entry x.D) x.D.γ _ x.t c_a CR m_a hA hN2 hL3 ht0 ht2 hGv.system R0
  have hSple : (∫ u in (0 : ℝ)..x.t, Sp u) ≤ sc (-cs') N * x.D.k :=
    hsp f N hNsp hN2 x.D hzeta hx.ready x.H hx.hist x.n x.t hx.pref
  -- continuity
  have hSub : Icc 0 x.t ⊆ Icc 0 x.D.tf := Icc_subset_Icc le_rfl htf
  have hXc : ∀ j, ContinuousOn (fun u => x.X j u) (Icc 0 x.t) := fun j =>
    (mxi_Xc x.D hD hpad (x.σ j) (hx.sig j).1 ((hx.sig j).2.trans htf) j).mono hSub
  have hVc : ∀ j, ContinuousOn (fun u => x.V j u) (Icc 0 x.t) := fun j =>
    (mxi_Vc x.D hD hpad j).mono hSub
  have hg1 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).1) (Icc 0 x.t) := fun i =>
    (mxi_g1_c x.D hD i).mono hSub
  have hg2 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).2) (Icc 0 x.t) := fun i =>
    (mxi_g2_c x.D hD i).mono hSub
  have hFc : ∀ i l, ContinuousOn (fun u => mxe_Fv x u i l) (Icc 0 x.t) := fun i l =>
    ((cp_core_continuous hζD hε).comp_continuousOn ((hg1 i).sub (hg1 l))).const_smul (charge N)
  -- the test
  obtain ⟨hcd, hb1, hb5, hb2⟩ := hTM x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 hW hW1 hWr hWrW hvs hA0' hbp' hhp' hε hs20
  have hk : ContDiff ℝ (⊤ : ℕ∞) (mxe_k (G M) x) := hcd
  have hint1 := mxe_pairDiff_int (G M) x hk ht0 hXc hVc hg1 hg2 hFc
  refine ⟨hint1, ?_⟩
  have hgood : mxe_Good (G M) M x C1 C5 C2 :=
    ⟨hN1, hε, hhp', hA0', hbp', hvs, hvsW, hW1, hζD, hpw2, hC1, hC5, hC2, hb1, hb5, hb2⟩
  -- integrability of the two quantities
  have hSmint : ∀ q : ℝ → Fin N → Fin N → ℝ,
      (∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, q u i j) volume 0 x.t) →
      IntervalIntegrable (x.Sm q) volume 0 x.t := by
    intro q h
    have h2 := IntervalIntegrable.sum x.J h
    have e : (∑ j ∈ x.J, fun u => ∑ i ∈ x.B u, q u i j) = x.Sm q := by
      funext u
      simp only [Finset.sum_apply, mx_Par.Sm]
      exact Finset.sum_comm
    rwa [e] at h2
  have hIs : IntervalIntegrable (x.Sm (x.qs M)) volume 0 x.t :=
    hSmint _ fun j hj => (hint' f N hNi hN2 x hx j hj).1
  have hIe : IntervalIntegrable (x.Sm (x.qe M)) volume 0 x.t :=
    hSmint _ fun j hj => (hint' f N hNi hN2 x hx j hj).2.1
  have hQs0 : 0 ≤ x.Qs M := intervalIntegral.integral_nonneg ht0 fun u _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgood.qs_nonneg u i j
  have hQe0 : 0 ≤ x.Qe M := intervalIntegral.integral_nonneg ht0 fun u _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hgood.qe_nonneg u i j
  set P : ℝ := logScale N ^ (po + ps) with hPdef
  have hP0 : 0 ≤ P := pow_nonneg hL0 _
  set A1 : ℝ := K1 * Lg * P with hA1def
  have hA10 : 0 ≤ A1 := by rw [hA1def]; positivity
  have h2W' : (2 : ℝ) ≤ sc (6 * eta) N := by
    have := h2W N hN2W
    simpa [sc] using this
  have hRN : 2 * C0 ≤ sc (3 * (6 * eta) / 4) N := by
    have := hNR' N hNR
    simpa [sc] using this
  -- the pointwise bound
  have hpt : ∀ u ∈ Ioo 0 x.t, -(x.pairDiff (mxe_fam (G M) x) u) ≤
      A1 * sc (-c0) N * (x.Sm (x.qs M) u + x.Sm (x.qe M) u) +
        A1 * sc (-c0) N * (x.D.k * x.s2 / x.hh) + A1 * (x.s2 / Wr) * Sp u := by
    intro u hu
    have huI : u ∈ Ico 0 x.t := ⟨hu.1.le, hu.2⟩
    have huc : u ∈ Icc 0 x.t := ⟨hu.1.le, hu.2.le⟩
    refine hgood.point hk hN2 u hu C0 Cs hC01 hCs ps po hD.beta hpk hcardA (fun e => ?_)
      (fun q hq => hsum' f N hNs hN2 x hx u huc q hq) (fun e he j hj hτ U hU1 hU2 hv hr => ?_) h2W' hRN hhhH
    · have h := hx.data.box e u huc
      rwa [Real.rpow_natCast] at h
    · have h := hocc' f N hNo hN2 x hx u huI e he j hj hτ U hU1 hU2 hv hr
      have hU0 : 0 ≤ U := hWr.le.trans hU1
      refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hU0),
        h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (pow_nonneg hL0 _)) ?_)⟩
      exact mxo_crowd_nonneg x.D.par N hW hU0
        (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hW.le) (Real.sqrt_nonneg _))
        (div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hk0.le) (sq_nonneg _)) hWr.le)
  -- integration
  have hIsum : IntervalIntegrable (fun u => x.Sm (x.qs M) u + x.Sm (x.qe M) u) volume 0 x.t := hIs.add hIe
  have hI1 : IntervalIntegrable (fun u => A1 * sc (-c0) N * (x.Sm (x.qs M) u + x.Sm (x.qe M) u)) volume 0 x.t :=
    hIsum.const_mul _
  have hI2 : IntervalIntegrable (fun _ : ℝ => A1 * sc (-c0) N * (x.D.k * x.s2 / x.hh)) volume 0 x.t :=
    intervalIntegrable_const
  have hI3 : IntervalIntegrable (fun u => A1 * (x.s2 / Wr) * Sp u) volume 0 x.t := hSpint.const_mul _
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo ht0 hint1.neg ((hI1.add hI2).add hI3) hpt
  have e1 : (∫ u in (0 : ℝ)..x.t, (-(x.pairDiff (mxe_fam (G M) x))) u) =
      -(∫ u in (0 : ℝ)..x.t, x.pairDiff (mxe_fam (G M) x) u) := intervalIntegral.integral_neg
  have e2 : (∫ u in (0 : ℝ)..x.t, (A1 * sc (-c0) N * (x.Sm (x.qs M) u + x.Sm (x.qe M) u) +
        A1 * sc (-c0) N * (x.D.k * x.s2 / x.hh) + A1 * (x.s2 / Wr) * Sp u)) =
      A1 * sc (-c0) N * (x.Qs M + x.Qe M) + x.t * (A1 * sc (-c0) N * (x.D.k * x.s2 / x.hh)) +
        A1 * (x.s2 / Wr) * (∫ u in (0 : ℝ)..x.t, Sp u) := by
    rw [intervalIntegral.integral_add (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hIs hIe, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    unfold mx_Par.Qs mx_Par.Qe
    ring
  rw [e1, e2] at hmono
  have hA1L : A1 ≤ K1 * CL * logScale N ^ pL * P := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLgL hK10) hP0
    refine h1.trans (le_of_eq ?_)
    ring
  have eL : K1 * CL * logScale N ^ pL * P = K1 * CL * logScale N ^ (po + ps + pL) := by
    rw [hPdef, pow_add _ (po + ps) pL]; ring
  rw [eL] at hA1L
  have hsc0 := mx_sc_nonneg (-c0) N
  refine mxe_arith hmono (show x.Zz = x.D.k * H * x.s2 / x.hh from rfl) hA10 hsc0
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
    (add_nonneg hQs0 hQe0) ht0 ht2 hSple hk0 hs20 hhp' hWr hH (by linarith) (by positivity)
    (pow_nonneg hL0 _) hA1L ?_
  exact (mul_le_mul_of_nonneg_right hA1L hsc0).trans (hab N hNab)

end ChaosF.Proofs
