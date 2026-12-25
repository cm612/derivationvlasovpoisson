module

public import ChaosF.Section3.Proofs.MkReg
public import ChaosF.Section3.Proofs.MkWork
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.EncGeom
public import ChaosF.Section3.Proofs.ParamsAdmissible
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Part F, Section 3: the hypotheses `Sparse.Given` on a prefix (FILE MkGivenFinal, prefix `mk_`)

`mk_given`: on a prefix `(n,t)` of a history, the fixed set `A = before n` with the physical path and the exterior acceleration `Work.acc`
satisfies `Sparse.Given` for the parameters `D.par`.  The system, cardinality and polynomial bound come from `mk_sys`, `Prefix` and
`Work.Data.box` of `mk_data`; the work fields from `mw_three` (with `FixedStmt`); the exterior integral from `mk_ext_int` and the
exterior bound of `RegularBounds`; the regular counts from `mr_reg1`, `mr_reg2`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- For `pad > 0` and large `N`, `2 H < pad` (for `pad ≤ 0` the statement is empty). -/
lemma mk_pad' (pad : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 0 < pad → 2 * sc eH N < pad := by
  by_cases hp : 0 < pad
  · obtain ⟨N₀, h⟩ := mk_pad pad hp
    exact ⟨N₀, fun N hN hN2 _ => h N hN hN2⟩
  · exact ⟨0, fun _ _ _ hq => absurd hq hp⟩

/-- A bound `x ≤ y` with `y ≥ 0` gives `x ≤ C y` for `C ≥ 1`. -/
lemma mk_card_le {x y C : ℝ} (hx : x ≤ y) (hy : 0 ≤ y) (hC : 1 ≤ C) : x ≤ C * y :=
  hx.trans (le_mul_of_one_le_left hy hC)

/-- **The hypotheses `Sparse.Given` on a prefix**, with the exterior acceleration `Work.acc` of the labels outside `before n`. -/
theorem mk_given (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR)
    (hF : FixedStmt) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        Sparse.Given D.ζ D.par (H.before D n) (H.entry D) D.γ
          (fun u i => Work.acc D.ζ D.ε (H.before D n) (D.γ u) i) t C₀ m := by
  obtain ⟨C₀d, hC₀d, N₀d, hdata⟩ := mk_data ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  have hΔ : sigmaStar < 1 / 100000 := by unfold sigmaStar eta; norm_num
  obtain ⟨Cw, hCw, mw, Nw, hW⟩ := hF ζ hζ (1 / 100000) C₀d hΔ hC₀d 3
  obtain ⟨Cr, c_r, hCr, -, m_r, N₁, hR⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨Ne, hNe⟩ := ec_free_N0 Cf
  obtain ⟨NR, hNR⟩ := mr_R1
  obtain ⟨Ng, hNg⟩ := mg_crowd CR hCR
  obtain ⟨c_a, hc_a, m_a, Na, hAd⟩ := params_admissible_proof CR hCR
  obtain ⟨Np, hNp⟩ := mk_pad' pad
  have hC1 : 1 ≤ max (max Cw (2 * Cr)) 1 := le_max_right _ _
  have hC0 : 0 < max (max Cw (2 * Cr)) 1 := lt_of_lt_of_le one_pos hC1
  have hCwC : Cw ≤ max (max Cw (2 * Cr)) 1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2C : 2 * Cr ≤ max (max Cw (2 * Cr)) 1 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨max (max Cw (2 * Cr)) 1, hC0, mw + 3,
    max (max (max N₀d Nw) (max N₁ Ne)) (max (max NR Ng) (max Na Np)),
    fun f N hN hN2 D hζD hR' H hH n t hP => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₀d, hNw⟩, hN₁', hNe'⟩, ⟨⟨hNR', hNg'⟩, hNa', hNp'⟩⟩ := hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hx : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ logScale N := vc_L_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hlik : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos hx _
  have hcur := hP.1
  have ht0 : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hcard := hP.2.1
  have hYb := hP.2.2
  have hD := hR'.physical
  have hβ := hD.beta
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ CR * likelihoodScale N := hR'.k_up
  have hk : 0 < D.k := lt_of_lt_of_le hlik hk1
  have hk0 : 0 ≤ D.k := hk.le
  have hpadD : D.tf < pad := lt_of_le_of_lt hD.range.2 (hNp N hNp' hN2 hR'.data.pad_pos)
  have hRB := hR f hR'.data N hN₁' hN2 D hD hR'.m₀_eq hk1 hk2 hR'.ref hR'.force H hH
  have hWr : 0 < sc eWr N := sp_sc_pos hN' eWr
  have hH0 : 0 < sc eH N := sp_sc_pos hN' eH
  have hW0 : 0 < sc eW N := sp_sc_pos hN' eW
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hcrowd_pos : ∀ V : ℝ, (params D.β N D.k).IsSize N V → 0 < V := fun V hV =>
    lt_of_lt_of_le hWr (mr_Wr_le N hN' D.β D.k V hV)
  -- the constants of the admissible table and of the crowd
  have hAdm := (hAd N hNa' hN2 D.β hβ D.k hk1 hk2).1
  have hV2 : ∀ V, (params D.β N D.k).IsSize N V → V ≤ 2 * (params D.β N D.k).Rmax N :=
    fun V hV => mr_V_le D.β N D.k c_a CR m_a hN2 hc_a hk hAdm V hV
  have hKf : ∀ V, (params D.β N D.k).IsSize N V → V ≤ 2 * (params D.β N D.k).Rmax N →
      CR * logScale N ^ 40 * markMean (params D.β N D.k) N V ≤ (params D.β N D.k).crowd N V :=
    fun V hV hV2' => hNg N hNg' hN2 D.β hβ D.k hk1 hk2 V (mr_Wr_le N hN' D.β D.k V hV) hV2'
  have hR1f : ∀ β k : ℝ, 3 * sc eWr N / 100 * logScale N ^ 5 ≤ (params β N k).R1 N :=
    hNR N hNR' hN2
  -- the work fields
  have hdat := hdata f N hN₀d hN2 D hζD hR' H hH n t hP
  have hFB := hW N hNw hN2 ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ (H.before D n) (H.entry D) D.γ t hdat
  rw [← hζD] at hFB
  have hLm : logScale N ^ mw ≤ logScale N ^ (mw + 3) := pow_le_pow_right₀ hL (by omega)
  have hΛ : Cw * logScale N ^ mw ≤ max (max Cw (2 * Cr)) 1 * logScale N ^ (mw + 3) :=
    mul_le_mul hCwC hLm (pow_nonneg hL0 _) hC0.le
  obtain ⟨hfast, hwork, htriple⟩ := mw_three ⟨sc eW N, D.ε, D.k, 2 * sc eH N * sc eW N / D.ε, 0⟩ D.ζ (H.before D n) D.γ t
    (Cw * logScale N ^ mw) (max (max Cw (2 * Cr)) 1 * logScale N ^ (mw + 3)) hFB hε hW0.le hΛ
  -- the exterior integral
  have hext := mk_ext_int D hD hN2 H n ht0 htf
  obtain ⟨hB0, _⟩ := mk_ext_bounds D H hcur ht0
  have hRe := hRB.exterior n t hcur hcard
  have hkH : 0 ≤ D.k * sc eH N := mul_nonneg hk0 hH0.le
  have h1 : Cr * (D.k * sc eH N + H.Y D t) ≤ Cr * (2 * (D.k * sc eH N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCr.le
  have h2 : H.extU D n t ≤ 2 * Cr * (D.k * sc eH N) := by linarith
  have h3 : 2 * Cr * (D.k * sc eH N) ≤ max (max Cw (2 * Cr)) 1 * (D.k * sc eH N) :=
    mul_le_mul_of_nonneg_right h2C hkH
  -- the regular counts
  have hregI : ∀ t' ∈ Icc 0 t, (0 : ℝ) ≤ t' := fun t' ht' => ht'.1
  refine ⟨mk_sys D hD hN2 (H.before D n) ht0 htf, hcard, ?_, ?_, hfast, hwork, htriple, ?_, ?_⟩
  · intro i _ s hs
    have hb := hdat.box i s hs
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (Nat.cast_le.mpr (by omega)))
  · exact (hext.trans (h2.trans (h3.trans (le_of_eq (by simp only [Block.par, params]; ring)))))
  · intro t' ht' V c hV hVR _
    have hV0 := hcrowd_pos V hV
    have hcr := mr_reg1 D H hD hpadD hR'.data hRB hN2 (hNe N hNe') hR'.ref hKf hV2 (H.before D n)
      ⟨ht'.1, ht'.2.trans htf⟩ c hV hVR
    exact mk_card_le hcr (sp_crowd_pos N hN' D.β D.k hk V hV0).le hC1
  · intro n' V c hV hVbig _ t' ht' ht2
    have hV0 := hcrowd_pos V hV
    have hcr := mr_reg2 D H hD hpadD hR'.data hRB hN2 (hNe N hNe') hR'.ref hKf hV2 hR1f (H.before D n)
      ⟨ht'.1, ht'.2.trans htf⟩ c n' hV hVbig ht2
    exact mk_card_le hcr (sp_crowd_pos N hN' D.β D.k hk V hV0).le hC1

end Proofs

end ChaosF
