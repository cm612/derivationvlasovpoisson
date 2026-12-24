module

public import ChaosF.Section3.Proofs.RegFinalSec
public import ChaosF.Section3.Proofs.RegFinalDisp
public import ChaosF.Section3.Proofs.RegFinalExt
public import ChaosF.Section3.Proofs.RegBoot

/-! # Part F, Section 3: the bounds for the regular particles (FILE RegFinal, `regular_bounds_proof`)

The nine clauses of `Entries.RegularBounds` are assembled: the six clauses of `rb_six` (`rb_clauses`), the displaced clause
(`rf_disp`), the secondary clause (`rf_sec`), and the exterior clause (`rf_ext`). Each clause is stated with its own
reference constant; `rb_ref_mono` passes the reference tests to the largest one. The bootstrap hypothesis `rb_Hyp D H D.tf`
comes from `rb_all`. The constant `C` is the largest of the clause constants, and `4 m₀` for the displaced clause. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The impulse `A_j(v)` is nonnegative. -/
lemma rfin_A_nonneg (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D) {v : ℝ}
    (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.A D v j := by
  unfold Entries.A
  exact intervalIntegral.integral_nonneg (le_min hv (entry_nonneg D hD.range.1 H hH.range j))
    fun u _ => Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j

/-- The displaced impulse `C_j(v)` is nonnegative. -/
lemma rfin_Cimp_nonneg (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D) {v : ℝ}
    (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.Cimp D v j := by
  unfold Entries.Cimp
  exact intervalIntegral.integral_nonneg (le_min hv (entry_nonneg D hD.range.1 H hH.range j))
    fun u _ => Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j

/-- The secondary group impulse `Y'` is nonnegative. -/
lemma rfin_Ysec_nonneg (D : Block N) (H : Entries N) (hD : D.Physical T pad f) (hH : H.IsHistory D) {v : ℝ}
    (hv : 0 ≤ v) (j : Fin N) : 0 ≤ H.Ysec D v j :=
  Finset.sum_nonneg fun i _ => add_nonneg (rfin_A_nonneg D H hD hH hv i) (rfin_Cimp_nonneg D H hD hH hv i)

/-- The mixed impulse `Y` is nonnegative. -/
lemma rfin_Y_nonneg (D : Block N) (H : Entries N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H.Y D t := by
  unfold Entries.Y
  exact intervalIntegral.integral_nonneg ht fun u _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => rg_F_nonneg D u i j

/-- **The bounds for the regular particles** (L1766-1947): the clauses of `Entries.RegularBounds`, for every history. -/
theorem regular_bounds_proof (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ (m₀ m₁ : ℕ) (CR : ℝ), 0 < CR → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.Physical T pad f → D.m₀ = m₀ → likelihoodScale N ≤ D.k → D.k ≤ CR * likelihoodScale N →
        RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O → D.ForceTests f (CR * logScale N ^ m₁) CR →
          ∀ H : Entries N, H.IsHistory D → H.RegularBounds D f C c m := by
  obtain ⟨K1, hK1, hA⟩ := rb_clauses T pad Cf cf
  obtain ⟨K2, hK2, hDi⟩ := rf_disp T pad Cf cf
  obtain ⟨K3, hK3, hE⟩ := rf_ext T pad Cf cf
  obtain ⟨K4, hK4, hS⟩ := rf_sec T pad Cf cf
  obtain ⟨K5, hK5, hAl⟩ := rb_all T pad Cf cf
  refine ⟨K1 + K2 + K3 + K4 + K5, by linarith, fun m₀ m₁ CR hCR => ?_⟩
  obtain ⟨C1, c, hC1, hc, N1, hA'⟩ := hA m₀ m₁ CR hCR
  obtain ⟨N2, hDi'⟩ := hDi m₀ CR hCR
  obtain ⟨C3, hC3, N3, hE'⟩ := hE m₀ m₁ CR hCR
  obtain ⟨C4, hC4, N4, hS'⟩ := hS m₀ m₁ CR hCR
  obtain ⟨N5, hAl'⟩ := hAl m₀ m₁ CR hCR
  -- the displacement of the pad: `2 sc eH N < pad/2` for large `N` (when `pad > 0`, which `ChaosData` gives)
  obtain ⟨N6, hN6⟩ : ∃ N6 : ℕ, ∀ N : ℕ, N6 ≤ N → 0 < pad → 2 * sc eH N ≤ pad / 2 := by
    by_cases hp : 0 < pad
    · obtain ⟨N6, h⟩ := rg_pow_small eH 0 2 (pad / 2) (by norm_num [eH, eta]) (by norm_num) (by linarith)
      refine ⟨N6, fun N hN _ => ?_⟩
      have h0 : sc 0 N = 1 := by unfold sc; exact Real.rpow_zero _
      have := h N hN
      rwa [h0, mul_one] at this
    · exact ⟨0, fun N _ hp' => absurd hp' hp⟩
  have k1 : K1 ≤ K1 + K2 + K3 + K4 + K5 := by linarith
  have k2 : K2 ≤ K1 + K2 + K3 + K4 + K5 := by linarith
  have k3 : K3 ≤ K1 + K2 + K3 + K4 + K5 := by linarith
  have k4 : K4 ≤ K1 + K2 + K3 + K4 + K5 := by linarith
  have k5 : K5 ≤ K1 + K2 + K3 + K4 + K5 := by linarith
  have hCall0 : 0 < max (max C1 C3) (max C4 (4 * (m₀:ℝ))) :=
    lt_of_lt_of_le hC1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC1le : C1 ≤ max (max C1 C3) (max C4 (4 * (m₀:ℝ))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC3le : C3 ≤ max (max C1 C3) (max C4 (4 * (m₀:ℝ))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC4le : C4 ≤ max (max C1 C3) (max C4 (4 * (m₀:ℝ))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4le : 4 * (m₀:ℝ) ≤ max (max C1 C3) (max C4 (4 * (m₀:ℝ))) := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max (max C1 C3) (max C4 (4 * (m₀:ℝ))), c, hCall0, hc, 4,
    max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) 2), fun f hC N hN hN2 D hD hm _ _ hR hF H hH => ?_⟩
  have hNA : N1 ≤ N := by omega
  have hNB : N2 ≤ N := by omega
  have hNC : N3 ≤ N := by omega
  have hND : N4 ≤ N := by omega
  have hNE : N5 ≤ N := by omega
  have hNF : N6 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hpadD : D.tf < pad := by
    have hpos := hC.pad_pos
    have := hN6 N hNF hpos
    linarith [hD.range.2]
  have hR1 := rb_ref_mono k1 hR
  have hR2 := rb_ref_mono k2 hR
  have hR3 := rb_ref_mono k3 hR
  have hR4 := rb_ref_mono k4 hR
  have hR5 := rb_ref_mono k5 hR
  have hyp : rb_Hyp D H D.tf := hAl' f hC N hNE D hD hpadD hm hR5 hF H hH
  have hrb := hA' f hC N hNA D hD hpadD hm hR1 hF H hH
  unfold rb_six at hrb
  obtain ⟨hv, hp, hv', hsh, hocc, hcr⟩ := hrb
  have hdisp := hDi' f hC N hNB D hD hpadD hm hR2 H hH hyp
  have hsec := hS' f hC N hND D hD hpadD hm hR4 hF H hH hyp
  have hexc := hE' f hC N hNC D hD hpadD hm hR3 hF H hH hyp
  have hL4 : 0 ≤ logScale N ^ 4 := pow_nonneg (rw_logScale_nonneg hN1) 4
  have hscH : 0 ≤ sc eH N := (rs_sc_pos eH N hN1).le
  refine ⟨hv, hp, hv', hsh, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu x
    exact (hocc u hu x).trans (mul_le_mul_of_nonneg_right hC1le hL4)
  · intro i t₁ ht₁ t₂ ht₂ hte
    obtain ⟨b1, b2⟩ := hcr i t₁ ht₁ t₂ ht₂ hte
    have ha : 0 ≤ charge N / D.ε := div_nonneg (rg_charge_nonneg N) (block_eps_pos D hN2).le
    have hd : 0 ≤ t₂ - t₁ := sub_nonneg.2 ht₂.1
    have hhi : 0 ≤ (t₂ - t₁) / H.hi D t₂ i := div_nonneg hd (rw_hi_pos D H hN1 t₂ i).le
    have hb1 : 0 ≤ 1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i :=
      add_nonneg (one_div_pos.2 (rs_sc_pos _ N hN1)).le hhi
    have hb2 : 0 ≤ 1 + (t₂ - t₁) / H.hi D t₂ i := add_nonneg zero_le_one hhi
    exact ⟨rb_cross_mono hC1le hL4 ha hb1 b1, rb_cross_mono hC1le hL4 ha hb2 b2⟩
  · intro t ht
    have hY : 0 ≤ H.Y D t := rfin_Y_nonneg D H ht.1
    exact (hdisp t ht).trans (mul_le_mul_of_nonneg_right h4le hY)
  · intro u hu j hj hkj hhalf
    have hYs : 0 ≤ H.Ysec D u j := rfin_Ysec_nonneg D H hD hH hu.1 j
    exact (hsec u hu j hj hkj hhalf).trans (mul_le_mul_of_nonneg_right hC4le hYs)
  · intro n t hcur hcard
    have ht0 : 0 ≤ t := by
      have h := hcur
      unfold Entries.Current at h
      exact h.2.1
    have hk0 : (0:ℝ) ≤ D.k := le_trans (Nat.cast_nonneg _) hcard
    have hnn : 0 ≤ D.k * sc eH N + H.Y D t := add_nonneg (mul_nonneg hk0 hscH) (rfin_Y_nonneg D H ht0)
    exact (hexc n t hcur hcard).trans (mul_le_mul_of_nonneg_right hC3le hnn)

end ChaosF.Proofs
