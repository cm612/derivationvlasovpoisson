module

public import ChaosF.Section7.Proofs.MkrFactor
public import ChaosF.Section7.Proofs.MkrSecond1
public import ChaosF.Section6.PredNodes
public import ChaosF.Section6.Proofs.CoarseJcap

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6 ChaosF.Proofs

theorem mkr_case_times {P : Prof} {N : ℕ} {a₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ}
    (hsθ : s ≤ θ) (hcase : MarkCase P N a₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    s ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ θ := by
  cases hcase with
  | outerSuffix _ hsb hbθ _ => exact ⟨hsb, hbθ, le_rfl⟩
  | outerStep _ hsb hbθ _ => exact ⟨le_rfl, hsb, hbθ⟩
  | outerStart => exact ⟨le_rfl, hsθ, le_rfl⟩
  | innerSuffix _ _ _ _ _ _ h3 _ h5 h6 _ _ => exact ⟨h3, h5, h6⟩
  | innerStep _ _ _ _ _ h3 h4 _ _ => exact ⟨le_rfl, h3, h4⟩

/-- **The second moment of the change of the marker** (L6880-7205): the marker difference is at most `C L^m α` (`marker_factor`), and the second moment of the pair variable is that of the frozen case, with `Jw ≤ C jStar` (`coarse_Jw_cap`). -/
theorem marker_second_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (e : Fin n) (ω : Fin n → Pos × Pos),
          ∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) ≤ C' * logScale N ^ m' * (α ^ 2 * (charge N ^ 2 / scRf N ^ 2)) ∧
          ∀ C₁ : Finset (Fin n), |Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ ω e| ≤ C' * logScale N ^ m' * (α * sStar2 F.E N) := by
  obtain ⟨K, hK⟩ := hP.φm.1
  obtain ⟨Cf1, hCf1, m1, N1, hfac⟩ := marker_factor_proof P Bs T pad Cf cf hP A hA C m
  obtain ⟨Cg, hCg, N2, hg⟩ := mkr_frozen_second_proof P hP Bs T pad Cf cf A hA C m
  obtain ⟨Cx, hCx, N3, hx⟩ := xval_cap_ind P hP Bs T pad Cf cf A hA
  obtain ⟨_, _, N4, h4⟩ := offset_density_proof P hP Bs T pad Cf cf
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1, one_pos, 0, 0, fun F N s _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨N5, h5⟩ := cap_small_power (100194 * eta) (pad / 2) (by norm_num [eta]) (half_pos hpad)
  have hM1pos : (0:ℝ) < max 1 Cf := lt_max_of_lt_left one_pos
  obtain ⟨N6, h6⟩ := cap_small_power (100194 * eta) (1 / (8 * max 1 Cf))
    (by norm_num [eta]) (div_pos one_pos (mul_pos (by norm_num) hM1pos))
  refine ⟨Cf1 ^ 2 * Cg * (8 * (A + 1)) + Cf1 * Cx, ?_, 2 * m1 + 1,
    max (max (max N1 N2) (max N3 N4)) (max N5 N6), ?_⟩
  · have hA1 : 0 < 8 * (A + 1) := by linarith
    exact add_pos (mul_pos (mul_pos (pow_pos hCf1 2) hCg) hA1) (mul_pos hCf1 hCx)
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hcoarse n M w hmatch ξ e ω
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, hN5, hN6⟩ := hN
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  have hnR : (0:ℝ) < N := by
    have : 2 ≤ N := hF.two
    exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    have h2N : (2:ℝ) ≤ N := by exact_mod_cast hF.two
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 ≤ logScale N := by linarith
  have hLm1 : logScale N ^ m1 ≤ logScale N ^ (2 * m1 + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hLm : 0 ≤ logScale N ^ m1 := pow_nonneg hL0 m1
  have hn0 : 0 < N := by exact_mod_cast hnR
  obtain ⟨hα, hb1, hb2, hdiffE⟩ := mkr_case_facts K hK hP.φm.2.1 hn0 hcase
  obtain ⟨hst1, ht12, ht2θ⟩ := mkr_case_times hF.mem.2 hcase
  have hαs : F.α ≤ s := hF.mem.1
  have hcandM : ∀ e' : Fin n, F.Cand s Zh A (Icc F.α F.θ) (M e').1 (M e').2 := by
    intro e'
    obtain ⟨h1, h2, t, ht, h3⟩ := hmatch.cand e'
    exact ⟨h1, h2, t, ⟨(hαs.trans hst1).trans ht.1, ht.2.trans ht2θ⟩, h3⟩
  have hτpad : scTau N ≤ pad / 2 := by
    unfold scTau powScale; push_cast; simpa only [neg_mul] using h5 N (by omega)
  have hT6 : scTau N ≤ 1 / (8 * max 1 Cf) := by
    unfold scTau powScale; push_cast; simpa only [neg_mul] using h6 N (by omega)
  have hT0 : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hsm : Cf * scTau N ^ 2 ≤ 1 / 8 := by
    have hM1 : 1 ≤ max 1 Cf := le_max_left _ _
    have hT8 : scTau N * (8 * max 1 Cf) ≤ 1 := (le_div_iff₀ (mul_pos (by norm_num) hM1pos)).mp hT6
    have hMT : max 1 Cf * scTau N ≤ 1 / 8 := by nlinarith [hT8]
    have hT' : scTau N ≤ 1 / 8 := by nlinarith [hMT, hM1, hT0]
    calc Cf * scTau N ^ 2 ≤ max 1 Cf * scTau N ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ = (max 1 Cf * scTau N) * scTau N := by ring
      _ ≤ (1 / 8) * (1 / 8) := mul_le_mul hMT hT' hT0 (by norm_num)
      _ ≤ 1 / 8 := by norm_num
  have hq0 : 0 ≤ charge N := by unfold charge; positivity
  have hρpos : 0 < scRho N := Real.rpow_pos_of_pos hnR _
  have hRpos : 0 < scRf N := Real.rpow_pos_of_pos hnR _
  have hqr : (charge N / scRho N) * jStar N = charge N ^ 2 / scRf N ^ 2 := by
    unfold jStar
    field_simp
  have hprob := (h4 F N s hN4 hF).2.1
  have hμ : IsProbabilityMeasure (F.pairLaw s Zh M e) := by
    unfold Pred.pairLaw
    haveI := hprob (Zh (M e).1)
    haveI := hprob (Zh (M e).2)
    infer_instance
  set Kc := Cf1 * logScale N ^ m1 * α with hKc_def
  have hKc : 0 ≤ Kc := mul_nonneg (mul_nonneg hCf1.le hLm) hα
  -- the marker difference on the frozen array of any class
  have hD : ∀ (C₁ : Finset (Fin n)) (ω' : Fin n → Pos × Pos),
      |F.mark s (shift Zh (freeze M C₁ e (glue M ξ ω'))) E₁ (M e).1 (M e).2 -
        F.mark s (shift Zh (freeze M C₁ e (glue M ξ ω'))) E₂ (M e).1 (M e).2| ≤ Kc := by
    intro C₁ ω'
    obtain ⟨hz, hb⟩ := hfac F N s hN1 hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hcoarse n M w hmatch ξ C₁ e ω'
    rw [hz E₁ (by simp), hz E₂ (by simp)]
    exact hb
  have hXmk : ∀ (C₁ : Finset (Fin n)) (ω' : Fin n → Pos × Pos),
      Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ C₁ ω' e =
        (F.mark s (shift Zh (freeze M C₁ e (glue M ξ ω'))) E₁ (M e).1 (M e).2 -
          F.mark s (shift Zh (freeze M C₁ e (glue M ξ ω'))) E₂ (M e).1 (M e).2) *
          F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω' e := fun _ _ => rfl
  have hXins : ∀ (C₁ : Finset (Fin n)) (ω' : Fin n → Pos × Pos), e ∉ C₁ →
      F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω' e = F.Xval s Zh (Icc t₁ t₂) M ξ (insert e C₁) ω' e := by
    intro C₁ ω' _
    have hfr : freeze M (insert e C₁) e (glue M ξ ω') = freeze M C₁ e (glue M ξ ω') := by
      funext l
      simp only [freeze, Finset.erase_insert_eq_erase]
    simp only [Pred.Xval, hfr]
  have hxb : ∀ (C₁ : Finset (Fin n)) (ω' : Fin n → Pos × Pos),
      |F.Xval s Zh (Icc t₁ t₂) M ξ C₁ ω' e| ≤ Cx * sStar2 F.E N := by
    intro C₁ ω'
    by_cases he : e ∈ C₁
    · exact (hx F N s hN3 hF Zh n M hmatch.matching t₁ t₂ hst1 ht12 ht2θ ξ C₁ e he).1 ω'
    · rw [hXins C₁ ω' he]
      exact (hx F N s hN3 hF Zh n M hmatch.matching t₁ t₂ hst1 ht12 ht2θ ξ (insert e C₁) e
        (Finset.mem_insert_self e C₁)).1 ω'
  have hs2 : 0 ≤ sStar2 F.E N :=
    (mul_nonneg_iff_of_pos_left hCx).mp ((abs_nonneg _).trans (hxb Finset.univ ω))
  have hsq : ∀ t : ℝ, |t| ≤ Kc → t ^ 2 ≤ Kc ^ 2 := fun t ht => by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hpos : 0 ≤ Cg * logScale N * (charge N / scRho N) := mul_nonneg (mul_nonneg hCg.le hL0) (div_nonneg hq0 hρpos.le)
  have hLp : 0 ≤ logScale N ^ (2 * m1 + 1) := pow_nonneg hL0 _
  have hC1 : 0 ≤ Cf1 ^ 2 * Cg * (8 * (A + 1)) := mul_nonneg (mul_nonneg (sq_nonneg _) hCg.le) (by linarith)
  have hrest : 0 ≤ α ^ 2 * (charge N ^ 2 / scRf N ^ 2) := by positivity
  constructor
  · -- the second moment
    have hupd : Measurable (fun x : Pos × Pos => Function.update ω e x) :=
      measurable_update (a := e) ω
    have hXm : Measurable (fun x : Pos × Pos => F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ
        (Function.update ω e x) e) :=
      ((xval_measurable P hP Bs T pad Cf cf F N s hF t₁ t₂ hst1 ht12 ht2θ).2 Zh ξ n M
        Finset.univ e).comp hupd
    have hbd : ∀ x : Pos × Pos, |F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ
        (Function.update ω e x) e| ≤ Cx * sStar2 F.E N := fun x => hxb _ _
    have hint : Integrable (fun x : Pos × Pos => Kc ^ 2 * F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ
        (Function.update ω e x) e ^ 2) (F.pairLaw s Zh M e) := by
      refine Integrable.mono' (integrable_const (Kc ^ 2 * (Cx * sStar2 F.E N) ^ 2)) ?_
        (ae_of_all _ fun x => ?_)
      · exact ((hXm.pow_const 2).const_mul _).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc _ = |F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e| ^ 2 :=
              (sq_abs _).symm
          _ ≤ (Cx * sStar2 F.E N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
    have hJ := coarse_Jw_cap s Zh P Bs T pad Cf cf (A + 1) hF hτpad hsm (by linarith) (M e).1 (M e).2
    have hgE := hg F N s hN2 hF Zh S hcoarse n M hmatch.matching hcandM t₁ t₂ hst1 ht12 ht2θ ξ e ω
    calc ∫ x, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e)
        ≤ ∫ x, Kc ^ 2 * F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint (ae_of_all _ fun x => ?_)
          dsimp only
          rw [hXmk, mul_pow]
          exact mul_le_mul_of_nonneg_right (hsq _ (hD Finset.univ (Function.update ω e x))) (sq_nonneg _)
      _ = Kc ^ 2 * ∫ x, F.Xval s Zh (Icc t₁ t₂) M ξ Finset.univ (Function.update ω e x) e ^ 2 ∂(F.pairLaw s Zh M e) :=
          integral_const_mul _ _
      _ ≤ Kc ^ 2 * (Cg * logScale N * (charge N / scRho N) * F.Jw s Zh (A + 1) (F.hor N) (M e).1 (M e).2) :=
          mul_le_mul_of_nonneg_left hgE (sq_nonneg _)
      _ ≤ Kc ^ 2 * (Cg * logScale N * (charge N / scRho N) * (8 * (A + 1) * jStar N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ hpos) (sq_nonneg _)
      _ = (Cf1 ^ 2 * Cg * (8 * (A + 1))) * logScale N ^ (2 * m1 + 1) * (α ^ 2 * (charge N ^ 2 / scRf N ^ 2)) := by
          have step2 : Cg * logScale N * (charge N / scRho N) * (8 * (A + 1) * jStar N)
              = Cg * logScale N * (8 * (A + 1)) * (charge N ^ 2 / scRf N ^ 2) := by
            rw [← hqr]; ring
          rw [step2, hKc_def]; ring
      _ ≤ (Cf1 ^ 2 * Cg * (8 * (A + 1)) + Cf1 * Cx) * logScale N ^ (2 * m1 + 1) * (α ^ 2 * (charge N ^ 2 / scRf N ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hCf1.le hCx.le)) hLp) hrest
  · intro C₁
    rw [hXmk C₁ ω, abs_mul]
    refine (mul_le_mul (hD C₁ ω) (hxb C₁ ω) (abs_nonneg _) hKc).trans ?_
    calc Kc * (Cx * sStar2 F.E N) = (Cf1 * Cx) * logScale N ^ m1 * (α * sStar2 F.E N) := by
          rw [hKc_def]; ring
      _ ≤ (Cf1 * Cx) * logScale N ^ (2 * m1 + 1) * (α * sStar2 F.E N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLm1 (mul_nonneg hCf1.le hCx.le))
            (mul_nonneg hα hs2)
      _ ≤ (Cf1 ^ 2 * Cg * (8 * (A + 1)) + Cf1 * Cx) * logScale N ^ (2 * m1 + 1) * (α * sStar2 F.E N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC1) hLp)
            (mul_nonneg hα hs2)

end ChaosF.S7
