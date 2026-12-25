module

public import ChaosF.Section6.CanonDefs
public import ChaosF.Section7.Proofs.MkrCaseA
public import ChaosF.Section7.Proofs.MkrCaseC
public import ChaosF.Section7.Proofs.MkrCaseD
public import ChaosF.Section6.Proofs.InitialScales
public import ChaosF.Section6.Proofs.InitialFinalScales
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Margins and the deterministic bound (J5c, part E)

`mkr_margin` is the exponent bookkeeping: the deterministic part and the union over the `K`
matchings are both at most `N^{-c'} · likelihoodScale · h₀` with `c'` a small positive exponent.
`mkr_det` is the deterministic bound of the marker difference at a shifted configuration. -/

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set


end ChaosF.S6

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

/-- Exponent bookkeeping: for a small `c' > 0`, the polylogarithmic factor `C (logScale N)^m` is
below `exp (likelihoodScale N)` and is absorbed by the powers `N^{-0.261}`, `N^{-c}`. -/
theorem mkr_margin (Co C : ℝ) (hCo : 0 < Co) (hC : 0 < C) (m : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c / 2 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C * logScale N ^ m ≤ Real.exp (likelihoodScale N) ∧
      2 * Co * (C * logScale N ^ m) * (N:ℝ) ^ (-0.261:ℝ) ≤ (1/2) * (N:ℝ) ^ (-c') * (N:ℝ) ^ (-0.26088:ℝ) ∧
      C * logScale N ^ m * (N:ℝ) ^ (-c) ≤ (1/2) * (N:ℝ) ^ (-c') := by
  obtain ⟨Na, hNa⟩ := RepulsiveChaos.polylog_le_rpow 0.05 C (by norm_num) m hC.le
  obtain ⟨Nb, hNb⟩ := RepulsiveChaos.polylog_le_rpow (c/2) (2*C) (by positivity) m (by positivity)
  obtain ⟨Nc, hNc⟩ := RepulsiveChaos.polylog_le_rpow (0.00007:ℝ) (4*Co*C) (by norm_num) m (by positivity)
  have hc4 : min (c/4) 0.00005 ≤ c/4 := min_le_left _ _
  have hc5 : min (c/4) 0.00005 ≤ 0.00005 := min_le_right _ _
  refine ⟨min (c/4) 0.00005, lt_min (by positivity) (by norm_num), by linarith, max (max (max Na Nb) Nc) 1,
    fun N hN => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_trans (le_max_left Na Nb) (le_max_left _ Nc))
    (le_max_left _ 1)) hN
  have hNb' : Nb ≤ N := le_trans (le_trans (le_trans (le_max_right Na Nb) (le_max_left _ Nc))
    (le_max_left _ 1)) hN
  have hNc' : Nc ≤ N := le_trans (le_trans (le_max_right _ Nc) (le_max_left _ 1)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ 1) hN
  have hx1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have hLexp : likelihoodScale N = (N:ℝ) ^ (0.100315:ℝ) := by
    unfold likelihoodScale eta; norm_num
  have h1 : C * logScale N ^ m ≤ (N:ℝ) ^ (0.05:ℝ) := hNa N hNa'
  have h2 : (N:ℝ) ^ (0.05:ℝ) ≤ likelihoodScale N := by
    rw [hLexp]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h3 : likelihoodScale N ≤ Real.exp (likelihoodScale N) := by
    linarith [Real.add_one_le_exp (likelihoodScale N)]
  refine ⟨h1.trans (h2.trans h3), ?_, ?_⟩
  · -- the deterministic part
    have e1 : (N:ℝ) ^ (-0.261:ℝ) = (N:ℝ) ^ (-0.26088:ℝ) * (N:ℝ) ^ (-0.00012:ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hY : 0 < (N:ℝ) ^ (-0.26088:ℝ) := Real.rpow_pos_of_pos hx0 _
    have hu0 : 0 < (N:ℝ) ^ (-0.00012:ℝ) := Real.rpow_pos_of_pos hx0 _
    have hm : (N:ℝ) ^ (0.00012:ℝ) * (N:ℝ) ^ (-0.00012:ℝ) = 1 := by
      rw [← Real.rpow_add hx0]; norm_num
    have hcw : 4 * Co * (C * logScale N ^ m) ≤ (N:ℝ) ^ (0.00007:ℝ) := by
      have := hNc N hNc'
      calc 4 * Co * (C * logScale N ^ m) = 4 * Co * C * logScale N ^ m := by ring
        _ ≤ (N:ℝ) ^ (0.00007:ℝ) := this
    have e2 : (N:ℝ) ^ (0.00007:ℝ) ≤ (N:ℝ) ^ (-min (c/4) 0.00005) * (N:ℝ) ^ (0.00012:ℝ) := by
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hcw' : 4 * Co * (C * logScale N ^ m) ≤ (N:ℝ) ^ (-min (c/4) 0.00005) * (N:ℝ) ^ (0.00012:ℝ) :=
      hcw.trans e2
    have hu : 2 * Co * (C * logScale N ^ m) * (N:ℝ) ^ (-0.00012:ℝ) ≤ (1/2) * (N:ℝ) ^ (-min (c/4) 0.00005) := by
      have h4 := mul_le_mul_of_nonneg_right hcw' hu0.le
      have h5 : (N:ℝ) ^ (-min (c/4) 0.00005) * (N:ℝ) ^ (0.00012:ℝ) * (N:ℝ) ^ (-0.00012:ℝ) =
          (N:ℝ) ^ (-min (c/4) 0.00005) := by
        rw [mul_assoc, hm, mul_one]
      nlinarith [h4, h5]
    rw [e1]
    calc 2 * Co * (C * logScale N ^ m) * ((N:ℝ) ^ (-0.26088:ℝ) * (N:ℝ) ^ (-0.00012:ℝ))
        = (N:ℝ) ^ (-0.26088:ℝ) * (2 * Co * (C * logScale N ^ m) * (N:ℝ) ^ (-0.00012:ℝ)) := by ring
      _ ≤ (N:ℝ) ^ (-0.26088:ℝ) * ((1/2) * (N:ℝ) ^ (-min (c/4) 0.00005)) :=
          mul_le_mul_of_nonneg_left hu hY.le
      _ = (1/2) * (N:ℝ) ^ (-min (c/4) 0.00005) * (N:ℝ) ^ (-0.26088:ℝ) := by ring
  · -- the union over the matchings
    have h4 : 2 * C * logScale N ^ m ≤ (N:ℝ) ^ (c/2) := hNb N hNb'
    have hxc : 0 < (N:ℝ) ^ (-c) := Real.rpow_pos_of_pos hx0 _
    have h5 : (N:ℝ) ^ (c/2) * (N:ℝ) ^ (-c) = (N:ℝ) ^ (-c/2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h6 : (N:ℝ) ^ (-c/2) ≤ (N:ℝ) ^ (-min (c/4) 0.00005) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc C * logScale N ^ m * (N:ℝ) ^ (-c)
        = (1/2) * (2 * C * logScale N ^ m) * (N:ℝ) ^ (-c) := by ring
      _ ≤ (1/2) * (N:ℝ) ^ (c/2) * (N:ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hxc.le
      _ = (1/2) * (N:ℝ) ^ (-c/2) := by rw [mul_assoc, h5]
      _ ≤ (1/2) * (N:ℝ) ^ (-min (c/4) 0.00005) := mul_le_mul_of_nonneg_left h6 (by norm_num)

/-- The scales of the four small-scale inequalities of `mkr_case_decomp`, for large `N`. -/
theorem mkr_scales_small (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Real.exp (max 1 Cf * scTau N) ≤ 3 / 2 ∧ 8 * scRf N ≤ scBf N := by
  obtain ⟨N₂, hN₂⟩ := ChaosF.Proofs.nc_small_scales Cf
  have hC : 0 < max 1 Cf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N₁, hN₁⟩ := ChaosF.Proofs.cap_small_power (100194*eta) (Real.log (3/2) / max 1 Cf) (by unfold eta; norm_num)
    (div_pos (Real.log_pos (by norm_num)) hC)
  refine ⟨max N₁ N₂, fun N hN => ⟨?_, (hN₂ N (le_trans (le_max_right _ _) hN)).2⟩⟩
  have h := hN₁ N (le_trans (le_max_left _ _) hN)
  have hτ : scTau N ≤ Real.log (3/2) / max 1 Cf := by
    unfold scTau powScale; push_cast; simpa only [neg_mul] using h
  have hτ' : max 1 Cf * scTau N ≤ Real.log (3/2) := by
    have := (le_div_iff₀ hC).mp hτ
    linarith
  calc Real.exp (max 1 Cf * scTau N) ≤ Real.exp (Real.log (3/2)) := Real.exp_le_exp.2 hτ'
    _ = 3 / 2 := Real.exp_log (by norm_num)

/-- The small-scale hypotheses of `mkr_case_decomp` that depend on the setting `F`. -/
theorem mkr_scales_F {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hN : 1 ≤ N) :
    0 < F.E.ε N ∧ F.E.ε N ≤ scRho N ∧ scRho N ≤ scRf N ∧ sch1 N ≤ 2 * hMark N := by
  have hx : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  obtain ⟨hβ1, hβ2⟩ := h.env.beta
  have hε : F.E.ε N = (N:ℝ) ^ (-F.E.β) := rfl
  have hRho : scRho N = (N:ℝ) ^ (-0.565751:ℝ) := by
    unfold scRho powScale; congr 1; norm_num [eta]
  have hRf : scRf N = (N:ℝ) ^ (-0.501919:ℝ) := by
    unfold scRf powScale; congr 1; norm_num [eta]
  have hH : hMark N = powScale 15295 N * sch1 N := rfl
  have hp : 1 ≤ powScale 15295 N := by
    unfold powScale; exact Real.one_le_rpow hx (by unfold eta; norm_num)
  have hs : 0 < sch1 N := by unfold sch1 powScale; exact Real.rpow_pos_of_pos hx0 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hε]; exact Real.rpow_pos_of_pos hx0 _
  · rw [hε, hRho]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · rw [hRho, hRf]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  · rw [hH]; nlinarith [hp, hs]

/-- The sStar factor `charge / ε` is at most `N^{-0.261}` for `β ∈ [0.7, 0.739]`. -/
theorem mkr_sstar (E : Env) (N : ℕ) (hN : 1 ≤ N) (hβ : BetaRange E.β) :
    sStar2 E N ≤ (N:ℝ) ^ (-0.261:ℝ) := by
  have hx : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have hc : charge N = (N:ℝ) ^ (-1:ℝ) := by simp [charge, Real.rpow_neg_one]
  have hε : E.ε N = (N:ℝ) ^ (-E.β) := rfl
  unfold sStar2
  rw [hε, hc, ← Real.rpow_sub hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hβ.2])

/-- The coarse scale `scH` bounds the launch scale `h₀` of every case of `MarkCase`. -/
theorem mkr_h0_lower {P : Prof} {N : ℕ} {α θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α' h₀ : ℝ}
    (hcase : MarkCase P N α θ s E₁ E₂ t₁ t₂ a' h' α' h₀) (hN : 1 ≤ N) :
    (N:ℝ) ^ (-0.26088:ℝ) ≤ h₀ := by
  have hx : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hH : scH N = (N:ℝ) ^ (-0.26088:ℝ) := by
    unfold scH powScale; congr 1; norm_num [eta]
  have hs1 : (N:ℝ) ^ (-0.26088:ℝ) ≤ sch1 N := by
    unfold sch1 powScale
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [eta])
  have hs2 : (N:ℝ) ^ (-0.26088:ℝ) ≤ scTau N := by
    unfold scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [eta])
  have hs3 : (N:ℝ) ^ (-0.26088:ℝ) ≤ scH N := le_of_eq hH.symm
  cases hcase
  all_goals first | exact hs1 | exact hs2 | exact hs3

/-- The deterministic bound of the marker difference at the shifted configuration, outside the coarse list
`S` (`mkr_outside`) and on the matchings (`mkr_case_decomp`). -/
theorem mkr_det (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A)
    (m₁ : ℕ) :
    ∃ Co : ℝ, 0 < Co ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ),
    MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ → ∀ (Λ : ℝ) (S : Finset (Fin N)), S ⊆ F.canon s Zh (A+4) m₁ →
    F.Coarse s Zh (A+4) Λ S → ∀ (K : ℕ) (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N)
      (w : ∀ r, Fin (n r) → Fin N),
    (∀ r, MarkMatch F s (A+4) Λ Zh S t₁ t₂ a' h' (M r) (w r)) →
    (∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh (A+4) (Icc t₁ t₂) i j →
      (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
      ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i)) →
    |F.PiC A m₁ s (shift Zh ξ) E₁ (Icc t₁ t₂) - F.PiC A m₁ s (shift Zh ξ) E₂ (Icc t₁ t₂)| ≤
      2 * Co * (Λ * likelihoodScale N) * sStar2 F.E N +
        ∑ r, |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (mkrOm (M r) ξ) e| := by
  obtain ⟨Co, hCo, N₁, hout⟩ := mkr_outside P hP Bs T pad Cf cf A hA m₁
  obtain ⟨N₂, hsc⟩ := mkr_scales_small Cf
  refine ⟨Co, hCo, max N₁ N₂, fun F N s hN h Zh ξ hξ E₁ E₂ t₁ t₂ a' h' α h₀ hcase Λ S hS hCr K n M w hM hcov => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 1 ≤ N := by have := h.two; omega
  have hFP : F.P.Ok := h.prof ▸ hP
  obtain ⟨hexp, hsc'⟩ := hsc N hN2
  obtain ⟨hε, heρ, hρR, hbig⟩ := mkr_scales_F h hN0
  have hA4 : (8:ℝ) ≤ A + 4 := by linarith
  have hdec' := mkr_case_decomp h hFP hexp hsc' hε heρ hρR hbig hA4 Zh ξ hξ hcase S M w hM hcov
  obtain ⟨⟨h₁, h₂, h₃⟩, hE₁, hE₂⟩ := mkr_case_bounds P hP h.mem.2 hcase
  have hO1 := hout F N s hN1 h Zh ξ hξ E₁ hE₁ t₁ t₂ h₁ h₂ h₃ S hS
  have hO2 := hout F N s hN1 h Zh ξ hξ E₂ hE₂ t₁ t₂ h₁ h₂ h₃ S hS
  have hcard : ((Sᶜ.card : ℕ) : ℝ) ≤ Λ * likelihoodScale N := hCr.missing
  have hs0 : 0 ≤ sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hb1 : Co * ((Sᶜ.card : ℕ) : ℝ) * sStar2 F.E N ≤ Co * (Λ * likelihoodScale N) * sStar2 F.E N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hCo.le) hs0
  have hO1' := hO1.trans hb1
  have hO2' := hO2.trans hb1
  have hD : |F.Pi s (shift Zh ξ) E₁ (Icc t₁ t₂) S - F.Pi s (shift Zh ξ) E₂ (Icc t₁ t₂) S| ≤
      ∑ r, |∑ e, Xmk F s E₁ E₂ Zh (Icc t₁ t₂) (M r) ξ {e} (mkrOm (M r) ξ) e| := by
    rw [hdec']
    exact Finset.abs_sum_le_sum_abs _ _
  unfold Pred.PiC
  have h1 := abs_le.mp hO1'
  have h2 := abs_le.mp hO2'
  have h3 := abs_le.mp hD
  apply abs_le.mpr
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ChaosF.S7
