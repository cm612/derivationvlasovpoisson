module

public import ChaosF.Section9.Proofs.LngCTubes
public import ChaosF.Section9.Proofs.LngCTargetAssembly

/-! Specialize the uniform tube estimates to the dyadic speeds. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc eW)
open S9 Set Classical

private lemma lngC_wrap_grid_lower {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    sc xr N / 4 ≤ (2 : ℝ)^l * (sc xr N / 4) :=
  le_mul_of_one_le_left (div_nonneg (lp_sc_pos (by exact_mod_cast hN) xr).le (by norm_num))
    (one_le_pow₀ (by norm_num))

theorem lngC_long_tubes (hs : lngC_SlowUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (z₀ : ℝ) (hz₀ : 0 < z₀) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ z ∈ Icc z₀ (261 / 1000 + xD), ∀ l : ℕ, let U := 2 ^ l * (sc xr N / 4)
          U ≤ (N : ℝ) ^ (5 : ℝ) → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
            (∀ e, 0 ≤ ω e ∧ (∃ ζ : Phase, ‖ζ‖ ≤ (N : ℝ) ^ m₁ ∧ (τ e).path = fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc xT N ∧
              (τ e).len = sc (xT - z) N / max 1 U ∧ (τ e).U = U ∧
              (τ e).B = P.Lv N * (if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N else sc (xT - z) N * U / max 1 U)) ∧
            ∑ e, ω e ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
            ∀ i, i ∉ D.O → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ entry D H i →
              shellB D H U t₁ t₂ i ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, u ∈ Icc (τ e).start ((τ e).start + (τ e).len) ∧
                ‖((τ e).path u).1 - (D.γ u i).1‖ ≤ (τ e).B ∧ ‖((τ e).path u).2 - (D.γ u i).2‖ ≤ P.Lv N * U), ω e := by
  obtain ⟨m₁, κ₀, hκ₀, h⟩ := lngC_tubes_unif hs ζ hζ T pad Cf cf r hr z₀ hz₀
  refine ⟨max m₁ 7, κ₀, hκ₀, ?_⟩
  intro P hP Cs hCs
  have hP' : P.Big m₁ κ₀ ∅ := ⟨(le_max_left _ _).trans hP.m, hP.κ, hP.𝒵, hP.pos⟩
  obtain ⟨C, _, m, N₁, h₁⟩ := h P hP' Cs hCs
  obtain ⟨N₂, h₂⟩ := pth_log_small C (P.κ/20) m (by positivity [hP.κ.1])
  refine ⟨max N₁ N₂, ?_⟩
  intro E hEζ hET N hN₀ hN R Z te g D hOver hReady H hH n t hprefix z hz l U hU
  have hlog : C * logScale N ^ m ≤ P.Lv N :=
    (div_le_one₀ (lp_sc_pos (by exact_mod_cast hN) (P.κ/20))).mp
      ((h₂ N ((le_max_right _ _).trans hN₀)).trans (by norm_num))
  have hU' : U ≤ (N : ℝ)^5 := by
    simpa only [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] using hU
  exact h₁ E hEζ hET N ((le_max_left _ _).trans hN₀) hN R Z te g D hOver hReady H hH n t hprefix
    P hlog (max m₁ 7) (le_max_right _ _) z hz U (lngC_wrap_grid_lower hN l) hU'

theorem lngC_target_tubes (hs : lngC_SlowUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) : lngC_TargetTubes ζ T pad Cf cf r := by
  obtain ⟨m₁, κ₀, hκ₀, h⟩ := lngC_tubes_unif hs ζ hζ T pad Cf cf r hr (1/100) (by norm_num)
  refine ⟨max m₁ 7, κ₀, hκ₀, ?_⟩
  intro P hP Cs hCs
  have hP' : P.Big m₁ κ₀ ∅ := ⟨(le_max_left _ _).trans hP.m, hP.κ, hP.𝒵, hP.pos⟩
  obtain ⟨C, _, m, N₁, h₁⟩ := h P hP' Cs hCs
  obtain ⟨N₂, h₂⟩ := pth_log_small C (P.κ/1000) m (by positivity [hP.κ.1])
  refine ⟨max N₁ N₂, ?_⟩
  intro E hEζ hET N hN₀ hN R Z te g D hOver hReady H hH n t hprefix
  let Q : Pm := {P with κ := P.κ/50}
  have hQ : Q.Lv N = sc (P.κ/1000) N := by
    change sc (P.κ / 50 / 20) N = _
    congr 1
    ring
  have hlog : C * logScale N ^ m ≤ Q.Lv N := by
    rw [hQ]
    exact (div_le_one₀ (lp_sc_pos (by exact_mod_cast hN) (P.κ/1000))).mp
      ((h₂ N ((le_max_right _ _).trans hN₀)).trans (by norm_num))
  refine ⟨Q, hQ, ?_⟩
  intro z hz l U hU
  have hU' : U ≤ (N : ℝ)^5 := by
    simpa only [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] using hU
  exact h₁ E hEζ hET N ((le_max_left _ _).trans hN₀) hN R Z te g D hOver hReady H hH n t hprefix
    Q hlog (max m₁ 7) (le_max_right _ _) z hz U (lngC_wrap_grid_lower hN l) hU'

end ChaosF.Proofs
