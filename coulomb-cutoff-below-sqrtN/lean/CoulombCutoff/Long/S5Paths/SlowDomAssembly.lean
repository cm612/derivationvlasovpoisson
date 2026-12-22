module

public import CoulombCutoff.Long.S5Paths.SlowDomBudgetAux
public import CoulombCutoff.Long.S5Paths.SlowDomPairAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- Enlarging the geometric comparisons preserves the original possible partners. -/
theorem slowDom_partners_mono {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {Cc Cv U H a J : ℝ} (hCc : 0 < Cc) (hCv : Cc ≤ Cv) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (i : Fin N) : pd.partners Z₀ Cc U H a J i ⊆ pd.partners Z₀ Cv U H a J i := by
  intro j hj
  obtain ⟨hj, hlo, hhi, r, hr, hR⟩ := (Finset.mem_filter.mp hj).2
  have hη : 0 ≤ etaScale pd.β N := by unfold etaScale cutoffScale; positivity
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj,
    (div_le_div_of_nonneg_left hU hCc hCv).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right hCv hU),
    r, hr, hR.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCv hH) hη)⟩

/-- The fixed-scale low-speed impulse estimate with its original probability budget.
Only the auxiliary very-slow event uses the larger geometry. -/
theorem slowDom_below_V_fixed : ImpulseBelowVFixedStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨Kv, Ck, Cdom, hKv, hCk, hCdom, N₀, hdet⟩ :=
    slowDom_eventual_widened (B := B) hP hCs hΔ hCc
  obtain ⟨C₂, hC₂⟩ := impulse_below_V_marks ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc Ck Cdom D hB
    hCs hΔ hCc hCk hCdom hD
  obtain ⟨C₃, hC₃⟩ := slow_partners_half_budget Kv hKv ω T β c C₀ κ χ W n fin ϕ Cg
    hP B Cs Δ Cc D hB hCs hΔ hCc hD
  refine ⟨(N₀ : ℝ) ^ D + (max C₂ 0 + max C₃ 0), ?_⟩
  intro f φ N Kε hS Φ hΦ U H a
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := hS.two_le; omega)
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  by_cases hn : N < N₀
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : (N : ℝ)^D * (N : ℝ)^(-D) = 1 := by rw [← Real.rpow_add hN0]; simp
    rw [← hprod]
    have h₀ : (N : ℝ)^D ≤ (N₀ : ℝ)^D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hn.le) hD.le
    exact mul_le_mul_of_nonneg_right (h₀.trans (le_add_of_nonneg_right (by positivity))) hpos
  have hn' : N₀ ≤ N := le_of_not_gt hn
  let Cv := Kv * Cc
  have hCc0 : 0 < Cc := by linarith
  have hCv : Cc ≤ Cv := le_mul_of_one_le_left hCc0.le hKv
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  have hsub : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        impulseEvent pd Cc U H a LJ ts Z₀ i} ⊆
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            Cc / 2 * (rangeOf β).Mcal N H U <
              (((pd.partners Z₀ Cc U H a LJ i).filter (fun j =>
                Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
                  Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j)).card : ℝ)} ∪
      {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
          ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
            Cc / 2 * (rangeOf β).Mcal N H U <
              (((pd.partners Z₀ Cv U H a LJ i).filter
                (fun j => pd.VerySlow Z₀ Cv U H a LJ j)).card : ℝ)} := by
    rintro Z₀ ⟨ts, hts, hbs, LJ, hscale, hats, i, hi⟩
    set P := pd.partners Z₀ Cc U H a LJ i with hPdef
    set Bad := P.filter (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
      pd.impulseBelowV Z₀ U H a LJ ts j) with hBad
    set VS := P.filter (fun j => pd.VerySlow Z₀ Cv U H a LJ j) with hVS
    set KL := P.filter (fun j => Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U <
      Cdom * slowRowSum φ β N a LJ H U Ck (Φ a Z₀) j) with hKL
    have hBadsub : Bad ⊆ VS ∪ KL := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases Classical.em (pd.VerySlow Z₀ Cv U H a LJ j) with hvs | hvs
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj.1, hvs⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj.1, ?_⟩)
        refine hj.2.trans_le ?_
        rw [PathData.impulseBelowV_eq_sum, slowRowSum, Finset.mul_sum]
        exact Finset.sum_le_sum (fun k hk =>
          hdet f φ N Kε hS hn' Φ hΦ U H a LJ ts hscale hats hts.2 Z₀ hbs j k
            (Finset.ne_of_mem_erase hk) hvs)
    have hcard : (Bad.card : ℝ) ≤ VS.card + KL.card := by
      exact_mod_cast (Finset.card_le_card hBadsub).trans (Finset.card_union_le _ _)
    have hi' : Cc * (rangeOf β).Mcal N H U < (Bad.card : ℝ) := hi
    by_cases hv : Cc / 2 * (rangeOf β).Mcal N H U < (VS.card : ℝ)
    · refine Or.inr ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hv.trans_le ?_⟩
      obtain ⟨hH, hU, -, -, -, -, -, -⟩ := scale_exponents hr hS.two_le hscale
      have hh := slowDom_partners_mono pd Z₀ hCc0 hCv hU.le hH.le i (a := a) (J := LJ)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hh)
    · refine Or.inl ⟨ts, hts, hbs, LJ, hscale, hats, i, ?_⟩
      show Cc / 2 * (rangeOf β).Mcal N H U < (KL.card : ℝ)
      linarith
  refine le_trans (measure_mono hsub) ((measure_union_le _ _).trans ?_)
  have h2 := hC₂ f φ N Kε hS Φ hΦ U H a
  have h3 := hC₃ f φ N Kε hS Φ hΦ
  refine (add_le_add h2 h3).trans ?_
  calc ENNReal.ofReal (C₂ * (N : ℝ) ^ (-D)) + ENNReal.ofReal (C₃ * (N : ℝ) ^ (-D))
      ≤ ENNReal.ofReal (max C₂ 0 * (N : ℝ) ^ (-D)) +
          ENNReal.ofReal (max C₃ 0 * (N : ℝ) ^ (-D)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos))
    _ = ENNReal.ofReal ((max C₂ 0 + max C₃ 0) * (N : ℝ) ^ (-D)) := by
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) hpos)
          (mul_nonneg (le_max_right _ _) hpos)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hpos)


/-- Union over the start windows using the unchanged fixed-scale event. -/
theorem slowDom_below_V : ImpulseBelowVStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  obtain ⟨C₁, hC₁⟩ := slowDom_below_V_fixed ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc (D + 2) hB hCs
    hΔ hCc (by linarith)
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * max C₁ 0, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  set Ev : ℝ × ℝ × ℝ → Set (Config N) := fun x =>
    {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ LJ : ℝ, IsPathScale (rangeOf β) N T Δ x.1 x.2.1 x.2.2 LJ ∧ x.2.2 ≤ ts ∧ ∃ i : Fin N,
        impulseEvent pd Cc x.1 x.2.1 x.2.2 LJ ts Z₀ i} with hEv
  have hsub : {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        impulseEvent pd Cc U H a LJ ts Z₀ i} ⊆ ⋃ x ∈ scaleFamily (rangeOf β) N T Δ, Ev x := by
    rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
    exact Set.mem_iUnion₂.2 ⟨(U, H, a), mem_scaleFamily hr hN2 hΔ hscale (hats.trans hts.2),
      ts, hts, hbs, LJ, hscale, hats, i, hi⟩
  refine le_trans (measure_mono hsub) ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ x ∈ scaleFamily (rangeOf β) N T Δ,
      initialLaw fin N (Ev x) ≤ ENNReal.ofReal (max C₁ 0 * (N : ℝ) ^ (-(D + 2))) :=
    fun x _ => (hC₁ f φ N Kε hS Φ hΦ x.1 x.2.1 x.2.2).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard := scaleFamily_card_le (rangeOf β) N T Δ
  have hcard' : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤ K * (N : ℝ) ^ 2 := by
    have h1 : (⌈Δ * N⌉₊ : ℝ) + 1 ≤ (Δ + 2) * N := by
      have := Nat.ceil_lt_add_one (show 0 ≤ Δ * (N : ℝ) by positivity)
      nlinarith
    have h2 : ((scaleFamily (rangeOf β) N T Δ).card : ℝ) ≤
        N + 3 * N * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) := by exact_mod_cast hcard
    refine h2.trans ?_
    have h3 : (N : ℝ) * ((⌈T / Δ⌉₊ + 1) * (⌈Δ * N⌉₊ + 1)) ≤ N * (Q * ((Δ + 2) * N)) := by
      gcongr
    have h4 : (N : ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith [mul_nonneg hN0.le hQ0]
  have hpw : (N : ℝ) ^ (-(D + 2)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹ := by
    rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0, Real.rpow_neg hN0.le (2 : ℝ),
      Real.rpow_two]
  calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (max C₁ 0 * (N : ℝ) ^ (-(D + 2)))
      ≤ (K * (N : ℝ) ^ 2) * (max C₁ 0 * (N : ℝ) ^ (-(D + 2))) := by gcongr
    _ = K * max C₁ 0 * (N : ℝ) ^ (-D) := by
        rw [hpw]
        have : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
        calc K * (N : ℝ) ^ 2 * (max C₁ 0 * ((N : ℝ) ^ (-D) * ((N : ℝ) ^ 2)⁻¹))
            = K * max C₁ 0 * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) := by ring
          _ = _ := by rw [this]; ring

/-- rev3 L1790-1798 (B.5.9), the original fixed-start probabilistic statement.
The geometric exclusion radius is separated from the original count budget. -/
theorem impulse_below_V_fixed : ImpulseBelowVFixedStatement :=
  slowDom_below_V_fixed

/-- rev3 L1790-1798 (B.5.9), the original all-starts probabilistic statement. -/
theorem impulse_below_V : ImpulseBelowVStatement :=
  slowDom_below_V

end CoulombCutoff
