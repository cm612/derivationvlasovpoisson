module

public import CoulombCutoff.Long.S5Paths.SlowPartners

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- Fixed local start: count the enlarged encounter geometry against the original budget. -/
theorem slow_local_half_budget_fixed {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {B Cc Cv D : ℝ} (hCc : 1 ≤ Cc) (hCv : Cc ≤ Cv) (hB : 0 < B) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Δ U H a LJ₀ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ₀ → a ∈ Set.Icc (0 : ℝ) T → 0 < U →
      H = (rangeOf β).Rsc N / min U 1 → ∀ LJ : ℝ, 0 ≤ LJ → LJ ≤ H → a + LJ ≤ T →
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
          {Z | ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
            ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
              slowPossLoc φ β N Cv U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
                slowRelLoc φ β N Cv ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) := by
  obtain ⟨c', hc', N₂, hprob⟩ := slow_local_prob_half hP hCc hCv
  obtain ⟨N₄, harith⟩ := slow_local_arith (c' := c') (B := B) (D := D) (Cc := Cc) hc' hCc hB hD
  refine ⟨max (max N₂ N₄) 2, ?_⟩
  intro f φ N Kε hS hN Δ U H a LJ₀ hs ha hU0 hHdef LJ hLJ0 hLJH hLJT
  have hN₂ : N₂ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₄ : N₄ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM4 := Mcal_ge_four (β := β) hN2 hs
  have hPM := Pcal_le_Mcal_local (β := β) hN2 hU0 hHdef
  have hpP := pLong_le_Pcal hP.β_mem hP.κ_mem hN2
  set E : Fin N → Set (Config N) := fun i => {Z | Cc / 2 * (rangeOf β).Mcal N H U <
      ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
        slowPossLoc φ β N Cv U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
          slowRelLoc φ β N Cv ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)}
    with hE
  have hsub : {Z : Config N | ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
      ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
        slowPossLoc φ β N Cv U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
          slowRelLoc φ β N Cv ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)} ⊆
      ⋃ i : Fin N, E i := fun Z ⟨i, hi⟩ => Set.mem_iUnion.2 ⟨i, hi⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hterm : ∀ i : Fin N,
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) (E i) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N)) / N) := by
    intro i
    refine (hprob f φ N Kε hS hN₂ Δ U H a LJ₀ hs ha LJ hLJ0 hLJH hLJT i).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have := harith N hN₄ ((rangeOf β).Mcal N H U) (pLong β κ N) ((rangeOf β).Mcal N H U) hM4
      (hpP.trans hPM) le_rfl
    rw [le_div_iff₀ hN0]
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hterm i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hN0.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [mul_div_cancel₀ _ hN0.ne']


/-- Fixed global start, with the budget kept independent of the larger geometry. -/
theorem slow_global_half_budget_fixed {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc Cv : ℝ} (hCc : 1 ≤ Cc) (hCv : Cc ≤ Cv) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ U : ℝ,
      (∃ k : ℕ, U = lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) → U ≤ (rangeOf β).Rsc N →
      ∀ i : Fin N,
        initialLaw fin N {Z₀ | Cc / 2 * (rangeOf β).Mcal N 1 U <
          ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ slowPoss φ β N Cv U 1 T (Z₀ i) (Z₀ j) ∧
            ∃ k, k ≠ j ∧ slowRel φ β N Cv ((rangeOf β).Sslow β N 1 U) 1 T (Z₀ j) (Z₀ k))).card :
              ℝ)} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨c₁, c₂, hc₁, hc₂, N₁, hdata⟩ := slow_global_data hP (hCc.trans hCv)
  obtain ⟨c', hc', N₀, hA⟩ := slow_iid_count hc₁ (half_pos hc₂)
  obtain ⟨N₃, hN₃⟩ := slow_half_eventually (half_pos hc₂) (2 * (Cv / Cc)) (max 4 (2 * D / c'))
  refine ⟨max (max N₀ N₁) (max N₃ 2), ?_⟩
  intro f φ N Kε hS hN U hU hUR i
  have hN₀ : N₀ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₁ : N₁ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₃' : N₃ ≤ N := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hN
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  obtain ⟨k, hk⟩ := hU
  obtain ⟨b, π, hb0, hπ0, hbm, hπm, h1, h2⟩ := hdata f φ N Kε hS hN₁ U ⟨k, hk⟩ hUR
  have hM := Mcal_ge_four (β := β) (T := T) (Δ := 1) (a := 0) (LJ := T) hN2
    (Or.inl ⟨rfl, rfl, rfl, ⟨k, hk⟩, hUR⟩ : IsPathScale (rangeOf β) N T 1 U 1 0 T)
  obtain ⟨hNc, hL4⟩ := hN₃ N hN₃'
  have hL4a : 4 ≤ lScale N ^ (4 : ℝ) := (le_max_left _ _).trans hL4
  have hL4b : 2 * D ≤ lScale N ^ (4 : ℝ) * c' := (div_le_iff₀ hc').1 ((le_max_right _ _).trans hL4)
  clear hL4
  have hX : 0 ≤ Cc * (rangeOf β).Mcal N 1 U := mul_nonneg (by linarith) (by linarith)
  have hu2 : 2 ≤ Cc * (rangeOf β).Mcal N 1 U / 2 := by rw [le_div_iff₀ two_pos]; nlinarith
  have hCc0 : 0 < Cc := by linarith
  have h2' := slow_half_budget hN0 hX (K := Cv / Cc) hNc (by
    rw [show (Cv / Cc) * (Cc * (rangeOf β).Mcal N 1 U) =
      Cv * (rangeOf β).Mcal N 1 U by
      field_simp [hCc0.ne']]
    exact h2)
  obtain ⟨hmP, hmR⟩ := slow_global_measurable hS hω Cv U ((rangeOf β).Sslow β N 1 U) 1 T
  have hmain := hA N hN₀ (initialMeasure fin) (slowPoss φ β N Cv U 1 T)
    (slowRel φ β N Cv ((rangeOf β).Sslow β N 1 U) 1 T) hmP hmR
    (slowRel_symm φ β N Cv _ 1 T) b π _ hb0 hπ0 hu2 hbm hπm h1 h2' i
  refine le_trans (measure_mono ?_) (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    rwa [div_mul_eq_mul_div] at hZ
  · have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hDu : D ≤ c' * (Cc * (rangeOf β).Mcal N 1 U / 2) := by
      have hM0 : 0 ≤ (rangeOf β).Mcal N 1 U := by linarith
      rw [show c' * (Cc * (rangeOf β).Mcal N 1 U / 2) = c' * (Cc * (rangeOf β).Mcal N 1 U) / 2 by
        ring, le_div_iff₀ two_pos]
      linarith only [hL4b, mul_le_mul_of_nonneg_left hM hc'.le,
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Cc - 1) hM0) hc'.le]
    calc Real.exp (-(c' * (Cc * (rangeOf β).Mcal N 1 U / 2) * Real.log N))
        ≤ Real.exp (-(D * Real.log N)) := by
          apply Real.exp_le_exp.2
          exact neg_le_neg (mul_le_mul_of_nonneg_right hDu hlog)
      _ = (N : ℝ) ^ (-D) := by
          rw [Real.rpow_def_of_pos hN0]; ring_nf


/-- The probability budget survives a fixed enlargement of the encounter geometry.
Both geometric comparisons are enlarged, but the cardinal threshold is not. -/
theorem slow_partners_half_budget (Kcv : ℝ) (hKcv : 1 ≤ Kcv) :
    PathProb fun N pd _ _ Δ Cc ts Z₀ =>
      ∃ U H a LJ : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        Cc / 2 * (rangeOf pd.β).Mcal N H U <
          (((pd.partners Z₀ (Kcv * Cc) U H a LJ i).filter
            (fun j => pd.VerySlow Z₀ (Kcv * Cc) U H a LJ j)).card : ℝ) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs Δ Cc D hB hCs hΔ hCc hD
  let Cv := Kcv * Cc
  have hCv : Cc ≤ Cv := le_mul_of_one_le_left (by linarith) hKcv
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨N₁, hloc⟩ := slow_local_half_budget_fixed hP (B := B) (D := D + 2) hCc hCv hB (by linarith)
  obtain ⟨N₂, hglob⟩ := slow_global_half_budget_fixed hP hCc hCv (D + 2)
  set Q : ℝ := (⌈T / Δ⌉₊ : ℝ) + 1 with hQ
  set K : ℝ := 1 + 3 * Q * (Δ + 2) with hK
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := by positivity
  set N₃ : ℕ := max (max N₁ N₂) 2 with hN₃
  refine ⟨(N₃ : ℝ) ^ D + K + 1, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by
    unfold initialLaw; infer_instance
  have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  have hND : (N : ℝ) ^ D * (N : ℝ) ^ (-D) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  by_cases hsmall : N < N₃
  · refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N : ℝ) ^ D ≤ (N₃ : ℝ) ^ D :=
      Real.rpow_le_rpow hN0.le (by exact_mod_cast hsmall.le) hD.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hpos]
  push Not at hsmall
  have hN₁ : N₁ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hsmall
  have hN₂ : N₂ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hsmall
  set pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ with hpd
  set pd' : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ,
    fun _ Z => Z⟩ with hpd'
  -- local scales: transfer to the product law at the start
  set S : ℝ → ℝ → ℝ → Set (Config N) := fun U H a =>
    {Z | ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ ∃ i : Fin N,
      Cc / 2 * (rangeOf β).Mcal N H U <
        (((pd'.partners Z Cv U H a LJ i).filter (fun j => pd'.VerySlow Z Cv U H a LJ j)).card : ℝ)}
    with hSdef
  have hE : ∀ U H a, (U, H, a) ∈ scaleFamily (rangeOf β) N T Δ → a ∈ Set.Icc (0 : ℝ) T →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a) (S U H a) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))) := by
    intro U H a _ ha
    by_cases hex : ∃ LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ
    swap
    · have : S U H a = ∅ := by
        ext Z
        simp only [hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨LJ, hl, -⟩
        exact hex ⟨LJ, hl⟩
      rw [this, measure_empty]; exact bot_le
    obtain ⟨LJ₀, hl⟩ := hex
    obtain ⟨-, -, hHdef, -, h0, hLH, hLT⟩ := id hl
    have hU0 : 0 < U := by
      obtain ⟨⟨k, hk⟩, -⟩ := hl
      rw [hk]
      have : 0 < (rangeOf β).Rsc N := Real.rpow_pos_of_pos (by
        have := one_lt_lScale hN2; linarith) _
      positivity
    set LJ' : ℝ := min H (T - a) with hLJ'
    have hLJ'0 : 0 ≤ LJ' := le_min (h0.trans hLH) (by linarith)
    have hLJ'H : LJ' ≤ H := min_le_left _ _
    have hLJ'T : a + LJ' ≤ T := by have := min_le_right H (T - a); linarith
    refine le_trans (measure_mono ?_) (hloc f φ N Kε hS hN₁ Δ U H a LJ₀ (Or.inr hl) ha hU0 hHdef
      LJ' hLJ'0 hLJ'H hLJ'T)
    rintro Z ⟨LJ, hlj, i, hi⟩
    obtain ⟨-, -, -, -, h0', hLH', hLT'⟩ := hlj
    have hLJle : LJ ≤ LJ' := le_min hLH' (by linarith)
    refine ⟨i, lt_of_lt_of_le hi ?_⟩
    rw [Nat.cast_le]
    refine Finset.card_le_card ?_
    intro j hj
    simp only [PathData.partners, PathData.IsPossiblePartner, PathData.VerySlow, Finset.mem_filter,
      Finset.mem_univ, true_and, hpd'] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [slowPossLoc, slowRelLoc]
    obtain ⟨⟨hji, h1, h2, s₀, hs₀, hss₀⟩, k, hkj, hd, s₁, hs₁, hss₁⟩ := hj
    exact ⟨hji, ⟨h1, h2, s₀, ⟨hs₀.1, hs₀.2.trans hLJle⟩, hss₀⟩, k, hkj, hd, s₁,
      ⟨hs₁.1, hs₁.2.trans hLJle⟩, hss₁⟩
  have hglue := initialLaw_scale_union hP hS hΦ B Cs Δ hΔ S _ hE
  have hlocal : initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
      ∃ U H a LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
        Cc / 2 * (rangeOf β).Mcal N H U <
          (((pd.partners Z₀ Cv U H a LJ i).filter
            (fun j => pd.VerySlow Z₀ Cv U H a LJ j)).card : ℝ)} ≤
      ENNReal.ofReal (K * (N : ℝ) ^ (-D)) := by
    refine le_trans (measure_mono ?_) (hglue.trans (ENNReal.ofReal_le_ofReal ?_))
    · rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
      exact ⟨ts, hts, hbs, U, H, a, LJ, Or.inr hscale, hats, ⟨LJ, hscale, i, hi⟩⟩
    · have hcard := scaleFamily_card_le (rangeOf β) N T Δ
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
        rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0,
          Real.rpow_neg hN0.le (2 : ℝ), Real.rpow_two]
      have hee : Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N)) = 1 := by
        rw [← Real.exp_add]; simp
      have hN2' : (N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹ = 1 := by field_simp
      calc ((scaleFamily (rangeOf β) N T Δ).card : ℝ) * (Real.exp (B * pLong β κ N) *
            ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N))))
          ≤ (K * (N : ℝ) ^ 2) * (Real.exp (B * pLong β κ N) *
            ((N : ℝ) ^ (-(D + 2)) * Real.exp (-(B * pLong β κ N)))) := by gcongr
        _ = K * (N : ℝ) ^ (-D) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2)⁻¹) *
              (Real.exp (B * pLong β κ N) * Real.exp (-(B * pLong β κ N))) := by
            rw [hpw]; ring
        _ = K * (N : ℝ) ^ (-D) := by rw [hN2', hee]; ring
  -- global scales: directly under `initialLaw`
  set E : ℕ → Fin N → Set (Config N) := fun k i => {Z₀ |
      lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N ∧
      Cc / 2 * (rangeOf β).Mcal N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) <
        ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
          slowPoss φ β N Cv (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) 1 T (Z₀ i) (Z₀ j) ∧
          ∃ k', k' ≠ j ∧ slowRel φ β N Cv
            ((rangeOf β).Sslow β N 1 (lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k)) 1 T
              (Z₀ j) (Z₀ k'))).card : ℝ)} with hEdef
  have hcover : {Z₀ | ∃ U H a LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧
      ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
        (((pd.partners Z₀ Cv U H a LJ i).filter
          (fun j => pd.VerySlow Z₀ Cv U H a LJ j)).card : ℝ)} ⊆
      ⋃ k ∈ Finset.range N, ⋃ i ∈ (Finset.univ : Finset (Fin N)), E k i := by
    rintro Z₀ ⟨U, H, a, LJ, ⟨hH, ha, hLJ, ⟨k, hk⟩, hUR⟩, i, hi⟩
    subst hH ha hk hLJ
    refine Set.mem_biUnion (Finset.mem_range.2 (global_index_lt hr hN2 hUR))
      (Set.mem_biUnion (Finset.mem_univ i) ⟨hUR, ?_⟩)
    refine lt_of_lt_of_le hi (le_of_eq ?_)
    congr 2
    ext j
    simp only [PathData.partners, PathData.IsPossiblePartner, PathData.VerySlow,
      Finset.mem_filter, Finset.mem_univ, true_and, hpd, hΦ.zero, slowPoss, slowRel, and_assoc]
  have hglobal : initialLaw fin N {Z₀ | ∃ U H a LJ : ℝ,
      IsGlobalPathScale (rangeOf β) N T U H a LJ ∧ ∃ i : Fin N,
        Cc / 2 * (rangeOf β).Mcal N H U <
          (((pd.partners Z₀ Cv U H a LJ i).filter
            (fun j => pd.VerySlow Z₀ Cv U H a LJ j)).card : ℝ)} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have hterm : ∀ k ∈ Finset.range N, ∀ i ∈ (Finset.univ : Finset (Fin N)),
        initialLaw fin N (E k i) ≤ ENNReal.ofReal ((N : ℝ) ^ (-(D + 2))) := by
      intro k _ i _
      by_cases hUR : lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k ≤ (rangeOf β).Rsc N
      · exact le_trans (measure_mono fun Z₀ hZ => hZ.2)
          (hglob f φ N Kε hS hN₂ _ ⟨k, rfl⟩ hUR i)
      · have : E k i = ∅ := by
          ext Z₀; simp only [hEdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hUR h.1
        rw [this, measure_empty]; exact bot_le
    refine (Finset.sum_le_sum fun k hk => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i hi => hterm k hk i hi)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show -(D + 2) = -D + -(2 : ℝ) by ring, Real.rpow_add hN0, Real.rpow_neg hN0.le (2 : ℝ),
      Real.rpow_two]
    field_simp
  calc _ ≤ initialLaw fin N ({Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T, pd.BeforeStop B Cs ts Z₀ ∧
        ∃ U H a LJ : ℝ, IsLocalPathScale (rangeOf β) N T Δ U H a LJ ∧ a ≤ ts ∧ ∃ i : Fin N,
          Cc / 2 * (rangeOf β).Mcal N H U <
            (((pd.partners Z₀ Cv U H a LJ i).filter
              (fun j => pd.VerySlow Z₀ Cv U H a LJ j)).card : ℝ)} ∪
        {Z₀ | ∃ U H a LJ : ℝ, IsGlobalPathScale (rangeOf β) N T U H a LJ ∧ ∃ i : Fin N,
          Cc / 2 * (rangeOf β).Mcal N H U <
            (((pd.partners Z₀ Cv U H a LJ i).filter
              (fun j => pd.VerySlow Z₀ Cv U H a LJ j)).card : ℝ)}) := by
        refine measure_mono ?_
        rintro Z₀ ⟨ts, hts, hbs, U, H, a, LJ, hscale, hats, i, hi⟩
        rcases hscale with hg | hl
        · exact Or.inr ⟨U, H, a, LJ, hg, i, hi⟩
        · exact Or.inl ⟨ts, hts, hbs, U, H, a, LJ, hl, hats, i, hi⟩
    _ ≤ _ := (measure_union_le _ _).trans ((add_le_add hlocal hglobal).trans (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : (0 : ℝ) ≤ (N₃ : ℝ) ^ D := by positivity
        nlinarith))


end CoulombCutoff
