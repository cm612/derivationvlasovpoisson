module

public import CoulombCutoff.Long.S5Paths.SlowPartnersLocal

/-!
# rev3 §5.4: very slow partners with the half budget `C_c ℳ/2` (node B.5.9)

Ingredients of `slow_partners_half` (`SlowPartners.lean`, rev3 L1752-1771): the per-start bounds
of `slow_partners_local` / `slow_partners_global` with the label budget `C_c ℳ/2` instead of
`C_c ℳ`.  The forest estimate (`slow_iid_count`) is applied with `u = C_c ℳ/2`; its hypothesis
`N² b π ≤ N^{-c₂'} u` follows from the one of `slow_local_data` / `slow_global_data` with
`c₂' = c₂/2` once `N^{c₂/2} ≥ 2` (`slow_half_budget`), and the exponent `c u log N` only changes
`c` (rev3: the printed budget is `O(ℳ)`).

Main declarations: `slow_half_budget`, `slow_half_eventually`, `slow_local_prob_half`,
`slow_local_half_fixed`, `slow_global_half_fixed`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Rescaling the budget in the forest numerology: `N² b π ≤ N^{-c₂} K X` and `N^{c₂/2} ≥ 2K`
give `N² b π ≤ N^{-c₂/2} (X/2)`. -/
theorem slow_half_budget {Nr c₂ b π X K : ℝ} (hN0 : 0 < Nr) (hX : 0 ≤ X)
    (hNc : 2 * K ≤ Nr ^ (c₂ / 2)) (h : Nr ^ 2 * b * π ≤ Nr ^ (-c₂) * (K * X)) :
    Nr ^ 2 * b * π ≤ Nr ^ (-(c₂ / 2)) * (X / 2) := by
  have hxx : Nr ^ (-c₂) = Nr ^ (-(c₂ / 2)) * Nr ^ (-(c₂ / 2)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hx : Nr ^ (-(c₂ / 2)) * Nr ^ (c₂ / 2) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hx0 : 0 < Nr ^ (-(c₂ / 2)) := Real.rpow_pos_of_pos hN0 _
  have h2 : 2 * K * Nr ^ (-(c₂ / 2)) ≤ 1 := by nlinarith
  rw [hxx] at h
  nlinarith [mul_nonneg (mul_nonneg hx0.le hX)
    (by linarith : (0 : ℝ) ≤ 1 - 2 * K * Nr ^ (-(c₂ / 2)))]

/-- For `e > 0` and any `A₁, A`, eventually `A₁ ≤ N^e` and `A ≤ L⁴`. -/
theorem slow_half_eventually {e : ℝ} (he : 0 < e) (A₁ A : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → A₁ ≤ (N : ℝ) ^ e ∧ A ≤ lScale N ^ (4 : ℝ) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ e) Filter.atTop Filter.atTop := tendsto_rpow_atTop he
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A₁
  have h3 : Filter.Tendsto (fun x : ℝ => x ^ (4 / 42 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h4 := (h3.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop A
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h2.and h4)
  refine ⟨N₀, fun N hN => ⟨(hN₀ N hN).1, ?_⟩⟩
  have := (hN₀ N hN).2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e : lScale N ^ (4 : ℝ) = (N : ℝ) ^ (4 / 42 : ℝ) := by
    unfold lScale; rw [← Real.rpow_mul hN0]; norm_num
  rw [e]; exact this

open Classical in
/-- **Very slow partners of a fixed label at a fixed start, half budget** (rev3 L1752-1771;
B.5.9): as `slow_local_prob` with the threshold `C_c ℳ/2` and the relations at a (larger)
comparison constant `C_v ≥ C_c`. -/
theorem slow_local_prob_half {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc Cv : ℝ} (hCc : 1 ≤ Cc) (hCv : Cc ≤ Cv) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₂ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₂ ≤ N → ∀ Δ U H a LJ₀ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ₀ → a ∈ Set.Icc (0 : ℝ) T → ∀ LJ : ℝ, 0 ≤ LJ →
      LJ ≤ H → a + LJ ≤ T → ∀ i : Fin N,
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
          {Z | Cc / 2 * (rangeOf β).Mcal N H U <
            ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
              slowPossLoc φ β N Cv U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
                slowRelLoc φ β N Cv ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c' * (Cc * (rangeOf β).Mcal N H U) * Real.log N))) := by
  have hCv1 : 1 ≤ Cv := hCc.trans hCv
  have hCc0 : 0 < Cc := by linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, N₁, hdata⟩ := slow_local_data hP hCv1
  obtain ⟨c', hc', N₀, hA⟩ := slow_iid_count hc₁ (half_pos hc₂)
  obtain ⟨N₃, hN₃⟩ := slow_half_eventually (half_pos hc₂) (2 * (Cv / Cc)) 4
  refine ⟨c' / 2, by positivity, max (max N₀ N₁) N₃, ?_⟩
  intro f φ N Kε hS hN Δ U H a LJ₀ hs ha LJ hLJ0 hLJH hLJT i
  have hN₀ : N₀ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₁ : N₁ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hN₃' : N₃ ≤ N := (le_max_right _ _).trans hN
  have hN2 := hS.two_le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hprob := vlasovMeasure_ref_isProb hP hS ha
  obtain ⟨b, π, hb0, hπ0, hbm, hπm, h1, h2⟩ := hdata f φ N Kε hS hN₁ Δ U H a LJ₀ hs ha LJ hLJ0
    hLJH hLJT
  have hM := Mcal_ge_four (β := β) hN2 hs
  obtain ⟨hNc, hL4⟩ := hN₃ N hN₃'
  have hX : 0 ≤ Cc * (rangeOf β).Mcal N H U := by nlinarith
  have hu2 : 2 ≤ Cc * (rangeOf β).Mcal N H U / 2 := by rw [le_div_iff₀ two_pos]; nlinarith
  have hK : 0 ≤ Cv / Cc := by positivity
  have h2'' : (N : ℝ) ^ 2 * b * π ≤
      (N : ℝ) ^ (-c₂) * (Cv / Cc * (Cc * (rangeOf β).Mcal N H U)) := by
    have e : Cv / Cc * (Cc * (rangeOf β).Mcal N H U) = Cv * (rangeOf β).Mcal N H U := by
      field_simp
    rw [e]; exact h2
  have h2' := slow_half_budget hN0 hX hNc h2''
  obtain ⟨hmP, hmR⟩ := slowLoc_measurable hS hω Cv U ((rangeOf β).Sslow β N H U) H a LJ
  have hmain := hA N hN₀ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
    (slowPossLoc φ β N Cv U H a LJ) (slowRelLoc φ β N Cv ((rangeOf β).Sslow β N H U) H a LJ)
    hmP hmR (slowRelLoc_symm φ β N Cv _ H a LJ) b π _ hb0 hπ0 hu2 hbm hπm h1 h2' i
  refine le_trans (measure_mono ?_) (hmain.trans (le_of_eq ?_))
  · intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    rwa [div_mul_eq_mul_div] at hZ
  · congr 3; ring

open Classical in
/-- **Very slow partners at a fixed local start, half budget, all labels** (rev3 L1752-1771;
B.5.9): for `N ≥ N₀`, at a local scale (`U > 0`, `H = R/min(U,1)`) with start `a ∈ [0, T]` and
any `L_J ∈ [0, H]` with `a + L_J ≤ T`, some label has more than `C_c ℳ/2` possible partners with a
very slow encounter with `μ_a^{⊗N}`-probability `≤ N^{-D} e^{-B p}` (`slow_local_prob_half`,
`slow_local_arith`, union over the `N` labels). -/
theorem slow_local_half_fixed {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {B Cc D : ℝ} (hCc : 1 ≤ Cc) (hB : 0 < B) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Δ U H a LJ₀ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ₀ → a ∈ Set.Icc (0 : ℝ) T → 0 < U →
      H = (rangeOf β).Rsc N / min U 1 → ∀ LJ : ℝ, 0 ≤ LJ → LJ ≤ H → a + LJ ≤ T →
        Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a)
          {Z | ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
            ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
              slowPossLoc φ β N Cc U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
                slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D) * Real.exp (-(B * pLong β κ N))) := by
  obtain ⟨c', hc', N₂, hprob⟩ := slow_local_prob_half hP hCc le_rfl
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
        slowPossLoc φ β N Cc U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
          slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)}
    with hE
  have hsub : {Z : Config N | ∃ i : Fin N, Cc / 2 * (rangeOf β).Mcal N H U <
      ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧
        slowPossLoc φ β N Cc U H a LJ (Z i) (Z j) ∧ ∃ k, k ≠ j ∧
          slowRelLoc φ β N Cc ((rangeOf β).Sslow β N H U) H a LJ (Z j) (Z k))).card : ℝ)} ⊆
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

open Classical in
/-- **Very slow partners at a global scale, half budget, fixed label** (rev3 L1748-1771; B.5.9):
for `N ≥ N₀`, at a global scale `U = L^{-eSlow} 2^k ≤ R` (`H = 1`, `a = 0`, `L_J = T`) under
`initialLaw` (`Φ_0 = id`), the label `i` has more than `C_c ℳ/2` possible partners with a very
slow encounter with probability `≤ N^{-D}` (`slow_global_data`, `slow_iid_count` with
`u = C_c ℳ/2`, `ℳ ≥ L⁴`). -/
theorem slow_global_half_fixed {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cc : ℝ} (hCc : 1 ≤ Cc) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ U : ℝ,
      (∃ k : ℕ, U = lScale N ^ (-(rangeOf β).eSlow) * 2 ^ k) → U ≤ (rangeOf β).Rsc N →
      ∀ i : Fin N,
        initialLaw fin N {Z₀ | Cc / 2 * (rangeOf β).Mcal N 1 U <
          ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ slowPoss φ β N Cc U 1 T (Z₀ i) (Z₀ j) ∧
            ∃ k, k ≠ j ∧ slowRel φ β N Cc ((rangeOf β).Sslow β N 1 U) 1 T (Z₀ j) (Z₀ k))).card :
              ℝ)} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨c₁, c₂, hc₁, hc₂, N₁, hdata⟩ := slow_global_data hP hCc
  obtain ⟨c', hc', N₀, hA⟩ := slow_iid_count hc₁ (half_pos hc₂)
  obtain ⟨N₃, hN₃⟩ := slow_half_eventually (half_pos hc₂) 2 (max 4 (2 * D / c'))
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
  have h2' := slow_half_budget hN0 hX (K := 1) (by rw [mul_one]; exact hNc)
    (by rw [one_mul]; exact h2)
  obtain ⟨hmP, hmR⟩ := slow_global_measurable hS hω Cc U ((rangeOf β).Sslow β N 1 U) 1 T
  have hmain := hA N hN₀ (initialMeasure fin) (slowPoss φ β N Cc U 1 T)
    (slowRel φ β N Cc ((rangeOf β).Sslow β N 1 U) 1 T) hmP hmR
    (slowRel_symm φ β N Cc _ 1 T) b π _ hb0 hπ0 hu2 hbm hπm h1 h2' i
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

end CoulombCutoff
