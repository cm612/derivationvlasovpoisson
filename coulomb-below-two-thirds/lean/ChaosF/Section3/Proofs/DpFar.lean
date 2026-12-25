module

public import ChaosF.Section3.Proofs.DpPick
public import ChaosF.Section3.Proofs.DpHelp

/-! # Part F, Section 3: the far contribution of one label (prefix `dp_`)

`dp_far_label`: for one label `i` (not in the group of `j`, not secondary), the integral over `[0, uj]` of the
force `D.F u i j` restricted to the times where `i` is displaced with `b₁ < r ≤ sc eb` is at most
`32 π charge/(b₁ ‖w_i‖)`, where `w_i` is the initial relative velocity of `i` and `j` (the speed bound of `dp_sep`
is an explicit hypothesis, to be supplied by `dp_sep` for large `N`). This is the per-label step of `dp_far`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

theorem dp_far_label {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ}
    (hn : 2 ≤ n) (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (D : Block n) (H : Entries n) (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    {t : ℝ} (htf : t ≤ D.tf) (uj : ℝ) (huj : uj ∈ Icc 0 t) (j i : Fin n)
    (hi : D.kind i ≠ Cls.secondary) (hj : D.kind j ≠ Cls.secondary) (hij : i ∉ D.grp j)
    (hje : uj ≤ H.entry D j) (b₁ : ℝ) (hb₁ : 0 < b₁)
    (hsep : ∀ u ∈ Icc 0 D.tf, u ≤ H.entry D i → u ≤ H.entry D j → D.r u i j ≤ sc eb n →
      10 * sc eU n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) :
    ∫ u in (0 : ℝ)..uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb n then D.F u i j else 0)
      ≤ 32 * Real.pi * charge n / (b₁ * ‖(D.γ 0 i).2 - (D.γ 0 j).2‖) := by
  have hu0 : 0 ≤ uj := huj.1
  have hujD : uj ≤ D.tf := huj.2.trans htf
  set Q : Set ℝ := Ioc 0 uj ∩ dpSd D H j b₁ i with hQdef
  have hQm : MeasurableSet Q := measurableSet_Ioc.inter (dpSd_meas D H hD hn hH j b₁ i)
  have hQsub : Q ⊆ Icc 0 uj := fun u hu => ⟨(hu.1.1).le, hu.1.2⟩
  -- the integrand on `(0, uj]` is the indicator of `Q`
  have hint : ∫ u in (0 : ℝ)..uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb n then D.F u i j else 0)
      = ∫ u in Q, D.F u i j := by
    rw [intervalIntegral.integral_of_le hu0]
    have hcongr : ∫ u in Ioc 0 uj, (if H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb n then D.F u i j else 0)
        = ∫ u in Ioc 0 uj, Q.indicator (fun u => D.F u i j) u := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      have hut : u ∈ Icc 0 D.tf := ⟨hu.1.le, (hu.2).trans hujD⟩
      have hiff : u ∈ Q ↔ (H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb n) := by
        rw [hQdef, mem_inter_iff, dpSd, mem_inter_iff, mem_setOf_eq]
        constructor
        · rintro ⟨_, _, h⟩; exact h
        · rintro h; exact ⟨hu, hut, h⟩
      by_cases hP : H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb n
      · simp only [if_pos hP, indicator_of_mem (hiff.2 hP)]
      · simp only [if_neg hP]
        rw [indicator_of_notMem (fun h => hP (hiff.1 h))]
    rw [hcongr, setIntegral_indicator hQm, inter_eq_right.2 (fun u (hu : u ∈ Q) => (hu.1 : u ∈ Ioc 0 uj))]
  rw [hint]
  -- empty case
  rcases Set.eq_empty_or_nonempty Q with hQe | ⟨u0, hu0Q⟩
  · rw [hQe, Measure.restrict_empty, integral_zero_measure]
    have : 0 ≤ charge n := by unfold charge; positivity
    have : 0 ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := norm_nonneg _
    positivity
  -- nonempty case: the relative speed is at least `10 sc eU`
  have hmem : ∀ u ∈ Q, H.Displaced D u i ∧ b₁ < D.r u i j ∧ D.r u i j ≤ sc eb n := fun u hu => by
    have := hu.2
    unfold dpSd at this
    exact this.2
  have hu0c : u0 ∈ Icc 0 D.tf := ⟨(hu0Q.1.1).le, (hu0Q.1.2).trans hujD⟩
  have hm0 := hmem u0 hu0Q
  have hu0i : u0 ≤ H.entry D i := dps_le_entry D H u0 hu0c.2 i hm0.1.2.1
  have hu0j : u0 ≤ H.entry D j := (hu0Q.1.2).trans hje
  have hU := hsep u0 hu0c hu0i hu0j hm0.2.2
  have hsc : 0 < sc eU n := dps_sc_pos hn eU
  have hU' : sc eU n ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by linarith
  have hQe : ∀ u ∈ Q, u ≤ H.entry D i ∧ u ≤ H.entry D j ∧ D.r u i j ≤ sc eb n := fun u hu => by
    have hm := hmem u hu
    refine ⟨dps_le_entry D H u ((hu.1.2).trans hujD) i hm.1.2.1, (hu.1.2).trans hje, hm.2.2⟩
  have hset : Q ∩ {u | b₁ ≤ D.r u i j} = Q :=
    inter_eq_left.2 (fun u hu => show b₁ ≤ D.r u i j from (hmem u hu).2.1.le)
  have hsing := (dp_single hC hn hsm D H hH hD hpad huj.1 hujD i j hi hj hij
    (‖(D.γ 0 i).2 - (D.γ 0 j).2‖) hU' le_rfl Q hQm hQsub hQe).2 b₁ hb₁
  rw [hset] at hsing
  exact hsing

end ChaosF.Proofs

end
