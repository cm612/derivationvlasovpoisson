module

public import VPFPChaos.Tracking.Interface.H2
public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H2.Force

/-!
# H2 support: stopping properties and the uniform bound on the exponential weight

The stopping time `trkH2_tau` implies that on `{s < τ}` every earlier time is free of the
bad events, so the drift `c` is bounded by `B` there.  Together with the uniform bounds on
the backward test `u` and its velocity gradient `G` from `trkP3_Backward`, this bounds the
exponential weight of `h_k` uniformly, independently of the solution's measurability.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The H2 and H3 weights agree. -/
lemma trkH2_weight_eq_trkH3 : trkH2_weight = trkH3_weight := rfl

/-- The H2 and H3 weighted marginals agree. -/
lemma trkH2_hk_eq_trkH3 : trkH2_hk = trkH3_hk := rfl

/-- The H2 and H3 stopping indicators agree. -/
lemma trkH2_chi_eq_trkH3 : trkH2_chi = trkH3_chi := rfl

/-- The H2 and H3 stopping times agree. -/
lemma trkH2_tau_eq_trkH3 : trkH2_tau = trkH3_tau := rfl

/-- The H2 and H3 bad sets agree. -/
lemma trkH2_bad_eq_trkH3 : trkH2_bad = trkH3_bad := rfl

/-- The H2 and H3 drift coefficient `c` agree. -/
lemma trkH2_c_eq_trkH3 : trkH2_c = trkH3_c := rfl

/-- The H2 and H3 flux pairings agree. -/
lemma trkH2_fluxPair_eq_trkH3 : trkH2_fluxPair = trkH3_fluxPair := rfl

/-- The H2 and H4 weighted marginals agree. -/
lemma trkH2_hk_eq_trkH4 : trkH2_hk = trkH4_hk := rfl

/-- `a(N) = (L²/N)^{1/3}` is positive for `N ≥ 1`. -/
lemma trkH2_a_pos {N : ℕ} (hN : 1 ≤ N) : 0 < trkH2_a N := by
  unfold trkH2_a trkH2_L
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hlog : 0 < Real.log (Real.exp 1 + (N : ℝ)) := by
    refine Real.log_pos ?_
    have hexp : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
    linarith
  exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hlog) hNpos) _

/-- `B = a exp(b L^{1/3})` is positive for `b > 0` and `N ≥ 1`. -/
lemma trkH2_B_pos {b : ℝ} {N : ℕ} (hN : 1 ≤ N) : 0 < trkH2_B b N := by
  unfold trkH2_B
  exact mul_pos (trkH2_a_pos hN) (Real.exp_pos _)

/-- The stopping indicator `χ` is nonnegative. -/
lemma trkH2_chi_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    0 ≤ trkH2_chi φ m N b M0 T E Z t := by
  unfold trkH2_chi
  split_ifs <;> norm_num

/-- The stopping indicator `χ` is at most one. -/
lemma trkH2_chi_le_one (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ) :
    trkH2_chi φ m N b M0 T E Z t ≤ 1 := by
  unfold trkH2_chi
  split_ifs <;> norm_num

/-- The stopping indicator `χ` is zero once the stopping time is reached. -/
lemma trkH2_chi_eq_zero_of_not_lt (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ)
    (h : ¬ t < trkH2_tau φ m N b M0 T E Z) :
    trkH2_chi φ m N b M0 T E Z t = 0 := by
  unfold trkH2_chi
  simp [h]

/-- The stopping indicator `χ` is one strictly before the stopping time. -/
lemma trkH2_chi_eq_one_of_lt (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (t : ℝ)
    (h : t < trkH2_tau φ m N b M0 T E Z) :
    trkH2_chi φ m N b M0 T E Z t = 1 := by
  unfold trkH2_chi
  simp [h]

/-- The exponential weight is nonnegative. -/
lemma trkH2_weight_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n) :
    0 ≤ trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω := by
  unfold trkH2_weight
  exact mul_nonneg (trkH2_chi_nonneg φ m N b M0 T E (Z ω) s) (Real.exp_pos _).le

/-- The exponential weight vanishes when the indicator vanishes. -/
lemma trkH2_weight_eq_zero_of_not_lt (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (ω : Config n × Noise n)
    (h : ¬ s < trkH2_tau φ m N b M0 T E (Z ω)) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω = 0 := by
  unfold trkH2_weight
  rw [trkH2_chi_eq_zero_of_not_lt φ m N b M0 T E (Z ω) s h, zero_mul]

/-- If `s < τ` and `0 ≤ s`, the initial inverse-distance restriction holds. -/
lemma trkH2_initOK_of_lt_tau {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {s : ℝ}
    (hs : 0 ≤ s) (h : s < trkH2_tau φ m N b M0 T E Z) :
    trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1) := by
  by_contra hni
  unfold trkH2_tau at h
  simp [hni] at h
  linarith

/-- If `r ∈ [0,T]` and `r < τ`, then `r` is not a bad time. -/
lemma trkH2_not_bad_of_lt_tau {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {r : ℝ}
    (hr0 : 0 ≤ r) (hrT : r ≤ T)
    (h : r < trkH2_tau φ m N b M0 T E Z) :
    ¬ trkH2_bad φ m N b E Z r := by
  intro hbad
  have hinit : trkH2_initOK N M0 (fun i : Fin n => (Z 0 i).1) :=
    trkH2_initOK_of_lt_tau hr0 h
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkH2_bad φ m N b E Z t}
  have hne : S.Nonempty := ⟨r, hr0, hrT, hbad⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hle : sInf S ≤ r := csInf_le hbdd ⟨hr0, hrT, hbad⟩
  unfold trkH2_tau at h
  rw [if_neg (not_not.mpr hinit)] at h
  rw [dif_pos hne] at h
  linarith

/-- Before the stopping time, `c` is bounded by `B`. -/
lemma trkH2_norm_c_le_of_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {r : ℝ}
    (h : ¬ trkH2_bad φ m N b E Z r) (i : Fin n) :
    ‖trkH2_c φ (trkH2_a N) N E Z r i‖ ≤ trkH2_B b N := by
  by_contra hgt
  exact h (Or.inl ⟨i, le_of_lt (not_le.mp hgt)⟩)

/-- Before the stopping time, positions are bounded by `N^J`. -/
lemma trkH2_norm_x_le_of_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {r : ℝ}
    (h : ¬ trkH2_bad φ m N b E Z r) (i : Fin n) :
    ‖(Z r i).1‖ ≤ (N : ℝ) ^ (trkH2_J m) := by
  by_contra hgt
  exact h (Or.inr (Or.inr (Or.inl ⟨i, le_of_lt (not_le.mp hgt)⟩)))

/-- Before the stopping time, velocities are bounded by `N`. -/
lemma trkH2_norm_v_le_of_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {r : ℝ}
    (h : ¬ trkH2_bad φ m N b E Z r) (i : Fin n) :
    ‖(Z r i).2‖ ≤ (N : ℝ) := by
  by_contra hgt
  exact h (Or.inr (Or.inl ⟨i, le_of_lt (not_le.mp hgt)⟩))

/-- Before the stopping time, pair distances are at least `N^{-4}`. -/
lemma trkH2_dist_ge_of_not_bad {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {r : ℝ}
    (h : ¬ trkH2_bad φ m N b E Z r) {i j : Fin n} (hij : i ≠ j) :
    (N : ℝ) ^ (-4 : ℝ) ≤ ‖(Z r i).1 - (Z r j).1‖ := by
  by_contra hlt
  exact h (Or.inr (Or.inr (Or.inr ⟨i, j, hij, le_of_lt (not_le.mp hlt)⟩)))

/-- Uniform bound on the H2 exponential weight on `[0,t]` whenever `s < τ`. -/
lemma trkH2_weight_abs_le {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {ν t : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun)
    {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (hT : t ≤ T) (hN : 1 ≤ N)
    (ω : Config n × Noise n)
    (hlt : s < trkH2_tau φ m N b M0 T E (Z ω)) :
    |trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω| ≤
      Real.exp (|α| * ((n : ℝ) * (hB.u_bounded.choose + |mfun t|)
        + t * ((n : ℝ) * trkH2_B b N * hB.grad_bounded.choose))) := by
  let Mu : ℝ := hB.u_bounded.choose
  have hMu : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, |u s z| ≤ Mu :=
    hB.u_bounded.choose_spec
  let Mg : ℝ := hB.grad_bounded.choose
  have hMg : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun s z‖ ≤ Mg :=
    hB.grad_bounded.choose_spec
  have hMu0 : 0 ≤ Mu := (abs_nonneg _).trans (hMu 0 ⟨le_rfl, hs.1.trans hs.2⟩ 0)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 ⟨le_rfl, hs.1.trans hs.2⟩ 0)
  have hBpos : 0 < trkH2_B b N := by
    -- `b > 0` is not needed for the pointwise bound by `B`; only positivity of `B`.
    -- If `B ≤ 0` the bound on `‖c‖` is vacuous, but here `B` is positive whenever
    -- `b` is arbitrary because `B = a exp(...) > 0`.
    unfold trkH2_B
    exact mul_pos (trkH2_a_pos hN) (Real.exp_pos _)
  -- Bound on the exponential state sum.
  have hsum : |∑ j : Fin n, if k ≤ (j : ℕ) then
        (u s (Z ω s j) - mfun t) else 0| ≤
      (n : ℝ) * (Mu + |mfun t|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin n,
        |(if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0)| ≤
          Mu + |mfun t| := by
      intro j
      by_cases hj : k ≤ (j : ℕ)
      · simp only [hj, ↓reduceIte]
        refine (abs_sub _ _).trans ?_
        exact add_le_add (hMu s hs (Z ω s j)) le_rfl
      · simp only [hj, ↓reduceIte, abs_zero]
        exact add_nonneg hMu0 (abs_nonneg _)
    calc ∑ j : Fin n, |(if k ≤ (j : ℕ) then (u s (Z ω s j) - mfun t) else 0)|
        ≤ ∑ _j : Fin n, (Mu + |mfun t|) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * (Mu + |mfun t|) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Pointwise bound on the integrated rate.
  let rate : ℝ → ℝ := fun r => ∑ j : Fin n,
    inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j) (Gfun r (Z ω r j))
  have hrate : ∀ r ∈ Set.uIcc (0 : ℝ) s, |rate r| ≤ (n : ℝ) * trkH2_B b N * Mg := by
    intro r hr
    have hrI : r ∈ Icc (0 : ℝ) s := by
      simpa [Set.uIcc_of_le hs.1] using hr
    have hrT : r ≤ T := hrI.2.trans (hs.2.trans hT)
    have hr0 : 0 ≤ r := hrI.1
    have hrn : ¬ trkH2_bad φ m N b E (Z ω) r := by
      have hrt : r < trkH2_tau φ m N b M0 T E (Z ω) := lt_of_le_of_lt hrI.2 hlt
      exact trkH2_not_bad_of_lt_tau hr0 hrT hrt
    have hterm : ∀ j : Fin n,
        |inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j) (Gfun r (Z ω r j))| ≤
          trkH2_B b N * Mg := by
      intro j
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul (trkH2_norm_c_le_of_not_bad hrn j)
        (hMg r ⟨hr0, hrI.2.trans hs.2⟩ (Z ω r j))
        (norm_nonneg _) hBpos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin n, |inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j)
            (Gfun r (Z ω r j))|
        ≤ ∑ _j : Fin n, (trkH2_B b N * Mg) := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * trkH2_B b N * Mg := by simp [mul_assoc]
  have hint_bound : |∫ r in (0 : ℝ)..s, rate r| ≤
      s * ((n : ℝ) * trkH2_B b N * Mg) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := s) (C := (n : ℝ) * trkH2_B b N * Mg)
      (f := rate) (fun r hr => by
        rw [Real.norm_eq_abs]
        exact hrate r (Set.uIoc_subset_uIcc hr))
    rw [Real.norm_eq_abs] at h
    have h' : |∫ r in (0 : ℝ)..s, rate r| ≤
        s * ((n : ℝ) * trkH2_B b N * Mg) := by
      calc |∫ r in (0 : ℝ)..s, rate r|
          ≤ (n : ℝ) * trkH2_B b N * Mg * s := by
            simpa [sub_zero, abs_of_nonneg hs.1] using h
        _ = s * ((n : ℝ) * trkH2_B b N * Mg) := by ring
    exact h'
  have hs_le_t : s ≤ t := hs.2
  have hs0 : 0 ≤ s := hs.1
  -- Expand the weight and bound the absolute value.
  unfold trkH2_weight
  rw [abs_mul, abs_of_nonneg (trkH2_chi_nonneg φ m N b M0 T E (Z ω) s),
    abs_of_pos (Real.exp_pos _)]
  have hchi : trkH2_chi φ m N b M0 T E (Z ω) s ≤ 1 :=
    trkH2_chi_le_one φ m N b M0 T E (Z ω) s
  have hexp_arg : |α * (∑ j : Fin n, if k ≤ (j : ℕ) then
        (u s (Z ω s j) - mfun t) else 0)
      - α * ∫ r in (0 : ℝ)..s, rate r| ≤
      |α| * ((n : ℝ) * (Mu + |mfun t|)
        + t * ((n : ℝ) * trkH2_B b N * Mg)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |α| * |∑ j : Fin n, if k ≤ (j : ℕ) then
          (u s (Z ω s j) - mfun t) else 0| ≤
        |α| * ((n : ℝ) * (Mu + |mfun t|)) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    have h2 : |α| * |∫ r in (0 : ℝ)..s, rate r| ≤
        |α| * (t * ((n : ℝ) * trkH2_B b N * Mg)) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact hint_bound.trans (mul_le_mul_of_nonneg_right hs_le_t
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hBpos.le) hMg0))
    calc |α| * |∑ j : Fin n, if k ≤ (j : ℕ) then
            (u s (Z ω s j) - mfun t) else 0|
          + |α| * |∫ r in (0 : ℝ)..s, rate r|
        ≤ |α| * ((n : ℝ) * (Mu + |mfun t|))
          + |α| * (t * ((n : ℝ) * trkH2_B b N * Mg)) := add_le_add h1 h2
      _ = |α| * ((n : ℝ) * (Mu + |mfun t|)
          + t * ((n : ℝ) * trkH2_B b N * Mg)) := by ring
  calc trkH2_chi φ m N b M0 T E (Z ω) s *
        Real.exp (α * (∑ j : Fin n, if k ≤ (j : ℕ) then
            (u s (Z ω s j) - mfun t) else 0)
          - α * ∫ r in (0 : ℝ)..s, rate r)
      ≤ 1 * Real.exp (|α| * ((n : ℝ) * (Mu + |mfun t|)
          + t * ((n : ℝ) * trkH2_B b N * Mg))) := by
        refine mul_le_mul hchi ?_ (Real.exp_pos _).le zero_le_one
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) hexp_arg)
    _ = Real.exp (|α| * ((n : ℝ) * (Mu + |mfun t|)
          + t * ((n : ℝ) * trkH2_B b N * Mg))) := one_mul _

end VPFPChaos.Tracking.H2
