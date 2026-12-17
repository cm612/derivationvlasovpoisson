module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The deterministic grid and the passage to all intervals (rev3 §6.1)

Realises the last paragraph of the proof of Theorem 3 (rev3 L2127-2133; node B.6.6, R3.6.6):
"take a deterministic grid of `O_T(1 + d_*^{-1})` points with cells of length at most `h₀/2` and
`𝒜`-mass at most `d_*`, using `eq:flux` and quantiles. Apply the estimate simultaneously to the grid
intervals of length at most `2 h₀`. Enclosing and inscribing grid intervals, allowing the empty set,
proves `eq:visitlaw` by monotonicity".

Lean form, abstract in the density `α ≥ 0` of the mass `𝒜(I) = ∫_I α` (for `eq:visitlaw`,
`α(t) = (π/2) ∫∫ |v - v'| f_t f_t`, integrable by `eq:flux`) and in the count `Cnt a b = C_{[a,b]}/(N² ε²)`:
* `visit_grid`: for `h, d > 0` there are `M ≤ T/h + 𝒜([0,T])/d + 1` cells `[s_i, s_{i+1}]` of
  length `≤ h` and mass `≤ d` covering `[0, T]` (explicit constant for `O_T(1 + d^{-1})`);
* `visit_grid_monotone`: if `Cnt` is nonnegative and monotone in the interval, and
  `|Cnt - 𝒜| ≤ err` on all grid intervals `[s_i, s_j]` of length `≤ 2 h₀` (cells of length `≤ h₀/2`,
  mass `≤ d`), then `|Cnt a b - 𝒜([a,b])| ≤ err + 2 d` for every `[a, b] ⊆ [0, T]` of length `≤ h₀`.

Differs from the paper: the cell-length bound is the parameter `h` (the paper takes `h = h₀/2`);
the count is an arbitrary monotone function (the proof only uses monotonicity of `C_I` and of
`𝒜`).

Main declarations: `visit_grid`, `visit_grid_monotone`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **The deterministic grid** (rev3 L2127-2130, R3.6.6; B.6.6): cells of length `≤ h` and mass
`≤ d`, at most `T/h + 𝒜([0,T])/d + 1` of them. -/
theorem visit_grid {α : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hα : ∀ t, 0 ≤ α t)
    (hint : IntervalIntegrable α volume 0 T) {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    ∃ (M : ℕ) (s : ℕ → ℝ), s 0 = 0 ∧ s M = T ∧ (∀ i < M, s i < s (i + 1)) ∧
      (∀ i < M, s (i + 1) - s i ≤ h ∧ ∫ t in (s i)..(s (i + 1)), α t ≤ d) ∧
      (M : ℝ) ≤ T / h + (∫ t in (0 : ℝ)..T, α t) / d + 1 := by
  set F : ℝ → ℝ := fun t => t / h + (∫ u in (0 : ℝ)..t, α u) / d with hF
  have hI : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable α volume x y := by
    intro x y hx hxy hy
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hxy, Set.uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc hx hy
  have hnn : ∀ x y : ℝ, x ≤ y → 0 ≤ ∫ t in x..y, α t :=
    fun x y hxy => intervalIntegral.integral_nonneg hxy (fun u _ => hα u)
  have hFdiff : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T →
      F y - F x = (y - x) / h + (∫ u in x..y, α u) / d := by
    intro x y hx hxy hy
    simp only [hF]
    have := intervalIntegral.integral_add_adjacent_intervals (hI 0 x le_rfl hx (hxy.trans hy))
      (hI x y hx hxy hy)
    rw [← this]; field_simp; ring
  have hFmono : StrictMonoOn F (Set.Icc 0 T) := by
    intro x hx y hy hxy
    have := hFdiff x y hx.1 hxy.le hy.2
    have h1 : 0 < (y - x) / h := div_pos (by linarith) hh
    have h2 := div_nonneg (hnn x y hxy.le) hd.le
    linarith
  have hFcont : ContinuousOn F (Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, α t) (Set.uIcc 0 T) :=
      intervalIntegral.continuousOn_primitive_interval
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hint |>.congr_set_ae
          (by rw [Set.uIcc_of_le hT.le]))
    rw [Set.uIcc_of_le hT.le] at h1
    exact (continuousOn_id.div_const h).add (h1.div_const d)
  set R := F T with hR
  have hF0 : F 0 = 0 := by simp [hF]
  have hRpos : 0 < R := by
    have := hFmono (a := 0) (b := T) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
    rwa [hF0] at this
  set M := ⌈R⌉₊ with hM
  have hMR1 : R ≤ M := Nat.le_ceil R
  have hMR2 : (M : ℝ) < R + 1 := Nat.ceil_lt_add_one hRpos.le
  have hMpos : 0 < M := Nat.ceil_pos.mpr hRpos
  have hex : ∀ i : ℕ, ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) T ∧ ((i : ℝ) ≤ R → F x = i) := by
    intro i
    by_cases hi : (i : ℝ) ≤ R
    · obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hT.le hFcont ⟨by rw [hF0]; positivity, hi⟩
      exact ⟨x, hx, fun _ => hfx⟩
    · exact ⟨0, ⟨le_rfl, hT.le⟩, fun h => absurd h hi⟩
  choose x hxmem hxF using hex
  have hsM : ∀ i, i < M → F (x i) = i ∧ x i ∈ Set.Icc (0 : ℝ) T := by
    intro i hi
    have hiR : (i : ℝ) ≤ R := by
      have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
      linarith
    exact ⟨hxF i hiR, hxmem i⟩
  have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  refine ⟨M, fun i => if i < M then x i else T, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hMpos, ite_true]
    have := hsM 0 hMpos
    apply hFmono.injOn this.2 ⟨le_rfl, hT.le⟩
    rw [this.1, hF0]; simp
  · simp
  · intro i hi
    by_cases h : i + 1 < M
    · simp only [hi, h, ite_true]
      have h1 := hsM i hi
      have h2 := hsM (i + 1) h
      have : F (x i) < F (x (i + 1)) := by rw [h1.1, h2.1]; push_cast; linarith
      by_contra hc
      have := hFmono.monotoneOn h2.2 h1.2 (not_lt.mp hc)
      linarith
    · have hM1 : i + 1 = M := by omega
      simp only [hi, h, ite_true, ite_false]
      have h1 := hsM i hi
      have : F (x i) < F T := by
        rw [h1.1]
        have : (i : ℝ) + 1 = M := by exact_mod_cast hM1
        linarith
      by_contra hc
      have := hFmono.monotoneOn hTmem h1.2 (not_lt.mp hc)
      linarith
  · intro i hi
    have hdiff : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) T → x i ≤ y → F y - F (x i) ≤ 1 →
        y - x i ≤ h ∧ ∫ u in (x i)..y, α u ≤ d := by
      intro y hy hxy hF1
      have h1 := hFdiff (x i) y (hsM i hi).2.1 hxy hy.2
      have h2 := div_nonneg (hnn (x i) y hxy) hd.le
      have h3 : 0 ≤ (y - x i) / h := div_nonneg (by linarith) hh.le
      constructor
      · have : (y - x i) / h ≤ 1 := by linarith
        rwa [div_le_one hh] at this
      · have : (∫ u in (x i)..y, α u) / d ≤ 1 := by linarith
        rwa [div_le_one hd] at this
    by_cases h : i + 1 < M
    · simp only [hi, h, ite_true]
      have h1 := hsM i hi
      have h2 := hsM (i + 1) h
      have hlt : x i < x (i + 1) := by
        by_contra hc
        have := hFmono.monotoneOn h2.2 h1.2 (not_lt.mp hc)
        rw [h1.1, h2.1] at this; push_cast at this; linarith
      exact hdiff _ h2.2 hlt.le (by rw [h1.1, h2.1]; push_cast; linarith)
    · have hM1 : i + 1 = M := by omega
      simp only [hi, h, ite_true, ite_false]
      have h1 := hsM i hi
      have hlt : x i ≤ T := h1.2.2
      refine hdiff T hTmem hlt ?_
      rw [h1.1]
      have : (i : ℝ) + 1 = M := by exact_mod_cast hM1
      linarith
  · have hRe : R = T / h + (∫ t in (0 : ℝ)..T, α t) / d := rfl
    linarith

/-- A grid with strictly increasing nodes is strictly increasing on `[0, M]`
(auxiliary for `visit_grid_monotone`). -/
theorem visitGrid_strictMonoOn {M : ℕ} {s : ℕ → ℝ} (hmon : ∀ i < M, s i < s (i + 1)) :
    ∀ i j, i < j → j ≤ M → s i < s j := by
  intro i j hij hjM
  induction j, hij using Nat.le_induction with
  | base => exact hmon i (by omega)
  | succ j hj ih => exact lt_trans (ih (by omega)) (hmon j (by omega))

/-- Every point of `[0, T]` lies in a closed grid cell (auxiliary for `visit_grid_monotone`). -/
theorem visitGrid_bracket {T : ℝ} {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hsM : s M = T)
    (hmon : ∀ i < M, s i < s (i + 1)) (hT : 0 < T) {x : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    ∃ i, i < M ∧ s i ≤ x ∧ x ≤ s (i + 1) := by
  have hM : 1 ≤ M := by
    by_contra h
    have : M = 0 := by omega
    subst this
    rw [hs0] at hsM; linarith
  have key : ∀ m, 1 ≤ m → m ≤ M → x ≤ s m → ∃ i, i < m ∧ s i ≤ x ∧ x ≤ s (i + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _ hx; exact ⟨0, by omega, by rw [hs0]; exact hx0, hx⟩
    | succ m hm ih =>
      intro hmM hx
      by_cases h : x ≤ s m
      · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) h
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨m, by omega, by linarith, hx⟩
  obtain ⟨i, hi, h1, h2⟩ := key M hM le_rfl (by rw [hsM]; exact hxT)
  exact ⟨i, hi, h1, h2⟩

/-- **Enclosing and inscribing grid intervals** (rev3 L2131-2133, R3.6.6; B.6.6): the estimate on
grid intervals of length `≤ 2 h₀` gives the estimate, with `2d` added, on every `[a, b] ⊆ [0, T]` of
length `≤ h₀`. -/
theorem visit_grid_monotone {α : ℝ → ℝ} {T h₀ d err : ℝ} (hT : 0 < T) (hh₀ : 0 < h₀)
    (hα : ∀ t, 0 ≤ α t) (hint : IntervalIntegrable α volume 0 T) (hd : 0 < d) (herr : 0 ≤ err)
    {Cnt : ℝ → ℝ → ℝ} (hCnt0 : ∀ a b, 0 ≤ Cnt a b)
    (hmono : ∀ a b a' b', a' ≤ a → b ≤ b' → Cnt a b ≤ Cnt a' b')
    {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hsM : s M = T) (hmon : ∀ i < M, s i < s (i + 1))
    (hcell : ∀ i < M, s (i + 1) - s i ≤ h₀ / 2 ∧ ∫ t in (s i)..(s (i + 1)), α t ≤ d)
    (hgrid : ∀ i j, i ≤ j → j ≤ M → s j - s i ≤ 2 * h₀ →
      |Cnt (s i) (s j) - ∫ t in (s i)..(s j), α t| ≤ err)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hlen : b - a ≤ h₀) :
    |Cnt a b - ∫ t in a..b, α t| ≤ err + 2 * d := by
  have hI : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable α volume x y := by
    intro x y hx hxy hy
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le hxy, Set.uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc hx hy
  have hnn : ∀ x y : ℝ, x ≤ y → 0 ≤ ∫ t in x..y, α t :=
    fun x y hxy => intervalIntegral.integral_nonneg hxy (fun u _ => hα u)
  have hadd : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → z ≤ T →
      ∫ t in x..z, α t = (∫ t in x..y, α t) + ∫ t in y..z, α t := by
    intro x y z hx hxy hyz hz
    rw [intervalIntegral.integral_add_adjacent_intervals (hI x y hx hxy (by linarith))
      (hI y z (by linarith) hyz hz)]
  have hsb : ∀ i, i ≤ M → 0 ≤ s i ∧ s i ≤ T := by
    intro i hi
    rcases hi.lt_or_eq with h | h
    · have h1 := visitGrid_strictMonoOn hmon
      have h0 : 0 ≤ s i := by
        rcases Nat.eq_zero_or_pos i with rfl | hp
        · rw [hs0]
        · rw [← hs0]; exact (h1 0 i hp hi).le
      exact ⟨h0, by rw [← hsM]; exact (h1 i M h le_rfl).le⟩
    · subst h; rw [hsM]; exact ⟨hT.le, le_rfl⟩
  have hcellI : ∀ i < M, ∫ t in (s i)..(s (i + 1)), α t ≤ d := fun i hi => (hcell i hi).2
  have hlt := visitGrid_strictMonoOn hmon
  obtain ⟨i, hi, hia1, hia2⟩ := visitGrid_bracket hs0 hsM hmon hT ha (by linarith)
  obtain ⟨j, hj, hjb1, hjb2⟩ := visitGrid_bracket hs0 hsM hmon hT (ha.trans hab) hb
  have hsi := hsb i hi.le
  have hsi' := hsb (i + 1) (by omega)
  have hsj := hsb j hj.le
  have hsj' := hsb (j + 1) (by omega)
  have hcl_i := (hcell i hi).1
  have hcl_j := (hcell j hj).1
  have hmi := hcellI i hi
  have hmj := hcellI j hj
  have hAab : (0 : ℝ) ≤ ∫ t in a..b, α t := hnn a b hab
  have hle : ∀ k l : ℕ, k ≤ l → l ≤ M → s k ≤ s l := by
    intro k l hkl hl
    rcases hkl.lt_or_eq with h | h
    · exact (hlt k l h hl).le
    · rw [h]
  -- cell masses split at `a` and `b`
  have hAi : (∫ t in (s i)..a, α t) + (∫ t in a..(s (i + 1)), α t) ≤ d := by
    rw [← hadd _ _ _ hsi.1 hia1 hia2 hsi'.2]; exact hmi
  have hAj : (∫ t in (s j)..b, α t) + (∫ t in b..(s (j + 1)), α t) ≤ d := by
    rw [← hadd _ _ _ hsj.1 hjb1 hjb2 hsj'.2]; exact hmj
  have n1 := hnn (s i) a hia1
  have n2 := hnn a (s (i + 1)) hia2
  have n3 := hnn (s j) b hjb1
  have n4 := hnn b (s (j + 1)) hjb2
  rw [abs_le]
  constructor
  · -- lower bound
    by_cases hij : i + 1 ≤ j
    · have hg := hgrid (i + 1) j hij hj.le (by linarith)
      rw [abs_le] at hg
      have hc := hmono (s (i + 1)) (s j) a b hia2 hjb1
      have hsplit : ∫ t in a..b, α t =
          (∫ t in a..(s (i + 1)), α t) + (∫ t in (s (i + 1))..(s j), α t) +
            ∫ t in (s j)..b, α t := by
        have h1 := hadd a (s (i + 1)) b ha hia2 (le_trans (hle _ _ hij hj.le) hjb1) hb
        have h2 := hadd (s (i + 1)) (s j) b hsi'.1 (hle _ _ hij hj.le) hjb1 hb
        rw [h1, h2]; ring
      linarith [hg.1, hg.2]
    · have hji : j ≤ i := by omega
      have hb' : b ≤ s (i + 1) := le_trans hjb2 (hle _ _ (by omega) (by omega))
      have hsplit : ∫ t in (s i)..(s (i + 1)), α t =
          (∫ t in (s i)..a, α t) + (∫ t in a..b, α t) + ∫ t in b..(s (i + 1)), α t := by
        have h1 := hadd (s i) a (s (i + 1)) hsi.1 hia1 hia2 hsi'.2
        have h2 := hadd a b (s (i + 1)) ha hab hb' hsi'.2
        rw [h1, h2]; ring
      have n5 := hnn b (s (i + 1)) hb'
      have := hCnt0 a b
      linarith
  · -- upper bound
    have hij : i ≤ j + 1 := by
      by_contra h
      have := hlt (j + 1) i (by omega) hi.le
      linarith
    have hg := hgrid i (j + 1) hij (by omega) (by linarith)
    rw [abs_le] at hg
    have hc := hmono a b (s i) (s (j + 1)) hia1 hjb2
    have hsplit : ∫ t in (s i)..(s (j + 1)), α t =
        (∫ t in (s i)..a, α t) + (∫ t in a..b, α t) + ∫ t in b..(s (j + 1)), α t := by
      have h1 := hadd (s i) a (s (j + 1)) hsi.1 hia1 (by linarith) hsj'.2
      have h2 := hadd a b (s (j + 1)) ha hab hjb2 hsj'.2
      rw [h1, h2]; ring
    linarith [hg.1, hg.2]

end CoulombCutoff
