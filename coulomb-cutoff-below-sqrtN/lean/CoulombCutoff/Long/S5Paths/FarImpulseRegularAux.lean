module

public import CoulombCutoff.Long.S5Paths.FarImpulseWindowAux
public import CoulombCutoff.Long.S5Paths.FarImpulseGeomAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A fixed regular speed bin is bounded using its exact global or local path windows. -/
theorem farImpulse_regular_single_speed {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hsol : IsClassicalVPSolution ω f)
    (hω : ω = 1 ∨ ω = -1) (hφ : IsVlasovCharacteristic ω f pd.φ)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {Λ Lip B Cs ts W ε C₀ : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ Lip) (hCs : 0 ≤ Cs)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (pd.T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (pd.T + 1),
      ∀ z z' : Phase, ‖pd.φ s u z - pd.φ s u z'‖ ≤ Lip * ‖z - z'‖)
    (hfield : ∀ s ∈ Set.Icc (0 : ℝ) pd.T, ∀ x y : Pos,
      ‖selfField ω f s x - selfField ω f s y‖ ≤ Λ * ‖x - y‖)
    (hstop : pd.BeforeStop B Cs ts Z₀)
    (hts : ts ≤ pd.T) (hK : IsCutoffKernel ω ε C₀ pd.Kε)
    (hε : 0 < ε) (hb : 0 < (rangeOf pd.β).bsc N) (hW : 0 < W) (hN : 0 < N)
    (hWLarge : 16 * (Cs + 1) * etaScale pd.β N ≤ W) (hbη : (rangeOf pd.β).bsc N ≤ etaScale pd.β N)
    (i : Fin N) (hN2 : 2 ≤ N) (hεN : (N : ℝ)⁻¹ ≤ ε) (hεb : ε ≤ (rangeOf pd.β).bsc N)
    (hb1 : (rangeOf pd.β).bsc N ≤ 1) (hts0 : 0 ≤ ts)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hcount : ∀ U H a J : ℝ, IsPathScale (rangeOf pd.β) N pd.T Δ U H a J → a ≤ ts →
      ∀ l ∈ Set.Icc ε ((rangeOf pd.β).bsc N),
        (encounterCountLong pd.Φ Z₀ i a (min (a + J) ts) l U : ℝ) ≤
          lScale N ^ (-deltaPath) * (N : ℝ) * l * U * H * etaScale pd.β N)
    (hscale : (∃ k : ℕ, W = lScale N ^ (-(rangeOf pd.β).eSlow) * 2 ^ k ∧ W ≤ (rangeOf pd.β).Rsc N) ∨
      (∃ k : ℕ, W = (rangeOf pd.β).Rsc N * 2 ^ k ∧ W ≤ (N : ℝ) ^ 2))
    (hR0 : 0 < (rangeOf pd.β).Rsc N) (hR1 : (rangeOf pd.β).Rsc N ≤ 1) :
    let b := (rangeOf pd.β).bsc N
    let X (k : Fin N) (r : ℝ) := (pd.Φ r Z₀ i).1 - (pd.Φ r Z₀ k).1
    let V (k : Fin N) (r : ℝ) := ‖(pd.Φ r Z₀ i).2 - (pd.Φ r Z₀ k).2‖
    let F (k : Fin N) (r : ℝ) := (N : ℝ)⁻¹ *
      ‖pd.Kε (X k r) - farKernelLong pd.χ pd.Kε b (X k r)‖
    (∑ k ∈ Finset.univ.erase i, ∫ r in (0 : ℝ)..ts,
      ({r | V k r ∈ Set.Icc W (2 * W)} : Set ℝ).indicator (F k) r) ≤
      ((pd.T / Δ + 1) * (Δ + 1) + 1) * ((partnerGrid N + 1 : ℝ) *
        (((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)) *
          (lScale N ^ (-deltaPath) * etaScale pd.β N))) := by
  classical
  dsimp only
  let b := (rangeOf pd.β).bsc N
  let E := lScale N ^ (-deltaPath) * etaScale pd.β N
  let C := (partnerGrid N + 1 : ℝ) *
    (((⌈pd.T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)) * E)
  let M := (pd.T / Δ + 1) * (Δ + 1)
  have hT : 0 ≤ pd.T := hts0.trans hts
  have hC : 0 ≤ C := by dsimp [C, E, etaScale, cutoffScale, lScale]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  change _ ≤ (M + 1) * C
  rcases hscale with ⟨k, hk, hWR⟩ | ⟨k, hk, hWN⟩
  · have hs : IsPathScale (rangeOf pd.β) N pd.T Δ W 1 0 pd.T :=
      Or.inl ⟨rfl, rfl, rfl, ⟨k, hk⟩, hWR⟩
    have hh := farImpulse_counted_window_full pd Z₀ hsol hω hφ hΦ hχ
      hΛ hL hCs hLip hfield hstop (Set.Subset.rfl) hts hts0 hK hε hb hW hN
      hWLarge hbη i hN2 hεN hεb hb1 (gain := E) (by
        intro l hl
        have h := hcount W 1 0 pd.T hs hts0 l hl
        rw [zero_add, min_eq_right hts, mul_one] at h
        exact h.trans_eq (by dsimp [E]; ring))
    exact hh.trans (le_mul_of_one_le_left hC (by linarith))
  · let H := (rangeOf pd.β).Rsc N / min W 1
    have hden : 0 < min W 1 := lt_min hW zero_lt_one
    have hH : 0 < H := div_pos hR0 hden
    have hRW : (rangeOf pd.β).Rsc N ≤ W := by
      rw [hk]
      exact le_mul_of_one_le_right hR0.le (one_le_pow₀ (by norm_num))
    have hH1 : H ≤ 1 := (div_le_one hden).mpr (le_min hRW hR1)
    let I₀ := (Finset.range (⌊pd.T / Δ⌋₊ + 1)).product (Finset.range ⌈Δ / H⌉₊)
    let lo (j : ℕ × ℕ) := (j.1 : ℝ) * Δ + (j.2 : ℝ) * H
    let len (j : ℕ × ℕ) := min H (min (((j.1 : ℝ) + 1) * Δ - lo j) (pd.T - lo j))
    let hi (j : ℕ × ℕ) := min (lo j + len j) ts
    let I := I₀.filter (fun j => (j.2 : ℝ) * H < Δ ∧ lo j ≤ ts)
    have hdat (j : ℕ × ℕ) (hj : j ∈ I) :
        0 ≤ lo j ∧ lo j ≤ ts ∧ 0 ≤ len j ∧ len j ≤ H ∧
          lo j + len j ≤ ((j.1 : ℝ) + 1) * Δ ∧ lo j + len j ≤ pd.T := by
      have ⟨hp, ha⟩ := (Finset.mem_filter.mp hj).2
      have hm : lo j ≤ ((j.1 : ℝ) + 1) * Δ := by dsimp [lo]; linarith only [hp]
      have hJT : lo j ≤ pd.T := ha.trans hts
      refine ⟨by dsimp [lo]; positivity, ha,
        le_min hH.le (le_min (sub_nonneg.mpr hm) (sub_nonneg.mpr hJT)), min_le_left _ _, ?_, ?_⟩
      · have hh : len j ≤ ((j.1 : ℝ) + 1) * Δ - lo j :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith only [hh]
      · have hh : len j ≤ pd.T - lo j := (min_le_right _ _).trans (min_le_right _ _)
        linarith only [hh]
    have hwin (j : ℕ × ℕ) (hj : j ∈ I) : 0 ≤ lo j ∧ lo j ≤ hi j ∧ hi j ≤ ts := by
      obtain ⟨h0, ha, hJ, -, -, -⟩ := hdat j hj
      exact ⟨h0, le_min (le_add_of_nonneg_right hJ) ha, min_le_right _ _⟩
    have hcover (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) ts) : ∃ j ∈ I, s ∈ Set.Icc (lo j) (hi j) := by
      obtain ⟨q, hq, p, hp, hpΔ, ha, hsJ, -, -, -, -⟩ :=
        farImpulse_path_window_cover hΔ hH ⟨hs.1, hs.2.trans hts⟩
      refine ⟨(q, p), Finset.mem_filter.mpr ⟨?_, hpΔ, ha.trans hs.2⟩,
        ha, le_min hsJ hs.2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq, Finset.mem_range.mpr hp⟩
    have hcards (j : ℕ × ℕ) (hj : j ∈ I) (l : ℝ) (hl : l ∈ Set.Icc ε b) :
        (encounterCountLong pd.Φ Z₀ i (lo j) (hi j) l W : ℝ) ≤ (H * E) * ((N : ℝ) * l * W) := by
      obtain ⟨-, ha, hJ0, hJH, haJ, hJT⟩ := hdat j hj
      have hs : IsPathScale (rangeOf pd.β) N pd.T Δ W H (lo j) (len j) :=
        Or.inr ⟨⟨k, hk⟩, hWN, rfl,
          ⟨j.1, j.2, rfl, (Finset.mem_filter.mp hj).2.1, haJ⟩, hJ0, hJH, hJT⟩
      exact (hcount W H (lo j) (len j) hs ha l hl).trans_eq (by dsimp [E]; ring)
    have hsum := farImpulse_counted_window_cover pd Z₀ hsol hω hφ hΦ hχ hΛ hL hCs hLip
      hfield hstop hts hK hε hb hW hN hWLarge hbη i hN2 hεN hεb hb1 I lo hi hts0
      hwin hcover hcards
    refine hsum.trans ?_
    have hcard : (I.card : ℝ) ≤ (I₀.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hweight : (I.card : ℝ) * H ≤ M := by
      refine (mul_le_mul_of_nonneg_right hcard hH.le).trans ?_
      change (((Finset.range (⌊pd.T / Δ⌋₊ + 1)) ×ˢ (Finset.range ⌈Δ / H⌉₊)).card : ℝ) * H ≤ M
      rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
      exact farImpulse_path_window_weight hT hΔ hH hH1
    calc
      _ = ((I.card : ℝ) * H) * C := by dsimp [C]; ring
      _ ≤ M * C := mul_le_mul_of_nonneg_right hweight hC
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hC

/-- The two anchored dyadic grids cover every regular speed, without counting an invalid
global or local lower endpoint. -/
theorem farImpulse_regular_grid_sum {N : ℕ} (hN : 2 ≤ N) {V₀ R a b C : ℝ}
    (hV₀ : (N : ℝ)⁻¹ ≤ V₀) (hVR : V₀ ≤ R) (hab : a ≤ b) (hC : 0 ≤ C)
    {ι : Type*} (A : Finset ι) (V F : ι → ℝ → ℝ)
    (hV : ∀ k ∈ A, Continuous (V k)) (hF : ∀ k ∈ A, Continuous (F k))
    (hF0 : ∀ k ∈ A, ∀ t ∈ Set.Icc a b, 0 ≤ F k t)
    (hbin : ∀ U : ℝ,
      ((∃ m : ℕ, U = V₀ * 2 ^ m ∧ U ≤ R) ∨ (∃ m : ℕ, U = R * 2 ^ m ∧ U ≤ (N : ℝ)^2)) →
      (∑ k ∈ A, ∫ t in a..b, ({t | V k t ∈ Set.Icc U (2 * U)} : Set ℝ).indicator (F k) t) ≤ C) :
    (∑ k ∈ A, ∫ t in a..b, ({t | V k t ∈ Set.Icc V₀ ((N : ℝ)^2)} : Set ℝ).indicator (F k) t) ≤
      2 * (partnerGrid N + 1 : ℝ) * C := by
  classical
  let G₀ := (Finset.univ : Finset Bool).product (Finset.range (partnerGrid N + 1))
  let U (j : Bool × ℕ) := (if j.1 then R else V₀) * 2 ^ j.2
  let G := G₀.filter (fun j => U j ≤ if j.1 then (N : ℝ)^2 else R)
  let Q (k : ι) : Set ℝ := {t | V k t ∈ Set.Icc V₀ ((N : ℝ)^2)}
  let J (k : ι) := (Q k).indicator (F k)
  let P (j : Bool × ℕ) (k : ι) : Set ℝ := {t | V k t ∈ Set.Icc (U j) (2 * U j)}
  have hmQ (k : ι) (hk : k ∈ A) : MeasurableSet (Q k) := (hV k hk).measurable measurableSet_Icc
  have hmP (j : Bool × ℕ) (k : ι) (hk : k ∈ A) : MeasurableSet (P j k) :=
    (hV k hk).measurable measurableSet_Icc
  have heq (j : Bool × ℕ) (k : ι) :
      (P j k).indicator (J k) = (P j k ∩ Q k).indicator (F k) := by
    funext t
    by_cases h₁ : t ∈ P j k <;> by_cases h₂ : t ∈ Q k <;> simp [J, Set.indicator, h₁, h₂]
  have hgc (j : Bool × ℕ) (hj : j ∈ G) :
      (∃ m : ℕ, U j = V₀ * 2 ^ m ∧ U j ≤ R) ∨
        (∃ m : ℕ, U j = R * 2 ^ m ∧ U j ≤ (N : ℝ)^2) := by
    have hh := (Finset.mem_filter.mp hj).2
    rcases j with ⟨q, m⟩
    cases q
    · exact Or.inl ⟨m, by simp [U], by simpa using hh⟩
    · exact Or.inr ⟨m, by simp [U], by simpa using hh⟩
  have hpc (k : ι) (hk : k ∈ A) (t : ℝ) (_ht : t ∈ Set.Icc a b) (ht' : 0 < J k t) :
      ∃ j ∈ G, t ∈ P j k := by
    have hq : t ∈ Q k := by
      by_contra hn
      simpa [J, Set.indicator_of_notMem hn] using ht'
    change V k t ∈ Set.Icc V₀ ((N : ℝ)^2) at hq
    by_cases hl : V k t ≤ R
    · obtain ⟨m, hm, hlo, hhi⟩ := partnerGrid_speed hN hV₀ hq.1 hq.2
      refine ⟨(false, m), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩
      · simpa [U] using hlo.trans hl
      · simpa [P, U] using (show V k t ∈ Set.Icc (V₀ * 2 ^ m) (2 * (V₀ * 2 ^ m)) from ⟨hlo, hhi⟩)
    · obtain ⟨m, hm, hlo, hhi⟩ := partnerGrid_speed hN (hV₀.trans hVR) (le_of_not_ge hl) hq.2
      refine ⟨(true, m), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩
      · simpa [U] using hlo.trans hq.2
      · simpa [P, U] using (show V k t ∈ Set.Icc (R * 2 ^ m) (2 * (R * 2 ^ m)) from ⟨hlo, hhi⟩)
  have hh := partner_mask_cover_sum_weighted A G hab (fun _ => C) J P
    (fun k hk t ht => Set.indicator_nonneg (fun _ _ => hF0 k hk t ht) _)
    hpc (fun k hk => partner_intervalIntegrable_indicator (hF k hk) (hmQ k hk) a b)
    (fun k hk j _ => by
      change IntervalIntegrable ((P j k).indicator (J k)) volume a b
      rw [heq]
      exact partner_intervalIntegrable_indicator (hF k hk) ((hmP j k hk).inter (hmQ k hk)) a b) (by
        intro j hj
        refine (Finset.sum_le_sum (fun k hk => ?_)).trans (hbin (U j) (hgc j hj))
        rw [heq]
        refine intervalIntegral.integral_mono_on hab
          (partner_intervalIntegrable_indicator (hF k hk) ((hmP j k hk).inter (hmQ k hk)) a b)
          (partner_intervalIntegrable_indicator (hF k hk) (hmP j k hk) a b) ?_
        intro t ht
        change (P j k ∩ Q k).indicator (F k) t ≤ (P j k).indicator (F k) t
        by_cases hp : t ∈ P j k
        · rw [Set.indicator_of_mem hp]
          by_cases hq : t ∈ Q k
          · rw [Set.indicator_of_mem (show t ∈ P j k ∩ Q k from ⟨hp, hq⟩)]
          · rw [Set.indicator_of_notMem (show t ∉ P j k ∩ Q k from fun h => hq h.2)]
            exact hF0 k hk t ht
        · rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show t ∉ P j k ∩ Q k from fun h => hp h.1)])
  have hg : (G.card : ℝ) ≤ 2 * (partnerGrid N + 1 : ℝ) := by
    have h : G.card ≤ G₀.card := Finset.card_le_card (Finset.filter_subset _ _ : G ⊆ G₀)
    calc
      _ ≤ (G₀.card : ℝ) := by exact_mod_cast h
      _ = _ := by
        change (((Finset.univ : Finset Bool) ×ˢ Finset.range (partnerGrid N + 1)).card : ℝ) = _
        simp [Finset.card_product]
  change (∑ k ∈ A, ∫ t in a..b, J k t) ≤ _
  exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hg hC)

end CoulombCutoff
