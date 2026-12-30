module

public import RieszChaos.ProofsB.SoftReverse.SofPath
public import RieszChaos.ProofsB.Lead.LmdC

/-! # Generic modulus of continuity (`sof_mod_gen`)

A process `X n z t = F n z t + sh n t + R n (τ n t) z / s n` on `[0, Tt]`, where
`F` is a centred pair-average fluctuation with a fourth-moment modulus, `sh` has a
deterministic modulus, and the remainder `R` is small in probability uniformly in `t`,
has the modulus of `F`. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

open Classical in
theorem sof_mod_gen {Tt T L : ℝ} (hTt : 0 < Tt) (hT : 0 < T) (hL0 : 0 ≤ L)
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ok : ℕ → Prop} (hOk : ∀ᶠ n : ℕ in atTop, Ok n) {A : ℕ → ℝ → Phase → Phase → ℝ} {τ : ℕ → ℝ → ℝ} {s : ℕ → ℝ}
    {sh : ℕ → ℝ → ℝ} {R : (n : ℕ) → ℝ → Config n → ℝ} {X : (n : ℕ) → Config n → ℝ → ℝ}
    (hτc : ∀ n, ContinuousOn (τ n) (Icc 0 Tt))
    (hτm : ∀ n, Ok n → ∀ t ∈ Icc 0 Tt, τ n t ∈ Icc 0 T)
    (hmeas : ∀ n, Ok n → ∀ t ∈ Icc 0 T, Measurable (Function.uncurry (A n t)))
    (hbnd : ∀ n, Ok n → ∃ K, ∀ t ∈ Icc 0 T, ∀ x y, |A n t x y| ≤ K)
    (hAc : ∀ n, Ok n → ∀ x y, ContinuousOn (fun t => A n t x y) (Icc 0 T))
    (hs : ∀ᶠ n : ℕ in atTop, 1 ≤ s n)
    (hfour : ∀ n, Ok n → 1 ≤ s n → ∀ u ∈ Icc 0 Tt, ∀ v ∈ Icc 0 Tt,
      ∫ z, ((pairKernelAverage (A n (τ n u)) z - pairKernelAverage (A n (τ n v)) z) / s n) ^ 4
        ∂(μ n) ≤ L * dist u v ^ 2)
    (hsh : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 Tt,
      ∀ u ∈ Icc 0 Tt, dist t u < r → |sh n t - sh n u| ≤ ε)
    (hX : ∀ᶠ n : ℕ in atTop, ∀ z : Config n, ∀ t ∈ Icc 0 Tt,
      X n z t = pairKernelAverage (A n (τ n t)) z / s n + sh n t + R n (τ n t) z / s n)
    (hrem : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {z | ∃ t ∈ Icc 0 T, ε < |R n t z|})
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      μ n {z | ∃ t u : Icc (0:ℝ) Tt, t ≤ u ∧ dist t u < r ∧
        ε < |X n z t.1 - X n z u.1|} ≤ δ := by
  intro ε hε δ hδ
  set F : (n : ℕ) → Config n → Icc (0:ℝ) Tt → ℝ := fun n z t =>
    if Ok n ∧ 1 ≤ s n then pairKernelAverage (A n (τ n t.1)) z / s n else 0 with hFdef
  have hc : ∀ n (z : Config n), Continuous (F n z) := by
    intro n z
    by_cases hcut : Ok n ∧ 1 ≤ s n
    · have hA' : ∀ x y, ContinuousOn (fun t => A n (τ n t) x y) (Icc 0 Tt) := fun x y =>
        ContinuousOn.comp (hAc n hcut.1 x y) (hτc n) (fun t ht => hτm n hcut.1 t ht)
      have hP : ContinuousOn (fun t => pairKernelAverage (A n (τ n t)) z) (Icc 0 Tt) :=
        sof_pka_contOn hA' z
      have e : F n z = fun t => pairKernelAverage (A n (τ n t.1)) z / s n := by
        funext t
        simp only [hFdef, if_pos hcut]
      rw [e]
      exact continuousOn_iff_continuous_restrict.mp (hP.div_const _)
    · have e : F n z = fun _ => 0 := by
        funext t
        simp only [hFdef, if_neg hcut]
      rw [e]
      exact continuous_const
  have hbF : ∀ n (t u : Icc (0:ℝ) Tt),
      Integrable (fun z => (F n z u - F n z t) ^ 4) (μ n) ∧
      ∫ z, (F n z u - F n z t) ^ 4 ∂(μ n) ≤ L * dist t u ^ 2 := by
    intro n t u
    by_cases hcut : Ok n ∧ 1 ≤ s n
    · obtain ⟨K, hK⟩ := hbnd n hcut.1
      have hPt := hτm n hcut.1 t.1 t.2
      have hPu := hτm n hcut.1 u.1 u.2
      have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK _ hPt 0 0)
      have e : (fun z => (F n z u - F n z t) ^ 4)
          = fun z => (pairKernelAverage (A n (τ n u.1)) z - pairKernelAverage (A n (τ n t.1)) z)
              ^ 4 / (s n) ^ 4 := by
        funext z
        simp only [hFdef, if_pos hcut]
        rw [div_sub_div_same, div_pow]
      have hint : Integrable (fun z => (F n z u - F n z t) ^ 4) (μ n) := by
        rw [e]
        exact (sof_pka_diff_pow4_integrable (hmeas n hcut.1 _ hPu) (hmeas n hcut.1 _ hPt) hK0
          (fun x y => hK _ hPu x y) (fun x y => hK _ hPt x y)).div_const _
      refine ⟨hint, ?_⟩
      have hf := hfour n hcut.1 hcut.2 u.1 u.2 t.1 t.2
      have e2 : ∫ z, (F n z u - F n z t) ^ 4 ∂(μ n)
          = ∫ z, ((pairKernelAverage (A n (τ n u.1)) z - pairKernelAverage (A n (τ n t.1)) z)
              / s n) ^ 4 ∂(μ n) := by
        congr 1
        funext z
        simp only [hFdef, if_pos hcut]
        rw [div_sub_div_same]
      rw [e2, Subtype.dist_eq, dist_comm t.1 u.1]
      exact hf
    · have e : (fun z => (F n z u - F n z t) ^ 4) = fun _ => (0:ℝ) := by
        funext z
        simp only [hFdef, if_neg hcut, sub_self]
        norm_num
      rw [e]
      refine ⟨integrable_const _, ?_⟩
      simp only [integral_const, smul_zero]
      exact mul_nonneg hL0 (sq_nonneg _)
  obtain ⟨rF, hrF, hmodF⟩ := lead_modulus_fourth hTt F hc hL0 hbF
    (ε := ε / 2) (by positivity) (δ := δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨rS, hrS, hshS⟩ := hsh (ε / 4) (by positivity)
  have hE' : ∀ᶠ n in atTop, μ n {z | ∃ t ∈ Icc 0 T, ε / 16 < |R n t z|} < δ / 2 :=
    (tendsto_order.1 (hrem (ε / 16) (by positivity))).2 _ (ENNReal.half_pos hδ.ne')
  refine ⟨min rF rS, lt_min hrF hrS, ?_⟩
  filter_upwards [hs, hX, hE', hshS, hOk] with n hsn hXn hEn hShn hN
  have hsub : {z | ∃ t u : Icc (0:ℝ) Tt, t ≤ u ∧ dist t u < min rF rS ∧
      ε < |X n z t.1 - X n z u.1|} ⊆
      {z | ∃ t ∈ Icc 0 T, ε / 16 < |R n t z|} ∪
        {z | ∃ t u : Icc (0:ℝ) Tt, t ≤ u ∧ dist t u < rF ∧
          ε / 2 < |F n z u - F n z t|} := by
    intro z hz
    obtain ⟨t, u, htu, hdist, hlt⟩ := hz
    by_cases hEz : ∃ t' ∈ Icc 0 T, ε / 16 < |R n t' z|
    · exact Or.inl hEz
    · right
      push_neg at hEz
      refine ⟨t, u, htu, lt_of_lt_of_le hdist (min_le_left _ _), ?_⟩
      have hcut : Ok n ∧ 1 ≤ s n := ⟨hN, hsn⟩
      have hs1 : 1 ≤ |s n| := by rw [abs_of_nonneg (by linarith)]; exact hsn
      have hRb : ∀ v : Icc (0:ℝ) Tt, |R n (τ n v.1) z / s n| ≤ ε / 16 := by
        intro v
        have h1 : |R n (τ n v.1) z / s n| ≤ |R n (τ n v.1) z| := by
          rw [abs_div]
          exact div_le_self (abs_nonneg _) hs1
        exact h1.trans (hEz _ (hτm n hcut.1 v.1 v.2))
      have hFt : ∀ v : Icc (0:ℝ) Tt, F n z v = pairKernelAverage (A n (τ n v.1)) z / s n := by
        intro v
        simp only [hFdef, if_pos hcut]
      have hdr : dist t.1 u.1 < rS := by
        rw [← Subtype.dist_eq]
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hshd : |sh n t.1 - sh n u.1| ≤ ε / 4 := hShn t.1 t.2 u.1 u.2 hdr
      have hx : X n z t.1 - X n z u.1
          = -(F n z u - F n z t) + (sh n t.1 - sh n u.1)
            + (R n (τ n t.1) z / s n - R n (τ n u.1) z / s n) := by
        rw [hXn z t.1 t.2, hXn z u.1 u.2, hFt t, hFt u]
        ring
      have htri : |X n z t.1 - X n z u.1| ≤ |F n z u - F n z t| + |sh n t.1 - sh n u.1|
          + (|R n (τ n t.1) z / s n| + |R n (τ n u.1) z / s n|) := by
        rw [hx]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_neg]
        have := abs_sub (R n (τ n t.1) z / s n) (R n (τ n u.1) z / s n)
        linarith
      have h1 := hRb t
      have h2 := hRb u
      linarith
  calc μ n {z | ∃ t u : Icc (0:ℝ) Tt, t ≤ u ∧ dist t u < min rF rS ∧
        ε < |X n z t.1 - X n z u.1|}
      ≤ μ n ({z | ∃ t ∈ Icc 0 T, ε / 16 < |R n t z|} ∪
        {z | ∃ t u : Icc (0:ℝ) Tt, t ≤ u ∧ dist t u < rF ∧
          ε / 2 < |F n z u - F n z t|}) := measure_mono hsub
    _ ≤ μ n {z | ∃ t ∈ Icc 0 T, ε / 16 < |R n t z|} +
        μ n {z | ∃ t u : Icc (0:ℝ) Tt, t ≤ u ∧ dist t u < rF ∧
          ε / 2 < |F n z u - F n z t|} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hEn.le (hmodF n)
    _ = δ := ENNReal.add_halves δ

end RieszChaos.ProofsB
