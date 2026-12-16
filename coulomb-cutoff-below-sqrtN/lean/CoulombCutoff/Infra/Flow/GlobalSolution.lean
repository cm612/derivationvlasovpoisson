module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Global solutions of ODEs with globally Lipschitz right-hand side

Infrastructure I1, node A.I1.1 (PLAN §3): global existence for `ẏ = F(t, y)` with `F` jointly
continuous and Lipschitz in `y` with a uniform constant, on a finite-dimensional real normed space.
Used for the particle flow of rev4 `eq:particles` and the characteristics of R4.4.3.

Route: Mathlib has local Picard-Lindelöf and uniqueness only. We get a uniform local existence
time `h = 1/(2(K+1))`, extend a solution step by step on `[s - n h, s + n h]` by gluing, make the
family consistent with the uniqueness theorem of Mathlib and read off the global solution.

Main declaration: `exists_global_solution`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Metric

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` solves `ẏ = F(t, y)` on the closed interval `[a, b]` (one-sided at the ends). -/
def IsSolOn (F : ℝ → E → E) (f : ℝ → E) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt f (F t (f t)) (Icc a b) t

lemma IsSolOn.mono {F : ℝ → E → E} {f : ℝ → E} {a b a' b' : ℝ} (hf : IsSolOn F f a b)
    (ha : a ≤ a') (hb : b' ≤ b) : IsSolOn F f a' b' := fun t ht =>
  (hf t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc ha hb)

/-- Gluing two solutions at a common point. -/
lemma IsSolOn.glue {F : ℝ → E → E} {f g : ℝ → E} {a b c : ℝ} (hf : IsSolOn F f a b)
    (hg : IsSolOn F g b c) (hab : a ≤ b) (hbc : b ≤ c) (hfg : f b = g b) :
    IsSolOn F (fun t => if t ≤ b then f t else g t) a c := by
  have hp1 : ∀ t ∈ Icc a b, (if t ≤ b then f t else g t) = f t := fun t ht => by simp [ht.2]
  have hp2 : ∀ t ∈ Icc b c, (if t ≤ b then f t else g t) = g t := fun t ht => by
    by_cases h : t ≤ b
    · simp [show t = b from le_antisymm h ht.1, hfg]
    · simp [h]
  intro t ht
  have d1 : t ∈ Icc a b → HasDerivWithinAt (fun t => if t ≤ b then f t else g t)
      (F t ((fun t => if t ≤ b then f t else g t) t)) (Icc a b) t := fun h => by
    have : (if t ≤ b then f t else g t) = f t := hp1 t h
    simp only [this]
    exact (hf t h).congr hp1 (hp1 t h)
  have d2 : t ∈ Icc b c → HasDerivWithinAt (fun t => if t ≤ b then f t else g t)
      (F t ((fun t => if t ≤ b then f t else g t) t)) (Icc b c) t := fun h => by
    have : (if t ≤ b then f t else g t) = g t := hp2 t h
    simp only [this]
    exact (hg t h).congr hp2 (hp2 t h)
  rcases lt_trichotomy t b with h | h | h
  · refine (d1 ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, h, ?_⟩
    rintro u ⟨hu1, hu2⟩
    exact ⟨hu2.1, hu1.le⟩
  · subst h
    have := (d1 ⟨hab, le_rfl⟩).union (d2 ⟨le_rfl, hbc⟩)
    rwa [Icc_union_Icc_eq_Icc hab hbc] at this
  · refine (d2 ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, h, ?_⟩
    rintro u ⟨hu1, hu2⟩
    exact ⟨hu1.le, hu2.2⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : NNReal} {F : ℝ → E → E}

/-- Uniform local existence: on the interval `[t₀ - h, t₀ + h]`, `h = 1/(2(K+1))`. -/
lemma exists_local_solution (hcont : Continuous (Function.uncurry F))
    (hF : ∀ t, LipschitzWith K (F t)) (t₀ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧
      IsSolOn F α (t₀ - 1 / (2 * (K + 1))) (t₀ + 1 / (2 * (K + 1))) := by
  set h : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hh
  have hKpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  have hh0 : 0 < h := by positivity
  have hKh : (K : ℝ) * h ≤ 1 / 2 := by
    rw [hh, mul_one_div, div_le_div_iff₀ hKpos (by norm_num)]
    nlinarith [K.coe_nonneg]
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcpt : IsCompact (Icc (t₀ - h) (t₀ + h)) := isCompact_Icc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Icc (t₀ - h) (t₀ + h), ‖F t x₀‖ ≤ M := by
    have hc : ContinuousOn (fun t => F t x₀) (Icc (t₀ - h) (t₀ + h)) :=
      (hcont.comp (Continuous.prodMk continuous_id continuous_const)).continuousOn
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hc
    exact ⟨C, hC⟩
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  set M' : NNReal := ⟨max M 0, hM0⟩ with hM'
  set a : NNReal := ⟨2 * max M 0 * h + 1, by positivity⟩ with ha
  set L : NNReal := M' + K * a with hL
  have hPL : IsPicardLindelof F (⟨t₀, by constructor <;> linarith⟩ : Icc (t₀ - h) (t₀ + h)) x₀
      a 0 L K := by
    refine ⟨fun t _ => (hF t).lipschitzOnWith, fun x _ => ?_, fun t ht x hx => ?_, ?_⟩
    · exact (hcont.comp (Continuous.prodMk continuous_id continuous_const)).continuousOn
    · have h1 : ‖F t x - F t x₀‖ ≤ K * ‖x - x₀‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact (hF t).dist_le_mul _ _
      have h2 : ‖x - x₀‖ ≤ a := by
        rw [← dist_eq_norm]; exact mem_closedBall.1 hx
      have : ‖F t x‖ ≤ ‖F t x₀‖ + ‖F t x - F t x₀‖ := by
        simpa using norm_add_le (F t x₀) (F t x - F t x₀)
      have h3 := hM t ht
      have : (L : ℝ) = max M 0 + K * a := by rw [hL, NNReal.coe_add, NNReal.coe_mul]; rfl
      nlinarith [K.coe_nonneg, le_max_left M 0]
    · have e1 : t₀ + h - t₀ = h := by ring
      have e2 : t₀ - (t₀ - h) = h := by ring
      have : (L : ℝ) = max M 0 + K * a := by rw [hL, NNReal.coe_add, NNReal.coe_mul]; rfl
      have ha' : (a : ℝ) = 2 * max M 0 * h + 1 := rfl
      simp only [e1, e2, max_self, NNReal.coe_zero, sub_zero]
      rw [this, ha']
      nlinarith [K.coe_nonneg, le_max_left M 0, mul_nonneg hM0 hh0.le]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-- Forward and backward extension: solutions on `[s - n h, s + n h]`. -/
lemma exists_sol_nat (hcont : Continuous (Function.uncurry F))
    (hF : ∀ t, LipschitzWith K (F t)) (s : ℝ) (x : E) (n : ℕ) :
    ∃ f : ℝ → E, f s = x ∧
      IsSolOn F f (s - n * (1 / (2 * (K + 1)))) (s + n * (1 / (2 * (K + 1)))) := by
  set h : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hh
  have hh0 : 0 < h := by positivity
  induction n with
  | zero =>
    refine ⟨fun _ => x, rfl, ?_⟩
    intro t ht
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, Icc_self, mem_singleton_iff] at ht ⊢
    subst ht
    exact HasFDerivWithinAt.of_subsingleton (subsingleton_singleton)
  | succ n ih =>
    obtain ⟨f, hf0, hf⟩ := ih
    set a := s - n * h with ha
    set b := s + n * h with hb
    have hab : a ≤ b := by
      have : (0 : ℝ) ≤ n * h := by positivity
      linarith
    obtain ⟨α, hα0, hα⟩ := exists_local_solution hcont hF a (f a)
    obtain ⟨β, hβ0, hβ⟩ := exists_local_solution hcont hF b (f b)
    have hα' : IsSolOn F α (a - h) a := hα.mono le_rfl (by linarith)
    have hβ' : IsSolOn F β b (b + h) := hβ.mono (by linarith) le_rfl
    have g1 := hα'.glue hf (by linarith) hab hα0
    have g1b : (fun t => if t ≤ a then α t else f t) b = f b := by
      simp only
      split_ifs with hba
      · rw [show b = a from le_antisymm hba hab, hα0]
      · rfl
    have g2 := g1.glue hβ' (by linarith) (by linarith) (g1b.trans hβ0.symm)
    refine ⟨fun t => if t ≤ b then (if t ≤ a then α t else f t) else β t, ?_, ?_⟩
    · show (if s ≤ b then (if s ≤ a then α s else f s) else β s) = x
      have hsb : s ≤ b := by have : (0 : ℝ) ≤ n * h := by positivity
                             linarith
      simp only [hsb, ↓reduceIte]
      by_cases hsa : s ≤ a
      · have : a = s := by
          have : (0 : ℝ) ≤ n * h := by positivity
          linarith
        simp only [hsa, ↓reduceIte]
        rw [← this, hα0, this, hf0]
      · simp only [hsa, ↓reduceIte]
        exact hf0
    · have e1 : s - ((n + 1 : ℕ) : ℝ) * h = a - h := by push_cast; rw [ha]; ring
      have e2 : s + ((n + 1 : ℕ) : ℝ) * h = b + h := by push_cast; rw [hb]; ring
      rw [e1, e2]
      exact g2

omit [FiniteDimensional ℝ E] in
/-- Two solutions on symmetric intervals agree on the common open interval. -/
lemma IsSolOn.eq_of_lt (hF : ∀ t, LipschitzWith K (F t)) {f g : ℝ → E} {s : ℝ} {r₁ r₂ : ℝ} (hf : IsSolOn F f (s - r₁) (s + r₁))
    (hg : IsSolOn F g (s - r₂) (s + r₂)) (hfg : f s = g s) {t : ℝ}
    (ht : |t - s| < min r₁ r₂) : f t = g t := by
  have hr : 0 < min r₁ r₂ := lt_of_le_of_lt (abs_nonneg _) ht
  have hop : ∀ {φ : ℝ → E} {r : ℝ}, IsSolOn F φ (s - r) (s + r) → min r₁ r₂ ≤ r →
      ∀ u ∈ Ioo (s - min r₁ r₂) (s + min r₁ r₂), HasDerivAt φ (F u (φ u)) u := by
    intro φ r hφ hle u hu
    have hu' : u ∈ Icc (s - r) (s + r) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine (hφ u hu').hasDerivAt (Icc_mem_nhds ?_ ?_) <;> linarith [hu.1, hu.2]
  have key := ODE_solution_unique_of_mem_Ioo (v := F) (s := fun _ => Set.univ) (K := K)
    (a := s - min r₁ r₂) (b := s + min r₁ r₂) (t₀ := s) (f := f) (g := g)
    (fun t _ => (hF t).lipschitzOnWith) ⟨by linarith, by linarith⟩
    (fun u hu => ⟨hop hf (min_le_left _ _) u hu, trivial⟩)
    (fun u hu => ⟨hop hg (min_le_right _ _) u hu, trivial⟩) hfg
  exact key ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩

end

/-- A.I1.1 (I1; rev4 `eq:particles`, R4.4.3): global existence for `ẏ = F(t, y)` with `F`
jointly continuous and uniformly Lipschitz in `y`, on a finite-dimensional real normed space.
Not in Mathlib (only local existence). -/
theorem exists_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : NNReal} {F : ℝ → E → E}
    (hcont : Continuous (Function.uncurry F)) (hF : ∀ t, LipschitzWith K (F t)) (s : ℝ) (x : E) :
    ∃ y : ℝ → E, y s = x ∧ ∀ t, HasDerivAt y (F t (y t)) t := by
  set h : ℝ := 1 / (2 * ((K : ℝ) + 1)) with hh
  have hh0 : 0 < h := by positivity
  choose f hf0 hf using exists_sol_nat hcont hF s x
  let N : ℝ → ℕ := fun t => ⌈|t - s| / h⌉₊ + 1
  have hN : ∀ t, |t - s| < N t * h := fun t => by
    refine (div_lt_iff₀ hh0).1 (lt_of_le_of_lt (Nat.le_ceil _) ?_)
    simp [N]
  have hy : ∀ (n : ℕ) (t : ℝ), |t - s| < n * h → f (N t) t = f n t := fun n t ht =>
    IsSolOn.eq_of_lt hF (hf (N t)) (hf n) ((hf0 _).trans (hf0 _).symm) (lt_min (hN t) ht)
  refine ⟨fun t => f (N t) t, (hf0 _), fun t₀ => ?_⟩
  have hnhds : ∀ᶠ u in nhds t₀, u ∈ Ioo (s - N t₀ * h) (s + N t₀ * h) := by
    refine Ioo_mem_nhds ?_ ?_ <;> linarith [(abs_lt.1 (hN t₀)).1, (abs_lt.1 (hN t₀)).2]
  have hev : (fun t => f (N t) t) =ᶠ[nhds t₀] f (N t₀) := by
    filter_upwards [hnhds] with u hu
    exact hy _ u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hd : HasDerivAt (f (N t₀)) (F t₀ (f (N t₀) t₀)) t₀ := by
    refine (hf (N t₀) t₀ ⟨by linarith [(abs_lt.1 (hN t₀)).1, (abs_lt.1 (hN t₀)).2], by
      linarith [(abs_lt.1 (hN t₀)).1, (abs_lt.1 (hN t₀)).2]⟩).hasDerivAt (Icc_mem_nhds ?_ ?_)
        <;> linarith [(abs_lt.1 (hN t₀)).1, (abs_lt.1 (hN t₀)).2]
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [hev.eq_of_nhds])

end CoulombCutoff
