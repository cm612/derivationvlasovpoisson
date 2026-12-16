module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Selecting disjoint tuples: `eq:disjoint`

Realises `eq:disjoint` (3.2) of rev4 (R4.3.3, node A.S3.1; also rev3 Lemma 10 `lem:disjoint`,
B.2.4): for `K_I ≥ 0` depending on the points of an ordered `r`-tuple `I` of distinct labels, and
weights `0 ≤ w_I ≤ 1` possibly depending on all points, with `U = ∑_I w_I K_I` and
`J = max_i ∑_{I ∋ i} w_I K_I`, for every `n ≥ 1` and `u > 0`:
`P(U ≥ u, 2 r n J ≤ u) ≤ (2 E ∑_I K_I / u)^n`.

Lean form, in the generality stated: points in any measurable space `α` (i.i.d. `μ`), tuples are
injective `I : Fin r → Fin N`, `K_I` is `Kf I` applied to `(z_{I 0}, …, z_{I (r-1)})`, so it
depends only on the points of `I` (as the paper's proof needs for independence). The condition
`2 r n J ≤ u` is written `∀ i, 2 r n (∑_{I ∋ i} w_I K_I) ≤ u` (no `max` over a possibly empty
index set). The expectation `E ∑_I K_I` is a lower integral in `ℝ≥0∞`, so no integrability is
assumed. Differs from the paper: the weights `w` are assumed measurable (harmless: they are
indicator-type weights built from the points).

Main declarations: `tuples`, `disjoint_tuples_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A measurable function of `Z` depending only on coordinates in `S` factors through the restriction to `S`. -/
lemma exists_factor_restrict {α : Type*} [MeasurableSpace α] [Nonempty α] {N : ℕ}
    (S : Finset (Fin N)) {β : Type*} [MeasurableSpace β] (g : (Fin N → α) → β)
    (hg : Measurable g) (hS : ∀ Z Z', (∀ i ∈ S, Z i = Z' i) → g Z = g Z') :
    ∃ G : (S → α) → β, Measurable G ∧ ∀ Z, g Z = G (fun i : S => Z i) := by
  classical
  obtain ⟨z0⟩ := ‹Nonempty α›
  refine ⟨fun y => g (fun i => if h : i ∈ S then y ⟨i, h⟩ else z0), ?_, ?_⟩
  · refine hg.comp ?_
    refine measurable_pi_iff.2 (fun i => ?_)
    by_cases h : i ∈ S
    · simp only [h, dite_true]; exact measurable_pi_apply _
    · simp only [h, dite_false]; exact measurable_const
  · intro Z
    apply hS
    intro i hi
    simp [hi]

/-- Expectation of a product of functions of pairwise disjoint coordinate blocks of an i.i.d. product factorises. -/
lemma lintegral_prod_indep {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (S : ι → Finset (Fin N)) (hS : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (g : ι → (Fin N → α) → ℝ≥0∞) (hgm : ∀ i, Measurable (g i))
    (hgS : ∀ i Z Z', (∀ k ∈ S i, Z k = Z' k) → g i Z = g i Z') :
    ∫⁻ Z, ∏ i ∈ s, g i Z ∂Measure.pi (fun _ : Fin N => μ) =
      ∏ i ∈ s, ∫⁻ Z, g i Z ∂Measure.pi (fun _ : Fin N => μ) := by
  have : Nonempty α := (MeasureTheory.nonempty_of_isProbabilityMeasure μ)
  have hind : iIndepFun (fun (i : Fin N) (Z : Fin N → α) => Z i) (Measure.pi (fun _ : Fin N => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hS' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j) :=
      fun i hi k hk => hS i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)
    simp_rw [Finset.prod_insert hj]
    rw [← ih hS']
    have hdisj : Disjoint (S j) (s.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hS j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (fun h => hj (h ▸ hi))
    have h := hind.indepFun_finset (S j) (s.biUnion S) hdisj (fun i => measurable_pi_apply i)
    obtain ⟨G1, hG1, e1⟩ := exists_factor_restrict (S j) (g j) (hgm j) (hgS j)
    obtain ⟨G2, hG2, e2⟩ := exists_factor_restrict (s.biUnion S) (fun Z => ∏ i ∈ s, g i Z)
      (Finset.measurable_prod _ (fun i _ => hgm i))
      (fun Z Z' hZ => Finset.prod_congr rfl (fun i hi => hgS i Z Z'
        (fun k hk => hZ k (Finset.mem_biUnion.2 ⟨i, hi, hk⟩))))
    have hi := h.comp hG1 hG2
    have hm1 : Measurable (g j) := hgm j
    have hm2 : Measurable (fun Z => ∏ i ∈ s, g i Z) := Finset.measurable_prod _ (fun i _ => hgm i)
    have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hm1.aemeasurable hm2.aemeasurable
      (by
        have e1' : g j = G1 ∘ (fun Z (i : S j) => Z i) := funext e1
        have e2' : (fun Z => ∏ i ∈ s, g i Z) = G2 ∘ (fun Z (i : s.biUnion S) => Z i) := funext e2
        rw [e1', e2']; exact hi)
    exact this

section Det
open Classical
/-- Weight carried by the tuples meeting a given finite family of label sets is small. -/
lemma sum_not_disjoint_le {τ : Type*} {N : ℕ} (T : Finset τ) (a : τ → ℝ) (ha : ∀ I, 0 ≤ a I)
    (s : τ → Finset (Fin N)) {m : ℕ} (g : Fin m → Finset (Fin N)) (c : ℝ)
    (hJ : ∀ i, ∑ I ∈ T.filter (fun I => i ∈ s I), a I ≤ c) :
    ∑ I ∈ T.filter (fun I => ¬ ∀ b, Disjoint (s I) (g b)), a I ≤ ∑ b, ((g b).card : ℝ) * c := by
  classical
  have h1 : ∀ I ∈ T.filter (fun I => ¬ ∀ b, Disjoint (s I) (g b)), a I ≤
      ∑ b, ∑ i ∈ g b, if i ∈ s I then a I else 0 := by
    intro I hI
    rw [Finset.mem_filter] at hI
    push Not at hI
    obtain ⟨b, hb⟩ := hI.2
    rw [Finset.not_disjoint_iff] at hb
    obtain ⟨i, hi1, hi2⟩ := hb
    calc a I = ∑ i ∈ ({i} : Finset (Fin N)), if i ∈ s I then a I else 0 := by simp [hi1]
      _ ≤ ∑ i ∈ g b, if i ∈ s I then a I else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (by simpa using hi2)
          intro j _ _; split_ifs <;> simp [ha]
      _ ≤ ∑ b, ∑ i ∈ g b, if i ∈ s I then a I else 0 := by
          apply Finset.single_le_sum (f := fun b => ∑ i ∈ g b, if i ∈ s I then a I else 0)
            (fun b _ => Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [ha])) (Finset.mem_univ b)
  calc ∑ I ∈ T.filter (fun I => ¬ ∀ b, Disjoint (s I) (g b)), a I
      ≤ ∑ I ∈ T.filter (fun I => ¬ ∀ b, Disjoint (s I) (g b)), ∑ b, ∑ i ∈ g b,
          if i ∈ s I then a I else 0 := Finset.sum_le_sum h1
    _ ≤ ∑ I ∈ T, ∑ b, ∑ i ∈ g b, if i ∈ s I then a I else 0 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro I _ _
        exact Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [ha]))
    _ = ∑ b, ∑ i ∈ g b, ∑ I ∈ T.filter (fun I => i ∈ s I), a I := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_filter]
    _ ≤ ∑ b, ((g b).card : ℝ) * c := by
        apply Finset.sum_le_sum
        intro b _
        calc ∑ i ∈ g b, ∑ I ∈ T.filter (fun I => i ∈ s I), a I ≤ ∑ i ∈ g b, c :=
              Finset.sum_le_sum (fun i _ => hJ i)
          _ = _ := by simp


/-- Sum over ordered `m`-tuples of pairwise disjoint (label sets of) elements of `T`. -/
lemma sum_disjoint_ge {τ : Type*} [Fintype τ] {N : ℕ} (T : Finset τ) (a : τ → ℝ)
    (ha : ∀ I, 0 ≤ a I) (s : τ → Finset (Fin N)) (r : ℕ) (hr : 1 ≤ r)
    (hs : ∀ I ∈ T, (s I).card ≤ r) (n : ℕ) (u : ℝ) (hu : 0 < u)
    (hU : u ≤ ∑ I ∈ T, a I)
    (hJ : ∀ i, 2 * r * n * ∑ I ∈ T.filter (fun I => i ∈ s I), a I ≤ u) :
    ∀ m ≤ n, (u / 2) ^ m ≤ ∑ f : Fin m → τ,
      if (∀ b, f b ∈ T) ∧ (∀ b c, b ≠ c → Disjoint (s (f b)) (s (f c))) then ∏ b, a (f b) else 0 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrn : (0 : ℝ) < 2 * r * n := by positivity
    have hJ' : ∀ i, ∑ I ∈ T.filter (fun I => i ∈ s I), a I ≤ u / (2 * r * n) := by
      intro i; rw [le_div_iff₀ hrn]; linarith [hJ i]
    have key : ∀ f : Fin m → τ,
        (u / 2) * (if (∀ b, f b ∈ T) ∧ (∀ b c, b ≠ c → Disjoint (s (f b)) (s (f c)))
            then ∏ b, a (f b) else 0) ≤
        ∑ I : τ, (if (∀ b, (Fin.cons I f : Fin (m+1) → τ) b ∈ T) ∧
          (∀ b c, b ≠ c → Disjoint (s ((Fin.cons I f : Fin (m+1) → τ) b))
            (s ((Fin.cons I f : Fin (m+1) → τ) c))) then ∏ b, a ((Fin.cons I f : Fin (m+1) → τ) b)
          else 0) := by
      intro f
      by_cases hg : (∀ b, f b ∈ T) ∧ (∀ b c, b ≠ c → Disjoint (s (f b)) (s (f c)))
      · rw [ite_eq_left hg]
        have e : ∀ I : τ, (if (∀ b, (Fin.cons I f : Fin (m+1) → τ) b ∈ T) ∧
          (∀ b c, b ≠ c → Disjoint (s ((Fin.cons I f : Fin (m+1) → τ) b))
            (s ((Fin.cons I f : Fin (m+1) → τ) c))) then ∏ b, a ((Fin.cons I f : Fin (m+1) → τ) b)
          else 0) = if I ∈ T ∧ ∀ b, Disjoint (s I) (s (f b)) then a I * ∏ b, a (f b) else 0 := by
          intro I
          have hc : ((∀ b, (Fin.cons I f : Fin (m+1) → τ) b ∈ T) ∧
            (∀ b c, b ≠ c → Disjoint (s ((Fin.cons I f : Fin (m+1) → τ) b))
              (s ((Fin.cons I f : Fin (m+1) → τ) c)))) ↔ (I ∈ T ∧ ∀ b, Disjoint (s I) (s (f b))) := by
            constructor
            · rintro ⟨hA, hB⟩
              refine ⟨by simpa using hA 0, fun b => ?_⟩
              simpa using hB 0 b.succ (Fin.succ_ne_zero b).symm
            · rintro ⟨hI, hD⟩
              refine ⟨fun b => ?_, fun b c hbc => ?_⟩
              · refine Fin.cases ?_ (fun b' => ?_) b
                · simpa using hI
                · simpa using hg.1 b'
              · cases b using Fin.cases with
                | zero =>
                  cases c using Fin.cases with
                  | zero => exact absurd rfl hbc
                  | succ c' => simpa using hD c'
                | succ b' =>
                  cases c using Fin.cases with
                  | zero => simpa using (hD b').symm
                  | succ c' => simpa using hg.2 b' c' (fun h => hbc (by rw [h]))
          by_cases hI : I ∈ T ∧ ∀ b, Disjoint (s I) (s (f b))
          · rw [ite_eq_left (hc.2 hI), ite_eq_left hI, Fin.prod_univ_succ]; simp
          · rw [ite_eq_right (fun h => hI (hc.1 h)), ite_eq_right hI]
        simp_rw [e]
        have hfil : (Finset.univ.filter (fun I : τ => I ∈ T ∧ ∀ b, Disjoint (s I) (s (f b)))) =
            T.filter (fun I => ∀ b, Disjoint (s I) (s (f b))) := by
          ext I; simp
        have hsum : ∑ I : τ, (if I ∈ T ∧ ∀ b, Disjoint (s I) (s (f b)) then
            a I * ∏ b, a (f b) else 0) =
            (∑ I ∈ T.filter (fun I => ∀ b, Disjoint (s I) (s (f b))), a I) * ∏ b, a (f b) := by
          rw [← hfil, Finset.sum_filter, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun I _ => by split_ifs <;> simp)
        rw [hsum]
        have hP : 0 ≤ ∏ b, a (f b) := Finset.prod_nonneg (fun _ _ => ha _)
        have hbd := sum_not_disjoint_le T a ha s (fun b => s (f b)) (u / (2 * r * n)) hJ'
        have hcard : ∑ b : Fin m, ((s (f b)).card : ℝ) * (u / (2 * r * n)) ≤
            ∑ b : Fin m, (r : ℝ) * (u / (2 * r * n)) := by
          apply Finset.sum_le_sum
          intro b _
          have : ((s (f b)).card : ℝ) ≤ r := by exact_mod_cast hs _ (hg.1 b)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have hm' : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
        have hfin : ∑ b : Fin m, (r : ℝ) * (u / (2 * r * n)) ≤ u / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (m : ℝ) * (r * (u / (2 * r * n))) = (m / n) * (u / 2) := by
            field_simp
          rw [this]
          have h1 : (m : ℝ) / n ≤ 1 := by rw [div_le_one (by positivity)]; exact hm'
          nlinarith
        have hsplit := Finset.sum_filter_add_sum_filter_not T (fun I => ∀ b, Disjoint (s I) (s (f b))) a
        have : u / 2 ≤ ∑ I ∈ T.filter (fun I => ∀ b, Disjoint (s I) (s (f b))), a I := by
          linarith
        exact mul_le_mul_of_nonneg_right this hP
      · rw [ite_eq_right hg, mul_zero]
        exact Finset.sum_nonneg (fun I _ => by
          split_ifs
          · exact Finset.prod_nonneg (fun _ _ => ha _)
          · exact le_rfl)
    calc (u / 2) ^ (m + 1) = (u / 2) * (u / 2) ^ m := by ring
      _ ≤ (u / 2) * ∑ f : Fin m → τ, (if (∀ b, f b ∈ T) ∧
            (∀ b c, b ≠ c → Disjoint (s (f b)) (s (f c))) then ∏ b, a (f b) else 0) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ∑ f : Fin m → τ, (u / 2) * (if (∀ b, f b ∈ T) ∧
            (∀ b c, b ≠ c → Disjoint (s (f b)) (s (f c))) then ∏ b, a (f b) else 0) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ f : Fin m → τ, ∑ I : τ, (if (∀ b, (Fin.cons I f : Fin (m+1) → τ) b ∈ T) ∧
          (∀ b c, b ≠ c → Disjoint (s ((Fin.cons I f : Fin (m+1) → τ) b))
            (s ((Fin.cons I f : Fin (m+1) → τ) c))) then ∏ b, a ((Fin.cons I f : Fin (m+1) → τ) b)
          else 0) := Finset.sum_le_sum (fun f _ => key f)
      _ = _ := by
          rw [Finset.sum_comm, ← (Fin.consEquiv (fun _ : Fin (m+1) => τ)).sum_comp,
            Fintype.sum_prod_type]
          rfl
end Det

/-- Arithmetic in `ℝ≥0∞` closing the Markov step. -/
lemma ennreal_div_pow_eq (B : ℝ≥0∞) (u : ℝ) (hu : 0 < u) (n : ℕ) :
    B ^ n / ENNReal.ofReal ((u / 2) ^ n) = (2 * B / ENNReal.ofReal u) ^ n := by
  have h2 : ENNReal.ofReal (u / 2) = ENNReal.ofReal u * 2⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv]; simp
  rw [ENNReal.ofReal_pow (by positivity), h2, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow,
    div_eq_mul_inv]
  congr 1
  rw [ENNReal.mul_inv (by simp) (by simp), inv_inv]
  ring

/-- Ordered `r`-tuples of distinct labels in `Fin N`. -/
def tuples (N r : ℕ) : Finset (Fin r → Fin N) :=
  Finset.univ.filter (fun I => Function.Injective I)

/-- **`eq:disjoint` (rev4 3.2; R4.3.3; A.S3.1).** -/
theorem disjoint_tuples_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N r : ℕ} (hr : 1 ≤ r)
    (Kf : (Fin r → Fin N) → (Fin r → α) → ℝ)
    (hKm : ∀ I, Measurable (Kf I)) (hK0 : ∀ I x, 0 ≤ Kf I x)
    (w : (Fin r → Fin N) → (Fin N → α) → ℝ) (_hwm : ∀ I, Measurable (w I))
    (hw : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1)
    (n : ℕ) (_hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a))) ≤ u} ≤
      (2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u) ^ n := by
  classical
  set P : Measure (Fin N → α) := Measure.pi (fun _ : Fin N => μ) with hP
  set T : Finset (Fin r → Fin N) := tuples N r with hT
  let k : (Fin r → Fin N) → (Fin N → α) → ℝ := fun I Z => Kf I (fun a => Z (I a))
  have hkm : ∀ I, Measurable (k I) := fun I =>
    (hKm I).comp (measurable_pi_iff.2 (fun a => measurable_pi_apply (I a)))
  have hk0 : ∀ I Z, 0 ≤ k I Z := fun I Z => hK0 I _
  let sup : (Fin r → Fin N) → Finset (Fin N) := fun I => Finset.univ.image I
  have hsc : ∀ I ∈ T, (sup I).card ≤ r := fun I _ =>
    Finset.card_image_le.trans (by simp)
  let good : (Fin n → (Fin r → Fin N)) → Prop := fun f =>
    (∀ b, f b ∈ T) ∧ (∀ b c, b ≠ c → Disjoint (sup (f b)) (sup (f c)))
  let V' : (Fin N → α) → ℝ≥0∞ := fun Z =>
    ∑ f : Fin n → (Fin r → Fin N), if good f then ∏ b, ENNReal.ofReal (k (f b) Z) else 0
  -- deterministic step on the event
  have hev : ∀ Z ∈ {Z : Fin N → α | u ≤ ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a))) ≤ u},
      ENNReal.ofReal ((u / 2) ^ n) ≤ V' Z := by
    intro Z hZ
    obtain ⟨hU, hJ⟩ := hZ
    have hnn : ∀ I, 0 ≤ w I Z * k I Z := fun I => mul_nonneg (hw I Z).1 (hk0 I Z)
    have hJ' : ∀ i : Fin N, 2 * r * n *
        ∑ I ∈ T.filter (fun I => i ∈ sup I), w I Z * k I Z ≤ u := by
      intro i
      have : T.filter (fun I => i ∈ sup I) = T.filter (fun I => ∃ a, I a = i) := by
        apply Finset.filter_congr
        intro I _
        simp [sup]
      rw [this]; exact hJ i
    have hdet := sum_disjoint_ge T (fun I => w I Z * k I Z) hnn sup r hr hsc n u hu hU hJ' n le_rfl
    have h1 : (u / 2) ^ n ≤ ∑ f : Fin n → (Fin r → Fin N),
        if good f then ∏ b, k (f b) Z else 0 := by
      refine hdet.trans (Finset.sum_le_sum (fun f _ => ?_))
      split_ifs
      · exact Finset.prod_le_prod₀ (fun b _ => hnn _)
          (fun b _ => mul_le_of_le_one_left (hk0 _ _) (hw _ _).2)
      · exact le_rfl
    calc ENNReal.ofReal ((u / 2) ^ n) ≤ ENNReal.ofReal (∑ f : Fin n → (Fin r → Fin N),
        if good f then ∏ b, k (f b) Z else 0) := ENNReal.ofReal_le_ofReal h1
      _ = V' Z := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl (fun f _ => ?_)
          split_ifs
          · exact ENNReal.ofReal_prod_of_nonneg (fun b _ => hk0 _ _)
          · simp
        · intro f _
          split_ifs
          · exact Finset.prod_nonneg (fun b _ => hk0 _ _)
          · exact le_rfl
  have hV'm : Measurable V' := by
    refine Finset.measurable_sum _ (fun f _ => ?_)
    by_cases h : good f
    · simp only [h, ite_true]
      exact Finset.measurable_prod _ (fun b _ => (hkm _).ennreal_ofReal)
    · simp only [h, ite_false]; exact measurable_const
  have hmeas : P {Z | u ≤ ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a))) ≤ u} ≤
      P {Z | ENNReal.ofReal ((u / 2) ^ n) ≤ V' Z} := measure_mono hev
  have hε : ENNReal.ofReal ((u / 2) ^ n) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero]; positivity
  have hMarkov := meas_ge_le_lintegral_div (μ := P) hV'm.aemeasurable hε ENNReal.ofReal_ne_top
  -- expectation
  set L : (Fin r → Fin N) → ℝ≥0∞ := fun I => ∫⁻ Z, ENNReal.ofReal (k I Z) ∂P with hL
  have hint : ∫⁻ Z, V' Z ∂P ≤ (∑ I ∈ T, L I) ^ n := by
    have e1 : ∫⁻ Z, V' Z ∂P = ∑ f : Fin n → (Fin r → Fin N),
        if good f then ∏ b, L (f b) else 0 := by
      simp only [V']
      rw [lintegral_finsetSum]
      · refine Finset.sum_congr rfl (fun f _ => ?_)
        by_cases h : good f
        · simp only [h, ite_true]
          rw [lintegral_prod_indep μ Finset.univ (fun b => sup (f b))
            (fun b _ c _ hbc => h.2 b c hbc) (fun b Z => ENNReal.ofReal (k (f b) Z))
            (fun b => (hkm _).ennreal_ofReal)]
          intro b Z Z' hZ
          simp only [k]
          congr 2
          funext a
          exact hZ _ (by simp [sup])
        · simp [h]
      · intro f _
        by_cases h : good f
        · simp only [h, ite_true]
          exact Finset.measurable_prod _ (fun b _ => (hkm _).ennreal_ofReal)
        · simp only [h, ite_false]; exact measurable_const
    rw [e1]
    calc ∑ f : Fin n → (Fin r → Fin N), (if good f then ∏ b, L (f b) else 0)
        ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin n => T), ∏ b, L (f b) := by
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset
          intro f hf
          rw [Finset.mem_filter] at hf
          rw [Fintype.mem_piFinset]; exact hf.2.1
      _ = (∑ I ∈ T, L I) ^ n := by
          rw [← Finset.prod_univ_sum (fun _ : Fin n => T) (fun _ I => L I)]
          simp
  calc P _ ≤ P {Z | ENNReal.ofReal ((u / 2) ^ n) ≤ V' Z} := hmeas
    _ ≤ (∫⁻ Z, V' Z ∂P) / ENNReal.ofReal ((u / 2) ^ n) := hMarkov
    _ ≤ (∑ I ∈ T, L I) ^ n / ENNReal.ofReal ((u / 2) ^ n) := by gcongr
    _ = _ := ennreal_div_pow_eq _ u hu n


end CoulombCutoff
