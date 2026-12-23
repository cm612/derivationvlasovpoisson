module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Wasserstein distance and the Fournier-Guillin estimate (infrastructure I7)

Realises the external result used in rev3 Remark 9 (L789-800): Fournier-Guillin [FG, Theorem 1]
at time zero; node B.I7.7. Neither the Wasserstein distance nor this estimate is in Mathlib.

Lean form:
* `wasserstein1 μ ν` is the Kantorovich-Rubinstein form of the Wasserstein-1 distance on a
  metric space, `sup_g (∫ g dμ - ∫ g dν)` over bounded `1`-Lipschitz `g : α → ℝ`, valued in
  `ℝ≥0∞` (for probability measures the integrals are never junk; the supremum over bounded
  Lipschitz functions equals the one over all Lipschitz functions by truncation, and equals the
  transport cost by Kantorovich-Rubinstein duality; the dual form is taken as the definition);
* `empiricalMeasure Z = N⁻¹ ∑_i δ_{Z i}`;
* `fournierGuillin_W1`: for `d = 6`, `p = 1`, `q > 1`, `q ≠ 6/5`: `E W₁(μ_N, μ) ≤ C M_q^{1/q}
  (N^{-1/6} + N^{-(q-1)/q})`, `M_q = ∫ |z|^q dμ`, the case `p < d/2` of [FG, Theorem 1] (for
  `p = 1`, `d = 6`; the exponent `d/(d-p)` of the exceptional `q` is `6/5`).

Differs from the paper: [FG, Theorem 1] is stated for `ℝ^d` with the Euclidean norm; here `Phase`
carries the product (max) norm, so `C` changes by a dimensional factor; the expectation is a
lower integral in `ℝ≥0∞`; the case `q = 6/5` is excluded as in [FG].

Main declarations: `wasserstein1`, `empiricalMeasure`, `fournierGuillin_W1`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Wasserstein-1 distance of two measures on a metric space, in Kantorovich-Rubinstein
form: the supremum over bounded `1`-Lipschitz `g` of `∫ g dμ - ∫ g dν`, in `ℝ≥0∞` (B.I7.7). -/
noncomputable def wasserstein1 {α : Type*} [MetricSpace α] [MeasurableSpace α] (μ ν : Measure α) :
    ENNReal :=
  ⨆ g : {g : α → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C},
    ENNReal.ofReal (∫ x, g.1 x ∂μ - ∫ x, g.1 x ∂ν)

/-- The empirical measure `N⁻¹ ∑_i δ_{Z i}` of a configuration (B.I7.7). -/
noncomputable def empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ} (Z : Fin N → α) :
    Measure α :=
  (N : ENNReal)⁻¹ • ∑ i, Measure.dirac (Z i)



/-- The coordinate `j = (a, i)` of a phase point: `x_i` for `a = 0`, `v_i` for `a = 1`. -/
noncomputable def fgCoord (z : Phase) (j : Fin 2 × Fin 3) : ℝ :=
  (![z.1, z.2] j.1).ofLp j.2

/-- The component of a phase point, indexed by `Fin 2`. -/
lemma norm_vec_le_phase (z : Phase) (a : Fin 2) : ‖(![z.1, z.2] a)‖ ≤ ‖z‖ := by
  fin_cases a
  · simpa using norm_fst_le z
  · simpa using norm_snd_le z

/-- Each coordinate of a phase point is bounded by its norm. -/
lemma fgCoord_abs_le (z : Phase) (j : Fin 2 × Fin 3) : |fgCoord z j| ≤ ‖z‖ := by
  unfold fgCoord
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans (norm_vec_le_phase z j.1)

/-- A Euclidean vector in `ℝ³` whose coordinates are bounded by `s` has norm at most `3 s`. -/
lemma norm_le_three_of_coord (x : EuclideanSpace ℝ (Fin 3)) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ i, |x.ofLp i| ≤ s) : ‖x‖ ≤ 3 * s := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e0 : (x.ofLp 0) ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg (x.ofLp 0), sq_abs (x.ofLp 0)]
  have e1 : (x.ofLp 1) ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg (x.ofLp 1), sq_abs (x.ofLp 1)]
  have e2 : (x.ofLp 2) ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg (x.ofLp 2), sq_abs (x.ofLp 2)]
  nlinarith

/-- Two phase points whose coordinates differ by at most `s` are at distance at most `3 s`. -/
lemma dist_le_three_of_coord (z w : Phase) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ j, |fgCoord z j - fgCoord w j| ≤ s) : dist z w ≤ 3 * s := by
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [dist_eq_norm]
    apply norm_le_three_of_coord _ s hs
    intro i
    have := h (0, i)
    simpa [fgCoord] using this
  · rw [dist_eq_norm]
    apply norm_le_three_of_coord _ s hs
    intro i
    have := h (1, i)
    simpa [fgCoord] using this

/-- The phase point whose coordinate `j` is `s * k j`. -/
noncomputable def fgPt (s : ℝ) (k : Fin 2 × Fin 3 → ℤ) : Phase :=
  (WithLp.toLp 2 (fun i : Fin 3 => s * (k (0, i) : ℝ)),
    WithLp.toLp 2 (fun i : Fin 3 => s * (k (1, i) : ℝ)))

/-- Coordinates of `fgPt`. -/
lemma fgCoord_fgPt (s : ℝ) (k : Fin 2 × Fin 3 → ℤ) (j : Fin 2 × Fin 3) :
    fgCoord (fgPt s k) j = s * (k j : ℝ) := by
  obtain ⟨a, i⟩ := j
  fin_cases a <;> simp [fgCoord, fgPt]

/-- The side `2 S / 2^l` of the level-`l` cells in the ball of radius `S`. -/
noncomputable def fgScale (S : ℝ) (l : ℕ) : ℝ := 2 * S / 2 ^ l

/-- The level-`l` label of `z`: the floor of its coordinates at the finest scale `fgScale S L`,
divided by `2^(L-l)` (integer division). Cells at level `l` are the fibres of this map. -/
noncomputable def fgQ (S : ℝ) (L l : ℕ) (z : Phase) : Fin 2 × Fin 3 → ℤ :=
  fun j => ⌊fgCoord z j / fgScale S L⌋ / 2 ^ (L - l)

/-- The labels at level `l` of points of the ball of radius `S`: `Ico (-2^l) (2^l)` in each
of the `6` coordinates. -/
noncomputable def fgLat (l : ℕ) : Finset (Fin 2 × Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Ico (-(2:ℤ) ^ l) ((2:ℤ) ^ l))

/-- The cell of level `l` with label `k`. -/
noncomputable def fgCell (S : ℝ) (L l : ℕ) (k : Fin 2 × Fin 3 → ℤ) : Set Phase :=
  fgQ S L l ⁻¹' {k}

/-- The scale relation `fgScale S l = 2^(L-l) * fgScale S L` for `l ≤ L`. -/
lemma fgScale_eq (S : ℝ) {L l : ℕ} (hl : l ≤ L) :
    fgScale S l = (2:ℝ) ^ (L - l) * fgScale S L := by
  have h2 : (2:ℝ) ^ L = 2 ^ (L - l) * 2 ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  unfold fgScale
  rw [h2]
  field_simp

/-- The scale is positive for `S > 0`. -/
lemma fgScale_pos {S : ℝ} (hS : 0 < S) (l : ℕ) : 0 < fgScale S l := by
  unfold fgScale; positivity

/-- Cell bounds: at level `l ≤ L`, the coordinates of `z` lie in the half-open cell
`[s_l q, s_l (q+1))` of side `s_l = fgScale S l`, where `q = fgQ S L l z`. -/
lemma fgQ_bounds (S : ℝ) (hS : 0 < S) {L l : ℕ} (hl : l ≤ L) (z : Phase)
    (j : Fin 2 × Fin 3) :
    fgScale S l * (fgQ S L l z j : ℝ) ≤ fgCoord z j ∧
      fgCoord z j < fgScale S l * ((fgQ S L l z j : ℝ) + 1) := by
  have hsL : 0 < fgScale S L := fgScale_pos hS L
  have hd0 : (0:ℤ) < 2 ^ (L - l) := by positivity
  have hdR : ((2:ℤ) ^ (L - l) : ℝ) = (2:ℝ) ^ (L - l) := by push_cast; rfl
  set x := fgCoord z j with hx
  set M := ⌊x / fgScale S L⌋ with hM
  have h1 : 2 ^ (L - l) * (M / 2 ^ (L - l)) ≤ M := Int.mul_ediv_self_le hd0.ne'
  have h2 : M < 2 ^ (L - l) * (M / 2 ^ (L - l)) + 2 ^ (L - l) := Int.lt_mul_ediv_self_add hd0
  have h2' : M + 1 ≤ 2 ^ (L - l) * (M / 2 ^ (L - l)) + 2 ^ (L - l) := Int.add_one_le_of_lt h2
  have r1 : ((2:ℝ) ^ (L - l)) * ((M / 2 ^ (L - l) : ℤ) : ℝ) ≤ (M : ℝ) := by
    rw [← hdR]; exact_mod_cast h1
  have r2 : (M : ℝ) ≤ x / fgScale S L := Int.floor_le _
  have r3 : x / fgScale S L < (M : ℝ) + 1 := Int.lt_floor_add_one _
  have r4 : (M : ℝ) + 1 ≤ ((2:ℝ) ^ (L - l)) * ((M / 2 ^ (L - l) : ℤ) : ℝ) + (2:ℝ) ^ (L - l) := by
    rw [← hdR]; exact_mod_cast h2'
  have hq : fgQ S L l z j = M / 2 ^ (L - l) := rfl
  rw [hq, fgScale_eq S hl]
  set q : ℝ := ((M / 2 ^ (L - l) : ℤ) : ℝ) with hqdef
  set d : ℝ := (2:ℝ) ^ (L - l) with hd
  have hdpos : 0 < d := by positivity
  have hxe : x = (x / fgScale S L) * fgScale S L := by field_simp
  constructor
  · have : d * q ≤ x / fgScale S L := le_trans r1 r2
    calc d * fgScale S L * q = (d * q) * fgScale S L := by ring
      _ ≤ (x / fgScale S L) * fgScale S L := mul_le_mul_of_nonneg_right this hsL.le
      _ = x := hxe.symm
  · have : x / fgScale S L < (d * q + d) := by linarith
    calc x = (x / fgScale S L) * fgScale S L := hxe
      _ < (d * q + d) * fgScale S L := mul_lt_mul_of_pos_right this hsL
      _ = d * fgScale S L * (q + 1) := by ring

/-- Nesting: the level-`l` label is half the level-`(l+1)` label, for `l + 1 ≤ L`. -/
lemma fgQ_nest (S : ℝ) {L l : ℕ} (hl : l + 1 ≤ L) (z : Phase) :
    fgQ S L l z = fun j => fgQ S L (l + 1) z j / 2 := by
  funext j
  unfold fgQ
  have e : L - l = (L - (l + 1)) + 1 := by omega
  rw [e, pow_succ, Int.ediv_ediv]
  have hpos : (0:ℤ) < 2 ^ (L - (l + 1)) := by positivity
  simp [not_lt.mpr hpos.le]

/-- Points of the ball of radius `S` have level-`l` labels in `fgLat l`. -/
lemma fgQ_mem (S : ℝ) (hS : 0 < S) {L l : ℕ} (hl : l ≤ L) {z : Phase} (hz : ‖z‖ ≤ S) :
    fgQ S L l z ∈ fgLat l := by
  unfold fgLat
  rw [Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Ico]
  obtain ⟨b1, b2⟩ := fgQ_bounds S hS hl z j
  have hc := fgCoord_abs_le z j
  have hcS : |fgCoord z j| ≤ S := hc.trans hz
  have hab := abs_le.mp hcS
  have hsl : 0 < fgScale S l := fgScale_pos hS l
  have hkey : fgScale S l * (2:ℝ) ^ l = 2 * S := by
    unfold fgScale; field_simp
  have ht1 : (1:ℤ) ≤ (2:ℤ) ^ l := one_le_pow₀ (by norm_num)
  have htR : ((2:ℤ) ^ l : ℝ) = (2:ℝ) ^ l := by push_cast; rfl
  set q := fgQ S L l z j with hqdef
  -- upper bound: 2 q ≤ 2^l
  have hu : (2 * q : ℝ) ≤ (2:ℝ) ^ l := by
    have h3 : fgScale S l * (2 * (q:ℝ)) ≤ fgScale S l * (2:ℝ) ^ l := by
      nlinarith [hkey, b1, hab.2]
    exact le_of_mul_le_mul_left h3 hsl
  -- lower bound: -2^l < 2 (q+1)
  have hl' : -((2:ℝ) ^ l) < 2 * ((q:ℝ) + 1) := by
    have h4 : fgScale S l * (-((2:ℝ) ^ l)) < fgScale S l * (2 * ((q:ℝ) + 1)) := by
      nlinarith [hkey, b2, hab.1]
    exact lt_of_mul_lt_mul_left h4 hsl.le
  have hu' : 2 * q ≤ (2:ℤ) ^ l := by exact_mod_cast hu
  have hl'' : -((2:ℤ) ^ l) < 2 * (q + 1) := by exact_mod_cast hl'
  constructor <;> omega

/-- The label map at level `l` is measurable. -/
lemma fgQ_measurable (S : ℝ) (L l : ℕ) : Measurable (fgQ S L l) := by
  unfold fgQ
  refine Measurable.of_eval (fun j => ?_)
  have hc : Measurable (fun z : Phase => fgCoord z j) := by
    unfold fgCoord
    fun_prop
  have hf : Measurable (fun z : Phase => ⌊fgCoord z j / fgScale S L⌋) :=
    Int.measurable_floor.comp (hc.div_const _)
  exact (measurable_of_countable (fun m : ℤ => m / 2 ^ (L - l))).comp hf

/-- The telescoping approximations: `fgH g S L 0 = 0` and `fgH g S L (l+1) z = g (c_l z)`,
where `c_l z` is the corner of the level-`l` cell of `z`. Plan: paper Step 1. -/
noncomputable def fgH (g : Phase → ℝ) (S : ℝ) (L : ℕ) : ℕ → Phase → ℝ
  | 0 => fun _ => 0
  | l + 1 => fun z => g (fgPt (fgScale S l) (fgQ S L l z))

/-- The increment `Φ_l(k)` of `fgH` on the level-`l` cell with label `k`. -/
noncomputable def fgPhi (g : Phase → ℝ) (S : ℝ) (l : ℕ) (k : Fin 2 × Fin 3 → ℤ) : ℝ :=
  g (fgPt (fgScale S l) k) -
    (if l = 0 then 0 else g (fgPt (fgScale S (l - 1)) (fun j => k j / 2)))

/-- The increment of `fgH` is constant on level-`l` cells: `fgH (l+1) z - fgH l z = Φ_l (fgQ l z)`
for `l ≤ L`. -/
lemma fgH_succ_sub (g : Phase → ℝ) (S : ℝ) {L l : ℕ} (hl : l ≤ L) (z : Phase) :
    fgH g S L (l + 1) z - fgH g S L l z = fgPhi g S l (fgQ S L l z) := by
  cases l with
  | zero => simp [fgH, fgPhi]
  | succ l' =>
    have hn := fgQ_nest S (L := L) (l := l') hl z
    simp only [fgH, fgPhi, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hn]

/-- Lipschitz bound for `g` (1-Lipschitz). -/
lemma lip_abs_le {g : Phase → ℝ} (hg : LipschitzWith 1 g) (a b : Phase) :
    |g a - g b| ≤ dist a b := by
  have h := hg.dist_le_mul a b
  rw [Real.dist_eq] at h
  simpa using h

/-- A point of the ball and its level-`l` corner are at distance at most `3 s_l`. -/
lemma dist_corner_le (S : ℝ) (hS : 0 < S) {L l : ℕ} (hl : l ≤ L) (z : Phase) :
    dist z (fgPt (fgScale S l) (fgQ S L l z)) ≤ 3 * fgScale S l := by
  apply dist_le_three_of_coord _ _ _ (fgScale_pos hS l).le
  intro j
  rw [fgCoord_fgPt]
  obtain ⟨b1, b2⟩ := fgQ_bounds S hS hl z j
  rw [abs_le]
  constructor <;> linarith

/-- The telescoping increments are bounded by `9 s_l` on the ball of radius `S`. -/
lemma fgH_succ_abs_le (g : Phase → ℝ) (hg : LipschitzWith 1 g) (hg0 : g 0 = 0) (S : ℝ)
    (hS : 0 < S) {L l : ℕ} (hl : l ≤ L) {z : Phase} (hz : ‖z‖ ≤ S) :
    |fgH g S L (l + 1) z - fgH g S L l z| ≤ 9 * fgScale S l := by
  rw [fgH_succ_sub g S hl z]
  unfold fgPhi
  cases l with
  | zero =>
    simp only [ite_true, sub_zero]
    have h1 : |g (fgPt (fgScale S 0) (fgQ S L 0 z))| ≤
        dist (fgPt (fgScale S 0) (fgQ S L 0 z)) 0 := by
      have := lip_abs_le hg (fgPt (fgScale S 0) (fgQ S L 0 z)) 0
      rwa [hg0, sub_zero] at this
    have h2 := dist_corner_le S hS (Nat.zero_le L) z
    have h3 : dist z 0 ≤ S := by rw [dist_zero_right]; exact hz
    have h4 : dist (fgPt (fgScale S 0) (fgQ S L 0 z)) 0 ≤
        dist (fgPt (fgScale S 0) (fgQ S L 0 z)) z + dist z 0 := dist_triangle _ _ _
    rw [dist_comm] at h2
    have hs0 : fgScale S 0 = 2 * S := by simp [fgScale]
    rw [hs0] at h1 h2 h4 ⊢
    linarith [h1, h2, h3, h4]
  | succ l' =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have h1 := lip_abs_le hg (fgPt (fgScale S (l' + 1)) (fgQ S L (l' + 1) z))
      (fgPt (fgScale S l') (fun j => fgQ S L (l' + 1) z j / 2))
    have hn := fgQ_nest S (L := L) (l := l') (by omega) z
    have h2 := dist_corner_le S hS (show l' + 1 ≤ L by omega) z
    have h3 := dist_corner_le S hS (show l' ≤ L by omega) z
    rw [hn] at h3
    have hsc : fgScale S l' = 2 * fgScale S (l' + 1) := by
      unfold fgScale; rw [pow_succ]; field_simp
    have h4 := dist_triangle (fgPt (fgScale S (l' + 1)) (fgQ S L (l' + 1) z)) z
      (fgPt (fgScale S l') (fun j => fgQ S L (l' + 1) z j / 2))
    rw [dist_comm] at h2
    linarith [h1, h2, h3, h4, hsc]

/-- A function bounded by `C` on a measurable set `A` is integrable on `A` (finite measure). -/
lemma integrableOn_of_abs_le {f : Phase → ℝ} (hf : Measurable f) (ν : Measure Phase)
    [IsFiniteMeasure ν] {A : Set Phase} (hA : MeasurableSet A) (C : ℝ)
    (h : ∀ z ∈ A, |f z| ≤ C) : IntegrableOn f A ν := by
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' hA).mpr (Filter.Eventually.of_forall (fun z hz => ?_))
  rw [Real.norm_eq_abs]
  exact h z hz

/-- Integral of a function of a finite-valued map over a measurable set: the sum over the
labels of the values times the masses of the cells. -/
lemma cell_integral {κ : Type*} [DecidableEq κ] (ν : Measure Phase) [IsFiniteMeasure ν]
    {A : Set Phase} (hA : MeasurableSet A) {F : Phase → κ} (hF : ∀ k, MeasurableSet (F ⁻¹' {k}))
    (Λ : Finset κ) (hcov : ∀ z ∈ A, F z ∈ Λ) (φ : κ → ℝ) :
    ∫ z in A, φ (F z) ∂ν = ∑ k ∈ Λ, φ k * ν.real (A ∩ F ⁻¹' {k}) := by
  have hU : A = ⋃ k ∈ Λ, A ∩ F ⁻¹' {k} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro hz; exact ⟨F z, hcov z hz, hz, rfl⟩
    · rintro ⟨k, _, hz, _⟩; exact hz
  have hmeas : ∀ k ∈ Λ, MeasurableSet (A ∩ F ⁻¹' {k}) := fun k _ => hA.inter (hF k)
  have hdisj : (↑Λ : Set κ).Pairwise (Function.onFun Disjoint fun k => A ∩ F ⁻¹' {k}) := by
    intro k _ k' _ hkk'
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨_, hz⟩ ⟨_, hz'⟩
    apply hkk'
    have h1 : F z = k := hz
    have h2 : F z = k' := hz'
    exact h1.symm.trans h2
  have hint : ∀ k ∈ Λ, IntegrableOn (fun z => φ (F z)) (A ∩ F ⁻¹' {k}) ν := by
    intro k hk
    refine IntegrableOn.congr_fun (f := fun _ => φ k) ?_ ?_ (hmeas k hk)
    · exact integrableOn_const
    · intro z hz
      have h1 : F z = k := hz.2
      show φ k = φ (F z)
      rw [h1]
  calc ∫ z in A, φ (F z) ∂ν = ∫ z in ⋃ k ∈ Λ, A ∩ F ⁻¹' {k}, φ (F z) ∂ν := by rw [← hU]
    _ = ∑ k ∈ Λ, ∫ z in A ∩ F ⁻¹' {k}, φ (F z) ∂ν :=
        integral_biUnion_finset Λ hmeas hdisj hint
    _ = ∑ k ∈ Λ, φ k * ν.real (A ∩ F ⁻¹' {k}) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hcongr : ∫ z in A ∩ F ⁻¹' {k}, φ (F z) ∂ν = ∫ z in A ∩ F ⁻¹' {k}, φ k ∂ν :=
          setIntegral_congr_fun (hmeas k hk) (fun z hz => by
            have h1 : F z = k := hz.2
            show φ (F z) = φ k
            rw [h1])
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Shell telescoping bound** (paper Step 1). For a `1`-Lipschitz `g` with `g 0 = 0`, a
measurable `A ⊆ closedBall 0 S`, finite measures `P`, `Q` and `L : ℕ`, with `s_l = fgScale S l`:
`|∫_A g dP - ∫_A g dQ| ≤ 3 s_L (P A + Q A) + ∑_{l ≤ L} 9 s_l ∑_{k ∈ Λ_l} |(P - Q)(A ∩ cell)|`.
Differs from the paper's chaining by the product norm (constants only). -/
theorem fg_shell_bound (g : Phase → ℝ) (hg : LipschitzWith 1 g) (hg0 : g 0 = 0) (S : ℝ)
    (hS : 0 < S) (P Q : Measure Phase) [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set Phase}
    (hA : MeasurableSet A) (hAS : A ⊆ Metric.closedBall (0 : Phase) S) (L : ℕ) :
    |(∫ z in A, g z ∂P) - ∫ z in A, g z ∂Q| ≤
      3 * fgScale S L * (P.real A + Q.real A) +
        ∑ l ∈ Finset.range (L + 1), 9 * fgScale S l *
          ∑ k ∈ fgLat l, |P.real (A ∩ fgCell S L l k) - Q.real (A ∩ fgCell S L l k)| := by
  have hnorm : ∀ z ∈ A, ‖z‖ ≤ S := fun z hz => by
    have := hAS hz
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hgm : Measurable g := hg.continuous.measurable
  have hid : ∀ z, g z = (g z - fgH g S L (L + 1) z) +
      ∑ l ∈ Finset.range (L + 1), (fgH g S L (l + 1) z - fgH g S L l z) := by
    intro z
    have hs : ∑ l ∈ Finset.range (L + 1), (fgH g S L (l + 1) z - fgH g S L l z) =
        fgH g S L (L + 1) z := by
      rw [Finset.sum_range_sub (fun l => fgH g S L l z) (L + 1)]
      have h0 : fgH g S L 0 z = 0 := rfl
      rw [h0, sub_zero]
    rw [hs]; ring
  have hHm : ∀ l, Measurable (fgH g S L l) := by
    intro l
    cases l with
    | zero => exact measurable_const
    | succ l =>
      exact hgm.comp ((measurable_of_countable (fgPt (fgScale S l))).comp (fgQ_measurable S L l))
  have hdiff : ∀ z ∈ A, |g z - fgH g S L (L + 1) z| ≤ 3 * fgScale S L := by
    intro z hz
    have h := lip_abs_le hg z (fgPt (fgScale S L) (fgQ S L L z))
    have h2 := dist_corner_le S hS (le_refl L) z
    exact h.trans h2
  have hstep : ∀ l, l ≤ L → ∀ z ∈ A,
      |fgH g S L (l + 1) z - fgH g S L l z| ≤ 9 * fgScale S l := fun l hl z hz =>
    fgH_succ_abs_le g hg hg0 S hS hl (hnorm z hz)
  have hR : ∀ (ν : Measure Phase) [IsFiniteMeasure ν],
      ∫ z in A, g z ∂ν = (∫ z in A, (g z - fgH g S L (L + 1) z) ∂ν) +
        ∑ l ∈ Finset.range (L + 1), ∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂ν := by
    intro ν _
    have h1 : IntegrableOn (fun z => g z - fgH g S L (L + 1) z) A ν :=
      integrableOn_of_abs_le ((hgm).sub (hHm (L + 1))) ν hA (3 * fgScale S L) hdiff
    have h2 : ∀ l ∈ Finset.range (L + 1),
        IntegrableOn (fun z => fgH g S L (l + 1) z - fgH g S L l z) A ν := by
      intro l hl
      have hl' : l ≤ L := by
        have := Finset.mem_range.mp hl; omega
      exact integrableOn_of_abs_le ((hHm (l + 1)).sub (hHm l)) ν hA (9 * fgScale S l)
        (fun z hz => hstep l hl' z hz)
    have h3 : IntegrableOn (fun z => ∑ l ∈ Finset.range (L + 1),
        (fgH g S L (l + 1) z - fgH g S L l z)) A ν :=
      integrable_finsetSum _ h2
    calc ∫ z in A, g z ∂ν
        = ∫ z in A, ((g z - fgH g S L (L + 1) z) +
            ∑ l ∈ Finset.range (L + 1), (fgH g S L (l + 1) z - fgH g S L l z)) ∂ν :=
          setIntegral_congr_fun hA (fun z _ => hid z)
      _ = (∫ z in A, (g z - fgH g S L (L + 1) z) ∂ν) +
            ∫ z in A, ∑ l ∈ Finset.range (L + 1), (fgH g S L (l + 1) z - fgH g S L l z) ∂ν :=
          integral_add h1 h3
      _ = _ := by
          rw [integral_finsetSum _ h2]
  have hrem : ∀ (ν : Measure Phase) [IsFiniteMeasure ν],
      |∫ z in A, (g z - fgH g S L (L + 1) z) ∂ν| ≤ 3 * fgScale S L * ν.real A := by
    intro ν _
    have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := A)
      (f := fun z => g z - fgH g S L (L + 1) z) (C := 3 * fgScale S L) (measure_lt_top ν A)
      (fun z hz => by rw [Real.norm_eq_abs]; exact hdiff z hz)
    rwa [Real.norm_eq_abs] at this
  have hlev : ∀ (ν : Measure Phase) [IsFiniteMeasure ν] (l : ℕ), l ≤ L →
      ∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂ν =
        ∑ k ∈ fgLat l, fgPhi g S l k * ν.real (A ∩ fgCell S L l k) := by
    intro ν _ l hl
    rw [setIntegral_congr_fun hA (fun z _ => fgH_succ_sub g S hl z)]
    exact cell_integral ν hA (fun k => fgQ_measurable S L l (measurableSet_singleton k))
      (fgLat l) (fun z hz => fgQ_mem S hS hl (hnorm z hz)) (fgPhi g S l)
  have hPhi : ∀ l, l ≤ L → ∀ k ∈ fgLat l, A ∩ fgCell S L l k |>.Nonempty →
      |fgPhi g S l k| ≤ 9 * fgScale S l := by
    intro l hl k _ hne
    obtain ⟨z, hzA, hzc⟩ := hne
    have hfq : fgQ S L l z = k := hzc
    have h1 := hstep l hl z hzA
    rw [fgH_succ_sub g S hl z, hfq] at h1
    exact h1
  have key : ∫ z in A, g z ∂P - ∫ z in A, g z ∂Q =
      ((∫ z in A, (g z - fgH g S L (L + 1) z) ∂P) - ∫ z in A, (g z - fgH g S L (L + 1) z) ∂Q) +
        ∑ l ∈ Finset.range (L + 1), ∑ k ∈ fgLat l, fgPhi g S l k *
          (P.real (A ∩ fgCell S L l k) - Q.real (A ∩ fgCell S L l k)) := by
    rw [hR P, hR Q]
    have hsum : ∀ l ∈ Finset.range (L + 1),
        (∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂P) -
          (∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂Q) =
        ∑ k ∈ fgLat l, fgPhi g S l k *
          (P.real (A ∩ fgCell S L l k) - Q.real (A ∩ fgCell S L l k)) := by
      intro l hl
      have hl' : l ≤ L := by
        have := Finset.mem_range.mp hl; omega
      rw [hlev P l hl', hlev Q l hl', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    have hS2 := Finset.sum_congr rfl hsum
    have hS3 : ∑ l ∈ Finset.range (L + 1), ((∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂P) -
        (∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂Q)) =
        (∑ l ∈ Finset.range (L + 1), ∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂P) -
        ∑ l ∈ Finset.range (L + 1), ∫ z in A, (fgH g S L (l + 1) z - fgH g S L l z) ∂Q :=
      Finset.sum_sub_distrib _ _
    linarith [hS2, hS3]
  rw [key]
  have hA1 := abs_add_le
    ((∫ z in A, (g z - fgH g S L (L + 1) z) ∂P) - ∫ z in A, (g z - fgH g S L (L + 1) z) ∂Q)
    (∑ l ∈ Finset.range (L + 1), ∑ k ∈ fgLat l, fgPhi g S l k *
          (P.real (A ∩ fgCell S L l k) - Q.real (A ∩ fgCell S L l k)))
  have hrd : |(∫ z in A, (g z - fgH g S L (L + 1) z) ∂P) -
      ∫ z in A, (g z - fgH g S L (L + 1) z) ∂Q| ≤
      3 * fgScale S L * (P.real A + Q.real A) := by
    have e1 := abs_sub (∫ z in A, (g z - fgH g S L (L + 1) z) ∂P)
      (∫ z in A, (g z - fgH g S L (L + 1) z) ∂Q)
    linarith [hrem P, hrem Q, e1]
  have hlvl : |∑ l ∈ Finset.range (L + 1), ∑ k ∈ fgLat l, fgPhi g S l k *
          (P.real (A ∩ fgCell S L l k) - Q.real (A ∩ fgCell S L l k))| ≤
      ∑ l ∈ Finset.range (L + 1), 9 * fgScale S l *
          ∑ k ∈ fgLat l, |P.real (A ∩ fgCell S L l k) - Q.real (A ∩ fgCell S L l k)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l hl => ?_))
    have hl' : l ≤ L := by
      have := Finset.mem_range.mp hl; omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [abs_mul]
    by_cases hne : (A ∩ fgCell S L l k).Nonempty
    · exact mul_le_mul_of_nonneg_right (hPhi l hl' k hk hne) (abs_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  linarith [hA1, hrd, hlvl]

/-- The masses of disjoint cells contained in `A` add up to at most `ν(A)`. -/
lemma sum_cell_real_le {κ : Type*} [DecidableEq κ] (ν : Measure Phase) [IsFiniteMeasure ν]
    {A : Set Phase} (hA : MeasurableSet A) {F : Phase → κ} (hF : ∀ k, MeasurableSet (F ⁻¹' {k}))
    (Λ : Finset κ) :
    ∑ k ∈ Λ, ν.real (A ∩ F ⁻¹' {k}) ≤ ν.real A := by
  have hdisj : Set.PairwiseDisjoint (↑Λ : Set κ) (fun k => A ∩ F ⁻¹' {k}) := by
    intro k _ k' _ hkk'
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨_, hz⟩ ⟨_, hz'⟩
    apply hkk'
    have h1 : F z = k := hz
    have h2 : F z = k' := hz'
    exact h1.symm.trans h2
  rw [← measureReal_biUnion_finset hdisj (fun k _ => hA.inter (hF k))]
  refine measureReal_mono ?_ (measure_ne_top ν A)
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨k, _, hz⟩ := hz
  exact hz.1

/-- Cauchy-Schwarz for square roots: `∑ √(x_k) ≤ √(|Λ| ∑ x_k)` for `x_k ≥ 0`. -/
lemma sum_sqrt_le_sqrt_card {κ : Type*} (Λ : Finset κ) (x : κ → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∑ k ∈ Λ, Real.sqrt (x k) ≤ Real.sqrt (Λ.card * ∑ k ∈ Λ, x k) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Λ (fun _ => (1:ℝ)) (fun k => Real.sqrt (x k))
  simp only [one_mul, one_pow, Real.sq_sqrt (hx _), Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h0 : 0 ≤ ∑ k ∈ Λ, Real.sqrt (x k) := Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _)
  have h1 : 0 ≤ (Λ.card : ℝ) * ∑ k ∈ Λ, x k :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun k _ => hx k))
  exact (Real.le_sqrt h0 h1).mpr (by simpa using h)

/-- `∑_{l ≤ n} 4^l ≤ (4/3) 4^n`. -/
lemma sum_four_pow_le (n : ℕ) : ∑ l ∈ Finset.range (n + 1), (4:ℝ) ^ l ≤ (4 / 3) * 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : (4:ℝ) ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [this]
    have h4 : (0:ℝ) ≤ 4 ^ n := by positivity
    nlinarith

/-- The scale identity `fgScale S l * 2^(3 l) = 2 S 4^l`. -/
lemma fgScale_mul_pow_three (S : ℝ) (l : ℕ) :
    fgScale S l * (2:ℝ) ^ (3 * l) = 2 * S * 4 ^ l := by
  unfold fgScale
  have h1 : (2:ℝ) ^ (3 * l) = 2 ^ l * 4 ^ l := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; ring
  rw [h1]
  have hpos : (0:ℝ) < 2 ^ l := by positivity
  field_simp

/-- **Core of the per-shell bound** (paper Step 4), in the variables `t = a^(1/6)`, `u = N^(1/6)`:
either `L = 0` (when `t u ≤ 1`) or `L` with `2^L ≤ t u < 2^(L+1)`. -/
lemma shell_core (S t u : ℝ) (hS : 0 < S) (ht : 0 < t) (hu : 1 ≤ u) (B : ℕ → ℝ)
    (hB1 : ∀ l, B l ≤ 2 * t ^ 6) (hB2 : ∀ l, B l ≤ 8 * 2 ^ (3 * l) * (t ^ 3 / u ^ 3)) :
    ∃ L : ℕ, 3 * fgScale S L * (2 * t ^ 6) +
      ∑ l ∈ Finset.range (L + 1), 9 * fgScale S l * B l ≤ 216 * (S * t ^ 5 / u) := by
  have hu0 : 0 < u := by linarith
  have ht5 : 0 < t ^ 5 := by positivity
  rcases le_or_gt (t * u) 1 with htu | htu
  · refine ⟨0, ?_⟩
    rw [Finset.sum_range_one]
    have hs0 : fgScale S 0 = 2 * S := by simp [fgScale]
    rw [hs0]
    have hle : t ^ 6 ≤ t ^ 5 / u := by
      rw [le_div_iff₀ hu0]
      have := mul_le_of_le_one_right ht5.le htu
      nlinarith
    have hB := hB1 0
    have h9 : 9 * (2 * S) * B 0 ≤ 9 * (2 * S) * (2 * t ^ 6) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h10 : S * t ^ 6 ≤ S * t ^ 5 / u := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hle hS.le
    have hpos : 0 ≤ S * t ^ 5 / u := by positivity
    linarith [h9, h10, hpos]
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := t * u) (y := 2) (by linarith) (by norm_num)
    refine ⟨n, ?_⟩
    have hT1 : 3 * fgScale S n * (2 * t ^ 6) ≤ 24 * (S * t ^ 5 / u) := by
      have h2n : (0:ℝ) < 2 ^ n := by positivity
      have e : 3 * fgScale S n * (2 * t ^ 6) = 12 * S * t ^ 6 / 2 ^ n := by
        unfold fgScale; ring
      rw [e, div_le_iff₀ h2n]
      have h3 : t * u ≤ 2 * 2 ^ n := by
        have : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
        linarith
      have h4 : t ^ 5 * (t * u) ≤ t ^ 5 * (2 * 2 ^ n) := mul_le_mul_of_nonneg_left h3 ht5.le
      have h5 : 12 * S * (t ^ 5 * (t * u)) ≤ 12 * S * (t ^ 5 * (2 * 2 ^ n)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have e2 : 24 * (S * t ^ 5 / u) * 2 ^ n = 12 * S * (t ^ 5 * (2 * 2 ^ n)) / u := by
        field_simp; ring
      rw [e2, le_div_iff₀ hu0]
      have e3 : 12 * S * t ^ 6 = 12 * S * (t ^ 5 * t) := by ring
      rw [e3]
      have e4 : 12 * S * (t ^ 5 * t) * u = 12 * S * (t ^ 5 * (t * u)) := by ring
      rw [e4]
      exact h5
    have hT2 : ∑ l ∈ Finset.range (n + 1), 9 * fgScale S l * B l ≤
        144 * S * (t ^ 3 / u ^ 3) * ∑ l ∈ Finset.range (n + 1), (4:ℝ) ^ l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun l _ => ?_)
      have hB := hB2 l
      have hcoef : 0 ≤ 9 * fgScale S l := by have := fgScale_pos hS l; positivity
      have h5 : 9 * fgScale S l * B l ≤ 9 * fgScale S l * (8 * 2 ^ (3 * l) * (t ^ 3 / u ^ 3)) :=
        mul_le_mul_of_nonneg_left hB hcoef
      have h6 : 9 * fgScale S l * (8 * 2 ^ (3 * l) * (t ^ 3 / u ^ 3)) =
          144 * S * (t ^ 3 / u ^ 3) * 4 ^ l := by
        have := fgScale_mul_pow_three S l
        have e : 9 * fgScale S l * (8 * 2 ^ (3 * l) * (t ^ 3 / u ^ 3)) =
            72 * (fgScale S l * 2 ^ (3 * l)) * (t ^ 3 / u ^ 3) := by ring
        rw [e, this]; ring
      linarith
    have hfour := sum_four_pow_le n
    have hT3 : 144 * S * (t ^ 3 / u ^ 3) * ∑ l ∈ Finset.range (n + 1), (4:ℝ) ^ l ≤
        192 * (S * t ^ 5 / u) := by
      have hc : 0 ≤ 144 * S * (t ^ 3 / u ^ 3) := by positivity
      have h7 : (4:ℝ) ^ n ≤ (t * u) ^ 2 := by
        have h2n : (2:ℝ) ^ n ≤ t * u := hn1
        have : (4:ℝ) ^ n = ((2:ℝ) ^ n) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [this]
        exact pow_le_pow_left₀ (by positivity) h2n 2
      have h8 : ∑ l ∈ Finset.range (n + 1), (4:ℝ) ^ l ≤ (4 / 3) * (t * u) ^ 2 := by
        nlinarith [hfour, h7]
      have h9 := mul_le_mul_of_nonneg_left h8 hc
      have e : 144 * S * (t ^ 3 / u ^ 3) * ((4 / 3) * (t * u) ^ 2) = 192 * (S * t ^ 5 / u) := by
        field_simp
        ring
      linarith [h9, e]
    linarith [hT1, hT2, hT3]

/-- **Per-shell bound** (paper Step 4): for `a ≥ 0`, `N ≥ 1` and a level `L` depending only on
`a` and `N`, the expected shell contribution is at most `216 S a^(5/6) N^(-1/6)`. -/
lemma shell_analytic (S a N : ℝ) (hS : 0 < S) (ha : 0 ≤ a) (hN : 1 ≤ N) :
    ∃ L : ℕ, 3 * fgScale S L * (2 * a) +
      ∑ l ∈ Finset.range (L + 1), 9 * fgScale S l *
        min (2 * a) (8 * 2 ^ (3 * l) * Real.sqrt (a / N)) ≤
      216 * (S * a ^ (5 / 6 : ℝ) * N ^ (-(1 / 6 : ℝ))) := by
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = a ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = N ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht_def]; exact Real.rpow_nonneg ha _
  have hu1 : 1 ≤ u := by
    rw [hu_def]; exact Real.one_le_rpow hN (by norm_num)
  have hu0 : 0 < u := by linarith
  have hat : a = t ^ 6 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hNu : N = u ^ 6 := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have ha56 : a ^ (5 / 6 : ℝ) = t ^ 5 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hNm : N ^ (-(1 / 6 : ℝ)) = u⁻¹ := by
    rw [Real.rpow_neg hN0, ← hu_def]
  have hsq : Real.sqrt (a / N) = t ^ 3 / u ^ 3 := by
    have : a / N = (t ^ 3 / u ^ 3) ^ 2 := by
      rw [hat, hNu]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rcases ht0.eq_or_lt with h0 | ht_pos
  · -- a = 0: every term vanishes
    have ha0 : a = 0 := by rw [hat, ← h0]; norm_num
    refine ⟨0, ?_⟩
    subst ha0
    simp [Real.zero_rpow]
  · obtain ⟨L, hL⟩ := shell_core S t u hS ht_pos hu1
      (fun l => min (2 * a) (8 * 2 ^ (3 * l) * Real.sqrt (a / N)))
      (fun l => (min_le_left _ _).trans (le_of_eq (by rw [hat])))
      (fun l => (min_le_right _ _).trans (le_of_eq (by rw [hsq])))
    refine ⟨L, ?_⟩
    have e1 : 3 * fgScale S L * (2 * a) = 3 * fgScale S L * (2 * t ^ 6) := by rw [hat]
    rw [e1]
    refine le_trans hL (le_of_eq ?_)
    rw [ha56, hNm, div_eq_mul_inv]

/-- Geometric sum bound for the shell sum, in the form needed for the Fournier-Guillin
exponents: for `x = N^(1/q)` with `2^n ≤ x < 2^(n+1)`, `r = 2^θ`, `θ = 1 - 5q/6 ≠ 0`:
`N^(-1/6) ∑_{i ≤ n} r^i ≤ K (N^(-1/6) + N^(-(q-1)/q))` with the explicit constant
`K = |r/(r-1)| + |1/(1-r)|`. -/
lemma geom_shell_bound (q θ N : ℝ) (hq : 1 < q) (hθ : θ = 1 - 5 * q / 6) (hθ0 : θ ≠ 0)
    (hN : 1 ≤ N) (n : ℕ) (hn1 : (2:ℝ) ^ n ≤ N ^ (1 / q)) :
    N ^ (-(1 / 6 : ℝ)) * ∑ i ∈ Finset.range (n + 1), ((2:ℝ) ^ θ) ^ i ≤
      (|(2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1)| + |1 / (1 - (2:ℝ) ^ θ)|) *
        (N ^ (-(1 / 6 : ℝ)) + N ^ (-((q - 1) / q))) := by
  have hN0 : 0 < N := by linarith
  have hq0 : 0 < q := by linarith
  have hNp : 0 ≤ N ^ (-(1 / 6 : ℝ)) := by positivity
  have hA : 0 ≤ N ^ (-((q - 1) / q)) := by positivity
  have hpow : ∀ m : ℕ, ((2:ℝ) ^ θ) ^ m = ((2:ℝ) ^ m) ^ θ := by
    intro m
    rw [← Real.rpow_natCast ((2:ℝ) ^ θ) m, ← Real.rpow_natCast (2:ℝ) m,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · -- θ < 0: the geometric sum is bounded by 1/(1-r)
    have hr1 : (2:ℝ) ^ θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    have hr0 : 0 < (2:ℝ) ^ θ := by positivity
    have hG : ∑ i ∈ Finset.range (n + 1), ((2:ℝ) ^ θ) ^ i ≤ 1 / (1 - (2:ℝ) ^ θ) := by
      have h1 := geom_sum_mul ((2:ℝ) ^ θ) (n + 1)
      rw [le_div_iff₀ (by linarith)]
      have : 0 ≤ ((2:ℝ) ^ θ) ^ (n + 1) := by positivity
      nlinarith
    have h1r : 1 / (1 - (2:ℝ) ^ θ) ≤ |1 / (1 - (2:ℝ) ^ θ)| := le_abs_self _
    have hterm : N ^ (-(1 / 6 : ℝ)) * ∑ i ∈ Finset.range (n + 1), ((2:ℝ) ^ θ) ^ i ≤
        N ^ (-(1 / 6 : ℝ)) * |1 / (1 - (2:ℝ) ^ θ)| :=
      (mul_le_mul_of_nonneg_left hG hNp).trans (mul_le_mul_of_nonneg_left h1r hNp)
    refine hterm.trans ?_
    have e2 : 0 ≤ |(2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1)| := abs_nonneg _
    have e3 : 0 ≤ |1 / (1 - (2:ℝ) ^ θ)| := abs_nonneg _
    nlinarith [mul_nonneg e2 hNp, mul_nonneg e2 hA, mul_nonneg e3 hA]
  · -- θ > 0: the geometric sum is bounded by r^(n+1)/(r-1)
    have hr1 : 1 < (2:ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hpos
    have hr0 : 0 < (2:ℝ) ^ θ := by positivity
    have hG : ∑ i ∈ Finset.range (n + 1), ((2:ℝ) ^ θ) ^ i ≤
        ((2:ℝ) ^ θ) ^ (n + 1) / ((2:ℝ) ^ θ - 1) := by
      have h1 := geom_sum_mul ((2:ℝ) ^ θ) (n + 1)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hle : (2:ℝ) ^ (n + 1) ≤ 2 * N ^ (1 / q) := by
      rw [pow_succ]; linarith
    have hbound : ((2:ℝ) ^ θ) ^ (n + 1) ≤ (2:ℝ) ^ θ * N ^ (θ / q) := by
      calc ((2:ℝ) ^ θ) ^ (n + 1) = ((2:ℝ) ^ (n + 1)) ^ θ := hpow (n + 1)
        _ ≤ (2 * N ^ (1 / q)) ^ θ :=
            Real.rpow_le_rpow (by positivity) hle hpos.le
        _ = (2:ℝ) ^ θ * (N ^ (1 / q)) ^ θ := Real.mul_rpow (by norm_num) (by positivity)
        _ = (2:ℝ) ^ θ * N ^ (θ / q) := by
            rw [← Real.rpow_mul hN0.le]; congr 2; ring
    have hexp : N ^ (θ / q) * N ^ (-(1 / 6 : ℝ)) = N ^ (-((q - 1) / q)) := by
      rw [← Real.rpow_add hN0]
      congr 1
      rw [hθ]; field_simp; ring
    have hGN : N ^ (-(1 / 6 : ℝ)) * ∑ i ∈ Finset.range (n + 1), ((2:ℝ) ^ θ) ^ i ≤
        (2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1) * N ^ (-((q - 1) / q)) := by
      have h3 : N ^ (-(1 / 6 : ℝ)) * (((2:ℝ) ^ θ) ^ (n + 1) / ((2:ℝ) ^ θ - 1)) ≤
          N ^ (-(1 / 6 : ℝ)) * ((2:ℝ) ^ θ * N ^ (θ / q) / ((2:ℝ) ^ θ - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hNp
        exact div_le_div_of_nonneg_right hbound (by linarith)
      calc N ^ (-(1 / 6 : ℝ)) * ∑ i ∈ Finset.range (n + 1), ((2:ℝ) ^ θ) ^ i
          ≤ N ^ (-(1 / 6 : ℝ)) * (((2:ℝ) ^ θ) ^ (n + 1) / ((2:ℝ) ^ θ - 1)) :=
            mul_le_mul_of_nonneg_left hG hNp
        _ ≤ N ^ (-(1 / 6 : ℝ)) * ((2:ℝ) ^ θ * N ^ (θ / q) / ((2:ℝ) ^ θ - 1)) := h3
        _ = (2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1) * N ^ (-((q - 1) / q)) := by
          rw [← hexp]; ring
    refine hGN.trans ?_
    have e1 : (2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1) ≤ |(2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1)| := le_abs_self _
    have e2 : 0 ≤ |1 / (1 - (2:ℝ) ^ θ)| := abs_nonneg _
    have e3 : 0 ≤ |(2:ℝ) ^ θ / ((2:ℝ) ^ θ - 1)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right e1 hA, mul_nonneg e2 hNp, mul_nonneg e2 hA,
      mul_nonneg e3 hNp]


open ProbabilityTheory

/-- The `i`-th marginal of the product measure is `μ`: integrals of `f (ω i)` are integrals
of `f`. -/
lemma integral_pi_eval_fg {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (f : Phase → ℝ)
    (hfm : Measurable f) (i : Fin N) :
    ∫ ω, f (ω i) ∂(Measure.pi fun _ : Fin N => μ) = ∫ z, f z ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) i
  calc ∫ ω, f (ω i) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ z, f z ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin N => μ)) :=
        (integral_map (measurable_pi_apply i).aemeasurable hfm.aestronglyMeasurable).symm
    _ = ∫ z, f z ∂μ := by rw [hmp.map_eq]

/-- Integrability of `f (ω i)` under the product measure, from integrability of `f`. -/
lemma integrable_pi_eval_fg {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    {f : Phase → ℝ} (hf : Integrable f μ) (i : Fin N) :
    Integrable (fun ω : Fin N → Phase => f (ω i)) (Measure.pi fun _ : Fin N => μ) := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) i
  exact hmp.integrable_comp_of_integrable hf

/-- The mean of the empirical average of `f` under i.i.d. sampling is `∫ f dμ`. -/
lemma integral_emp_fun {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (f : Phase → ℝ) (hfm : Measurable f) (hf : Integrable f μ) :
    ∫ Z, (N : ℝ)⁻¹ * ∑ i, f (Z i) ∂(Measure.pi fun _ : Fin N => μ) = ∫ z, f z ∂μ := by
  rw [integral_const_mul, integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun i _ => integral_pi_eval_fg μ f hfm i)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN' : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp
  · intro i _
    exact integrable_pi_eval_fg μ hf i

/-- The pointwise inequality behind the variance bound: `|x| ≤ (x^2/t + t)/2` for `t > 0`. -/
lemma abs_le_sq_div_add (x t : ℝ) (ht : 0 < t) : |x| ≤ (x ^ 2 / t + t) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h : 0 ≤ (|x| - t) ^ 2 := sq_nonneg _
  have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have : |x| * 2 * t ≤ (x ^ 2 + t ^ 2) := by nlinarith [h, hx]
  have h2 : |x| * 2 ≤ x ^ 2 / t + t := by
    rw [div_add' _ _ _ ht.ne', le_div_iff₀ ht]
    nlinarith
  linarith

/-- Mean absolute deviation of a square-integrable random variable is at most its standard
deviation: `E |X - E X| ≤ sqrt (Var X)` (Cauchy-Schwarz, through `|x| ≤ (x²/t + t)/2`). -/
lemma integral_abs_sub_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (X : Ω → ℝ) (hX : MemLp X 2 ν) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂ν| ∂ν ≤ Real.sqrt (variance X ν) := by
  set m := ∫ ω, X ω ∂ν with hm
  have hX1 : Integrable X ν := hX.integrable one_le_two
  have hX2 : Integrable (fun ω => X ω ^ 2) ν := hX.integrable_sq
  have hV : variance X ν = (∫ ω, (X ^ 2) ω ∂ν) - m ^ 2 := variance_eq_sub hX
  have hsq : ∫ ω, (X ω - m) ^ 2 ∂ν = variance X ν := by
    have e : (fun ω => (X ω - m) ^ 2) = fun ω => (X ω ^ 2 - 2 * m * X ω) + m ^ 2 := by
      funext ω; ring
    have hA : Integrable (fun ω => X ω ^ 2 - 2 * m * X ω) ν :=
      hX2.sub (hX1.const_mul (2 * m))
    rw [e, integral_add hA (integrable_const _), integral_sub hX2 (hX1.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul]
    rw [hV, ← hm]
    simp only [Pi.pow_apply]
    ring
  have hint_abs : Integrable (fun ω => |X ω - m|) ν := by
    have : Integrable (fun ω => X ω - m) ν := hX1.sub (integrable_const _)
    exact this.abs
  have hsqI : Integrable (fun ω => (X ω - m) ^ 2) ν :=
    (hX.sub (memLp_const m)).integrable_sq
  have key : ∀ t : ℝ, 0 < t → ∫ ω, |X ω - m| ∂ν ≤ (variance X ν / t + t) / 2 := by
    intro t ht
    have hint2 : Integrable (fun ω => ((X ω - m) ^ 2 / t + t) / 2) ν :=
      ((hsqI.div_const t).add (integrable_const t)).div_const 2
    calc ∫ ω, |X ω - m| ∂ν ≤ ∫ ω, ((X ω - m) ^ 2 / t + t) / 2 ∂ν :=
          integral_mono hint_abs hint2 (fun ω => abs_le_sq_div_add _ t ht)
      _ = (variance X ν / t + t) / 2 := by
          rw [integral_div, integral_add (hsqI.div_const t) (integrable_const t),
            integral_div, integral_const, hsq]
          simp
  have hV0 : 0 ≤ variance X ν := variance_nonneg _ _
  rcases hV0.eq_or_lt with hz | hpos
  · rw [← hz, Real.sqrt_zero]
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    have h := key ε hε
    rw [← hz, zero_div, zero_add] at h
    linarith
  · have hs : 0 < Real.sqrt (variance X ν) := Real.sqrt_pos.mpr hpos
    have h := key _ hs
    have h1 : variance X ν / Real.sqrt (variance X ν) = Real.sqrt (variance X ν) := by
      rw [div_eq_iff hs.ne']
      exact (Real.mul_self_sqrt hV0).symm
    rw [h1] at h
    have : (Real.sqrt (variance X ν) + Real.sqrt (variance X ν)) / 2 =
        Real.sqrt (variance X ν) := by ring
    linarith [this]

/-- The indicator of a measurable set is square integrable (bounded measurable). -/
lemma memLp_two_indicator_one {μ : Measure Phase} [IsProbabilityMeasure μ] {B : Set Phase}
    (hB : MeasurableSet B) : MemLp (B.indicator (1 : Phase → ℝ)) 2 μ := by
  refine MemLp.of_bound (measurable_const.indicator hB).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall (fun z => ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ B <;> simp [Set.indicator, hz]

/-- The square of an indicator is the indicator. -/
lemma indicator_one_sq (B : Set Phase) :
    (B.indicator (1 : Phase → ℝ)) ^ 2 = B.indicator 1 := by
  funext z
  by_cases hz : z ∈ B <;> simp [Set.indicator, hz]

/-- The variance of an indicator is at most its mean. -/
lemma variance_indicator_le {μ : Measure Phase} [IsProbabilityMeasure μ] {B : Set Phase}
    (hB : MeasurableSet B) : variance (B.indicator (1 : Phase → ℝ)) μ ≤ μ.real B := by
  rw [variance_eq_sub (memLp_two_indicator_one hB)]
  have h1 : (∫ z, ((B.indicator (1 : Phase → ℝ)) ^ 2) z ∂μ) = μ.real B := by
    rw [indicator_one_sq, integral_indicator_one hB]
  have h2 : (∫ z, B.indicator (1 : Phase → ℝ) z ∂μ) = μ.real B := integral_indicator_one hB
  rw [h1, h2]
  nlinarith [sq_nonneg (μ.real B)]

/-- The mean of the sum of the indicators under the product measure is `N μ(B)`. -/
lemma integral_sum_indicator_pi {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    {B : Set Phase} (hB : MeasurableSet B) :
    ∫ ω, ∑ i : Fin N, B.indicator (1 : Phase → ℝ) (ω i) ∂(Measure.pi fun _ : Fin N => μ) =
      (N : ℝ) * μ.real B := by
  have hmeas : Measurable (B.indicator (1 : Phase → ℝ)) := measurable_const.indicator hB
  have h1 : ∀ i : Fin N, ∫ ω : Fin N → Phase, B.indicator (1 : Phase → ℝ) (ω i)
      ∂(Measure.pi fun _ : Fin N => μ) = μ.real B := fun i => by
    rw [integral_pi_eval_fg μ _ hmeas i, integral_indicator_one hB]
  rw [integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro i _
    exact integrable_pi_eval_fg μ ((integrable_const (1:ℝ)).indicator hB) i

/-- The variance of the sum of the indicators under the product measure is at most `N μ(B)`. -/
lemma variance_sum_indicator_pi {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    {B : Set Phase} (hB : MeasurableSet B) :
    variance (fun ω : Fin N → Phase => ∑ i : Fin N, B.indicator (1 : Phase → ℝ) (ω i))
      (Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) * μ.real B := by
  have h := variance_sum_pi (ι := Fin N) (Ω := fun _ : Fin N => Phase)
    (μ := fun _ : Fin N => μ) (X := fun _ : Fin N => B.indicator (1 : Phase → ℝ))
    (fun _ => memLp_two_indicator_one hB)
  have hfun : (fun ω : Fin N → Phase => ∑ i : Fin N, B.indicator (1 : Phase → ℝ) (ω i)) =
      ∑ i : Fin N, (fun ω : Fin N → Phase => B.indicator (1 : Phase → ℝ) (ω i)) := by
    funext ω
    rw [Finset.sum_apply]
  rw [hfun, h]
  refine (Finset.sum_le_sum (fun i _ => variance_indicator_le (μ := μ) hB)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Mean absolute deviation of an empirical mass** (paper Step 2 (P3)): for a probability
measure `μ`, a measurable `B`, and `N ≥ 1` i.i.d. samples,
`E |N⁻¹ ∑ i, 1_B (Z i) - μ(B)| ≤ sqrt (μ(B) / N)`. -/
lemma integral_emp_absdev_le_sqrt {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] {B : Set Phase} (hB : MeasurableSet B) :
    ∫ Z : Fin N → Phase, |(N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) - μ.real B|
      ∂(Measure.pi fun _ : Fin N => μ) ≤ Real.sqrt (μ.real B / N) := by
  set P := Measure.pi fun _ : Fin N => μ with hP
  set Y : (Fin N → Phase) → ℝ := fun ω => ∑ i : Fin N, B.indicator (1 : Phase → ℝ) (ω i)
    with hY
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hmeasInd : Measurable (B.indicator (1 : Phase → ℝ)) := measurable_const.indicator hB
  have hYm : Measurable Y :=
    Finset.measurable_sum _ (fun i _ => hmeasInd.comp (measurable_pi_apply i))
  have hb : ∀ ω, |Y ω| ≤ (N : ℝ) := fun ω => by
    calc |Y ω| ≤ ∑ i : Fin N, |B.indicator (1 : Phase → ℝ) (ω i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
          by_cases h : ω i ∈ B <;> simp [Set.indicator, h])
      _ = (N : ℝ) := by simp
  have hYmem : MemLp Y 2 P := by
    refine MemLp.of_bound hYm.aestronglyMeasurable (N : ℝ)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    exact hb ω
  have hmean : ∫ ω, Y ω ∂P = (N : ℝ) * μ.real B := integral_sum_indicator_pi μ hB
  have hpt : ∀ Z : Fin N → Phase,
      |(N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) - μ.real B| =
        (N : ℝ)⁻¹ * |Y Z - ∫ ω, Y ω ∂P| := by
    intro Z
    rw [hmean, hY]
    simp only
    have : (N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) - μ.real B =
        (N : ℝ)⁻¹ * ((∑ i, B.indicator (1 : Phase → ℝ) (Z i)) - (N : ℝ) * μ.real B) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hdev := integral_abs_sub_le_sqrt_variance P Y hYmem
  have hvar := variance_sum_indicator_pi (N := N) μ hB
  have hV : variance Y P ≤ (N : ℝ) * μ.real B := hvar
  have hsq : (Real.sqrt (variance Y P)) ≤ Real.sqrt ((N : ℝ) * μ.real B) :=
    Real.sqrt_le_sqrt hV
  have hsd : (N : ℝ)⁻¹ * ∫ ω, |Y ω - ∫ ω', Y ω' ∂P| ∂P ≤
      (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) * μ.real B) := by
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hNpos.le)
    exact hdev.trans hsq
  have hfin : (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) * μ.real B) ≤ Real.sqrt (μ.real B / N) := by
    have hp : 0 ≤ μ.real B := measureReal_nonneg
    rw [show (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) * μ.real B) =
        Real.sqrt ((N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * μ.real B)) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hNpos.le)]]
    apply Real.sqrt_le_sqrt
    field_simp
    rfl
  exact hsd.trans hfin

/-- **Crude mean absolute deviation** (paper Step 2 (P2)):
`E |N⁻¹ ∑ i, 1_B (Z i) - μ(B)| ≤ 2 μ(B)`. -/
lemma integral_emp_absdev_le_two {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] {B : Set Phase} (hB : MeasurableSet B) :
    ∫ Z : Fin N → Phase, |(N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) - μ.real B|
      ∂(Measure.pi fun _ : Fin N => μ) ≤ 2 * μ.real B := by
  set P := Measure.pi fun _ : Fin N => μ with hP
  set E : (Fin N → Phase) → ℝ := fun Z => (N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i)
    with hE
  have hmeasInd : Measurable (B.indicator (1 : Phase → ℝ)) := measurable_const.indicator hB
  have hint : Integrable E P := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ (fun i _ =>
      integrable_pi_eval_fg μ ((integrable_const (1:ℝ)).indicator hB) i)
  have hp : 0 ≤ μ.real B := measureReal_nonneg
  have hE0 : ∀ Z, 0 ≤ E Z := fun Z => by
    refine mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg (fun i _ => ?_))
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hpt : ∀ Z, |E Z - μ.real B| ≤ E Z + μ.real B := fun Z => by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hE0 Z]
  have hab : Integrable (fun Z => |E Z - μ.real B|) P :=
    (hint.sub (integrable_const _)).abs
  have hEint : ∫ Z, E Z ∂P = μ.real B := by
    simp only [hE]
    rw [integral_emp_fun hN μ _ hmeasInd ((integrable_const (1:ℝ)).indicator hB),
      integral_indicator_one hB]
  calc ∫ Z, |E Z - μ.real B| ∂P ≤ ∫ Z, (E Z + μ.real B) ∂P :=
        integral_mono hab (hint.add (integrable_const _)) hpt
    _ = 2 * μ.real B := by
        rw [integral_add hint (integrable_const _), hEint, integral_const]
        simp only [probReal_univ, smul_eq_mul]
        ring

/-- Integral against the empirical measure `N⁻¹ ∑ δ_{Z i}` is the empirical average. -/
lemma integral_empiricalMeasure {N : ℕ} (Z : Fin N → Phase) (f : Phase → ℝ) :
    ∫ z, f z ∂(empiricalMeasure Z) = (N : ℝ)⁻¹ * ∑ i, f (Z i) := by
  unfold empiricalMeasure
  rw [integral_smul_measure, integral_finsetSum_measure]
  · rw [Finset.sum_congr rfl (fun i _ => integral_dirac f (Z i)), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]
  · intro i _
    exact integrable_dirac (by simp)

/-- Integrability of any real function against the empirical measure of `N ≥ 1` points. -/
lemma integrable_empiricalMeasure {N : ℕ} (hN : 1 ≤ N) (Z : Fin N → Phase) (f : Phase → ℝ) :
    Integrable f (empiricalMeasure Z) := by
  unfold empiricalMeasure
  refine Integrable.smul_measure ?_ ?_
  · exact integrable_finsetSum_measure.2 (fun i _ => integrable_dirac (by simp))
  · exact ENNReal.inv_ne_top.2 (by exact_mod_cast (show N ≠ 0 by omega))

/-- The empirical measure of `N ≥ 1` points has total mass one. -/
lemma empiricalMeasure_univ {N : ℕ} (hN : 1 ≤ N) (Z : Fin N → Phase) :
    empiricalMeasure Z Set.univ = 1 := by
  have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  unfold empiricalMeasure
  rw [smul_apply, FunLike.coe_sum]
  simp only [Finset.sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hN0 hNt

/-- The empirical measure is a probability measure for `N ≥ 1`. -/
lemma empiricalMeasure_isProb {N : ℕ} (hN : 1 ≤ N) (Z : Fin N → Phase) :
    IsProbabilityMeasure (empiricalMeasure Z) :=
  ⟨empiricalMeasure_univ hN Z⟩

/-- The real mass of a measurable set under the empirical measure is the empirical frequency. -/
lemma empiricalMeasure_real_eq {N : ℕ} (Z : Fin N → Phase) {B : Set Phase}
    (hB : MeasurableSet B) :
    (empiricalMeasure Z).real B = (N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) := by
  rw [← integral_indicator_one hB, integral_empiricalMeasure]

/-- Integrability of the empirical frequency of a measurable set, under i.i.d. sampling. -/
lemma integrable_emp_real {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {B : Set Phase}
    (hB : MeasurableSet B) :
    Integrable (fun Z : Fin N → Phase => (empiricalMeasure Z).real B)
      (Measure.pi fun _ : Fin N => μ) := by
  have hf : Integrable (B.indicator (1 : Phase → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have heq : (fun Z : Fin N → Phase => (empiricalMeasure Z).real B) =
      fun Z => (N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) := by
    funext Z
    exact empiricalMeasure_real_eq Z hB
  rw [heq]
  exact ((integrable_finsetSum _ (fun i _ => integrable_pi_eval_fg μ hf i)).const_mul _)

/-- The expectation of the empirical frequency of `B` is `μ(B)`. -/
lemma integral_emp_real {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {B : Set Phase} (hB : MeasurableSet B) :
    ∫ Z : Fin N → Phase, (empiricalMeasure Z).real B ∂(Measure.pi fun _ : Fin N => μ) =
      μ.real B := by
  have heq : (fun Z : Fin N → Phase => (empiricalMeasure Z).real B) =
      fun Z => (N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) := by
    funext Z
    exact empiricalMeasure_real_eq Z hB
  rw [heq, integral_emp_fun hN μ (B.indicator (1 : Phase → ℝ))
    ((measurable_const).indicator hB) ((integrable_const (1 : ℝ)).indicator hB),
    integral_indicator_one hB]

/-- The empirical frequency of a measurable set is bounded by one. -/
lemma empiricalMeasure_real_le_one {N : ℕ} (hN : 1 ≤ N) (Z : Fin N → Phase) {B : Set Phase}
    (hB : MeasurableSet B) : (empiricalMeasure Z).real B ≤ 1 := by
  rw [empiricalMeasure_real_eq Z hB]
  have hsum : ∑ i, B.indicator (1 : Phase → ℝ) (Z i) ≤ N := by
    calc ∑ i, B.indicator (1 : Phase → ℝ) (Z i) ≤ ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          by_cases h : Z i ∈ B <;> simp [Set.indicator, h]
      _ = N := by simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc (N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hN0.ne'

/-- The absolute deviation of the empirical frequency from `μ(B)` is integrable. -/
lemma integrable_absdev_emp {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    {B : Set Phase} (hB : MeasurableSet B) :
    Integrable (fun Z : Fin N → Phase => |(empiricalMeasure Z).real B - μ.real B|)
      (Measure.pi fun _ : Fin N => μ) :=
  ((integrable_emp_real (N := N) μ hB).sub (integrable_const _)).abs

/-- Expected absolute deviation of the empirical frequency: at most `min(2 μ(B), sqrt(μ(B)/N))`. -/
lemma integral_absdev_emp_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {B : Set Phase} (hB : MeasurableSet B) :
    ∫ Z : Fin N → Phase, |(empiricalMeasure Z).real B - μ.real B| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ min (2 * μ.real B) (Real.sqrt (μ.real B / N)) := by
  have heq : (fun Z : Fin N → Phase => |(empiricalMeasure Z).real B - μ.real B|) =
      fun Z => |(N : ℝ)⁻¹ * ∑ i, B.indicator (1 : Phase → ℝ) (Z i) - μ.real B| := by
    funext Z
    rw [empiricalMeasure_real_eq Z hB]
  rw [heq]
  exact le_min (integral_emp_absdev_le_two hN μ hB) (integral_emp_absdev_le_sqrt hN μ hB)

/-- The labels at level `l` are `(8 * 2^(3l))^2` in number. -/
lemma card_fgLat (l : ℕ) : ((fgLat l).card : ℝ) = (8 * 2 ^ (3 * l)) ^ 2 := by
  unfold fgLat
  rw [Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  have h1 : ((2:ℤ) ^ l - -(2:ℤ) ^ l).toNat = 2 * 2 ^ l := by
    have : (2:ℤ) ^ l - -(2:ℤ) ^ l = ((2 * 2 ^ l : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [h1]
  push_cast
  ring

/-- The `m`-th dyadic shell around `0`: `closedBall 0 R` for `m = 0`, and
`closedBall 0 (R 2^(m+1)) \ closedBall 0 (R 2^m)` for `m + 1`. -/
noncomputable def fgShell (R : ℝ) : ℕ → Set Phase
  | 0 => Metric.closedBall 0 R
  | m + 1 => Metric.closedBall 0 (R * 2 ^ (m + 1)) \ Metric.closedBall 0 (R * 2 ^ m)

/-- Cells of the dyadic grids are measurable. -/
lemma fgCell_measurable (S : ℝ) (L l : ℕ) (k : Fin 2 × Fin 3 → ℤ) :
    MeasurableSet (fgCell S L l k) :=
  fgQ_measurable S L l (measurableSet_singleton k)

/-- The dyadic shells are measurable. -/
lemma fgShell_measurable (R : ℝ) (m : ℕ) : MeasurableSet (fgShell R m) := by
  cases m with
  | zero => exact measurableSet_closedBall
  | succ m => exact measurableSet_closedBall.diff measurableSet_closedBall

/-- The `m`-th dyadic shell lies in the ball of radius `R 2^m`. -/
lemma fgShell_sub (R : ℝ) (m : ℕ) : fgShell R m ⊆ Metric.closedBall 0 (R * 2 ^ m) := by
  cases m with
  | zero => intro z hz; rw [pow_zero, mul_one]; exact hz
  | succ m => exact fun z hz => hz.1

/-- The zeroth ball is the zeroth shell. -/
lemma fgBall_zero (R : ℝ) : Metric.closedBall (0 : Phase) (R * 2 ^ 0) = fgShell R 0 := by
  simp [fgShell]

/-- The ball of radius `R 2^(m+1)` is the ball of radius `R 2^m` together with the shell. -/
lemma fgBall_succ (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    Metric.closedBall (0 : Phase) (R * 2 ^ (n + 1)) =
      Metric.closedBall 0 (R * 2 ^ n) ∪ fgShell R (n + 1) := by
  have hsub : Metric.closedBall (0 : Phase) (R * 2 ^ n) ⊆
      Metric.closedBall 0 (R * 2 ^ (n + 1)) := by
    apply Metric.closedBall_subset_closedBall
    have : (0:ℝ) ≤ 2 ^ n := by positivity
    rw [pow_succ]
    nlinarith
  show _ = _ ∪ (Metric.closedBall (0 : Phase) (R * 2 ^ (n + 1)) \
    Metric.closedBall 0 (R * 2 ^ n))
  rw [Set.union_sdiff_cancel hsub]

/-- The shell `m + 1` is disjoint from the ball of radius `R 2^m`. -/
lemma fgBall_disjoint (R : ℝ) (n : ℕ) :
    Disjoint (Metric.closedBall (0 : Phase) (R * 2 ^ n)) (fgShell R (n + 1)) :=
  Set.disjoint_right.2 (fun _ hz hz' => hz.2 hz')

/-- Points of the shell `m + 1` have norm larger than `R 2^m`. -/
lemma fgShell_norm_gt {R : ℝ} {m : ℕ} {z : Phase} (hz : z ∈ fgShell R (m + 1)) :
    R * 2 ^ m < ‖z‖ := by
  have h := hz.2
  rw [mem_closedBall_zero_iff, not_le] at h
  exact h

/-- The shell term: the right-hand side of `fg_shell_bound` for the shell `A` at scale `S`, depth
`L`, with the empirical measure of the configuration `Z`. -/
noncomputable def shellTermG {N : ℕ} (μ : Measure Phase) (A : Set Phase) (S : ℝ) (L : ℕ)
    (Z : Fin N → Phase) : ℝ :=
  3 * fgScale S L * ((empiricalMeasure Z).real A + μ.real A) +
    ∑ l ∈ Finset.range (L + 1), 9 * fgScale S l *
      ∑ k ∈ fgLat l, |(empiricalMeasure Z).real (A ∩ fgCell S L l k) -
        μ.real (A ∩ fgCell S L l k)|

/-- The shell term is nonnegative. -/
lemma shellTermG_nonneg {N : ℕ} (μ : Measure Phase) (A : Set Phase) {S : ℝ} (hS : 0 < S)
    (L : ℕ) (Z : Fin N → Phase) : 0 ≤ shellTermG μ A S L Z := by
  unfold shellTermG
  have h1 : 0 ≤ (empiricalMeasure Z).real A := measureReal_nonneg
  have h2 : 0 ≤ μ.real A := measureReal_nonneg
  have hs : ∀ l, 0 < fgScale S l := fgScale_pos hS
  apply add_nonneg
  · exact mul_nonneg (by linarith [hs L]) (add_nonneg h1 h2)
  · exact Finset.sum_nonneg (fun l _ => mul_nonneg (by linarith [hs l])
      (Finset.sum_nonneg (fun k _ => abs_nonneg _)))

/-- The shell term is integrable under i.i.d. sampling. -/
lemma integrable_shellTermG {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {A : Set Phase}
    (hA : MeasurableSet A) (S : ℝ) (L : ℕ) :
    Integrable (shellTermG (N := N) μ A S L) (Measure.pi fun _ : Fin N => μ) := by
  unfold shellTermG
  refine (((integrable_emp_real (N := N) μ hA).add (integrable_const _)).const_mul _).add ?_
  refine integrable_finsetSum _ (fun l _ => ?_)
  refine (integrable_finsetSum _ (fun k _ => integrable_absdev_emp (N := N) μ
    (hA.inter (fgCell_measurable S L l k)))).const_mul _

/-- Sum over the level-`l` labels of the expected absolute deviations of the cell masses. -/
lemma level_sum_absdev_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {A : Set Phase} (hA : MeasurableSet A) (S : ℝ) (L l : ℕ) :
    ∑ k ∈ fgLat l, ∫ Z : Fin N → Phase,
        |(empiricalMeasure Z).real (A ∩ fgCell S L l k) - μ.real (A ∩ fgCell S L l k)|
          ∂(Measure.pi fun _ : Fin N => μ)
      ≤ min (2 * μ.real A) (8 * 2 ^ (3 * l) * Real.sqrt (μ.real A / N)) := by
  set x : (Fin 2 × Fin 3 → ℤ) → ℝ := fun k => μ.real (A ∩ fgCell S L l k) with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k => measureReal_nonneg
  have h1 : ∑ k ∈ fgLat l, ∫ Z : Fin N → Phase,
        |(empiricalMeasure Z).real (A ∩ fgCell S L l k) - μ.real (A ∩ fgCell S L l k)|
          ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∑ k ∈ fgLat l, min (2 * x k) (Real.sqrt (x k / N)) :=
    Finset.sum_le_sum (fun k _ =>
      integral_absdev_emp_le hN μ (hA.inter (fgCell_measurable S L l k)))
  have h2 : ∑ k ∈ fgLat l, min (2 * x k) (Real.sqrt (x k / N)) ≤
      min (∑ k ∈ fgLat l, 2 * x k) (∑ k ∈ fgLat l, Real.sqrt (x k / N)) :=
    le_min (Finset.sum_le_sum (fun k _ => min_le_left _ _))
      (Finset.sum_le_sum (fun k _ => min_le_right _ _))
  have hcell : ∑ k ∈ fgLat l, x k ≤ μ.real A :=
    sum_cell_real_le μ hA (fun k => fgCell_measurable S L l k) (fgLat l)
  have hS1 : ∑ k ∈ fgLat l, 2 * x k ≤ 2 * μ.real A := by
    rw [← Finset.mul_sum]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcs := sum_sqrt_le_sqrt_card (fgLat l) (fun k => x k / N)
    (fun k => div_nonneg (hx0 k) hN0)
  have hsumdiv : ∑ k ∈ fgLat l, x k / N ≤ μ.real A / N := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hcell hN0
  have hS2 : ∑ k ∈ fgLat l, Real.sqrt (x k / N) ≤ 8 * 2 ^ (3 * l) * Real.sqrt (μ.real A / N) := by
    refine hcs.trans ?_
    have hcard : ((fgLat l).card : ℝ) * ∑ k ∈ fgLat l, x k / N ≤
        (8 * 2 ^ (3 * l)) ^ 2 * (μ.real A / N) := by
      rw [← card_fgLat]
      exact mul_le_mul_of_nonneg_left hsumdiv (Nat.cast_nonneg _)
    refine (Real.sqrt_le_sqrt hcard).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact h1.trans (h2.trans (le_min ((min_le_left _ _).trans hS1) ((min_le_right _ _).trans hS2)))

/-- Expected shell term: at most `3 s_L (2 μ(A)) + ∑_l 9 s_l min(2 μ(A), 8 2^(3l) sqrt(μ(A)/N))`. -/
lemma integral_shellTermG_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {A : Set Phase} (hA : MeasurableSet A) {S : ℝ} (hS : 0 < S) (L : ℕ) :
    ∫ Z : Fin N → Phase, shellTermG (N := N) μ A S L Z ∂(Measure.pi fun _ : Fin N => μ) ≤
      3 * fgScale S L * (2 * μ.real A) +
        ∑ l ∈ Finset.range (L + 1), 9 * fgScale S l *
          min (2 * μ.real A) (8 * 2 ^ (3 * l) * Real.sqrt (μ.real A / N)) := by
  unfold shellTermG
  have hX : ∫ Z : Fin N → Phase, (empiricalMeasure Z).real A
      ∂(Measure.pi fun _ : Fin N => μ) = μ.real A := integral_emp_real hN μ hA
  have hI1 : Integrable (fun Z : Fin N → Phase =>
      3 * fgScale S L * ((empiricalMeasure Z).real A + μ.real A))
      (Measure.pi fun _ : Fin N => μ) :=
    ((integrable_emp_real (N := N) μ hA).add (integrable_const _)).const_mul _
  have hI2 : Integrable (fun Z : Fin N → Phase => ∑ l ∈ Finset.range (L + 1),
      9 * fgScale S l * ∑ k ∈ fgLat l, |(empiricalMeasure Z).real (A ∩ fgCell S L l k) -
        μ.real (A ∩ fgCell S L l k)|) (Measure.pi fun _ : Fin N => μ) := by
    refine integrable_finsetSum _ (fun l _ => ?_)
    exact (integrable_finsetSum _ (fun k _ => integrable_absdev_emp (N := N) μ
      (hA.inter (fgCell_measurable S L l k)))).const_mul _
  rw [integral_add hI1 hI2, integral_const_mul, integral_add
    ((integrable_emp_real (N := N) μ hA)) (integrable_const _), hX, integral_const,
    probReal_univ, one_smul]
  have hsum : ∀ l ∈ Finset.range (L + 1), ∫ Z : Fin N → Phase, 9 * fgScale S l *
      ∑ k ∈ fgLat l, |(empiricalMeasure Z).real (A ∩ fgCell S L l k) -
        μ.real (A ∩ fgCell S L l k)| ∂(Measure.pi fun _ : Fin N => μ)
      = 9 * fgScale S l * ∑ k ∈ fgLat l, ∫ Z : Fin N → Phase,
        |(empiricalMeasure Z).real (A ∩ fgCell S L l k) - μ.real (A ∩ fgCell S L l k)|
          ∂(Measure.pi fun _ : Fin N => μ) := by
    intro l _
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => integrable_absdev_emp (N := N) μ
      (hA.inter (fgCell_measurable S L l k)))]
  rw [integral_finsetSum _ (fun l _ => ((integrable_finsetSum _ (fun k _ =>
    integrable_absdev_emp (N := N) μ (hA.inter (fgCell_measurable S L l k)))).const_mul _)),
    Finset.sum_congr rfl hsum]
  apply add_le_add
  · apply le_of_eq
    ring
  · refine Finset.sum_le_sum (fun l _ => ?_)
    have hl := fgScale_pos hS l
    exact mul_le_mul_of_nonneg_left (level_sum_absdev_le hN μ hA S L l) (by linarith)

/-- For `ρ > 0`, `q > 1` and `‖z‖ > ρ`: `‖z‖ ≤ ρ^(1-q) ‖z‖^q`. -/
lemma le_rpow_mul_of_gt {ρ q x : ℝ} (hρ : 0 < ρ) (hq : 1 < q) (hx : ρ < x) :
    x ≤ ρ ^ (1 - q) * x ^ q := by
  have hx0 : 0 < x := hρ.trans hx
  have h1 : x ^ q * x ^ (1 - q) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h2 : x ^ (1 - q) ≤ ρ ^ (1 - q) := Real.rpow_le_rpow_of_nonpos hρ hx.le (by linarith)
  calc x = x ^ q * x ^ (1 - q) := h1.symm
    _ ≤ x ^ q * ρ ^ (1 - q) := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
    _ = ρ ^ (1 - q) * x ^ q := mul_comm _ _

/-- The integral of a Lipschitz function vanishing at `0` over the complement of a ball of radius
`ρ` is at most `ρ^(1-q)` times the `q`-th moment. -/
lemma abs_integral_compl_le (ν : Measure Phase) [IsFiniteMeasure ν] {g : Phase → ℝ}
    (hg : LipschitzWith 1 g) (hg0 : g 0 = 0) {ρ q : ℝ} (hρ : 0 < ρ) (hq : 1 < q)
    (hf : Integrable (fun z : Phase => ‖z‖ ^ q) ν) :
    |∫ z in (Metric.closedBall (0 : Phase) ρ)ᶜ, g z ∂ν| ≤
      ρ ^ (1 - q) * ∫ z, ‖z‖ ^ q ∂ν := by
  have hBm : MeasurableSet (Metric.closedBall (0 : Phase) ρ)ᶜ := measurableSet_closedBall.compl
  have hG : Integrable (fun z : Phase => ρ ^ (1 - q) * ‖z‖ ^ q) ν := hf.const_mul _
  have hpt : ∀ᵐ z ∂(ν.restrict (Metric.closedBall (0 : Phase) ρ)ᶜ),
      ‖g z‖ ≤ ρ ^ (1 - q) * ‖z‖ ^ q := by
    refine (ae_restrict_mem hBm).mono (fun z hz => ?_)
    have hz' : ρ < ‖z‖ := by
      have : ¬ ‖z‖ ≤ ρ := fun h => hz (mem_closedBall_zero_iff.2 h)
      exact lt_of_not_ge this
    rw [Real.norm_eq_abs]
    have hlip : |g z| ≤ ‖z‖ := by
      have := lip_abs_le hg z 0
      rw [hg0, sub_zero, dist_zero_right] at this
      exact this
    exact hlip.trans (le_rpow_mul_of_gt hρ hq hz')
  have hint := norm_integral_le_of_norm_le (hG.restrict) hpt
  have hnonneg : 0 ≤ᵐ[ν] fun z : Phase => ρ ^ (1 - q) * ‖z‖ ^ q :=
    ae_of_all _ (fun z =>
      mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h2 := setIntegral_le_integral (s := (Metric.closedBall (0 : Phase) ρ)ᶜ) hG hnonneg
  have h3 : ∫ z, ρ ^ (1 - q) * ‖z‖ ^ q ∂ν = ρ ^ (1 - q) * ∫ z, ‖z‖ ^ q ∂ν :=
    integral_const_mul _ _
  rw [Real.norm_eq_abs] at hint
  exact hint.trans (h2.trans_eq h3)

/-- The dyadic radii are positive. -/
lemma fgBall_pos {R : ℝ} (hR : 0 < R) (m : ℕ) : 0 < R * 2 ^ m :=
  mul_pos hR (pow_pos (by norm_num) m)

/-- A bounded measurable function is integrable for a finite measure. -/
lemma integrable_of_bdd {g : Phase → ℝ} (hgm : Measurable g) {C0 : ℝ} (hC0 : ∀ z, |g z| ≤ C0)
    (ν : Measure Phase) [IsFiniteMeasure ν] : Integrable g ν :=
  Integrable.of_bound hgm.aestronglyMeasurable C0
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hC0 z))

/-- Triangle inequality in the form used for the telescoping. -/
lemma abs_sum_split_le (a b c d : ℝ) : |a + b - (c + d)| ≤ |a - c| + |b - d| := by
  have h := abs_add_le (a - c) (b - d)
  rw [show a + b - (c + d) = (a - c) + (b - d) by ring]
  exact h

/-- Telescoping over the dyadic balls `closedBall 0 (R 2^n)`: the difference of the integrals of
a normalised Lipschitz `g` is bounded by the sum of the shell terms. -/
lemma ball_diff_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ] {R : ℝ}
    (hR : 0 < R) (L : ℕ → ℕ) (Z : Fin N → Phase) {g : Phase → ℝ} (hg : LipschitzWith 1 g)
    (hg0 : g 0 = 0) {C0 : ℝ} (hgb : ∀ z, |g z| ≤ C0) (n : ℕ) :
    |(∫ z in Metric.closedBall (0 : Phase) (R * 2 ^ n), g z ∂(empiricalMeasure Z)) -
        ∫ z in Metric.closedBall (0 : Phase) (R * 2 ^ n), g z ∂μ| ≤
      ∑ m ∈ Finset.range (n + 1), shellTermG (N := N) μ (fgShell R m) (R * 2 ^ m) (L m) Z := by
  have := empiricalMeasure_isProb hN Z
  have hgm : Measurable g := hg.continuous.measurable
  have hIP : ∀ A : Set Phase, MeasurableSet A → IntegrableOn g A (empiricalMeasure Z) :=
    fun A hA => integrableOn_of_abs_le hgm _ hA C0 (fun z _ => hgb z)
  have hIμ : ∀ A : Set Phase, MeasurableSet A → IntegrableOn g A μ :=
    fun A hA => integrableOn_of_abs_le hgm _ hA C0 (fun z _ => hgb z)
  induction n with
  | zero =>
    rw [fgBall_zero R, Finset.sum_range_one]
    have h := fg_shell_bound g hg hg0 (R * 2 ^ 0) (fgBall_pos hR 0) (empiricalMeasure Z) μ
      (fgShell_measurable R 0) (fgShell_sub R 0) (L 0)
    unfold shellTermG
    exact h
  | succ n ih =>
    rw [fgBall_succ R hR.le n]
    rw [setIntegral_union (fgBall_disjoint R n) (fgShell_measurable R (n + 1))
      (hIP _ measurableSet_closedBall) (hIP _ (fgShell_measurable R (n + 1))),
      setIntegral_union (fgBall_disjoint R n) (fgShell_measurable R (n + 1))
      (hIμ _ measurableSet_closedBall) (hIμ _ (fgShell_measurable R (n + 1)))]
    have h2 := fg_shell_bound g hg hg0 (R * 2 ^ (n + 1)) (fgBall_pos hR (n + 1))
      (empiricalMeasure Z) μ (fgShell_measurable R (n + 1)) (fgShell_sub R (n + 1)) (L (n + 1))
    have h2' : |(∫ z in fgShell R (n + 1), g z ∂(empiricalMeasure Z)) -
        ∫ z in fgShell R (n + 1), g z ∂μ| ≤
        shellTermG (N := N) μ (fgShell R (n + 1)) (R * 2 ^ (n + 1)) (L (n + 1)) Z := by
      unfold shellTermG
      exact h2
    rw [Finset.sum_range_succ]
    exact (abs_sum_split_le _ _ _ _).trans (add_le_add ih h2')

/-- Pointwise bound for a normalised Lipschitz `g`: the difference of the integrals is bounded by
the shell terms up to level `J` plus the tail term. -/
lemma integral_sub_le_shells {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {q R : ℝ} (hq : 1 < q) (hR : 0 < R)
    (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (L : ℕ → ℕ) (J : ℕ) (Z : Fin N → Phase)
    {g : Phase → ℝ} (hg : LipschitzWith 1 g) (hg0 : g 0 = 0) {C0 : ℝ} (hgb : ∀ z, |g z| ≤ C0) :
    |(∫ z, g z ∂(empiricalMeasure Z)) - ∫ z, g z ∂μ| ≤
      ∑ m ∈ Finset.range (J + 1), shellTermG (N := N) μ (fgShell R m) (R * 2 ^ m) (L m) Z +
        (R * 2 ^ J) ^ (1 - q) * ((N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q + ∫ z, ‖z‖ ^ q ∂μ) := by
  have := empiricalMeasure_isProb hN Z
  have hgm : Measurable g := hg.continuous.measurable
  have hρ : 0 < R * 2 ^ J := fgBall_pos hR J
  have hsplit : ∀ (ν : Measure Phase) [IsFiniteMeasure ν], ∫ z, g z ∂ν =
      ∫ z in Metric.closedBall (0 : Phase) (R * 2 ^ J), g z ∂ν +
        ∫ z in (Metric.closedBall (0 : Phase) (R * 2 ^ J))ᶜ, g z ∂ν := fun ν _ =>
    (integral_add_compl measurableSet_closedBall (integrable_of_bdd hgm hgb ν)).symm
  rw [hsplit (empiricalMeasure Z), hsplit μ]
  have hB := ball_diff_le hN μ hR L Z hg hg0 hgb J
  have hC1 := abs_integral_compl_le (empiricalMeasure Z) hg hg0 hρ hq
    (integrable_empiricalMeasure hN Z _)
  have hC2 := abs_integral_compl_le μ hg hg0 hρ hq hμq
  have hemp : ∫ z, ‖z‖ ^ q ∂(empiricalMeasure Z) = (N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q :=
    integral_empiricalMeasure Z (fun z => ‖z‖ ^ q)
  rw [hemp] at hC1
  have hCdiff := (abs_sub _ _).trans (add_le_add hC1 hC2)
  refine (abs_sum_split_le _ _ _ _).trans ?_
  rw [mul_add]
  have hB' : |(∫ z in Metric.closedBall (0 : Phase) (R * 2 ^ J), g z ∂(empiricalMeasure Z)) -
      ∫ z in Metric.closedBall (0 : Phase) (R * 2 ^ J), g z ∂μ| ≤
      ∑ m ∈ Finset.range (J + 1), shellTermG (N := N) μ (fgShell R m) (R * 2 ^ m) (L m) Z := hB
  linarith [hB', hCdiff]

/-- Wasserstein distance of an empirical measure to `μ`, bounded pointwise in the configuration. -/
lemma wasserstein1_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {q R : ℝ} (hq : 1 < q) (hR : 0 < R)
    (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (L : ℕ → ℕ) (J : ℕ) (Z : Fin N → Phase) :
    wasserstein1 (empiricalMeasure Z) μ ≤
      ENNReal.ofReal (∑ m ∈ Finset.range (J + 1), shellTermG (N := N) μ (fgShell R m)
          (R * 2 ^ m) (L m) Z +
        (R * 2 ^ J) ^ (1 - q) * ((N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q + ∫ z, ‖z‖ ^ q ∂μ)) := by
  have := empiricalMeasure_isProb hN Z
  unfold wasserstein1
  refine iSup_le (fun gg => ?_)
  obtain ⟨hg, C0, hC0⟩ := gg.2
  set g : Phase → ℝ := gg.1 with hgdef
  have hgm : Measurable g := hg.continuous.measurable
  have hg' : LipschitzWith 1 (fun z => g z - g 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have := hg.dist_le_mul x y
    simpa [dist_sub_right] using this
  have hg'0 : (fun z => g z - g 0) 0 = 0 := by simp
  have hbd : ∀ z, |(fun z => g z - g 0) z| ≤ C0 + |g 0| := fun z =>
    (abs_sub _ _).trans (add_le_add (hC0 z) le_rfl)
  have key := integral_sub_le_shells hN μ hq hR hμq L J Z hg' hg'0 hbd
  have hI : ∀ ν : Measure Phase, [IsProbabilityMeasure ν] →
      ∫ z, (g z - g 0) ∂ν = ∫ z, g z ∂ν - g 0 := fun ν _ => by
    rw [integral_sub (integrable_of_bdd hgm hC0 ν) (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have h1 : (∫ z, g z ∂(empiricalMeasure Z)) - ∫ z, g z ∂μ =
      (∫ z, (g z - g 0) ∂(empiricalMeasure Z)) - ∫ z, (g z - g 0) ∂μ := by
    rw [hI (empiricalMeasure Z), hI μ]; ring
  show ENNReal.ofReal ((∫ z, g z ∂(empiricalMeasure Z)) - ∫ z, g z ∂μ) ≤ _
  rw [h1]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans key)

/-- Powers of two with real exponent: `((2^i)^θ) = ((2^θ)^i)`. -/
lemma rpow_two_pow_eq (θ : ℝ) (i : ℕ) : ((2 : ℝ) ^ i) ^ θ = ((2 : ℝ) ^ θ) ^ i := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Mass of a dyadic shell against the moment: `μ(shell_{i+1}) (R 2^i)^q ≤ M`. -/
lemma fgShell_mass_le (μ : Measure Phase) [IsProbabilityMeasure μ] {q R : ℝ} (hR : 0 < R)
    (hq : 1 < q) (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (i : ℕ) :
    μ.real (fgShell R (i + 1)) * (R * 2 ^ i) ^ q ≤ ∫ z, ‖z‖ ^ q ∂μ := by
  have hsub : ∀ z ∈ fgShell R (i + 1), (R * 2 ^ i) ^ q ≤ ‖z‖ ^ q := fun z hz =>
    Real.rpow_le_rpow (fgBall_pos hR i).le (fgShell_norm_gt hz).le (by linarith)
  have h1 : ∫ z in fgShell R (i + 1), (R * 2 ^ i) ^ q ∂μ ≤
      ∫ z in fgShell R (i + 1), ‖z‖ ^ q ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn hμq.integrableOn
      (fgShell_measurable R (i + 1)) hsub
  have h2 : ∫ z in fgShell R (i + 1), ‖z‖ ^ q ∂μ ≤ ∫ z, ‖z‖ ^ q ∂μ :=
    setIntegral_le_integral hμq (ae_of_all _ (fun z => Real.rpow_nonneg (norm_nonneg _) _))
  have h3 : ∫ z in fgShell R (i + 1), (R * 2 ^ i) ^ q ∂μ =
      μ.real (fgShell R (i + 1)) * (R * 2 ^ i) ^ q := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith [h1, h2, h3]

/-- The shell bound with the moment: `(R 2^(i+1)) a^(5/6) ≤ 2 R^θ M^(5/6) (2^θ)^i` for
`a (R 2^i)^q ≤ M`, `θ = 1 - 5q/6`. -/
lemma shell_pow_bound {R M a q : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ a) (i : ℕ)
    (h : a * (R * 2 ^ i) ^ q ≤ M) :
    R * 2 ^ (i + 1) * a ^ (5 / 6 : ℝ) ≤
      2 * (R ^ (1 - 5 * q / 6) * M ^ (5 / 6 : ℝ)) * ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i := by
  have hY : 0 < R * 2 ^ i := mul_pos hR (pow_pos (by norm_num) i)
  have hYq : 0 < (R * 2 ^ i) ^ q := Real.rpow_pos_of_pos hY q
  have ha' : a ≤ M / (R * 2 ^ i) ^ q := (le_div_iff₀ hYq).2 h
  have h1 : a ^ (5 / 6 : ℝ) ≤ (M / (R * 2 ^ i) ^ q) ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow ha ha' (by norm_num)
  rw [Real.div_rpow hM hYq.le, ← Real.rpow_mul hY.le] at h1
  have hkey : (R * 2 ^ i) / (R * 2 ^ i) ^ (q * (5 / 6)) =
      R ^ (1 - 5 * q / 6) * ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i := by
    have e1 : (R * 2 ^ i) / (R * 2 ^ i) ^ (q * (5 / 6)) = (R * 2 ^ i) ^ (1 - q * (5 / 6)) := by
      rw [Real.rpow_sub hY, Real.rpow_one]
    have hexp : (1 : ℝ) - q * (5 / 6) = 1 - 5 * q / 6 := by ring
    rw [e1, hexp, Real.mul_rpow hR.le (by positivity), rpow_two_pow_eq]
  have hR2 : R * 2 ^ (i + 1) = 2 * (R * 2 ^ i) := by ring
  rw [hR2]
  calc 2 * (R * 2 ^ i) * a ^ (5 / 6 : ℝ)
      ≤ 2 * (R * 2 ^ i) * (M ^ (5 / 6 : ℝ) / (R * 2 ^ i) ^ (q * (5 / 6))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 2 * M ^ (5 / 6 : ℝ) * ((R * 2 ^ i) / (R * 2 ^ i) ^ (q * (5 / 6))) := by ring
    _ = 2 * (R ^ (1 - 5 * q / 6) * M ^ (5 / 6 : ℝ)) * ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i := by
        rw [hkey]; ring

/-- The pointwise majorant of `W₁(μ_N, μ)`: the shell terms up to level `J` plus the tail term. -/
noncomputable def fgD {N : ℕ} (μ : Measure Phase) (R q : ℝ) (L : ℕ → ℕ) (J : ℕ)
    (Z : Fin N → Phase) : ℝ :=
  ∑ m ∈ Finset.range (J + 1), shellTermG (N := N) μ (fgShell R m) (R * 2 ^ m) (L m) Z +
    (R * 2 ^ J) ^ (1 - q) * ((N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q + ∫ z, ‖z‖ ^ q ∂μ)

/-- The majorant is nonnegative. -/
lemma fgD_nonneg {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {q R : ℝ}
    (hR : 0 < R) (L : ℕ → ℕ) (J : ℕ) (Z : Fin N → Phase) : 0 ≤ fgD μ R q L J Z := by
  unfold fgD
  have hM : 0 ≤ ∫ z, ‖z‖ ^ q ∂μ := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hS : 0 ≤ ∑ i, ‖Z i‖ ^ q := Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  refine add_nonneg (Finset.sum_nonneg (fun m _ => shellTermG_nonneg μ _ (fgBall_pos hR m) _ Z))
    (mul_nonneg (Real.rpow_nonneg (fgBall_pos hR J).le _) (add_nonneg (mul_nonneg hN0 hS) hM))

/-- The majorant is integrable under i.i.d. sampling. -/
lemma fgD_integrable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {q R : ℝ}
    (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (L : ℕ → ℕ) (J : ℕ) :
    Integrable (fgD (N := N) μ R q L J) (Measure.pi fun _ : Fin N => μ) := by
  unfold fgD
  refine (integrable_finsetSum _ (fun m _ => integrable_shellTermG μ
    (fgShell_measurable R m) _ _)).add ?_
  refine (((integrable_finsetSum _ (fun i _ => integrable_pi_eval_fg μ hμq i)).const_mul _).add
    (integrable_const _)).const_mul _

/-- Integral of `W₁` bounded by the integral of the majorant. -/
lemma lintegral_wasserstein_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {q R : ℝ} (hq : 1 < q) (hR : 0 < R)
    (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (L : ℕ → ℕ) (J : ℕ) :
    ∫⁻ Z : Fin N → Phase, wasserstein1 (empiricalMeasure Z) μ
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (∫ Z, fgD μ R q L J Z ∂(Measure.pi fun _ : Fin N => μ)) := by
  calc ∫⁻ Z : Fin N → Phase, wasserstein1 (empiricalMeasure Z) μ ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫⁻ Z : Fin N → Phase, ENNReal.ofReal (fgD μ R q L J Z)
          ∂(Measure.pi fun _ : Fin N => μ) :=
        lintegral_mono (fun Z => wasserstein1_le hN μ hq hR hμq L J Z)
    _ = ENNReal.ofReal (∫ Z, fgD μ R q L J Z ∂(Measure.pi fun _ : Fin N => μ)) :=
        (ofReal_integral_eq_lintegral_ofReal (fgD_integrable μ hμq L J)
          (ae_of_all _ (fun Z => fgD_nonneg μ hR L J Z))).symm

/-- The moment-tail exponent: `(R 2^(j+1))^(1-q) ≤ R^(1-q) N^(-(q-1)/q)` when
`N^(1/q) < 2^(j+1)`. -/
lemma tail_pow_le {N : ℕ} (hN : 1 ≤ N) {q R : ℝ} (hR : 0 < R) (hq : 1 < q) (j : ℕ)
    (hj : (N : ℝ) ^ (1 / q) < 2 ^ (j + 1)) :
    (R * 2 ^ (j + 1)) ^ (1 - q) ≤ R ^ (1 - q) * (N : ℝ) ^ (-((q - 1) / q)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : 0 < (N : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos hN0 _
  rw [Real.mul_rpow hR.le (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _)
  calc ((2 : ℝ) ^ (j + 1)) ^ (1 - q) ≤ ((N : ℝ) ^ (1 / q)) ^ (1 - q) :=
        Real.rpow_le_rpow_of_nonpos hx hj.le (by linarith)
    _ = (N : ℝ) ^ (-((q - 1) / q)) := by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring

/-- The sum over the shells of the expected shell bounds, up to level `j + 1`. -/
lemma shell_sum_le {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {q R : ℝ}
    (hq : 1 < q) (hR : 0 < R) (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (j : ℕ) :
    ∑ m ∈ Finset.range (j + 1 + 1), 216 * (R * 2 ^ m * (μ.real (fgShell R m)) ^ (5 / 6 : ℝ) *
        (N : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      216 * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
        432 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
          ((N : ℝ) ^ (-(1 / 6 : ℝ)) *
            ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i) := by
  have hA0 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 ≤ ∫ z, ‖z‖ ^ q ∂μ := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hX : 0 ≤ R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hM _)
  rw [Finset.sum_range_succ']
  have h0 : 216 * (R * 2 ^ 0 * (μ.real (fgShell R 0)) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)))
      ≤ 216 * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have ha0 : (μ.real (fgShell R 0)) ^ (5 / 6 : ℝ) ≤ 1 :=
      Real.rpow_le_one measureReal_nonneg (measureReal_le_one) (by norm_num)
    have hx : R * 2 ^ 0 * (μ.real (fgShell R 0)) ^ (5 / 6 : ℝ) ≤ R := by
      rw [pow_zero, mul_one]
      exact mul_le_of_le_one_right hR.le ha0
    nlinarith [mul_le_mul_of_nonneg_right hx hA0]
  have hsucc : ∑ i ∈ Finset.range (j + 1), 216 * (R * 2 ^ (i + 1) *
      (μ.real (fgShell R (i + 1))) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ))) ≤
      ∑ i ∈ Finset.range (j + 1), 432 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ))
        * ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsp := shell_pow_bound hR hM measureReal_nonneg i (fgShell_mass_le μ hR hq hμq i)
    have h2 := mul_le_mul_of_nonneg_right hsp hA0
    have h3 : 216 * (R * 2 ^ (i + 1) * (μ.real (fgShell R (i + 1))) ^ (5 / 6 : ℝ) *
        (N : ℝ) ^ (-(1 / 6 : ℝ))) ≤ 216 * (2 * (R ^ (1 - 5 * q / 6) *
          (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) * ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i) *
          (N : ℝ) ^ (-(1 / 6 : ℝ)) := by
      nlinarith [h2]
    have h4 : 216 * (2 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
        ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i) * (N : ℝ) ^ (-(1 / 6 : ℝ)) =
        432 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
          ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i * (N : ℝ) ^ (-(1 / 6 : ℝ)) := by ring
    linarith [h3, h4]
  have hgeo_sum : ∑ i ∈ Finset.range (j + 1), 432 * (R ^ (1 - 5 * q / 6) *
        (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) * ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i *
        (N : ℝ) ^ (-(1 / 6 : ℝ)) =
      432 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
        ((N : ℝ) ^ (-(1 / 6 : ℝ)) *
          ∑ i ∈ Finset.range (j + 1), ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  linarith [h0, hsucc, hgeo_sum]

/-- Expectation of the majorant, with the level-`m` shell choices `L m` of `shell_analytic`. -/
lemma integral_fgD_le {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ] {q R : ℝ}
    (hR : 0 < R) (hμq : Integrable (fun z : Phase => ‖z‖ ^ q) μ) (L : ℕ → ℕ) (J : ℕ)
    (hL : ∀ m : ℕ, 3 * fgScale (R * 2 ^ m) (L m) * (2 * μ.real (fgShell R m)) +
        ∑ l ∈ Finset.range (L m + 1), 9 * fgScale (R * 2 ^ m) l *
          min (2 * μ.real (fgShell R m))
            (8 * 2 ^ (3 * l) * Real.sqrt (μ.real (fgShell R m) / N)) ≤
        216 * (R * 2 ^ m * (μ.real (fgShell R m)) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)))) :
    ∫ Z, fgD μ R q L J Z ∂(Measure.pi fun _ : Fin N => μ) ≤
      ∑ m ∈ Finset.range (J + 1), 216 * (R * 2 ^ m * (μ.real (fgShell R m)) ^ (5 / 6 : ℝ) *
        (N : ℝ) ^ (-(1 / 6 : ℝ))) +
      (R * 2 ^ J) ^ (1 - q) * (2 * ∫ z, ‖z‖ ^ q ∂μ) := by
  unfold fgD
  have hmeas : Measurable (fun z : Phase => ‖z‖ ^ q) := measurable_norm.pow_const q
  have hE : ∫ Z : Fin N → Phase, (N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ z, ‖z‖ ^ q ∂μ := integral_emp_fun hN μ (fun z => ‖z‖ ^ q) hmeas hμq
  have hsh : Integrable (fun Z : Fin N → Phase => ∑ m ∈ Finset.range (J + 1),
      shellTermG (N := N) μ (fgShell R m) (R * 2 ^ m) (L m) Z) (Measure.pi fun _ : Fin N => μ) :=
    integrable_finsetSum _ (fun m _ => integrable_shellTermG μ (fgShell_measurable R m) _ _)
  have hNS : Integrable (fun Z : Fin N → Phase => (N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q)
      (Measure.pi fun _ : Fin N => μ) :=
    (integrable_finsetSum _ (fun i _ => integrable_pi_eval_fg μ hμq i)).const_mul _
  have htail : Integrable (fun Z : Fin N → Phase => (R * 2 ^ J) ^ (1 - q) *
      ((N : ℝ)⁻¹ * ∑ i, ‖Z i‖ ^ q + ∫ z, ‖z‖ ^ q ∂μ)) (Measure.pi fun _ : Fin N => μ) :=
    (hNS.add (integrable_const _)).const_mul _
  rw [integral_add hsh htail, integral_finsetSum _ (fun m _ => integrable_shellTermG μ
      (fgShell_measurable R m) _ _), integral_const_mul, integral_add hNS (integrable_const _),
    hE, integral_const, probReal_univ, one_smul]
  apply add_le_add
  · exact Finset.sum_le_sum (fun m _ =>
      (integral_shellTermG_le hN μ (fgShell_measurable R m) (fgBall_pos hR m) (L m)).trans (hL m))
  · exact le_of_eq (by ring)

/-- **Fournier-Guillin, Theorem 1, `d = 6`, `p = 1`** (rev3 Remark 9, L789-800, [FG]; B.I7.7):
for a probability measure `μ` on phase space `ℝ⁶` with a finite moment `M_q = ∫ |z|^q dμ` of order
`q > 1`, `q ≠ 6/5`, there is `C` depending only on `q` such that for `Z_1, …, Z_N` independent
with law `μ`, `E W₁(μ_N, μ) ≤ C M_q^{1/q} (N^{-1/6} + N^{-(q-1)/q})`. -/
theorem fournierGuillin_W1 {q : ℝ} (hq : 1 < q) (hq' : q ≠ 6 / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],
      Integrable (fun z : Phase => ‖z‖ ^ q) μ → ∀ N : ℕ, 1 ≤ N →
        ∫⁻ Z, wasserstein1 (empiricalMeasure Z) μ ∂(Measure.pi (fun _ : Fin N => μ)) ≤
          ENNReal.ofReal (C * (∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q) *
            ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) := by
  have hθ0 : (1 : ℝ) - 5 * q / 6 ≠ 0 := by
    intro h; apply hq'; linarith
  have hq0 : q ≠ 0 := by intro h; linarith
  have hK0 : 0 ≤ |(2 : ℝ) ^ (1 - 5 * q / 6) / ((2 : ℝ) ^ (1 - 5 * q / 6) - 1)| +
      |1 / (1 - (2 : ℝ) ^ (1 - 5 * q / 6))| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨218 + 432 * (|(2 : ℝ) ^ (1 - 5 * q / 6) / ((2 : ℝ) ^ (1 - 5 * q / 6) - 1)| +
      |1 / (1 - (2 : ℝ) ^ (1 - 5 * q / 6))|), by linarith, ?_⟩
  intro μ _ hμq N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hM0 : 0 ≤ ∫ z, ‖z‖ ^ q ∂μ :=
    integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hA0 : 0 < (N : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hB0 : 0 < (N : ℝ) ^ (-((q - 1) / q)) := Real.rpow_pos_of_pos hN0 _
  -- the bound for every dyadic radius `R`
  have hG : ∀ R : ℝ, 0 < R →
      ∫⁻ Z : Fin N → Phase, wasserstein1 (empiricalMeasure Z) μ ∂(Measure.pi fun _ : Fin N => μ) ≤
        ENNReal.ofReal (216 * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
          432 * (|(2 : ℝ) ^ (1 - 5 * q / 6) / ((2 : ℝ) ^ (1 - 5 * q / 6) - 1)| +
            |1 / (1 - (2 : ℝ) ^ (1 - 5 * q / 6))|) *
              (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
              ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q))) +
          2 * (R ^ (1 - q) * (∫ z, ‖z‖ ^ q ∂μ)) * (N : ℝ) ^ (-((q - 1) / q))) := by
    intro R hR
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, (2 : ℝ) ^ j ≤ (N : ℝ) ^ (1 / q) ∧
        (N : ℝ) ^ (1 / q) < 2 ^ (j + 1) := by
      obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := (N : ℝ) ^ (1 / q)) (y := 2)
        (Real.one_le_rpow hN1 (by positivity)) (by norm_num)
      exact ⟨n, h1, h2⟩
    have hLex : ∀ m : ℕ, ∃ L : ℕ, 3 * fgScale (R * 2 ^ m) L * (2 * μ.real (fgShell R m)) +
        ∑ l ∈ Finset.range (L + 1), 9 * fgScale (R * 2 ^ m) l *
          min (2 * μ.real (fgShell R m))
            (8 * 2 ^ (3 * l) * Real.sqrt (μ.real (fgShell R m) / N)) ≤
        216 * (R * 2 ^ m * (μ.real (fgShell R m)) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ))) :=
      fun m => shell_analytic (R * 2 ^ m) _ (N : ℝ) (fgBall_pos hR m) measureReal_nonneg hN1
    choose L hL using hLex
    have hW := lintegral_wasserstein_le hN μ hq hR hμq L (j + 1)
    have hE := integral_fgD_le hN μ hR hμq L (j + 1) hL
    have hS := shell_sum_le (N := N) μ hq hR hμq j
    have hgeo := geom_shell_bound q (1 - 5 * q / 6) (N : ℝ) hq rfl hθ0 hN1 j hj1
    have ht := tail_pow_le hN hR hq j hj2
    have hX : 0 ≤ R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hM0 _)
    have hgeo' := mul_le_mul_of_nonneg_left hgeo (by positivity : (0:ℝ) ≤ 432 *
      (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)))
    have ht' := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2 * ∫ z, ‖z‖ ^ q ∂μ)
    have e1 : 432 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
        ((|(2 : ℝ) ^ (1 - 5 * q / 6) / ((2 : ℝ) ^ (1 - 5 * q / 6) - 1)| +
            |1 / (1 - (2 : ℝ) ^ (1 - 5 * q / 6))|) *
          ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) =
        432 * (|(2 : ℝ) ^ (1 - 5 * q / 6) / ((2 : ℝ) ^ (1 - 5 * q / 6) - 1)| +
            |1 / (1 - (2 : ℝ) ^ (1 - 5 * q / 6))|) *
          (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
          ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q))) := by ring
    have e2 : (R ^ (1 - q) * (N : ℝ) ^ (-((q - 1) / q))) * (2 * ∫ z, ‖z‖ ^ q ∂μ) =
        2 * (R ^ (1 - q) * (∫ z, ‖z‖ ^ q ∂μ)) * (N : ℝ) ^ (-((q - 1) / q)) := by ring
    have hfin : ∫ Z, fgD μ R q L (j + 1) Z ∂(Measure.pi fun _ : Fin N => μ) ≤
        216 * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
          432 * (|(2 : ℝ) ^ (1 - 5 * q / 6) / ((2 : ℝ) ^ (1 - 5 * q / 6) - 1)| +
            |1 / (1 - (2 : ℝ) ^ (1 - 5 * q / 6))|) *
              (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
              ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q))) +
          2 * (R ^ (1 - q) * (∫ z, ‖z‖ ^ q ∂μ)) * (N : ℝ) ^ (-((q - 1) / q)) := by
      have hEnd : ∫ Z, fgD μ R q L (j + 1) Z ∂(Measure.pi fun _ : Fin N => μ) ≤
          216 * R * (N : ℝ) ^ (-(1 / 6 : ℝ)) +
            432 * (R ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ)) *
              ((N : ℝ) ^ (-(1 / 6 : ℝ)) * ∑ i ∈ Finset.range (j + 1),
                ((2 : ℝ) ^ (1 - 5 * q / 6)) ^ i) +
            (R * 2 ^ (j + 1)) ^ (1 - q) * (2 * ∫ z, ‖z‖ ^ q ∂μ) :=
        hE.trans (add_le_add hS (le_refl _))
      have hmul : (R * 2 ^ (j + 1)) ^ (1 - q) * (2 * ∫ z, ‖z‖ ^ q ∂μ) ≤
          R ^ (1 - q) * (N : ℝ) ^ (-((q - 1) / q)) * (2 * ∫ z, ‖z‖ ^ q ∂μ) := ht'
      linarith [hEnd, hmul, hgeo', e1, e2]
    exact (lintegral_wasserstein_le hN μ hq hR hμq L (j + 1)).trans
      (ENNReal.ofReal_le_ofReal hfin)
  rcases hM0.eq_or_lt with hM | hMpos
  · -- zero moment: the bound holds for every radius, hence the integral vanishes
    have hMz : ∫ z, ‖z‖ ^ q ∂μ = 0 := hM.symm
    have hle : ∀ R : ℝ, 0 < R →
        ∫⁻ Z : Fin N → Phase, wasserstein1 (empiricalMeasure Z) μ ∂(Measure.pi fun _ : Fin N => μ) ≤
          ENNReal.ofReal (216 * R * (N : ℝ) ^ (-(1 / 6 : ℝ))) := fun R hR =>
      (hG R hR).trans (ENNReal.ofReal_le_ofReal (by
        rw [hMz]
        simp [Real.zero_rpow (by norm_num : (5 / 6 : ℝ) ≠ 0)]))
    rw [hMz, Real.zero_rpow (one_div_ne_zero hq0), mul_zero, zero_mul, ENNReal.ofReal_zero]
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    rw [zero_add]
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    refine (hle ((ε : ℝ) / (216 * (N : ℝ) ^ (-(1 / 6 : ℝ))))
      (div_pos hεR (mul_pos (by norm_num) hA0))).trans (le_of_eq ?_)
    rw [show 216 * ((ε : ℝ) / (216 * (N : ℝ) ^ (-(1 / 6 : ℝ)))) * (N : ℝ) ^ (-(1 / 6 : ℝ)) =
      (ε : ℝ) by field_simp]
    exact ENNReal.ofReal_coe_nnreal
  · -- positive moment: choose `R = M^(1/q)`
    have hMq : 0 < (∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q) := Real.rpow_pos_of_pos hMpos _
    refine (hG _ hMq).trans (ENNReal.ofReal_le_ofReal ?_)
    have id1 : ((∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q)) ^ (1 - 5 * q / 6) * (∫ z, ‖z‖ ^ q ∂μ) ^ (5 / 6 : ℝ) =
        (∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q) := by
      rw [← Real.rpow_mul hM0, ← Real.rpow_add hMpos]
      congr 1
      field_simp
      ring
    have id2 : ((∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q)) ^ (1 - q) * (∫ z, ‖z‖ ^ q ∂μ) =
        (∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q) := by
      rw [← Real.rpow_mul hM0]
      have e2 : (∫ z, ‖z‖ ^ q ∂μ) ^ ((1 / q) * (1 - q) + 1) =
          (∫ z, ‖z‖ ^ q ∂μ) ^ ((1 / q) * (1 - q)) * (∫ z, ‖z‖ ^ q ∂μ) := by
        rw [Real.rpow_add hMpos, Real.rpow_one]
      have e3 : (1 / q) * (1 - q) + 1 = 1 / q := by
        field_simp
        ring
      rw [← e2, e3]
    rw [id1, id2]
    nlinarith [mul_nonneg hMq.le hA0.le, mul_nonneg hMq.le hB0.le]

end CoulombCutoff
