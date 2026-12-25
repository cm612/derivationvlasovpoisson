module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Part F, Section 3: piecewise continuous functions (FILE CpPC, prefix `cp_`)

`cp_PC t f` says that `f : ℝ → E` is piecewise continuous on `[0, t]`: there is a finite set `S`
of break points such that on every open interval `(a, b) ⊆ [0, t]` avoiding `S`, `f` agrees with
a function continuous on `[a, b]`.

Closure properties: continuous functions, composition with continuous maps, pairs, sums,
products, scalar multiples, norms, applications of continuous linear maps, and the indicators
`if e ≤ u then f u else 0`, `if u < q then f u else 0`, `if u ∈ Ico p q then f u else 0`.
Consequence: `cp_PC.intervalIntegrable_of`, interval integrability on subintervals of `[0, t]`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology Classical

variable {E E₁ E₂ E₃ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E₁]
  [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]

/-- `f` is piecewise continuous on `[0, t]`: off a finite set of break points, on every interval
`(a, b) ⊆ [0, t]`, `f` agrees with a function continuous on `[a, b]`. -/
def cp_PC {E : Type*} [NormedAddCommGroup E] (t : ℝ) (f : ℝ → E) : Prop :=
  ∃ S : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ t → Disjoint (Ioo a b) (S : Set ℝ) →
    ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ EqOn f g (Ioo a b)

/-- A function continuous on `[0, t]` is piecewise continuous. -/
lemma cp_PC_of_continuousOn {t : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc 0 t)) :
    cp_PC t f :=
  ⟨∅, fun _ _ ha _ hb _ => ⟨f, hf.mono (Icc_subset_Icc ha hb), fun _ _ => rfl⟩⟩

lemma cp_PC_const {t : ℝ} (c : E) : cp_PC t (fun _ : ℝ => c) :=
  cp_PC_of_continuousOn continuousOn_const

/-- Composition with a globally continuous map. -/
lemma cp_PC_comp {t : ℝ} {Φ : E₁ → E₂} (hΦ : Continuous Φ) {f : ℝ → E₁} (hf : cp_PC t f) :
    cp_PC t (fun u => Φ (f u)) := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨S, fun a b ha hab hb hd => ?_⟩
  obtain ⟨g, hg, heq⟩ := hS a b ha hab hb hd
  exact ⟨fun u => Φ (g u), hΦ.comp_continuousOn hg, fun u hu => congrArg Φ (heq hu)⟩

/-- A pair of piecewise continuous functions. -/
lemma cp_PC_pair {t : ℝ} {f : ℝ → E₁} {g : ℝ → E₂} (hf : cp_PC t f) (hg : cp_PC t g) :
    cp_PC t (fun u => (f u, g u)) := by
  obtain ⟨S₁, h₁⟩ := hf
  obtain ⟨S₂, h₂⟩ := hg
  refine ⟨S₁ ∪ S₂, fun a b ha hab hb hd => ?_⟩
  have hS1 : (S₁ : Set ℝ) ⊆ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) := Finset.coe_subset.mpr Finset.subset_union_left
  have hS2 : (S₂ : Set ℝ) ⊆ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) := Finset.coe_subset.mpr Finset.subset_union_right
  obtain ⟨g₁, hc₁, e₁⟩ := h₁ a b ha hab hb (Disjoint.mono_right hS1 hd)
  obtain ⟨g₂, hc₂, e₂⟩ := h₂ a b ha hab hb (Disjoint.mono_right hS2 hd)
  exact ⟨fun u => (g₁ u, g₂ u), hc₁.prodMk hc₂, fun u hu => Prod.ext (e₁ hu) (e₂ hu)⟩

lemma cp_PC_add {t : ℝ} {f g : ℝ → E} (hf : cp_PC t f) (hg : cp_PC t g) :
    cp_PC t (fun u => f u + g u) :=
  cp_PC_comp (Φ := fun p : E × E => p.1 + p.2) (continuous_fst.add continuous_snd)
    (cp_PC_pair hf hg)

lemma cp_PC_sub {t : ℝ} {f g : ℝ → E} (hf : cp_PC t f) (hg : cp_PC t g) :
    cp_PC t (fun u => f u - g u) :=
  cp_PC_comp (Φ := fun p : E × E => p.1 - p.2) (continuous_fst.sub continuous_snd)
    (cp_PC_pair hf hg)

lemma cp_PC_neg {t : ℝ} {f : ℝ → E} (hf : cp_PC t f) : cp_PC t (fun u => -f u) :=
  cp_PC_comp (Φ := fun x : E => -x) continuous_neg hf

lemma cp_PC_mul {t : ℝ} {f g : ℝ → ℝ} (hf : cp_PC t f) (hg : cp_PC t g) :
    cp_PC t (fun u => f u * g u) :=
  cp_PC_comp (Φ := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd)
    (cp_PC_pair hf hg)

/-- Scalar multiple of a vector-valued piecewise continuous function by a real one. -/
lemma cp_PC_smul [NormedSpace ℝ E] {t : ℝ} {c : ℝ → ℝ} {x : ℝ → E} (hc : cp_PC t c) (hx : cp_PC t x) :
    cp_PC t (fun u => c u • x u) :=
  cp_PC_comp (Φ := fun p : ℝ × E => p.1 • p.2) (continuous_fst.smul continuous_snd)
    (cp_PC_pair hc hx)

lemma cp_PC_norm {t : ℝ} {f : ℝ → E} (hf : cp_PC t f) : cp_PC t (fun u => ‖f u‖) :=
  cp_PC_comp continuous_norm hf

/-- Application of a piecewise continuous family of continuous linear maps. -/
lemma cp_PC_clm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {t : ℝ} {L : ℝ → E →L[ℝ] F} {x : ℝ → E} (hL : cp_PC t L)
    (hx : cp_PC t x) : cp_PC t (fun u => L u (x u)) :=
  cp_PC_comp (Φ := fun p : (E →L[ℝ] F) × E => p.1 p.2)
    isBoundedBilinearMap_apply.continuous (cp_PC_pair hL hx)

/-- Finite sums. -/
lemma cp_PC_sum {t : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (h : ∀ i ∈ s, cp_PC t (f i)) : cp_PC t (fun u => ∑ i ∈ s, f i u) := by
  induction s using Finset.induction_on with
  | empty => simpa using cp_PC_const (t := t) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact cp_PC_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The indicator-type truncation `if e ≤ u then f u else 0`. -/
lemma cp_PC_ite_le {t : ℝ} {f : ℝ → E} (e : ℝ) (hf : cp_PC t f) :
    cp_PC t (fun u => if e ≤ u then f u else 0) := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨insert e S, fun a b ha hab hb hd => ?_⟩
  have hd' : Disjoint (Ioo a b) (S : Set ℝ) :=
    Disjoint.mono_right (Finset.coe_subset.mpr (Finset.subset_insert e S)) hd
  have he : e ∉ Ioo a b := fun h =>
    Set.disjoint_left.1 hd h (Finset.mem_coe.2 (Finset.mem_insert_self e S))
  by_cases hea : e ≤ a
  · obtain ⟨g, hg, heq⟩ := hS a b ha hab hb hd'
    refine ⟨g, hg, fun u hu => ?_⟩
    show (if e ≤ u then f u else 0) = g u
    rw [if_pos (hea.trans hu.1.le), heq hu]
  · have hbe : b ≤ e := by
      by_contra hc
      exact he ⟨not_le.1 hea, not_le.1 hc⟩
    refine ⟨fun _ => 0, continuousOn_const, fun u hu => ?_⟩
    show (if e ≤ u then f u else 0) = 0
    rw [if_neg (not_le.2 (lt_of_lt_of_le hu.2 hbe))]

/-- The truncation `if u < q then f u else 0`. -/
lemma cp_PC_ite_lt {t : ℝ} {f : ℝ → E} (q : ℝ) (hf : cp_PC t f) :
    cp_PC t (fun u => if u < q then f u else 0) := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨insert q S, fun a b ha hab hb hd => ?_⟩
  have hd' : Disjoint (Ioo a b) (S : Set ℝ) :=
    Disjoint.mono_right (Finset.coe_subset.mpr (Finset.subset_insert q S)) hd
  have hq : q ∉ Ioo a b := fun h =>
    Set.disjoint_left.1 hd h (Finset.mem_coe.2 (Finset.mem_insert_self q S))
  by_cases hqb : b ≤ q
  · obtain ⟨g, hg, heq⟩ := hS a b ha hab hb hd'
    refine ⟨g, hg, fun u hu => ?_⟩
    show (if u < q then f u else 0) = g u
    rw [if_pos (lt_of_lt_of_le hu.2 hqb), heq hu]
  · have hqa : q ≤ a := by
      by_contra hc
      exact hq ⟨not_le.1 hc, not_le.1 hqb⟩
    refine ⟨fun _ => 0, continuousOn_const, fun u hu => ?_⟩
    show (if u < q then f u else 0) = 0
    rw [if_neg (not_lt.2 (le_trans hqa hu.1.le))]

/-- The indicator `if u ∈ Ico p q then f u else 0`. -/
lemma cp_PC_ite_Ico {t : ℝ} {f : ℝ → E} (p q : ℝ) (hf : cp_PC t f) :
    cp_PC t (fun u => if u ∈ Ico p q then f u else 0) := by
  have key : (fun u => if u ∈ Ico p q then f u else 0) =
      fun u => if p ≤ u then (if u < q then f u else 0) else 0 := by
    funext u
    by_cases h1 : p ≤ u <;> by_cases h2 : u < q <;> simp [Set.mem_Ico, h1, h2]
  rw [key]
  exact cp_PC_ite_le p (cp_PC_ite_lt q hf)

/-- On a piece where `f` agrees with a continuous `g`, `f` is interval integrable. -/
lemma cp_PC_direct {f g : ℝ → E} {a b : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (heq : EqOn f g (Ioo a b)) : IntervalIntegrable f volume a b := by
  have hc : IntervalIntegrable g volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab.le])
  have hu : uIoo a b = Ioo a b := by
    unfold uIoo
    rw [inf_eq_left.2 hab.le, sup_eq_right.2 hab.le]
  refine hc.congr_uIoo (fun x hx => (heq ?_).symm)
  rw [hu] at hx
  exact hx

/-- Integrability on the subintervals of `[0, t]` where the break points are counted. -/
lemma cp_PC_ii_aux {t : ℝ} {f : ℝ → E} (S : Finset ℝ)
    (hS : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ t → Disjoint (Ioo a b) (S : Set ℝ) →
      ∃ g : ℝ → E, ContinuousOn g (Icc a b) ∧ EqOn f g (Ioo a b)) :
    ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      (S.filter (fun x => x ∈ Ioo a b)).card ≤ k → IntervalIntegrable f volume a b := by
  have direct : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      (S.filter (fun x => x ∈ Ioo a b)).card = 0 → IntervalIntegrable f volume a b := by
    intro a b ha hab hb hc
    rcases hab.eq_or_lt with rfl | hlt
    · simp [IntervalIntegrable]
    · have hdisj : Disjoint (Ioo a b) (S : Set ℝ) := by
        rw [Set.disjoint_left]
        intro x hx hxS
        have hempty := Finset.card_eq_zero.1 hc
        have hmem : x ∈ S.filter (fun x => x ∈ Ioo a b) :=
          Finset.mem_filter.2 ⟨Finset.mem_coe.1 hxS, hx⟩
        rw [hempty] at hmem
        exact absurd hmem (Finset.notMem_empty x)
      obtain ⟨g, hg, heq⟩ := hS a b ha hlt hb hdisj
      exact cp_PC_direct hlt hg heq
  intro k
  induction k with
  | zero =>
    intro a b ha hab hb hc
    exact direct a b ha hab hb (Nat.le_zero.1 hc)
  | succ k ih =>
    intro a b ha hab hb hc
    by_cases h0 : (S.filter (fun x => x ∈ Ioo a b)).card = 0
    · exact direct a b ha hab hb h0
    · obtain ⟨c, hcF⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨-, hcI⟩ := Finset.mem_filter.1 hcF
      have hca : a < c := hcI.1
      have hcb : c < b := hcI.2
      have hlt1 : (S.filter (fun x => x ∈ Ioo a c)).card < (S.filter (fun x => x ∈ Ioo a b)).card := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun h => ?_⟩
        · obtain ⟨hxS, hxI⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxS, ⟨hxI.1, lt_trans hxI.2 hcb⟩⟩
        · have := (Finset.mem_filter.1 (h hcF)).2
          exact lt_irrefl c (Set.mem_Ioo.1 this).2
      have hlt2 : (S.filter (fun x => x ∈ Ioo c b)).card < (S.filter (fun x => x ∈ Ioo a b)).card := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun h => ?_⟩
        · obtain ⟨hxS, hxI⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxS, ⟨lt_trans hca hxI.1, hxI.2⟩⟩
        · have := (Finset.mem_filter.1 (h hcF)).2
          exact lt_irrefl c (Set.mem_Ioo.1 this).1
      have h1 := ih a c ha hca.le (hcb.le.trans hb) (by omega)
      have h2 := ih c b (ha.trans hca.le) hcb.le hb (by omega)
      exact h1.trans h2

/-- Piecewise continuous functions are interval integrable on subintervals of `[0, t]`. -/
lemma cp_PC.intervalIntegrable_of {t : ℝ} {f : ℝ → E} (hf : cp_PC t f) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) : IntervalIntegrable f volume a b := by
  obtain ⟨S, hS⟩ := hf
  exact cp_PC_ii_aux S hS _ a b ha hab hb le_rfl

end ChaosF.Proofs
