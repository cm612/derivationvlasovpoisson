module

public import RieszChaos.ProofsB.Lead.CltCoord

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- The kernel `G(x,y) = ∫ H(x,w) H(y,w) dμ(w)`. -/
noncomputable def cltG (μ : Measure X) (H : X → X → ℝ) (x y : X) : ℝ :=
  ∫ w, H x w * H y w ∂μ

/-- The total second moment `∫ G(x,x) dμ`. -/
noncomputable def cltVN (μ : Measure X) (H : X → X → ℝ) : ℝ :=
  ∫ x, cltG μ H x x ∂μ

/-- The double integral `∬ G(x,y)² dμ dμ`. -/
noncomputable def cltG2 (μ : Measure X) (H : X → X → ℝ) : ℝ :=
  ∫ x, ∫ y, cltG μ H x y ^ 2 ∂μ ∂μ

/-- The centred pair term `G(Z a, Z b) - δ_{ab} v_N`. -/
noncomputable def cltF {n : ℕ} (μ : Measure X) (H : X → X → ℝ) (a b : Fin (n + 1))
    (Z : Fin (n + 1) → X) : ℝ :=
  cltG μ H (Z a) (Z b) - (if a = b then cltVN μ H else 0)

/-- The coefficient bounding the orthogonality of the centred pair terms. -/
noncomputable def cltBeta {n : ℕ} (R g2 : ℝ) (a b c d : Fin (n + 1)) : ℝ :=
  (if a = b ∧ c = a ∧ d = a then R ^ 2 else 0) +
    (if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then g2 else 0)

/-- Integral of a bounded measurable function over a probability space is bounded. -/
lemma clt_abs_integral_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {g : Y → ℝ} (hg : Measurable g) {C : ℝ}
    (hb : ∀ y, |g y| ≤ C) : |∫ y, g y ∂ν| ≤ C := by
  have hi := clt_integrable_bdd (ν := ν) hg hb
  rw [abs_le]
  constructor
  · have := integral_mono (integrable_const (-C)) hi (fun y => (abs_le.mp (hb y)).1)
    simpa using this
  · have := integral_mono hi (integrable_const C) (fun y => (abs_le.mp (hb y)).2)
    simpa using this

section Kernel

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}

lemma clt_meas_row (hm : Measurable (Function.uncurry H)) (x : X) :
    Measurable (fun w => H x w) :=
  hm.comp (measurable_const.prodMk measurable_id)

lemma clt_meas_uncurry' (hm : Measurable (Function.uncurry H)) :
    Measurable (fun p : X × X => H p.1 p.2) := hm

lemma clt_meas_col (hm : Measurable (Function.uncurry H)) (y : X) :
    Measurable (fun w => H w y) :=
  hm.comp (measurable_id.prodMk measurable_const)

lemma clt_cltG_meas (hm : Measurable (Function.uncurry H)) :
    Measurable (fun p : X × X => cltG μ H p.1 p.2) := by
  have hf : StronglyMeasurable (fun q : (X × X) × X => H q.1.1 q.2 * H q.1.2 q.2) := by
    have h1 : Measurable (fun q : (X × X) × X => H q.1.1 q.2) :=
      hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun q : (X × X) × X => H q.1.2 q.2) :=
      hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (h1.mul h2).stronglyMeasurable
  exact (hf.integral_prod_right' (ν := μ)).measurable

lemma clt_cltG_abs (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (x y : X) : |cltG μ H x y| ≤ L ^ 2 := by
  have := clt_abs_integral_le (ν := μ) (g := fun w => H x w * H y w)
    ((clt_meas_row hm x).mul (clt_meas_row hm y)) (C := L * L)
    (fun w => by
      rw [abs_mul]
      exact mul_le_mul (hb x w) (hb y w) (abs_nonneg _) hL0)
  unfold cltG
  rw [sq]
  exact this

lemma clt_cltG_symm (x y : X) : cltG μ H x y = cltG μ H y x := by
  unfold cltG
  simp only [mul_comm]

lemma clt_cltG_centre (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hc2 : ∀ w, ∫ x, H x w ∂μ = 0) (y : X) :
    ∫ x, cltG μ H x y ∂μ = 0 := by
  unfold cltG
  have hmeas : Measurable (fun p : X × X => H p.1 p.2 * H y p.2) :=
    (clt_meas_uncurry' hm).mul (hm.comp (measurable_const.prodMk measurable_snd))
  have hint : Integrable (Function.uncurry (fun (x w : X) => H x w * H y w)) (μ.prod μ) :=
    clt_integrable_bdd (ν := μ.prod μ) hmeas (C := L * L) (fun p => by
      show |H p.1 p.2 * H y p.2| ≤ L * L
      rw [abs_mul]
      exact mul_le_mul (hb p.1 p.2) (hb y p.2) (abs_nonneg _) hL0)
  rw [integral_integral_swap hint]
  have h0 : ∀ w, ∫ x, H x w * H y w ∂μ = 0 := fun w => by
    rw [integral_mul_const, hc2 w, zero_mul]
  simp only [h0, integral_const, smul_zero]

lemma clt_cltVN_bounds (hm : Measurable (Function.uncurry H)) {R : ℝ}
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) (x : X) :
    0 ≤ cltG μ H x x ∧ cltG μ H x x ≤ R := by
  have e : cltG μ H x x = ∫ w, H x w ^ 2 ∂μ := by
    unfold cltG
    simp only [sq]
  rw [e]
  exact ⟨integral_nonneg fun w => sq_nonneg _, hrow x⟩

lemma clt_vN_bounds (hm : Measurable (Function.uncurry H)) {R : ℝ}
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) :
    0 ≤ cltVN μ H ∧ cltVN μ H ≤ R := by
  constructor
  · exact integral_nonneg fun x => (clt_cltVN_bounds hm hrow x).1
  · calc cltVN μ H ≤ ∫ _x, R ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            (clt_cltVN_bounds hm hrow x).1) (integrable_const R)
            (Filter.Eventually.of_forall fun x => (clt_cltVN_bounds hm hrow x).2)
      _ = R := by simp

lemma clt_F_meas {n : ℕ} (hm : Measurable (Function.uncurry H)) (a b : Fin (n + 1)) :
    Measurable (cltF μ H a b) := by
  unfold cltF
  have hpair : Measurable (fun Z : Fin (n + 1) → X => (Z a, Z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  exact ((clt_cltG_meas hm).comp hpair).sub measurable_const

lemma clt_F_abs {n : ℕ} (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (a b : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    |cltF μ H a b Z| ≤ 2 * L ^ 2 := by
  have hV : |cltVN μ H| ≤ L ^ 2 := by
    have hmeas : Measurable (fun x => cltG μ H x x) :=
      (clt_cltG_meas hm).comp (measurable_id.prodMk measurable_id)
    exact clt_abs_integral_le (ν := μ) hmeas (fun x => clt_cltG_abs (μ := μ) hm hL0 hb x x)
  unfold cltF
  have hG := clt_cltG_abs (μ := μ) hm hL0 hb (Z a) (Z b)
  have hite : |if a = b then cltVN μ H else 0| ≤ L ^ 2 := by
    split_ifs
    · exact hV
    · simp only [abs_zero]; positivity
  calc |cltG μ H (Z a) (Z b) - if a = b then cltVN μ H else 0|
      ≤ |cltG μ H (Z a) (Z b)| + |if a = b then cltVN μ H else 0| := abs_sub _ _
    _ ≤ L ^ 2 + L ^ 2 := add_le_add hG hite
    _ = 2 * L ^ 2 := by ring

lemma clt_F_diag_abs {n : ℕ} (hm : Measurable (Function.uncurry H)) {R : ℝ}
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) (a : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    |cltF μ H a a Z| ≤ R := by
  unfold cltF
  rw [if_pos rfl]
  obtain ⟨h1, h2⟩ := clt_cltVN_bounds hm hrow (Z a)
  obtain ⟨h3, h4⟩ := clt_vN_bounds hm hrow
  rw [abs_le]
  constructor <;> linarith

lemma clt_F_offdiag {n : ℕ} (a b : Fin (n + 1)) (hab : a ≠ b) (Z : Fin (n + 1) → X) :
    cltF μ H a b Z = cltG μ H (Z a) (Z b) := by
  unfold cltF
  rw [if_neg hab, sub_zero]

/-- Centring of the pair term in one of its two coordinates. -/
lemma clt_F_coord_centre {n : ℕ} (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hc2 : ∀ w, ∫ x, H x w ∂μ = 0) (a b k : Fin (n + 1))
    (hk : k = a ∨ k = b) (Z : Fin (n + 1) → X) :
    ∫ x, cltF μ H a b (Function.update Z k x) ∂μ = 0 := by
  by_cases hab : a = b
  · have hka : k = a := by
      rcases hk with h | h
      · exact h
      · exact h.trans hab.symm
    have e : ∀ x, cltF μ H a b (Function.update Z k x) = cltG μ H x x - cltVN μ H := by
      intro x
      unfold cltF
      rw [if_pos hab, ← hab, ← hka]
      simp
    simp only [e]
    have hI : Integrable (fun x => cltG μ H x x) μ :=
      clt_integrable_bdd ((clt_cltG_meas hm).comp (measurable_id.prodMk measurable_id))
        (C := L ^ 2) (fun x => clt_cltG_abs (μ := μ) hm hL0 hb x x)
    rw [integral_sub hI (integrable_const _), integral_const]
    simp [cltVN]
  · rcases hk with hka | hkb
    · have hbk : b ≠ k := fun h => hab (hka.symm.trans h.symm)
      have e : ∀ x, cltF μ H a b (Function.update Z k x) = cltG μ H x (Z b) := by
        intro x
        rw [clt_F_offdiag a b hab]
        simp [hka, Function.update_of_ne (Ne.symm hab)]
      simp only [e]
      exact clt_cltG_centre hm hL0 hb hc2 (Z b)
    · have hak : a ≠ k := fun h => hab (h.trans hkb)
      have e : ∀ x, cltF μ H a b (Function.update Z k x) = cltG μ H (Z a) x := by
        intro x
        rw [clt_F_offdiag a b hab]
        simp [hkb, Function.update_of_ne hab]
      simp only [e]
      have h := clt_cltG_centre hm hL0 hb hc2 (Z a)
      have e2 : ∫ x, cltG μ H (Z a) x ∂μ = ∫ x, cltG μ H x (Z a) ∂μ := by
        congr 1
        funext x
        exact clt_cltG_symm _ _
      rw [e2, h]

end Kernel

end RieszChaos.ProofsB
