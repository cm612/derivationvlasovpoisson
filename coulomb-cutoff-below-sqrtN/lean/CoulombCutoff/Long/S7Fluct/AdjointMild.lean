module

public import CoulombCutoff.Long.S1Intro.FluctDefs
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The adjoint linearised equation from abstract source and flow bounds (rev3 §7, B.7.1 support)

Support for `adjoint_bounds` and `adjoint_unique` (rev3 L2188-2206, R3.7.1; node B.7.1). The
construction of A.S5.9 (`adjoint_solution_C2b`, iteration of the mild operator `adjointMild` along
the characteristics) uses the datum only through six facts on `[-1, T+1]`: the Poisson estimate
`‖A_r‖_{C²} ≲ ‖b_r‖_{C²}` for the source `A = adjointSource`, its linearity, its continuity in
`(r, x)`, the `C²` bounds of the characteristics `χ_{r,s}` and the continuity of `∇χ_{r,s}` in the
initial time. Here these facts are hypotheses (`AdjointInput`), together with the `j = 0` bound
`|A_r(x)| ≤ C₀ sup |b_r|` (integration by parts in `w`, rev3 L2193-2194) and a bound on the field.
From them:
* `AdjointInput.fixedPoint`, `AdjointInput.isAdjointSolution`: the A.S5.9 construction (ported
  verbatim, the datum replaced by `AdjointInput`), with a radius linear in the `C²_b` norm of the
  final datum;
* `AdjointInput.mild_window`: every solution in the `C²_b` class satisfies the mild equation on the
  open window (derivative along the characteristics and the fundamental theorem of calculus);
* `gronwall_iter`, `AdjointInput.abs_le_of_window`, `AdjointInput.abs_le_of_mild`: the `j = 0`
  bound `|b_s| ≤ M e^{C₀ |s - t|}` by Picard iteration of the integral inequality;
* `AdjointInput.unique`: uniqueness in the `C²_b` class on the open window;
* `AdjointInput.bounds`: existence with the `j = 2` and `j = 0` bounds (statement of
  `adjoint_bounds` for one solution and one family of characteristics).

Differs from the paper: none in substance; the constants are explicit in `CA, Cχ, C₀, T`.

Main declarations: `AdjointInput`, `AdjointInput.fixedPoint`, `AdjointInput.isAdjointSolution`,
`AdjointInput.mild_window`, `gronwall_iter`, `AdjointInput.unique`, `AdjointInput.bounds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The facts on the solution `f` and its characteristics `χ` on `[-1, T+1]` that the adjoint
equation uses (B.7.1 helper): the source `A = adjointSource ω f` maps `C²_b(Λ)` to `C²_b(C_A Λ)`
(Poisson estimates), is linear, satisfies `|A_r(x)| ≤ C₀ sup|b_r|` (integration by parts in `w`),
is jointly continuous when `∇_v b` is; `χ_{r,s} ∈ C²` with bounds `Cχ`, `∇χ_{r,s}` is continuous
in `s`; `|E_r| ≤ CE`. -/
structure AdjointInput (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase)
    (T CA Cχ C0 CE : ℝ) : Prop where
  /-- `ω = ±1`. -/
  omega : ω = 1 ∨ ω = -1
  /-- `T > 0`. -/
  T_pos : 0 < T
  /-- `f` is a classical solution. -/
  sol : IsClassicalVPSolution ω f
  /-- `χ` are its characteristics. -/
  char : IsVlasovCharacteristic ω f χ
  /-- `C_A ≥ 0`. -/
  CA_nonneg : 0 ≤ CA
  /-- `Cχ ≥ 1`. -/
  one_le_Cχ : 1 ≤ Cχ
  /-- `C₀ ≥ 0`. -/
  C0_nonneg : 0 ≤ C0
  /-- `CE ≥ 0`. -/
  CE_nonneg : 0 ≤ CE
  /-- `|E_r| ≤ CE`. -/
  field_le : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖selfField ω f r x‖ ≤ CE
  /-- Poisson estimates. -/
  src_c2 : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ : ℝ),
    IsC2Bounded Λ (b r) → IsC2Bounded (CA * Λ) (adjointSource ω f b r)
  /-- Linearity. -/
  src_sub : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b b' : ℝ → Phase → ℝ) (Λ : ℝ),
    IsC2Bounded Λ (b r) → IsC2Bounded Λ (b' r) →
      adjointSource ω f (b - b') r = adjointSource ω f b r - adjointSource ω f b' r
  /-- The `j = 0` bound. -/
  src_abs : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ M : ℝ),
    IsC2Bounded Λ (b r) → (∀ z, |b r z| ≤ M) → ∀ x, |adjointSource ω f b r x| ≤ C0 * M
  /-- Joint continuity. -/
  src_cont : ∀ (b : ℝ → Phase → ℝ) (Λ : ℝ), (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded Λ (b r)) →
    ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2) (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) →
    ContinuousOn (fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)
  /-- `χ_{r,s} ∈ C²` with bounds. -/
  char_c2 : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
    ContDiff ℝ 2 (χ r s) ∧ ∀ z, ‖fderiv ℝ (χ r s) z‖ ≤ Cχ ∧ ‖iteratedFDeriv ℝ 2 (χ r s) z‖ ≤ Cχ
  /-- Continuity of `∇χ_{r,s}` in the initial time. -/
  char_init : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (χ r p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)

/-- The Volterra constant `2 (Cχ² + Cχ)(1 + C_A)` (B.7.1 helper). -/
noncomputable def adjointVolConst (CA Cχ : ℝ) : ℝ := 2 * (Cχ ^ 2 + Cχ) * (1 + CA)

/-- The fixed-point constant `C_V ∑ₙ (C_V (T+2))ⁿ/n!` (B.7.1 helper). -/
noncomputable def adjointFPConst (T CA Cχ : ℝ) : ℝ :=
  adjointVolConst CA Cχ * ∑' n : ℕ, (adjointVolConst CA Cχ * (T + 2)) ^ n / n.factorial


/-- `-g` stays in the `C²_b` ball of `g` (B.7.1 helper). -/
theorem IsC2Bounded.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : ℝ}
    {g : E → ℝ} (h : IsC2Bounded Λ g) : IsC2Bounded Λ (-g) := by
  refine ⟨h.1.neg, fun k hk z => ?_⟩
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact h.2 k hk z

/-- Difference of two `C²_b` functions (B.7.1 helper). -/
theorem IsC2Bounded.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ Λ' : ℝ}
    {g g' : E → ℝ} (h : IsC2Bounded Λ g) (h' : IsC2Bounded Λ' g') :
    IsC2Bounded (Λ + Λ') (g - g') := by
  have h2 := h.add h'.neg
  have e : (fun z => g z + (-g') z) = g - g' := by
    funext z; simp [sub_eq_add_neg]
  rwa [e] at h2

/-- A function in some `C²_b` ball lies in a smallest one (B.7.1 helper): the infimum of the
admissible radii is admissible. -/
theorem IsC2Bounded.exists_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (h : ∃ Λ : ℝ, IsC2Bounded Λ g) :
    ∃ Λ₀ : ℝ, IsC2Bounded Λ₀ g ∧ ∀ Λ : ℝ, IsC2Bounded Λ g → Λ₀ ≤ Λ := by
  obtain ⟨Λ₁, h₁⟩ := h
  have hne : ({Λ : ℝ | IsC2Bounded Λ g}).Nonempty := ⟨Λ₁, h₁⟩
  have hbdd : BddBelow {Λ : ℝ | IsC2Bounded Λ g} := ⟨0, fun Λ hΛ => IsC2Bounded.nonneg hΛ⟩
  exact ⟨sInf {Λ : ℝ | IsC2Bounded Λ g},
    ⟨h₁.1, fun k hk z => le_csInf hne fun Λ hΛ => hΛ.2 k hk z⟩, fun Λ hΛ => csInf_le hbdd hΛ⟩

/-- A slice of a `C²_b`-bounded family (B.7.1 helper). -/
theorem AdjointC2b.isC2Bounded {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) : IsC2Bounded Λ (b s) :=
  ⟨hb.contDiff s hs, hb.bound s hs⟩

/-- Difference of two `C²_b`-bounded families (B.7.1 helper). -/
theorem AdjointC2b.sub {T Λ Λ' : ℝ} {b b' : ℝ → Phase → ℝ} (hb : AdjointC2b T Λ b)
    (hb' : AdjointC2b T Λ' b') : AdjointC2b T (Λ + Λ') (b - b') :=
  ⟨fun _ hs => ((hb.isC2Bounded hs).sub (hb'.isC2Bounded hs)).1,
    fun _ hs => ((hb.isC2Bounded hs).sub (hb'.isC2Bounded hs)).2⟩

/-- `|∫_s^t F| ≤ |∫_s^t G|` if `|F| ≤ G` on `(s, t]` (either orientation; B.7.1 helper). -/
theorem abs_intervalIntegral_le_of_le {F G : ℝ → ℝ} {s t : ℝ}
    (hG : IntervalIntegrable G volume s t) (h : ∀ r ∈ Set.uIoc s t, |F r| ≤ G r) :
    |∫ r in s..t, F r| ≤ |∫ r in s..t, G r| := by
  rcases le_total s t with hst | hst
  · have := intervalIntegral.norm_integral_le_of_norm_le hst
      (Filter.Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs]; exact h r (by rw [Set.uIoc_of_le hst]; exact hr)) hG
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  · rw [intervalIntegral.integral_symm t s, intervalIntegral.integral_symm t s, abs_neg, abs_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le hst
      (Filter.Eventually.of_forall fun r hr => by
        rw [Real.norm_eq_abs]; exact h r (by rw [Set.uIoc_of_ge hst]; exact hr)) hG.symm
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)

/-- `C₀ |∫_s^t (C₀|r - t|)^k/k!| = (C₀|s - t|)^{k+1}/(k+1)!` (B.7.1 helper). -/
theorem gronwall_term {C0 : ℝ} (hC0 : 0 ≤ C0) (s t : ℝ) (k : ℕ) :
    C0 * |∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)| =
      (C0 * |s - t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have e : (fun r => (C0 * |r - t|) ^ k / (k.factorial : ℝ)) =
      fun r => (C0 ^ k / (k.factorial : ℝ)) * |r - t| ^ k := by
    funext r; rw [mul_pow]; ring
  rw [e, intervalIntegral.integral_const_mul, abs_mul, abs_integral_abs_sub_pow,
    abs_of_nonneg (by positivity : 0 ≤ C0 ^ k / (k.factorial : ℝ)), Nat.factorial_succ, mul_pow]
  push_cast
  field_simp
  ring

/-- **Grönwall by iteration** (B.7.1 helper): if `|u_s| ≤ B` on an interval `J ∋ t` and every
continuous bound `h` of `|u|` on `J` improves to `M + C₀ |∫_s^t h|`, then
`|u_s(z)| ≤ M e^{C₀ |s - t|}` on `J`. -/
theorem gronwall_iter {J : Set ℝ} {t : ℝ} (ht : t ∈ J) {u : ℝ → Phase → ℝ} {M C0 B : ℝ}
    (hM : 0 ≤ M) (hC0 : 0 ≤ C0) (hB : ∀ s ∈ J, ∀ z, |u s z| ≤ B)
    (hstep : ∀ h : ℝ → ℝ, Continuous h → (∀ s ∈ J, ∀ z, |u s z| ≤ h s) →
      ∀ s ∈ J, ∀ z, |u s z| ≤ M + C0 * |∫ r in s..t, h r|) :
    ∀ s ∈ J, ∀ z, |u s z| ≤ M * Real.exp (C0 * |s - t|) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t ht (0 : Phase))
  set hn : ℕ → ℝ → ℝ := fun n s => M * ∑ k ∈ Finset.range n,
    (C0 * |s - t|) ^ k / (k.factorial : ℝ) + B * ((C0 * |s - t|) ^ n / (n.factorial : ℝ))
    with hndef
  have hint : ∀ (k : ℕ) (a : ℝ), IntervalIntegrable
      (fun r => (C0 * |r - t|) ^ k / (k.factorial : ℝ)) volume a t := fun k a =>
    (by fun_prop : Continuous fun r => (C0 * |r - t|) ^ k / (k.factorial : ℝ)).intervalIntegrable _ _
  have key : ∀ n s, M + C0 * |∫ r in s..t, hn n r| ≤ hn (n + 1) s := by
    intro n s
    have hI : ∫ r in s..t, hn n r = M * ∑ k ∈ Finset.range n,
        (∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)) +
          B * ∫ r in s..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ) := by
      simp only [hndef]
      rw [intervalIntegral.integral_add
        (((by fun_prop : Continuous fun r => ∑ k ∈ Finset.range n,
          (C0 * |r - t|) ^ k / (k.factorial : ℝ)).intervalIntegrable _ _).const_mul M)
        ((hint n s).const_mul B), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
          (fun k _ => hint k s)]
    have h1 : C0 * |∫ r in s..t, hn n r| ≤ M * ∑ k ∈ Finset.range n,
        (C0 * |s - t|) ^ (k + 1) / ((k + 1).factorial : ℝ) +
          B * ((C0 * |s - t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      rw [hI]
      have hab := abs_add_le (M * ∑ k ∈ Finset.range n,
        (∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)))
        (B * ∫ r in s..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ))
      rw [abs_mul M, abs_of_nonneg hM, abs_mul B, abs_of_nonneg hB0] at hab
      have h2 := Finset.abs_sum_le_sum_abs (fun k => ∫ r in s..t,
        (C0 * |r - t|) ^ k / (k.factorial : ℝ)) (Finset.range n)
      have h3 : C0 * ∑ k ∈ Finset.range n,
          |∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)| =
            ∑ k ∈ Finset.range n, (C0 * |s - t|) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => gronwall_term hC0 s t k
      have h4 := gronwall_term hC0 s t n
      calc C0 * |M * ∑ k ∈ Finset.range n,
            (∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)) +
            B * ∫ r in s..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ)|
          ≤ C0 * (M * ∑ k ∈ Finset.range n,
              |∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)| +
              B * |∫ r in s..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ)|) :=
            mul_le_mul_of_nonneg_left (hab.trans
              (add_le_add_left (mul_le_mul_of_nonneg_left h2 hM) _)) hC0
        _ = M * (C0 * ∑ k ∈ Finset.range n,
              |∫ r in s..t, (C0 * |r - t|) ^ k / (k.factorial : ℝ)|) +
              B * (C0 * |∫ r in s..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ)|) := by ring
        _ = _ := by rw [h3, h4]
    have h7 : hn (n + 1) s = M * (∑ k ∈ Finset.range n,
        (C0 * |s - t|) ^ (k + 1) / ((k + 1).factorial : ℝ) + 1) +
          B * ((C0 * |s - t|) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      simp only [hndef]
      rw [Finset.sum_range_succ']
      simp
    rw [h7]
    nlinarith [h1]
  have hind : ∀ n, ∀ s ∈ J, ∀ z, |u s z| ≤ hn n s := by
    intro n
    induction n with
    | zero => intro s hs z; simpa [hndef] using hB s hs z
    | succ n ih =>
      intro s hs z
      have hc : Continuous (hn n) := by simp only [hndef]; fun_prop
      exact (hstep (hn n) hc ih s hs z).trans (key n s)
  intro s hs z
  set x := C0 * |s - t| with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : ∀ n : ℕ, |u s z| ≤ M * Real.exp x + B * (x ^ n / (n.factorial : ℝ)) := fun n => by
    have h2 := hind n s hs z
    have h3 := Real.sum_le_exp_of_nonneg hx0 n
    simp only [hndef, ← hx] at h2
    nlinarith [mul_le_mul_of_nonneg_left h3 hM]
  have hlim : Filter.Tendsto (fun n : ℕ => M * Real.exp x + B * (x ^ n / (n.factorial : ℝ)))
      Filter.atTop (nhds (M * Real.exp x + B * 0)) :=
    tendsto_const_nhds.add ((FloorSemiring.tendsto_pow_div_factorial_atTop x).const_mul B)
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim h1

/-- The constant of `AdjointInput.bounds`: `max 1 (max (adjointFPConst T CA Cχ) e^{C₀ (T+2)})`
(B.7.1 helper). -/
noncomputable def adjointBoundConst (T CA Cχ C0 : ℝ) : ℝ :=
  max 1 (max (adjointFPConst T CA Cχ) (Real.exp (C0 * (T + 2))))

namespace AdjointInput

variable {ω : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase} {T CA Cχ C0 CE : ℝ}

/-- `χ` is jointly continuous (B.7.1 helper). -/
theorem cont_char (H : AdjointInput ω f χ T CA Cχ C0 CE) :
    Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2) :=
  IsVlasovCharacteristic.continuous H.omega H.sol H.char

/-- `g ∘ χ_{r,s} ∈ C²_b(C_V Λ)` for `g ∈ C²_b(Λ)` (port of `isC2Bounded_comp_characteristic`;
B.7.1 helper). -/
theorem comp_char (H : AdjointInput ω f χ T CA Cχ C0 CE) {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) (T + 1)) {φ : Phase → ℝ} {Λ : ℝ} (hφ : IsC2Bounded Λ φ) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    IsC2Bounded (2 * (Cχ ^ 2 + Cχ) * Λ) (fun z => φ (χ r s z)) := by
  have hCχ := H.one_le_Cχ
  obtain ⟨h2, hD⟩ := H.char_c2 r hr s hs
  have hΛ : 0 ≤ Λ := hφ.nonneg
  have hφ1 : ∀ y, ‖fderiv ℝ φ y‖ ≤ Λ := fun y => by
    simpa [norm_iteratedFDeriv_one] using hφ.2 1 (by norm_num) y
  have hcomp := norm_iteratedFDeriv_two_comp_le hφ.1 h2 hφ1 (fun y => hφ.2 2 le_rfl y)
    (fun z => (hD z).1) (fun z => (hD z).2)
  have hCV : 1 ≤ 2 * (Cχ ^ 2 + Cχ) := by nlinarith
  refine ⟨hφ.1.comp h2, fun k hk z => ?_⟩
  interval_cases k
  · have h0' : ‖φ (χ r s z)‖ ≤ Λ := by
      simpa [norm_iteratedFDeriv_zero] using hφ.2 0 (by norm_num) (χ r s z)
    rw [norm_iteratedFDeriv_zero]
    exact h0'.trans (le_mul_of_one_le_left hΛ hCV)
  · rw [norm_iteratedFDeriv_one]
    refine ((hcomp z).1).trans ?_
    nlinarith
  · refine ((hcomp z).2).trans (le_of_eq ?_)
    ring

/-- `r ↦ A_r(X_{r,s} z)` is continuous on `[-1, T+1]` for `b` in the Picard class (port of
`AdjointClass.source_comp_continuousOn`; B.7.1 helper). -/
theorem source_comp_continuousOn (H : AdjointInput ω f χ T CA Cχ C0 CE) {Λ' : ℝ}
    {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ' b) (s : ℝ) (z : Phase) :
    ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1) (Set.Icc (-1 : ℝ) (T + 1)) := by
  have hA := H.src_cont b Λ' hb.c2 hb.vGrad_continuousOn
  have hγ : Continuous fun r : ℝ => (r, (χ r s z).1) :=
    continuous_id.prodMk (continuous_fst.comp (H.cont_char.comp
      (by fun_prop : Continuous fun r : ℝ => (r, s, z))))
  exact ContinuousOn.comp (g := fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
    (f := fun r : ℝ => (r, (χ r s z).1)) (s := Set.Icc (-1 : ℝ) (T + 1))
    (t := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) hA hγ.continuousOn
    fun r hr => ⟨hr, Set.mem_univ _⟩

/-- Volterra estimates for the mild operator (port of `adjointMild_volterra`; B.7.1 helper). -/
theorem volterra (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : Phase → ℝ} {Λ : ℝ} (hφ : IsC2Bounded Λ φ) :
    (∀ (b : ℝ → Phase → ℝ) (Λ' : ℝ), AdjointClass T Λ' b →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
        IsC2Bounded (adjointVolConst CA Cχ * Λ + adjointVolConst CA Cχ * Λ' * (T + 2))
          (adjointMild ω f χ t φ b s)) ∧
    (∀ (b b' : ℝ → Phase → ℝ) (Λ' : ℝ) (Δ : ℝ → ℝ), Continuous Δ →
      AdjointClass T Λ' b → AdjointClass T Λ' b' →
      (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (Δ r) (b r - b' r)) →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
        IsC2Bounded (adjointVolConst CA Cχ * |∫ r in s..t, Δ r|)
          (adjointMild ω f χ t φ b s - adjointMild ω f χ t φ b' s)) := by
  have hT := H.T_pos
  set CV₁ := 2 * (Cχ ^ 2 + Cχ) with hCV₁def
  have hCV₁ : 1 ≤ CV₁ := by have := H.one_le_Cχ; nlinarith
  have hCA0 := H.CA_nonneg
  have e : adjointVolConst CA Cχ = CV₁ * (1 + CA) := rfl
  rw [e]
  have hcomp : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (CV₁ * Λ) (fun z => φ (χ r s z)) :=
    fun r hr φ Λ hφ s hs => H.comp_char hr hφ hs
  clear_value CV₁
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsrc : ∀ (b : ℝ → Phase → ℝ) (Λ' : ℝ), AdjointClass T Λ' b → ∀ s z,
      ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1) (Set.Icc (-1 : ℝ) (T + 1)) :=
    fun b Λ' hb s z => H.source_comp_continuousOn hb s z
  have hsub : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), Set.uIcc s t ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => Set.uIcc_subset_Icc hs htI
  refine ⟨fun b Λ' hb s hs => ?_, fun b b' Λ' Δ hΔ hb hb' hd s hs => ?_⟩
  · have hΛ := hφ.nonneg
    have hΛ' := hb.nonneg hT
    have hG := (c2Bounded_intervalIntegral (F := fun r z => adjointSource ω f b r (χ r s z).1)
      (M := fun _ => CV₁ * (CA * Λ')) (a := s) (b := t) continuousOn_const
      (fun r hr => hcomp r (hsub s hs hr) _ _
        (H.src_c2 r (hsub s hs hr) b Λ' (hb.c2 r (hsub s hs hr))).comp_fst s hs)
      (fun z => (hsrc b Λ' hb s z).mono (hsub s hs))).1
    have h1 := (hcomp t htI φ Λ hφ s hs).add hG
    refine h1.mono ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ CV₁ * (CA * Λ'))]
    have hts : |t - s| ≤ T + 2 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have a1 : CV₁ * Λ ≤ CV₁ * (1 + CA) * Λ := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ CV₁) hCA0) hΛ]
    have a2 : |t - s| * (CV₁ * (CA * Λ')) ≤ CV₁ * (1 + CA) * Λ' * (T + 2) := by
      have h0' : 0 ≤ CV₁ * (CA * Λ') := by positivity
      calc |t - s| * (CV₁ * (CA * Λ')) ≤ (T + 2) * (CV₁ * (CA * Λ')) :=
            mul_le_mul_of_nonneg_right hts h0'
        _ ≤ CV₁ * (1 + CA) * Λ' * (T + 2) := by
            nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ CV₁) hΛ')
              (by linarith : (0 : ℝ) ≤ T + 2)]
    linarith
  · have hcb := hsrc b Λ' hb s
    have hcb' := hsrc b' Λ' hb' s
    have hAsub : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
        adjointSource ω f (b - b') r x = adjointSource ω f b r x - adjointSource ω f b' r x :=
      fun r hr x => congrFun (H.src_sub r hr b b' Λ' (hb.c2 r hr) (hb'.c2 r hr)) x
    have e : adjointMild ω f χ t φ b s - adjointMild ω f χ t φ b' s =
        fun z => ∫ r in s..t, adjointSource ω f (b - b') r (χ r s z).1 := by
      funext z
      simp only [Pi.sub_apply, adjointMild]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hcb z).mono (hsub s hs)).intervalIntegrable
        ((hcb' z).mono (hsub s hs)).intervalIntegrable]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [hAsub r (hsub s hs hr)]
    rw [e]
    have hG := (c2Bounded_intervalIntegral
      (F := fun r z => adjointSource ω f (b - b') r (χ r s z).1)
      (M := fun r => CV₁ * (CA * Δ r)) (a := s) (b := t)
      (by fun_prop : Continuous fun r => CV₁ * (CA * Δ r)).continuousOn
      (fun r hr => hcomp r (hsub s hs hr) _ _
        (H.src_c2 r (hsub s hs hr) (b - b') (Δ r) (hd r (hsub s hs hr))).comp_fst s hs)
      (fun z => (((hcb z).sub (hcb' z)).mono (hsub s hs)).congr fun r hr => by
        rw [hAsub r (hsub s hs hr)]; rfl)).1
    refine IsC2Bounded.mono (Λ := |∫ r in s..t, CV₁ * (CA * Δ r)|) hG ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, abs_mul,
      abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ CV₁), abs_of_nonneg hCA0]
    have := abs_nonneg (∫ r in s..t, Δ r)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CV₁) this]

/-- Joint continuity of `∇(𝓜 b)` (port of `adjointMild_continuousOn_fderiv`; B.7.1 helper). -/
theorem continuousOn_fderiv (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ} {Λ Λ' : ℝ} (hφ : IsC2Bounded Λ φ)
    {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ' b) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (adjointMild ω f χ t φ b p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  have hT := H.T_pos
  set CV₁ := 2 * (Cχ ^ 2 + Cχ) with hCV₁def
  have hcomp : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (CV₁ * Λ) (fun z => φ (χ r s z)) :=
    fun r hr φ Λ hφ s hs => H.comp_char hr hφ hs
  clear_value CV₁
  have hCA0 := H.CA_nonneg
  have hCχ := H.one_le_Cχ
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hχc := H.cont_char
  have hsub : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), Set.uIcc s t ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => Set.uIcc_subset_Icc hs htI
  have hΛ' := hb.nonneg hT
  have hAc : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (CA * Λ') (adjointSource ω f b r) :=
    fun r hr => H.src_c2 r hr b Λ' (hb.c2 r hr)
  have hAd : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
      ‖fderiv ℝ (adjointSource ω f b r) x‖ ≤ CA * Λ' := fun r hr x => by
    simpa [norm_iteratedFDeriv_one] using (hAc r hr).2 1 (by norm_num) x
  have hFd : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
      ContDiff ℝ 2 (fun z => adjointSource ω f b r (χ r s z).1) := fun s hs r hr =>
    (hAc r hr).1.comp (contDiff_fst.comp (H.char_c2 r hr s hs).1)
  have hGform : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z =
        (fderiv ℝ (adjointSource ω f b r) (χ r s z).1).comp
          ((ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (χ r s) z)) := by
    intro s hs r hr z
    have h1 : DifferentiableAt ℝ (adjointSource ω f b r) (χ r s z).1 :=
      (hAc r hr).1.differentiable (by norm_num) _
    have h2 : DifferentiableAt ℝ (χ r s) z :=
      (H.char_c2 r hr s hs).1.differentiable (by norm_num) z
    have h3 : DifferentiableAt ℝ (fun w : Phase => adjointSource ω f b r w.1) (χ r s z) :=
      h1.comp (χ r s z) differentiableAt_fst
    have e := fderiv_comp z h3 h2
    have e2 := fderiv_comp (χ r s z) h1 (differentiableAt_fst (p := χ r s z))
    rw [fderiv_fst] at e2
    show fderiv ℝ ((fun w : Phase => adjointSource ω f b r w.1) ∘ χ r s) z = _
    rw [e]
    have e3 : fderiv ℝ (fun w : Phase => adjointSource ω f b r w.1) (χ r s z) =
        (fderiv ℝ (adjointSource ω f b r) (χ r s z).1).comp (ContinuousLinearMap.fst ℝ Pos Pos) :=
      e2
    rw [e3, ContinuousLinearMap.comp_assoc]
  have hGb : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      ‖fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z‖ ≤ CA * Λ' * Cχ := by
    intro s hs r hr z
    rw [hGform s hs r hr z]
    have hD := H.char_c2 r hr s hs
    have h4 : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (χ r s) z)‖ ≤ Cχ :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos))).trans
        (hD.2 z).1
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (hAd r hr _) h4 (norm_nonneg _) (by positivity)
  have hGc : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ContinuousOn
      (fun p : ℝ × Phase => fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    intro r hr
    have hg : Continuous fun p : ℝ × Phase =>
        fderiv ℝ (adjointSource ω f b r) (χ r p.1 p.2).1 :=
      ((hAc r hr).1.continuous_fderiv (by norm_num)).comp
        (continuous_fst.comp (hχc.comp (by fun_prop : Continuous fun p : ℝ × Phase =>
          (r, p.1, p.2))))
    have hf' : ContinuousOn (fun p : ℝ × Phase =>
        (ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (χ r p.1) p.2))
        (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
      continuousOn_const.clm_comp (H.char_init r hr)
    exact (hg.continuousOn.clm_comp hf').congr fun p hp => hGform p.1 hp.1 r hr p.2
  have hsrc : ∀ s z, ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1)
      (Set.Icc (-1 : ℝ) (T + 1)) :=
    fun s z => H.source_comp_continuousOn hb s z
  have hmeas : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, AEStronglyMeasurable
      (fun r => fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z)
      (volume.restrict (Set.Icc (-1 : ℝ) (T + 1))) := by
    intro s hs z
    refine aestronglyMeasurable_fderiv_apply_of_ae
      (G := fun r z => adjointSource ω f b r (χ r s z).1)
      (fun y => (hsrc s y).aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (hFd s hs r hr).differentiable (by norm_num) z
  have hGint : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ∀ a ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ a' ∈ Set.Icc (-1 : ℝ) (T + 1),
      IntervalIntegrable (fun r => fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z)
        volume a a' := by
    intro s hs z a ha a' ha'
    have hsub' : Set.uIoc a a' ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha ha')
    have hm : AEStronglyMeasurable
        (fun r => fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z)
        (volume.restrict (Set.uIoc a a')) :=
      (hmeas s hs z).mono_measure (Measure.restrict_mono hsub' le_rfl)
    refine (intervalIntegrable_iff).2 ?_
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a a')) :=
      ⟨by rw [Measure.restrict_apply_univ]; simp [Set.uIoc]⟩
    refine Integrable.of_bound (C := CA * Λ' * Cχ) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hGb s hs r (hsub' hr) z
  have hmild : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      fderiv ℝ (adjointMild ω f χ t φ b s) z =
        (fderiv ℝ φ (χ t s z)).comp (fderiv ℝ (χ t s) z) +
          ∫ r in s..t, fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z := by
    intro s hs z
    have h2 : DifferentiableAt ℝ (χ t s) z :=
      (H.char_c2 t htI s hs).1.differentiable (by norm_num) z
    have hG := (c2Bounded_intervalIntegral
      (F := fun r z => adjointSource ω f b r (χ r s z).1)
      (M := fun _ => CV₁ * (CA * Λ')) (a := s) (b := t) continuousOn_const
      (fun r hr => hcomp r (hsub s hs hr) _ _ (hAc r (hsub s hs hr)).comp_fst s hs)
      (fun z => (hsrc s z).mono (hsub s hs))).2 z
    have h1 := ((hφ.1.differentiable (by norm_num) (χ t s z)).hasFDerivAt.comp z
      h2.hasFDerivAt).add hG
    exact h1.fderiv
  have hT1 : ContinuousOn (fun p : ℝ × Phase =>
      (fderiv ℝ φ (χ t p.1 p.2)).comp (fderiv ℝ (χ t p.1) p.2))
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
    (((hφ.1.continuous_fderiv (by norm_num)).comp (hχc.comp
      (by fun_prop : Continuous fun p : ℝ × Phase => (t, p.1, p.2)))).continuousOn).clm_comp
      (H.char_init t htI)
  have hT2 : ContinuousOn (fun p : ℝ × Phase =>
      ∫ r in p.1..t, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    rintro ⟨s₀, z₀⟩ hp
    have hs₀ : s₀ ∈ Set.Icc (-1 : ℝ) (T + 1) := hp.1
    have hsub0 : Set.uIoc s₀ t ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
      Set.uIoc_subset_uIcc.trans (hsub s₀ hs₀)
    have P1 : ContinuousWithinAt (fun p : ℝ × Phase =>
        ∫ r in s₀..t, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
        (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) (s₀, z₀) := by
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ => CA * Λ' * Cχ) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp'
        exact (hmeas p.1 hp'.1 p.2).mono_measure (Measure.restrict_mono hsub0 le_rfl)
      · filter_upwards [self_mem_nhdsWithin] with p hp'
        exact Filter.Eventually.of_forall fun r hr => hGb p.1 hp'.1 r (hsub0 hr) p.2
      · exact Filter.Eventually.of_forall fun r hr => (hGc r (hsub0 hr)).continuousWithinAt hp
    have P2 : Filter.Tendsto (fun p : ℝ × Phase =>
        ∫ r in p.1..s₀, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
        (nhdsWithin (s₀, z₀) (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)) (nhds 0) := by
      refine squeeze_zero_norm' (a := fun p : ℝ × Phase => CA * Λ' * Cχ * |s₀ - p.1|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp'
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
          hGb p.1 hp'.1 r ((Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hp'.1 hs₀)) hr) p.2
      · have hcn : Continuous fun p : ℝ × Phase => CA * Λ' * Cχ * |s₀ - p.1| := by fun_prop
        have := (hcn.tendsto (s₀, z₀)).mono_left
          (nhdsWithin_le_nhds (s := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ))
        simpa using this
    have P2' : ContinuousWithinAt (fun p : ℝ × Phase =>
        ∫ r in p.1..s₀, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
        (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) (s₀, z₀) := by
      unfold ContinuousWithinAt
      simpa using P2
    refine (P2'.add P1).congr (fun p hp' => ?_) (by simp)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hGint p.1 hp'.1 p.2 _ hp'.1 _ hs₀) (hGint p.1 hp'.1 p.2 _ hs₀ _ htI)).symm
  exact (hT1.add hT2).congr fun p hp => hmild p.1 hp.1 p.2

/-- Picard iteration: the mild equation has a fixed point in the Picard class of radius
`adjointFPConst T CA Cχ * Λ` (port of `adjointMild_fixedPoint`; B.7.1 helper). -/
theorem fixedPoint (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {φ : Phase → ℝ} {Λ : ℝ} (hφ : IsC2Bounded Λ φ) :
    ∃ b : ℝ → Phase → ℝ, AdjointClass T (adjointFPConst T CA Cχ * Λ) b ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z := by
  have hT := H.T_pos
  obtain ⟨hV1, hV2⟩ := H.volterra ht hφ
  have hCV : 1 ≤ adjointVolConst CA Cχ := by
    have h1 := H.one_le_Cχ
    have h2 := H.CA_nonneg
    simp only [adjointVolConst]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 2 * (Cχ ^ 2 + Cχ)) h2]
  set CV := adjointVolConst CA Cχ with hCVdef
  set K : ℝ := CV * (T + 2) with hK
  set v : ℕ → ℝ := fun n => CV * Λ * K ^ n / n.factorial with hvdef
  have hΛ := hφ.nonneg
  have hK0 : 0 ≤ K := by positivity
  have hv : Summable v := by
    have := (Real.summable_pow_div_factorial K).mul_left (CV * Λ)
    refine this.congr fun n => ?_
    simp only [hvdef]; ring
  have hv0 : ∀ n, 0 ≤ v n := fun n => by positivity
  have hsumv : ∑' n, v n = adjointFPConst T CA Cχ * Λ := by
    have e : v = fun n => (CV * Λ) * (K ^ n / n.factorial) := by
      funext n; simp only [hvdef]; ring
    rw [e, tsum_mul_left]
    simp only [adjointFPConst, ← hCVdef, ← hK]
    ring
  have hcls : ∀ (b : ℝ → Phase → ℝ) (R : ℝ), AdjointClass T R b →
      AdjointClass T (CV * Λ + CV * R * (T + 2)) (adjointMild ω f χ t φ b) := fun b R hb =>
    ⟨fun s hs => hV1 b R hb s hs, H.continuousOn_fderiv ht hφ hb⟩
  let bs : ℕ → ℝ → Phase → ℝ := fun n =>
    Nat.rec (fun _ _ => (0 : ℝ)) (fun _ bn => adjointMild ω f χ t φ bn) n
  have hbsS : ∀ n, bs (n + 1) = adjointMild ω f χ t φ (bs n) := fun n => rfl
  have hclass : ∀ n, ∃ R, AdjointClass T R (bs n) := by
    intro n
    induction n with
    | zero => exact ⟨0, adjointClass_zero T⟩
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      exact ⟨_, hbsS n ▸ hcls _ _ hR⟩
  set Δ : ℕ → ℝ → ℝ := fun n r => CV * Λ * (CV * |r - t|) ^ n / n.factorial with hΔdef
  have hdiff : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
      IsC2Bounded (Δ n r) (bs (n + 1) r - bs n r) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have h := hV1 (bs 0) 0 (adjointClass_zero T) r hr
      have e : bs (0 + 1) r - bs 0 r = adjointMild ω f χ t φ (bs 0) r := by
        funext z; simp [bs]
      rw [e]
      refine h.mono (le_of_eq ?_)
      simp [hΔdef]
    | succ n ih =>
      intro r hr
      obtain ⟨R1, hR1⟩ := hclass (n + 1)
      obtain ⟨R0, hR0⟩ := hclass n
      have hΔc : Continuous (Δ n) := by simp only [hΔdef]; fun_prop
      have h := hV2 (bs (n + 1)) (bs n) (max R1 R0) (Δ n) hΔc (hR1.mono (le_max_left _ _))
        (hR0.mono (le_max_right _ _)) ih r hr
      rw [← hbsS (n + 1), ← hbsS n] at h
      refine h.mono (le_of_eq ?_)
      have e1 : (fun u => Δ n u) =
          fun u => (CV * Λ * CV ^ n / n.factorial) * |u - t| ^ n := by
        funext u; simp only [hΔdef]; rw [mul_pow]; ring
      rw [e1, intervalIntegral.integral_const_mul, abs_mul, abs_integral_abs_sub_pow,
        abs_of_nonneg (by positivity : 0 ≤ CV * Λ * CV ^ n / n.factorial)]
      simp only [hΔdef]
      rw [Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      ring
  have hΔv : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), Δ n r ≤ v n := by
    intro n r hr
    have hrt : CV * |r - t| ≤ K := by
      rw [hK]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
    simp only [hΔdef, hvdef]
    gcongr
  have hd : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (v n) (bs (n + 1) r - bs n r) :=
    fun n r hr => (hdiff n r hr).mono (hΔv n r hr)
  set bL : ℝ → Phase → ℝ := fun s z => ∑' n, (bs (n + 1) s z - bs n s z) with hbL
  have hsumm : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      Summable fun n => bs (n + 1) s z - bs n s z := fun s hs z =>
    Summable.of_norm_bounded hv fun n => by
      simpa [norm_iteratedFDeriv_zero] using (hd n s hs).2 0 (by norm_num) z
  have hbsum : ∀ n s z, ∑ i ∈ Finset.range n, (bs (i + 1) s z - bs i s z) = bs n s z := by
    intro n s z
    rw [Finset.sum_range_sub (fun i => bs i s z)]
    simp [bs]
  have hC2 : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (∑' n, v n) (bL s) := fun s hs =>
    isC2Bounded_tsum (g := fun n => bs (n + 1) s - bs n s) (fun n => hd n s hs) hv
  have hcont : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (bL p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    have e : ∀ p ∈ Set.Icc (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase),
        fderiv ℝ (bL p.1) p.2 = ∑' n, fderiv ℝ (bs (n + 1) p.1 - bs n p.1) p.2 := by
      rintro ⟨s, z⟩ ⟨hs, -⟩
      exact fderiv_tsum_apply (f := fun n => bs (n + 1) s - bs n s) hv
        (fun n => (hd n s hs).1.differentiable (by norm_num))
        (fun n y => by simpa [norm_iteratedFDeriv_one] using (hd n s hs).2 1 (by norm_num) y)
        (hsumm s hs 0) z
    refine (continuousOn_tsum (u := v) (fun n => ?_) hv fun n p hp => ?_).congr e
    · obtain ⟨R1, hR1⟩ := hclass (n + 1)
      obtain ⟨R0, hR0⟩ := hclass n
      refine (hR1.cont.sub hR0.cont).congr fun p hp => ?_
      exact fderiv_sub ((hR1.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)
        ((hR0.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)
    · simpa [norm_iteratedFDeriv_one] using (hd n p.1 hp.1).2 1 (by norm_num) p.2
  have hLcls : AdjointClass T (∑' n, v n) bL := ⟨hC2, hcont⟩
  refine ⟨bL, hLcls.mono (le_of_eq hsumv), fun s hs z => ?_⟩
  have hT1 : Filter.Tendsto (fun n => bs n s z) Filter.atTop (nhds (bL s z)) := by
    have := (hsumm s hs z).hasSum.tendsto_sum_nat
    simpa [hbsum] using this
  have htail : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
      IsC2Bounded (∑' m, v (m + n)) (bL r - bs n r) := by
    intro n r hr
    have h := isC2Bounded_tsum (g := fun m => bs (m + n + 1) r - bs (m + n) r)
      (fun m => hd (m + n) r hr) ((summable_nat_add_iff n).2 hv)
    refine (show bL r - bs n r = fun z => ∑' m, (bs (m + n + 1) r - bs (m + n) r) z from ?_) ▸ h
    funext z
    have h2 := (hsumm r hr z).sum_add_tsum_nat_add n
    rw [hbsum] at h2
    simp only [Pi.sub_apply, hbL]
    rw [← h2]
    ring
  have hT2 : Filter.Tendsto (fun n => adjointMild ω f χ t φ (bs n) s z) Filter.atTop
      (nhds (adjointMild ω f χ t φ bL s z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun n => CV * (T + 2) * ∑' m, v (m + n)) Filter.atTop
        (nhds 0) := by
      simpa using (tendsto_sum_nat_add v).const_mul (CV * (T + 2))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    · obtain ⟨R0, hR0⟩ := hclass n
      have h := hV2 bL (bs n) (max (∑' n, v n) R0) (fun _ => ∑' m, v (m + n)) continuous_const
        (hLcls.mono (le_max_left _ _)) (hR0.mono (le_max_right _ _)) (htail n) s hs
      have h0 := h.2 0 (by norm_num) z
      rw [norm_iteratedFDeriv_zero, intervalIntegral.integral_const, smul_eq_mul] at h0
      rw [norm_sub_rev]
      refine h0.trans ?_
      have hts : |t - s| ≤ T + 2 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have hε0 : 0 ≤ ∑' m, v (m + n) := tsum_nonneg fun m => hv0 _
      rw [abs_mul, abs_of_nonneg hε0]
      calc CV * (|t - s| * ∑' m, v (m + n)) ≤ CV * ((T + 2) * ∑' m, v (m + n)) := by
            gcongr
        _ = CV * (T + 2) * ∑' m, v (m + n) := by ring
  have hT1' := hT1.comp (Filter.tendsto_add_atTop_nat 1)
  have e : (fun n => bs n s z) ∘ (fun n => n + 1) = fun n => adjointMild ω f χ t φ (bs n) s z :=
    funext fun n => by simp only [Function.comp_apply, hbsS]
  rw [e] at hT1'
  exact tendsto_nhds_unique hT1' hT2

/-- A fixed point of `𝓜` in the Picard class solves the adjoint equation on `(-1, T+1)` with
`b_t = φ` (port of `adjointMild_isAdjointSolution`; B.7.1 helper). -/
theorem isAdjointSolution (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ} {C : ℝ} {b : ℝ → Phase → ℝ}
    (hb : AdjointClass T C b)
    (hfix : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z) :
    IsAdjointSolution ω f T t φ b := by
  have hω' := H.omega
  have hf := H.sol
  have hχ := H.char
  set I := Set.Icc (-1 : ℝ) (T + 1) with hI
  have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hA := H.src_cont b C hb.c2 hb.vGrad_continuousOn
  have halong : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      HasDerivAt (fun u => b u (χ u s z)) (-adjointSource ω f b s z.1) s := by
    intro s hs z
    have hsI : s ∈ I := Set.Ioo_subset_Icc_self hs
    have hg : ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1) I :=
      H.source_comp_continuousOn hb s z
    have hInt : HasDerivAt (fun u => ∫ r in u..t, adjointSource ω f b r (χ r s z).1)
        (-adjointSource ω f b s (χ s s z).1) s :=
      intervalIntegral.integral_hasDerivAt_left
        ((hg.mono (Set.uIcc_subset_Icc hsI htI)).intervalIntegrable)
        ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hg.continuousAt (Icc_mem_nhds hs.1 hs.2))
    rw [hχ.self] at hInt
    refine (hInt.const_add (φ (χ t s z))).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    rw [hfix u hu]
    simp only [adjointMild]
    rw [IsVlasovCharacteristic.comp hω' hf hχ t u s z]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [IsVlasovCharacteristic.comp hω' hf hχ r u s z]
  set D : ℝ → Phase → (ℝ × Phase →L[ℝ] ℝ) := fun s z =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (-adjointSource ω f b s z.1 -
      fderiv ℝ (b s) z (z.2, selfField ω f s z.1))).coprod (fderiv ℝ (b s) z) with hD
  have hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      HasFDerivAt (fun p : ℝ × Phase => b p.1 p.2) (D s z) (s, z) := by
    intro s hs z
    have hN : I ×ˢ (Set.univ : Set Phase) ∈ nhds (s, z) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem
    have hγ : HasDerivAt (fun u => χ u s z) (z.2, selfField ω f s z.1) s := by
      simpa [hχ.self] using hχ.deriv s z s
    exact hasFDerivAt_uncurry_of_hasDerivAt_along (b := b) (γ := fun u => χ u s z)
      (Filter.mem_of_superset hN fun p hp => (hb.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)
      (hb.cont.continuousAt hN) hγ (hχ.self s z) (halong s hs z)
  have hsubI : Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) ⊆ I ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Icc_self le_rfl
  have hDc : ContinuousOn (fun p : ℝ × Phase => D p.1 p.2)
      (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    have hF : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
        (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := hb.cont.mono hsubI
    have hA' : ContinuousOn (fun p : ℝ × Phase => adjointSource ω f b p.1 p.2.1)
        (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
      (ContinuousOn.comp (g := fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
        (f := fun p : ℝ × Phase => (p.1, p.2.1)) (s := I ×ˢ Set.univ) (t := I ×ˢ Set.univ) hA
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun p (hp : p ∈ I ×ˢ (Set.univ : Set Phase)) => ⟨hp.1, Set.mem_univ _⟩).mono hsubI
    have hV : Continuous (fun p : ℝ × Phase => ((p.2.2, selfField ω f p.1 p.2.1) : Phase)) :=
      (continuous_snd.comp continuous_snd).prodMk
        (hf.field_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hsc := hA'.neg.sub (hF.clm_apply hV.continuousOn)
    have h1 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ
      (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hsc
    exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn (h1.prodMk hF)
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hCD : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2)
      (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    have : ContDiffOn ℝ ((0 : ℕ) + 1) (fun p : ℝ × Phase => b p.1 p.2)
        (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun p (hp : p ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) =>
        (hderiv p.1 hp.1 p.2).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (contDiffOn_zero.2 hDc).congr
        fun p (hp : p ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) =>
          (hderiv p.1 hp.1 p.2).fderiv
    simpa using this
  refine ⟨⟨hCD, fun s hs x v => ?_⟩, ?_⟩
  · rw [(hderiv s hs (x, v)).fderiv]
    simp only [hD, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply]
    have h1 : (1 : ℝ →L[ℝ] ℝ) 1 = 1 := rfl
    rw [h1, one_smul]
    ring
  · funext z
    rw [hfix t htI z]
    simp only [adjointMild, intervalIntegral.integral_same, add_zero, hχ.self]


/-- The derivative along a characteristic of a solution of the adjoint equation on the window
(rev3 `eq:adjoint`; B.7.1 helper): `d/du b_u(χ_{u,s} z) = -A_u(X_{u,s} z)`. -/
theorem hasDerivAt_along (H : AdjointInput ω f χ T CA Cχ C0 CE) {b : ℝ → Phase → ℝ}
    (hb : IsAdjointEquation ω f T b) (s : ℝ) (z : Phase) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) (T + 1)) :
    HasDerivAt (fun u => b u (χ u s z)) (-adjointSource ω f b u (χ u s z).1) u := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : ((u, χ u s z) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) :=
    ⟨hu, Set.mem_univ _⟩
  have hD := ((hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt
    (hopen.mem_nhds hmem)).hasFDerivAt
  have hγ : HasDerivAt (fun r => ((r, χ r s z) : ℝ × Phase))
      ((1 : ℝ), ((χ u s z).2, selfField ω f u (χ u s z).1)) u :=
    (hasDerivAt_id' u).prodMk (H.char.deriv s z u)
  have h1 := hD.comp_hasDerivAt u hγ
  have heq := hb.equation u hu (χ u s z).1 (χ u s z).2
  rw [Prod.mk.eta] at heq
  rw [heq] at h1
  exact h1

/-- **Mild form on the window** (B.7.1 helper): a solution of the adjoint equation with `C²_b`
bounds satisfies `b_s(z) = b_t(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr` for `s, t ∈ (-1, T+1)`, the
integrand being interval integrable (it is a derivative, bounded by `C₀ Λ`). -/
theorem mild_window (H : AdjointInput ω f χ T CA Cχ C0 CE) {b : ℝ → Phase → ℝ}
    (hb : IsAdjointEquation ω f T b) {Λ : ℝ} (hbC : AdjointC2b T Λ b) {s t : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1)) (z : Phase) :
    IntervalIntegrable (fun r => adjointSource ω f b r (χ r s z).1) volume s t ∧
      b s z = b t (χ t s z) + ∫ r in s..t, adjointSource ω f b r (χ r s z).1 := by
  set g : ℝ → ℝ := fun u => b u (χ u s z) with hg
  have hsub : Set.uIcc s t ⊆ Set.Ioo (-1 : ℝ) (T + 1) := Set.ordConnected_Ioo.uIcc_subset hs ht
  have hder : ∀ u ∈ Set.uIcc s t, HasDerivAt g (-adjointSource ω f b u (χ u s z).1) u :=
    fun u hu => H.hasDerivAt_along hb s z (hsub hu)
  have hbd : ∀ u ∈ Set.uIcc s t, ‖adjointSource ω f b u (χ u s z).1‖ ≤ C0 * Λ := by
    intro u hu
    have hu' := Set.Ioo_subset_Icc_self (hsub hu)
    rw [Real.norm_eq_abs]
    exact H.src_abs u hu' b Λ Λ (hbC.isC2Bounded hu')
      (fun y => by simpa [norm_iteratedFDeriv_zero] using hbC.bound u hu' 0 (by norm_num) y) _
  have hmeas : AEStronglyMeasurable (fun u => adjointSource ω f b u (χ u s z).1)
      (volume.restrict (Set.uIoc s t)) := by
    have hm : Measurable (fun u => -deriv g u) := (measurable_deriv g).neg
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [(hder u (Set.uIoc_subset_uIcc hu)).deriv, neg_neg]
  have hint : IntervalIntegrable (fun u => adjointSource ω f b u (χ u s z).1) volume s t :=
    IntervalIntegrable.mono_fun' (g := fun _ => C0 * Λ) intervalIntegrable_const hmeas
      (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
        exact hbd u (Set.uIoc_subset_uIcc hu))
  refine ⟨hint, ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint.neg
  rw [intervalIntegral.integral_neg] at hftc
  have hgs : g s = b s z := by simp only [hg, H.char.self]
  have hgt : g t = b t (χ t s z) := rfl
  linarith

/-- The improvement step of `gronwall_iter` from a mild representation (B.7.1 helper). -/
theorem step_of_mild (H : AdjointInput ω f χ T CA Cχ C0 CE) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJI : J ⊆ Set.Icc (-1 : ℝ) (T + 1)) {t : ℝ} (ht : t ∈ J) {b : ℝ → Phase → ℝ} {Λ M : ℝ}
    (hbC : ∀ r ∈ J, IsC2Bounded Λ (b r)) {g : ℝ → Phase → ℝ}
    (hg : ∀ s ∈ J, ∀ z, |g s z| ≤ M)
    (hmild : ∀ s ∈ J, ∀ z,
      IntervalIntegrable (fun r => adjointSource ω f b r (χ r s z).1) volume s t ∧
        b s z = g s z + ∫ r in s..t, adjointSource ω f b r (χ r s z).1)
    (h : ℝ → ℝ) (hc : Continuous h) (hh : ∀ s ∈ J, ∀ z, |b s z| ≤ h s) :
    ∀ s ∈ J, ∀ z, |b s z| ≤ M + C0 * |∫ r in s..t, h r| := by
  intro s hs z
  obtain ⟨-, he⟩ := hmild s hs z
  rw [he]
  have hsub := hJ.uIcc_subset hs ht
  have hA : ∀ r ∈ Set.uIoc s t, |adjointSource ω f b r (χ r s z).1| ≤ C0 * h r := fun r hr =>
    H.src_abs r (hJI (hsub (Set.uIoc_subset_uIcc hr))) b Λ (h r)
      (hbC r (hsub (Set.uIoc_subset_uIcc hr))) (hh r (hsub (Set.uIoc_subset_uIcc hr))) _
  have h2 := abs_intervalIntegral_le_of_le
    ((hc.const_mul C0).intervalIntegrable s t) hA
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg H.C0_nonneg] at h2
  exact (abs_add_le _ _).trans (add_le_add (hg s hs z) h2)

/-- **The `j = 0` bound on the window** (rev3 L2190-2194; B.7.1 helper): a solution in the `C²_b`
class with `|b_t| ≤ M` satisfies `|b_s| ≤ M e^{C₀ |s - t|}` on `(-1, T+1)`. -/
theorem abs_le_of_window (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) (T + 1)) {b : ℝ → Phase → ℝ} (hb : IsAdjointEquation ω f T b)
    {Λ M : ℝ} (hbC : AdjointC2b T Λ b) (hM : ∀ z, |b t z| ≤ M) :
    ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z, |b s z| ≤ M * Real.exp (C0 * |s - t|) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine gronwall_iter ht hM0 H.C0_nonneg (B := Λ) (fun s hs z => ?_) fun h hc hh =>
    H.step_of_mild Set.ordConnected_Ioo Set.Ioo_subset_Icc_self ht
      (fun r hr => hbC.isC2Bounded (Set.Ioo_subset_Icc_self hr))
      (g := fun s z => b t (χ t s z)) (fun s _ z => hM _)
      (fun s hs z => H.mild_window hb hbC hs ht z) h hc hh
  simpa [norm_iteratedFDeriv_zero] using hbC.bound s (Set.Ioo_subset_Icc_self hs) 0 (by norm_num) z

/-- **The `j = 0` bound for the mild solution** (rev3 L2190-2194; B.7.1 helper): a fixed point of
`𝓜` in the Picard class with `|φ| ≤ M` satisfies `|b_s| ≤ M e^{C₀ |s - t|}` on `[-1, T+1]`. -/
theorem abs_le_of_mild (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ} {C : ℝ} {b : ℝ → Phase → ℝ}
    (hb : AdjointClass T C b)
    (hfix : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z) {M : ℝ}
    (hM : ∀ z, |φ z| ≤ M) :
    ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, |b s z| ≤ M * Real.exp (C0 * |s - t|) := by
  have hT := H.T_pos
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine gronwall_iter htI hM0 H.C0_nonneg (B := C) (fun s hs z => ?_) fun h hc hh =>
    H.step_of_mild Set.ordConnected_Icc subset_rfl htI hb.c2
      (g := fun s z => φ (χ t s z)) (fun s _ z => hM _)
      (fun s hs z => ⟨((H.source_comp_continuousOn hb s z).mono
        (Set.uIcc_subset_Icc hs htI)).intervalIntegrable, hfix s hs z⟩) h hc hh
  simpa [norm_iteratedFDeriv_zero] using (hb.c2 s hs).2 0 (by norm_num) z

/-- **Linearity** (B.7.1 helper): the difference of two solutions in the `C²_b` class solves the
adjoint equation. -/
theorem isAdjointEquation_sub (H : AdjointInput ω f χ T CA Cχ C0 CE) {b b' : ℝ → Phase → ℝ}
    (hb : IsAdjointEquation ω f T b) (hb' : IsAdjointEquation ω f T b') {Λ Λ' : ℝ}
    (hbC : AdjointC2b T Λ b) (hbC' : AdjointC2b T Λ' b') :
    IsAdjointEquation ω f T (b - b') := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  refine ⟨hb.contDiffOn.sub hb'.contDiffOn, fun s hs x v => ?_⟩
  have hmem : ((s, (x, v)) : ℝ × Phase) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) :=
    ⟨hs, Set.mem_univ _⟩
  have hd := (hb.contDiffOn.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hmem)
  have hd' :=
    (hb'.contDiffOn.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hmem)
  have e : (fun p : ℝ × Phase => (b - b') p.1 p.2) = fun p => b p.1 p.2 - b' p.1 p.2 := rfl
  have hs' := Set.Ioo_subset_Icc_self hs
  rw [e, fderiv_fun_sub hd hd']
  show fderiv ℝ (fun p : ℝ × Phase => b p.1 p.2) (s, (x, v)) (1, (v, selfField ω f s x)) -
    fderiv ℝ (fun p : ℝ × Phase => b' p.1 p.2) (s, (x, v)) (1, (v, selfField ω f s x)) = _
  rw [hb.equation s hs x v, hb'.equation s hs x v, H.src_sub s hs' b b' (max Λ Λ')
      ((hbC.isC2Bounded hs').mono (le_max_left _ _)) ((hbC'.isC2Bounded hs').mono (le_max_right _ _))]
  simp only [Pi.sub_apply]
  ring

/-- **Uniqueness in the `C²_b` class** (rev3 L2205-2206; B.7.1 helper): two solutions with the
same final datum agree on `(-1, T+1)` (the difference has `j = 0` bound `0 · e^{C₀|s - t|}`). -/
theorem unique (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {ζ : Phase → ℝ} {b b' : ℝ → Phase → ℝ} (hb : IsAdjointSolution ω f T t ζ b) {Λ : ℝ}
    (hbC : AdjointC2b T Λ b) (hb' : IsAdjointSolution ω f T t ζ b') {Λ' : ℝ}
    (hbC' : AdjointC2b T Λ' b') : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), b s = b' s := by
  have hT := H.T_pos
  have htI : t ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd := H.isAdjointEquation_sub hb.toIsAdjointEquation hb'.toIsAdjointEquation hbC hbC'
  have h0 : ∀ z, |(b - b') t z| ≤ 0 := fun z => by simp [hb.terminal, hb'.terminal]
  intro s hs
  funext z
  have h1 := H.abs_le_of_window htI hd (hbC.sub hbC') h0 s hs z
  rw [zero_mul] at h1
  have h2 := abs_nonpos_iff.1 h1
  simpa [sub_eq_zero] using h2

/-- **Existence with the `j = 2` and `j = 0` bounds** (rev3 L2188-2206; B.7.1 helper), with the
constant `adjointBoundConst T CA Cχ C0`. -/
theorem bounds (H : AdjointInput ω f χ T CA Cχ C0 CE) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {ζ : Phase → ℝ} (hζ : ∃ Λ : ℝ, IsC2Bounded Λ ζ) :
    ∃ b : ℝ → Phase → ℝ, IsAdjointSolution ω f T t ζ b ∧
      (∀ Λ : ℝ, IsC2Bounded Λ ζ → AdjointC2b T (adjointBoundConst T CA Cχ C0 * Λ) b) ∧
      (∀ M : ℝ, (∀ z, |ζ z| ≤ M) → ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
        |b s z| ≤ adjointBoundConst T CA Cχ C0 * M) := by
  have hT := H.T_pos
  have hCb1 : 1 ≤ adjointBoundConst T CA Cχ C0 := le_max_left _ _
  obtain ⟨Λ₀, hΛ₀, hmin⟩ := IsC2Bounded.exists_min hζ
  obtain ⟨b, hb, hfix⟩ := H.fixedPoint ht hΛ₀
  refine ⟨b, H.isAdjointSolution ht hb hfix, fun Λ hΛ => ?_, fun M hM s hs z => ?_⟩
  · have hΛ₀0 := hΛ₀.nonneg
    have h1 : adjointFPConst T CA Cχ ≤ adjointBoundConst T CA Cχ C0 :=
      le_max_of_le_right (le_max_left _ _)
    have hle : adjointFPConst T CA Cχ * Λ₀ ≤ adjointBoundConst T CA Cχ C0 * Λ :=
      calc adjointFPConst T CA Cχ * Λ₀ ≤ adjointBoundConst T CA Cχ C0 * Λ₀ :=
            mul_le_mul_of_nonneg_right h1 hΛ₀0
        _ ≤ adjointBoundConst T CA Cχ C0 * Λ :=
            mul_le_mul_of_nonneg_left (hmin Λ hΛ) (by linarith)
    have hb' := hb.mono hle
    exact ⟨fun s hs => (hb'.c2 s hs).1, fun s hs => (hb'.c2 s hs).2⟩
  · have h1 := H.abs_le_of_mild ht hb hfix hM s hs z
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hts : |s - t| ≤ T + 2 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hexp : Real.exp (C0 * |s - t|) ≤ adjointBoundConst T CA Cχ C0 :=
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts H.C0_nonneg)).trans
        (le_max_of_le_right (le_max_right _ _))
    calc |b s z| ≤ M * Real.exp (C0 * |s - t|) := h1
      _ ≤ M * adjointBoundConst T CA Cχ C0 := mul_le_mul_of_nonneg_left hexp hM0
      _ = adjointBoundConst T CA Cχ C0 * M := mul_comm _ _

end AdjointInput

end CoulombCutoff
