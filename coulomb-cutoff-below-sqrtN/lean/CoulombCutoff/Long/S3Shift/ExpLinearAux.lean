module

public import CoulombCutoff.Long.S3Shift.HRowAux
public import CoulombCutoff.Infra.Probability.Laplace
public import CoulombCutoff.Long.S2Law.Disjoint
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Auxiliary lemmas for the exponential estimate of the linear term (rev3 §3.3, L1056-1067)

The probabilistic core of `exp_linear_term_le` (B.3.9), for a kernel `h` centred in its first
variable and dominated by a nonnegative bounded kernel `b`, with
`H(y, y') = N ∫ b(z, y) b(z, y') dμ(z)` (written out, `Hker` is defined downstream):

* `expLin_colour_card`, `expLin_colour_sum`, `expLin_jensen_colour`: "Jensen reduces it to two
  colour classes `I, J`, with exponent `4c' ∑_{i∈I, k∈J} h_{ik}`" (L1058-1059): the average over all
  `J ⊆ [N]` (`I = Jᶜ`) of `4 ∑_{i ∉ J, k ∈ J} a_{ik}` is `∑_{i ≠ k} a_{ik}`, and `exp` is convex;
* `expLin_integrate_out`: for one colouring, given the `J` variables the `X_i = 4c' ∑_{k∈J} h_{ik}`
  (`i ∉ J`) are independent and centred, `|X_i| ≤ 1` on the set, `e^x ≤ 1 + x + 2x²` and
  `1 + x + 2x² > 0` (`eq:mgf`): integrating the `I` variables gives `exp(32 c'² ∑_{k,l∈J} H_{kl})`
  on the row restriction within `J` (L1059-1064);
* `expLin_decouple`: the two steps combined;
* `expLin_offdiag_tail`: "the off-diagonal sum has bounded exponential integral there ... Lemma 10
  with `n = ⌈u⌉` bounds its tail together with the row restriction" (L1064-1067);
* `expLin_abstract`: everything combined with the diagonal bound ("the diagonal estimate proves
  the assertion", L1067).

Differs from the paper: the colouring average is over all `2^N` subsets `J` (uniform random
colouring); the constant is explicit (`32 c'²`); the tail is summed over integer levels
`u = j ≥ 1`, which gives the bound `2 e^C` under `4 e₀ e^C ≤ 1` (`e₀` the unrestricted
expectation of the off-diagonal sum) and row restriction `ρ ≤ 1/16`.

Main declarations: `expLin_jensen_colour`, `expLin_integrate_out`, `expLin_decouple`,
`expLin_offdiag_tail`, `expLin_abstract`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- **Colouring count**: for `i ≠ k` in `Fin N`, exactly `2^N/4` subsets `J` contain `k` and not
`i`. -/
theorem expLin_colour_card {N : ℕ} {i k : Fin N} (hik : i ≠ k) :
    ((((Finset.univ : Finset (Finset (Fin N))).filter (fun J => i ∉ J ∧ k ∈ J)).card : ℕ) : ℝ) =
      2 ^ N / 4 := by
  classical
  set S : Finset (Fin N) := (Finset.univ.erase i).erase k with hS
  have hN2 : 2 ≤ N := by
    have h := Finset.card_le_univ ({i, k} : Finset (Fin N))
    rw [Finset.card_pair hik, Fintype.card_fin] at h
    exact h
  have hSc : S.card = N - 2 := by
    rw [hS, Finset.card_erase_of_mem (by simp [Ne.symm hik]),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hkS : k ∉ S := by simp [hS]
  have heq : (Finset.univ : Finset (Finset (Fin N))).filter (fun J => i ∉ J ∧ k ∈ J) =
      S.powerset.image (insert k) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hi, hk⟩
      refine ⟨J.erase k, ?_, Finset.insert_erase hk⟩
      intro x hx
      rw [hS, Finset.mem_erase, Finset.mem_erase]
      refine ⟨Finset.ne_of_mem_erase hx, ?_, Finset.mem_univ _⟩
      rintro rfl
      exact hi (Finset.mem_of_mem_erase hx)
    · rintro ⟨J', hJ', rfl⟩
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hik h
      · have := hJ' h
        rw [hS] at this
        simp at this
  have hinj : Set.InjOn (insert k) (S.powerset : Set (Finset (Fin N))) := by
    intro J₁ h₁ J₂ h₂ he
    have h₁' : k ∉ J₁ := fun h => hkS ((Finset.mem_powerset.1 h₁) h)
    have h₂' : k ∉ J₂ := fun h => hkS ((Finset.mem_powerset.1 h₂) h)
    rw [← Finset.erase_insert h₁', ← Finset.erase_insert h₂']
    exact congrArg (fun J => Finset.erase J k) he
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_powerset, hSc]
  have e : (2 : ℝ) ^ N = 2 ^ (N - 2) * 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hN2]
  rw [e]
  push_cast
  ring

/-- **Colouring identity** (rev3 L1058-1059): `∑_{J ⊆ [N]} ∑_{i ∉ J} ∑_{k ∈ J} a_{ik}
= (2^N/4) ∑_{i ≠ k} a_{ik}`. -/
theorem expLin_colour_sum {N : ℕ} (a : Fin N → Fin N → ℝ) :
    ∑ J : Finset (Fin N), ∑ i ∈ Jᶜ, ∑ k ∈ J, a i k =
      2 ^ N / 4 * ∑ i, ∑ k ∈ Finset.univ.erase i, a i k := by
  classical
  have h1 : ∀ J : Finset (Fin N), ∑ i ∈ Jᶜ, ∑ k ∈ J, a i k =
      ∑ i, ∑ k, a i k * (if i ∉ J ∧ k ∈ J then 1 else 0) := by
    intro J
    rw [← Finset.sum_compl_add_sum J]
    have h0 : ∑ i ∈ J, ∑ k, a i k * (if i ∉ J ∧ k ∈ J then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun k _ => by simp [hi]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ∉ J := Finset.mem_compl.1 hi
    rw [← Finset.sum_subset (Finset.subset_univ J)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [hi', hk]
    · intro k _ hk
      simp [hk]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin N, ∑ J : Finset (Fin N), ∑ k, a i k * (if i ∉ J ∧ k ∈ J then 1 else 0) =
      ∑ k, a i k *
        ((((Finset.univ : Finset (Finset (Fin N))).filter (fun J => i ∉ J ∧ k ∈ J)).card : ℕ) :
          ℝ) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.card_filter]
    push_cast
    rfl
  simp_rw [h2]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hii : (((Finset.univ : Finset (Finset (Fin N))).filter (fun J => i ∉ J ∧ i ∈ J)).card) =
      0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro J _ h
    exact h.1 h.2
  rw [hii, Nat.cast_zero, mul_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [expLin_colour_card (Finset.ne_of_mem_erase hk).symm]
  ring

/-- **Jensen over the colourings** (rev3 L1058-1059): `exp(c' ∑_{i≠k} a_{ik}) ≤
2^{-N} ∑_{J ⊆ [N]} exp(4c' ∑_{i∉J, k∈J} a_{ik})`. -/
theorem expLin_jensen_colour {N : ℕ} (a : Fin N → Fin N → ℝ) (c' : ℝ) :
    Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i, a i k) ≤
      ((2 : ℝ) ^ N)⁻¹ * ∑ J : Finset (Fin N), Real.exp (4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, a i k) := by
  classical
  have hcard : ((Finset.univ : Finset (Finset (Fin N))).card : ℝ) = 2 ^ N := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rfl
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hw : ∑ _J : Finset (Fin N), ((2 : ℝ) ^ N)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ h2N.ne']
  have hsum : c' * ∑ i, ∑ k ∈ Finset.univ.erase i, a i k =
      ∑ J : Finset (Fin N), ((2 : ℝ) ^ N)⁻¹ • (4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, a i k) := by
    simp_rw [smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, expLin_colour_sum]
    field_simp
  rw [hsum]
  have := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Finset (Fin N))))
    (w := fun _ => ((2 : ℝ) ^ N)⁻¹)
    (p := fun J => 4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, a i k)
    (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  refine this.trans (le_of_eq ?_)
  simp_rw [smul_eq_mul]
  rw [Finset.mul_sum]

/-- A factor that does not depend on the coordinates in `T` comes out of the marginal over `T`. -/
theorem expLin_lmarginal_mul_indep (μ : Measure Phase) {N : ℕ} (T : Finset (Fin N))
    (F Ψ : (Fin N → Phase) → ℝ≥0∞)
    (hF : ∀ x y : Fin N → Phase, (∀ k ∉ T, x k = y k) → F x = F y) (hΨ : Measurable Ψ)
    (x : Fin N → Phase) :
    lmarginal (fun _ : Fin N => μ) T (fun Z => F Z * Ψ Z) x =
      F x * lmarginal (fun _ : Fin N => μ) T Ψ x := by
  have hc : ∀ y : (i : T) → Phase, F (Function.updateFinset x T y) = F x := fun y =>
    hF _ _ (fun k hk => by simp [Function.updateFinset_def, hk])
  simp only [lmarginal, hc]
  exact lintegral_const_mul _ (hΨ.comp measurable_updateFinset)

/-- The marginal over `T` of a function not depending on the coordinates in `T` is the function
itself (`μ` a probability measure). -/
theorem expLin_lmarginal_indep (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (T : Finset (Fin N)) (F : (Fin N → Phase) → ℝ≥0∞)
    (hF : ∀ x y : Fin N → Phase, (∀ k ∉ T, x k = y k) → F x = F y) (x : Fin N → Phase) :
    lmarginal (fun _ : Fin N => μ) T F x = F x := by
  have hc : ∀ y : (i : T) → Phase, F (Function.updateFinset x T y) = F x := fun y =>
    hF _ _ (fun k hk => by simp [Function.updateFinset_def, hk])
  simp only [lmarginal, hc, lintegral_const, measure_univ, mul_one]

/-- **One colour-`Jᶜ` coordinate** (rev3 L1061-1063, `eq:mgf`): for `X(y) = 4c' ∑_{k∈J} h(y, w_k)`,
`∫ (1 + X + 2X²) dμ = 1 + 2 ∫ X² ≤ 1 + 32 c'² ∑_{k,l∈J} ∫ b(z, w_k) b(z, w_l) dμ(z)`
(`∫ h(·, y) dμ = 0`, `|h| ≤ b`). -/
theorem expLin_one_coord (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (h b : Phase → Phase → ℝ) (hhm : Measurable (Function.uncurry h))
    (hbm : Measurable (Function.uncurry b)) (hb0 : ∀ z y, 0 ≤ b z y) {M : ℝ}
    (hbM : ∀ z y, b z y ≤ M) (hhb : ∀ z y, |h z y| ≤ b z y) (hcen : ∀ y, ∫ z, h z y ∂μ = 0)
    (c' : ℝ) (J : Finset (Fin N)) (w : Fin N → Phase) :
    ∫⁻ y, ENNReal.ofReal (1 + 4 * c' * ∑ k ∈ J, h y (w k) +
        2 * (4 * c' * ∑ k ∈ J, h y (w k)) ^ 2) ∂μ ≤
      ENNReal.ofReal (1 + 32 * c' ^ 2 * ∑ k ∈ J, ∑ l ∈ J, ∫ z, b z (w k) * b z (w l) ∂μ) := by
  set s : Phase → ℝ := fun y => ∑ k ∈ J, h y (w k) with hs
  have hhk : ∀ k, Measurable fun y => h y (w k) := fun k =>
    (hhm.comp (measurable_id.prodMk measurable_const) :
      Measurable ((Function.uncurry h) ∘ fun y : Phase => (y, w k)))
  have hbk : ∀ k, Measurable fun y => b y (w k) := fun k =>
    (hbm.comp (measurable_id.prodMk measurable_const) :
      Measurable ((Function.uncurry b) ∘ fun y : Phase => (y, w k)))
  have hM0 : 0 ≤ M := (hb0 0 0).trans (hbM 0 0)
  have hhint : ∀ k, Integrable (fun y => h y (w k)) μ := fun k =>
    Integrable.of_bound (hhk k).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact (hhb _ _).trans (hbM _ _))
  have hbb : ∀ k l, Integrable (fun y => b y (w k) * b y (w l)) μ := fun k l =>
    Integrable.of_bound ((hbk k).mul (hbk l)).aestronglyMeasurable (M * M)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb0 _ _) (hb0 _ _))]
        exact mul_le_mul (hbM _ _) (hbM _ _) (hb0 _ _) hM0)
  have hsm : Measurable s := Finset.measurable_sum _ fun k _ => hhk k
  have hsint : Integrable s μ := integrable_finsetSum _ fun k _ => hhint k
  have hBint : Integrable (fun y => ∑ k ∈ J, ∑ l ∈ J, b y (w k) * b y (w l)) μ :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hbb k l
  have hs2 : ∀ y, s y ^ 2 ≤ ∑ k ∈ J, ∑ l ∈ J, b y (w k) * b y (w l) := by
    intro y
    rw [← Finset.sum_mul_sum, ← sq]
    have : |s y| ≤ ∑ k ∈ J, b y (w k) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hhb _ _)
    calc s y ^ 2 = |s y| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ k ∈ J, b y (w k)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  have hs2int : Integrable (fun y => s y ^ 2) μ :=
    hBint.mono' (hsm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hs2 y)
  have hF0 : ∀ y, 0 ≤ 1 + 4 * c' * s y + 2 * (4 * c' * s y) ^ 2 := fun y => by
    nlinarith [sq_nonneg (4 * c' * s y + 1 / 4)]
  have hfun : (fun y => 1 + 4 * c' * s y + 2 * (4 * c' * s y) ^ 2) =
      fun y => 1 + 4 * c' * s y + 32 * c' ^ 2 * s y ^ 2 := funext fun y => by ring
  have hFint : Integrable (fun y => 1 + 4 * c' * s y + 2 * (4 * c' * s y) ^ 2) μ := by
    rw [hfun]
    exact ((integrable_const 1).add (hsint.const_mul (4 * c'))).add
      (hs2int.const_mul (32 * c' ^ 2))
  have hs0 : ∫ y, s y ∂μ = 0 := by
    rw [integral_finsetSum _ fun k _ => hhint k]
    exact Finset.sum_eq_zero fun k _ => hcen _
  have hsq : ∫ y, s y ^ 2 ∂μ ≤ ∑ k ∈ J, ∑ l ∈ J, ∫ z, b z (w k) * b z (w l) ∂μ := by
    calc ∫ y, s y ^ 2 ∂μ ≤ ∫ y, ∑ k ∈ J, ∑ l ∈ J, b y (w k) * b y (w l) ∂μ :=
          integral_mono hs2int hBint hs2
      _ = ∑ k ∈ J, ∑ l ∈ J, ∫ z, b z (w k) * b z (w l) ∂μ := by
          rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hbb k l]
          exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hbb k l
  change ∫⁻ y, ENNReal.ofReal (1 + 4 * c' * s y + 2 * (4 * c' * s y) ^ 2) ∂μ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hF0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have i1 : Integrable (fun y => 4 * c' * s y) μ := hsint.const_mul _
  have i2 : Integrable (fun y => 32 * c' ^ 2 * s y ^ 2) μ := hs2int.const_mul _
  have i0 : Integrable (fun y => 1 + 4 * c' * s y) μ := (integrable_const 1).add i1
  rw [hfun, integral_add i0 i2, integral_add (integrable_const 1) i1,
    integral_const, integral_const_mul, integral_const_mul, hs0, probReal_univ, one_smul]
  have hc2 : 0 ≤ 32 * c' ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hc2]

/-- **Integrating out the colour class `I = Jᶜ`** (rev3 L1059-1064): given the `J` variables, the
`X_i = 4c' ∑_{k∈J} h(z_i, z_k)` (`i ∉ J`) are independent and centred (`∫ h(z, y) dμ(z) = 0`); on
`A`, `|X_i| ≤ 4|c'| ∑_{k≠i} b(z_i, z_k) ≤ 1`, so `e^{X_i} ≤ 1 + X_i + 2X_i²` (`eq:mgf`, A.I6.11);
since `1 + x + 2x² > 0` the set `A` may be enlarged to the row restriction within `J` (`H ≥ 0`);
then `∫ (1 + X_i + 2 X_i²) dμ(z_i) = 1 + 2 E[X_i² | J] ≤ exp(32 c'² N⁻¹ ∑_{k,l∈J} H_{kl})`
(`|h| ≤ b`, Fubini), and the product over the `≤ N` indices `i ∉ J` gives the bound.

Lean: the marginal over `Jᶜ` (`lmarginal`, `lintegral_le_of_lmarginal_le`) is computed by
induction on `T ⊆ Jᶜ` (`lmarginal_insert`, `expLin_lmarginal_mul_indep`, `expLin_one_coord`). -/
theorem expLin_integrate_out (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (h b : Phase → Phase → ℝ) (hhm : Measurable (Function.uncurry h))
    (hbm : Measurable (Function.uncurry b)) (hb0 : ∀ z y, 0 ≤ b z y) {M : ℝ}
    (hbM : ∀ z y, b z y ≤ M) (hhb : ∀ z y, |h z y| ≤ b z y) (hcen : ∀ y, ∫ z, h z y ∂μ = 0)
    (c' ρ : ℝ) (A : Set (Fin N → Phase))
    (hA1 : ∀ Z ∈ A, ∀ i, 4 * |c'| * ∑ k ∈ Finset.univ.erase i, b (Z i) (Z k) ≤ 1)
    (hA2 : ∀ Z ∈ A, ∀ i, ∑ k ∈ Finset.univ.erase i,
      (N : ℝ) * ∫ z, b z (Z i) * b z (Z k) ∂μ ≤ ρ)
    (J : Finset (Fin N)) :
    ∫⁻ Z in A, ENNReal.ofReal (Real.exp (4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, h (Z i) (Z k)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤
      ∫⁻ Z in {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, (N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ ≤ ρ},
        ENNReal.ofReal (Real.exp (32 * c' ^ 2 * ∑ k ∈ J, ∑ l ∈ J,
          (N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ)) ∂Measure.pi (fun _ : Fin N => μ) := by
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set Hb : Phase → Phase → ℝ := fun y y' => (N : ℝ) * ∫ z, b z y * b z y' ∂μ with hHb
  set A' : Set (Fin N → Phase) := {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, Hb (Z k) (Z l) ≤ ρ} with hA'
  set X : Fin N → (Fin N → Phase) → ℝ := fun i Z => 4 * c' * ∑ k ∈ J, h (Z i) (Z k) with hX
  set q : Fin N → (Fin N → Phase) → ℝ≥0∞ :=
    fun i Z => ENNReal.ofReal (1 + X i Z + 2 * X i Z ^ 2) with hq
  set D : (Fin N → Phase) → ℝ :=
    fun Z => ∑ k ∈ J, ∑ l ∈ J, ∫ z, b z (Z k) * b z (Z l) ∂μ with hD
  set G : (Fin N → Phase) → ℝ≥0∞ :=
    fun Z => ENNReal.ofReal (Real.exp (32 * c' ^ 2 * ∑ k ∈ J, ∑ l ∈ J, Hb (Z k) (Z l))) with hG
  -- measurability
  have hbb2 : Measurable (fun p : Phase × Phase => ∫ z, b z p.1 * b z p.2 ∂μ) := by
    have : StronglyMeasurable (fun p : (Phase × Phase) × Phase => b p.2 p.1.1 * b p.2 p.1.2) :=
      ((hbm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (hbm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hHbZ : ∀ k l, Measurable fun Z : Fin N → Phase => Hb (Z k) (Z l) := fun k l =>
    measurable_const.mul
      (hbb2.comp ((measurable_pi_apply k).prodMk (measurable_pi_apply l)) :
        Measurable ((fun p : Phase × Phase => ∫ z, b z p.1 * b z p.2 ∂μ) ∘
          fun Z : Fin N → Phase => (Z k, Z l)))
  have hA'm : MeasurableSet A' := by
    have : A' = ⋂ k ∈ J, {Z | ∑ l ∈ J.erase k, Hb (Z k) (Z l) ≤ ρ} := by
      ext Z; simp [hA']
    rw [this]
    exact Finset.measurableSet_biInter J fun k _ =>
      measurableSet_le (Finset.measurable_sum _ fun l _ => hHbZ k l) measurable_const
  have hXm : ∀ i, Measurable (X i) := fun i =>
    measurable_const.mul (Finset.measurable_sum _ fun k _ =>
      (hhm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
        Measurable ((Function.uncurry h) ∘ fun Z : Fin N → Phase => (Z i, Z k))))
  have hqm : ∀ i, Measurable (q i) := fun i =>
    ENNReal.measurable_ofReal.comp
      ((measurable_const.add (hXm i)).add (measurable_const.mul ((hXm i).pow_const 2)))
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => hHbZ k l)))
  have hψm : Measurable fun Z => ∏ i ∈ Jᶜ, q i Z := Finset.measurable_prod _ fun i _ => hqm i
  have hIm : Measurable (A'.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hA'm
  -- step 1: `e^{X_i} ≤ 1 + X_i + 2X_i²` on `A`
  have hpt : ∀ Z ∈ A, ENNReal.ofReal (Real.exp (4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, h (Z i) (Z k))) ≤
      ∏ i ∈ Jᶜ, q i Z := by
    intro Z hZ
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    refine Finset.prod_le_prod fun i hi => ENNReal.ofReal_le_ofReal ?_
    apply exp_le_one_add_add_two_mul_sq
    have hiJ : i ∉ J := Finset.mem_compl.1 hi
    calc |4 * c' * ∑ k ∈ J, h (Z i) (Z k)| = 4 * |c'| * |∑ k ∈ J, h (Z i) (Z k)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * |c'| * ∑ k ∈ Finset.univ.erase i, b (Z i) (Z k) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun k _ => hhb _ _).trans ?_)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_erase.2 ⟨fun hki => hiJ (hki ▸ hk), Finset.mem_univ _⟩)
            (fun k _ _ => hb0 _ _)
      _ ≤ 1 := hA1 Z hZ i
  -- step 2: `A ⊆ A'`
  have hAA' : A ⊆ A' := by
    intro Z hZ k _
    refine le_trans ?_ (hA2 Z hZ k)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase k (Finset.subset_univ J))
      (fun l _ _ => mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun z => mul_nonneg (hb0 _ _) (hb0 _ _)))
  -- dependence on the `J` coordinates only
  have hdepJ : ∀ x y : Fin N → Phase, (∀ k ∉ Jᶜ, x k = y k) → ∀ k ∈ J, x k = y k :=
    fun x y hxy k hk => hxy k (by simp [hk])
  have hA'dep : ∀ x y : Fin N → Phase, (∀ k ∉ Jᶜ, x k = y k) → (x ∈ A' ↔ y ∈ A') := by
    intro x y hxy
    have e := hdepJ x y hxy
    have hsum : ∀ k ∈ J, ∑ l ∈ J.erase k, Hb (x k) (x l) = ∑ l ∈ J.erase k, Hb (y k) (y l) :=
      fun k hk => Finset.sum_congr rfl fun l hl => by
        rw [e k hk, e l (Finset.mem_of_mem_erase hl)]
    exact forall₂_congr fun k hk => by rw [hsum k hk]
  have hind : ∀ x y : Fin N → Phase, (∀ k ∉ Jᶜ, x k = y k) →
      A'.indicator (fun _ => (1 : ℝ≥0∞)) x = A'.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro x y hxy
    by_cases hx : x ∈ A'
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hA'dep x y hxy).1 hx)]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun hy => hx ((hA'dep x y hxy).2 hy))]
  have hGdep : ∀ x y : Fin N → Phase, (∀ k ∉ Jᶜ, x k = y k) → G x = G y := by
    intro x y hxy
    have e := hdepJ x y hxy
    have hs : ∑ k ∈ J, ∑ l ∈ J, Hb (x k) (x l) = ∑ k ∈ J, ∑ l ∈ J, Hb (y k) (y l) :=
      Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => by rw [e k hk, e l hl]
    simp only [hG, hs]
  -- one coordinate and the induction over `T ⊆ Jᶜ`
  have hDdep : ∀ (x : Fin N → Phase) (j : Fin N) (y : Phase), j ∉ J →
      D (Function.update x j y) = D x := by
    intro x j y hj
    simp only [hD]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (fun e : k = j => hj (e ▸ hk)),
      Function.update_of_ne (fun e : l = j => hj (e ▸ hl))]
  have hone : ∀ (x : Fin N → Phase) (j : Fin N), j ∉ J →
      ∫⁻ y, q j (Function.update x j y) ∂μ ≤ ENNReal.ofReal (1 + 32 * c' ^ 2 * D x) := by
    intro x j hj
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_))
      (expLin_one_coord μ h b hhm hbm hb0 hbM hhb hcen c' J x)
    have hs : ∑ k ∈ J, h y (Function.update x j y k) = ∑ k ∈ J, h y (x k) :=
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (fun e : k = j => hj (e ▸ hk))]
    simp only [hq, hX, Function.update_self, hs]
  have hindT : ∀ T : Finset (Fin N), T ⊆ Jᶜ → ∀ x,
      lmarginal (fun _ : Fin N => μ) T (fun Z => ∏ i ∈ T, q i Z) x ≤
        ENNReal.ofReal (1 + 32 * c' ^ 2 * D x) ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ x; simp
    | insert j T hjT ih =>
      intro hsub x
      have hjJ : j ∉ J := Finset.mem_compl.1 (hsub (Finset.mem_insert_self j T))
      have hTsub : T ⊆ Jᶜ := (Finset.subset_insert j T).trans hsub
      have hTm : Measurable fun Z => ∏ i ∈ T, q i Z := Finset.measurable_prod _ fun i _ => hqm i
      have hfun : (fun Z => ∏ i ∈ insert j T, q i Z) = fun Z => q j Z * ∏ i ∈ T, q i Z :=
        funext fun Z => Finset.prod_insert hjT
      rw [hfun, lmarginal_insert (fun Z => q j Z * ∏ i ∈ T, q i Z) ((hqm j).mul hTm) hjT]
      have hqdep : ∀ x y : Fin N → Phase, (∀ k ∉ T, x k = y k) → q j x = q j y := by
        intro x y hxy
        have hj' : x j = y j := hxy j hjT
        have hJ' : ∀ k ∈ J, x k = y k := fun k hk =>
          hxy k (fun hkT => (Finset.mem_compl.1 (hTsub hkT)) hk)
        have hs : ∑ k ∈ J, h (y j) (x k) = ∑ k ∈ J, h (y j) (y k) :=
          Finset.sum_congr rfl fun k hk => by rw [hJ' k hk]
        simp only [hq, hX, hj', hs]
      set c₁ := ENNReal.ofReal (1 + 32 * c' ^ 2 * D x) with hc₁
      calc ∫⁻ y, lmarginal (fun _ : Fin N => μ) T (fun Z => q j Z * ∏ i ∈ T, q i Z)
            (Function.update x j y) ∂μ
          = ∫⁻ y, q j (Function.update x j y) *
              lmarginal (fun _ : Fin N => μ) T (fun Z => ∏ i ∈ T, q i Z)
                (Function.update x j y) ∂μ :=
            lintegral_congr fun y => expLin_lmarginal_mul_indep μ T _ _ hqdep hTm _
        _ ≤ ∫⁻ y, q j (Function.update x j y) * c₁ ^ T.card ∂μ := by
            gcongr with y
            rw [hc₁, ← hDdep x j y hjJ]
            exact ih hTsub _
        _ = (∫⁻ y, q j (Function.update x j y) ∂μ) * c₁ ^ T.card :=
            lintegral_mul_const _ ((hqm j).comp (measurable_update x))
        _ ≤ c₁ * c₁ ^ T.card := by
            gcongr
            exact hone x j hjJ
        _ = c₁ ^ (insert j T).card := by
            rw [Finset.card_insert_of_notMem hjT, pow_succ, mul_comm]
  have hmarg : ∀ x, lmarginal (fun _ : Fin N => μ) Jᶜ (fun Z => ∏ i ∈ Jᶜ, q i Z) x ≤ G x := by
    intro x
    refine (hindT Jᶜ le_rfl x).trans ?_
    have hD0 : 0 ≤ D x := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      integral_nonneg fun z => mul_nonneg (hb0 _ _) (hb0 _ _)
    have hcard : (Jᶜ.card : ℝ) ≤ N := by
      have := Finset.card_le_univ Jᶜ
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hSD : ∑ k ∈ J, ∑ l ∈ J, Hb (x k) (x l) = N * D x := by
      simp only [hHb, hD, Finset.mul_sum]
    have ha : 0 ≤ 32 * c' ^ 2 * D x := by positivity
    rw [← ENNReal.ofReal_pow (by positivity)]
    simp only [hG]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hSD]
    calc (1 + 32 * c' ^ 2 * D x) ^ Jᶜ.card ≤ Real.exp (32 * c' ^ 2 * D x) ^ Jᶜ.card :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (32 * c' ^ 2 * D x)]) _
      _ = Real.exp (Jᶜ.card * (32 * c' ^ 2 * D x)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (32 * c' ^ 2 * (N * D x)) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_right hcard ha
          linarith
  -- assemble
  calc ∫⁻ Z in A, ENNReal.ofReal (Real.exp (4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, h (Z i) (Z k))) ∂P
      ≤ ∫⁻ Z in A, ∏ i ∈ Jᶜ, q i Z ∂P := setLIntegral_mono hψm hpt
    _ ≤ ∫⁻ Z in A', ∏ i ∈ Jᶜ, q i Z ∂P := lintegral_mono_set hAA'
    _ = ∫⁻ Z, A'.indicator (fun _ => (1 : ℝ≥0∞)) Z * ∏ i ∈ Jᶜ, q i Z ∂P := by
        rw [← lintegral_indicator hA'm]
        refine lintegral_congr fun Z => ?_
        by_cases hZ : Z ∈ A' <;> simp [hZ]
    _ ≤ ∫⁻ Z, A'.indicator (fun _ => (1 : ℝ≥0∞)) Z * G Z ∂P := by
        refine lintegral_le_of_lmarginal_le Jᶜ (hIm.mul hψm) (hIm.mul hGm) fun x => ?_
        rw [expLin_lmarginal_mul_indep μ Jᶜ _ _ hind hψm x,
          expLin_lmarginal_indep μ Jᶜ (fun Z => A'.indicator (fun _ => (1 : ℝ≥0∞)) Z * G Z)
            (fun x y hxy => by rw [hind x y hxy, hGdep x y hxy]) x]
        gcongr
        exact hmarg x
    _ = ∫⁻ Z in A', G Z ∂P := by
        rw [← lintegral_indicator hA'm]
        refine lintegral_congr fun Z => ?_
        by_cases hZ : Z ∈ A' <;> simp [hZ]

/-- **Decoupling** (rev3 L1058-1064): `expLin_jensen_colour` and `expLin_integrate_out`. -/
theorem expLin_decouple (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (h b : Phase → Phase → ℝ) (hhm : Measurable (Function.uncurry h))
    (hbm : Measurable (Function.uncurry b)) (hb0 : ∀ z y, 0 ≤ b z y) {M : ℝ}
    (hbM : ∀ z y, b z y ≤ M) (hhb : ∀ z y, |h z y| ≤ b z y) (hcen : ∀ y, ∫ z, h z y ∂μ = 0)
    (c' ρ : ℝ) (A : Set (Fin N → Phase))
    (hA1 : ∀ Z ∈ A, ∀ i, 4 * |c'| * ∑ k ∈ Finset.univ.erase i, b (Z i) (Z k) ≤ 1)
    (hA2 : ∀ Z ∈ A, ∀ i, ∑ k ∈ Finset.univ.erase i,
      (N : ℝ) * ∫ z, b z (Z i) * b z (Z k) ∂μ ≤ ρ) :
    ∫⁻ Z in A, ENNReal.ofReal (Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤
      ⨆ J : Finset (Fin N),
        ∫⁻ Z in {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, (N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ ≤ ρ},
          ENNReal.ofReal (Real.exp (32 * c' ^ 2 * ∑ k ∈ J, ∑ l ∈ J,
            (N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ)) ∂Measure.pi (fun _ : Fin N => μ) := by
  classical
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set Φ : Finset (Fin N) → ℝ≥0∞ := fun J =>
    ∫⁻ Z in {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, (N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ ≤ ρ},
      ENNReal.ofReal (Real.exp (32 * c' ^ 2 * ∑ k ∈ J, ∑ l ∈ J,
        (N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ)) ∂P with hΦ
  set F : Finset (Fin N) → (Fin N → Phase) → ℝ≥0∞ := fun J Z =>
    ENNReal.ofReal (Real.exp (4 * c' * ∑ i ∈ Jᶜ, ∑ k ∈ J, h (Z i) (Z k))) with hF
  have hhZ : ∀ i k : Fin N, Measurable fun Z : Fin N → Phase => h (Z i) (Z k) := fun i k =>
    (hhm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
      Measurable ((Function.uncurry h) ∘ fun Z : Fin N → Phase => (Z i, Z k)))
  have hFm : ∀ J, Measurable (F J) := fun J =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => hhZ i k)))
  have hpt : ∀ Z : Fin N → Phase,
      ENNReal.ofReal (Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k))) ≤
        (2 ^ N : ℝ≥0∞)⁻¹ * ∑ J, F J Z := by
    intro Z
    have := expLin_jensen_colour (fun i k => h (Z i) (Z k)) c'
    refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [hF]
  calc ∫⁻ Z in A, ENNReal.ofReal (Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i,
          h (Z i) (Z k))) ∂P
      ≤ ∫⁻ Z in A, (2 ^ N : ℝ≥0∞)⁻¹ * ∑ J, F J Z ∂P := lintegral_mono fun Z => hpt Z
    _ = (2 ^ N : ℝ≥0∞)⁻¹ * ∑ J, ∫⁻ Z in A, F J Z ∂P := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun J _ => hFm J),
          lintegral_finsetSum _ fun J _ => hFm J]
    _ ≤ (2 ^ N : ℝ≥0∞)⁻¹ * ∑ _J : Finset (Fin N), ⨆ J', Φ J' := by
        gcongr with J
        exact (expLin_integrate_out μ h b hhm hbm hb0 hbM hhb hcen c' ρ A hA1 hA2 J).trans
          (le_iSup Φ J)
    _ = ⨆ J', Φ J' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc]
        rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- **Tail of the off-diagonal sum** (rev3 L1064-1067): for a nonnegative symmetric measurable
kernel `H`, on the row restriction `∑_{l∈J, l≠k} H(z_k, z_l) ≤ ρ ≤ 1/16` (`k ∈ J`), the
off-diagonal sum `U_J = ∑_{k≠l∈J} H(z_k, z_l)` satisfies `∫ e^{C U_J} ≤ 2 e^C` provided the
unrestricted expectation `e₀ ≥ E ∑_{k≠l} H(z_k, z_l)` satisfies `4 e₀ e^C ≤ 1`.

Informal proof: pointwise `e^{CU} ≤ e^C + ∑_{j≥1} e^{C(j+1)} 1_{U ≥ j}`; Lemma 10
(`disjoint_lemma`, `r = 2`, `Kf I x = H(x 0, x 1)`, weights `w_I = 1_{I 0, I 1 ∈ J}`, `n = j`,
`u = j`; the incident sums are `≤ 2ρ`, so `2·2·j·2ρ ≤ j`) gives
`P(U_J ≥ j, rows) ≤ (2 e₀/j)^j ≤ (2 e₀)^j`; then `∑_{j≥1} e^{C(j+1)} (2e₀)^j ≤ e^C` since
`2 e₀ e^C ≤ 1/2` (in Lean: the finitely many levels `1 ≤ j ≤ N`, since `U ≤ N ρ` on the row
restriction, and `geom_sum_Ico_le_of_lt_one`). -/
theorem expLin_offdiag_tail (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (Hk : Phase → Phase → ℝ) (hHm : Measurable (Function.uncurry Hk))
    (hH0 : ∀ y y', 0 ≤ Hk y y') (hHs : ∀ y y', Hk y y' = Hk y' y) {ρ C e₀ : ℝ}
    (hρ : 16 * ρ ≤ 1) (hC : 0 ≤ C)
    (he : ∑ k, ∑ l ∈ Finset.univ.erase k,
        ∫⁻ Z, ENNReal.ofReal (Hk (Z k) (Z l)) ∂Measure.pi (fun _ : Fin N => μ) ≤
      ENNReal.ofReal e₀)
    (he₀ : 4 * e₀ * Real.exp C ≤ 1) (J : Finset (Fin N)) :
    ∫⁻ Z in {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l) ≤ ρ},
        ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal (2 * Real.exp C) := by
  classical
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set B : Set (Fin N → Phase) := {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l) ≤ ρ} with hB
  set U : (Fin N → Phase) → ℝ := fun Z => ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l) with hU
  have hHZ : ∀ k l : Fin N, Measurable fun Z : Fin N → Phase => Hk (Z k) (Z l) := fun k l =>
    (hHm.comp ((measurable_pi_apply k).prodMk (measurable_pi_apply l)) :
      Measurable ((Function.uncurry Hk) ∘ fun Z : Fin N → Phase => (Z k, Z l)))
  have hUm : Measurable U :=
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => hHZ k l
  have hU0 : ∀ Z, 0 ≤ U Z := fun Z =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hH0 _ _
  have hUB : ∀ Z ∈ B, U Z ≤ N := by
    intro Z hZ
    have hJ : (J.card : ℝ) ≤ N := by
      have := Finset.card_le_univ J
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    calc U Z ≤ ∑ k ∈ J, ρ := Finset.sum_le_sum fun k hk => hZ k hk
      _ = J.card * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ J.card * (1 / 16) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) J.card]
  -- Lemma 10 data: pairs `I = (k, l)`, `K_I(x) = H(x 0, x 1)`, `w_I = 1_{k, l ∈ J}`
  set Kf : (Fin 2 → Fin N) → (Fin 2 → Phase) → ℝ := fun _ x => Hk (x 0) (x 1) with hKf
  set w : (Fin 2 → Fin N) → (Fin N → Phase) → ℝ :=
    fun I _ => if I 0 ∈ J ∧ I 1 ∈ J then 1 else 0 with hw
  have hKm : ∀ I, Measurable (Kf I) := fun I =>
    (hHm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry Hk) ∘ fun x : Fin 2 → Phase => (x 0, x 1)))
  have hK0 : ∀ I x, 0 ≤ Kf I x := fun I x => hH0 _ _
  have hwm : ∀ I, Measurable (w I) := fun I => measurable_const
  have hw01 : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1 := fun I Z => by
    simp only [hw]
    split_ifs <;> norm_num
  have hrowZ : ∀ (Z : Fin N → Phase) (a : Fin N),
      ∑ b ∈ Finset.univ.erase a, (if a ∈ J ∧ b ∈ J then (1 : ℝ) else 0) * Hk (Z a) (Z b) =
        if a ∈ J then ∑ l ∈ J.erase a, Hk (Z a) (Z l) else 0 := by
    intro Z a
    by_cases ha : a ∈ J
    · simp only [ha, ↓reduceIte]
      rw [show J.erase a = (Finset.univ.erase a).filter (· ∈ J) by
        ext b; simp [Finset.mem_erase, Finset.mem_filter], Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ J <;> simp [hb]
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_eq_zero fun b _ => by simp
  have hsumU : ∀ Z, ∑ I ∈ tuples N 2, w I Z * Kf I (fun a => Z (I a)) = U Z := by
    intro Z
    refine (sum_tuples_two
      (fun a b => (if a ∈ J ∧ b ∈ J then (1 : ℝ) else 0) * Hk (Z a) (Z b))).trans ?_
    rw [Finset.sum_congr rfl fun a _ => hrowZ Z a, Finset.sum_ite_mem, Finset.univ_inter]
  -- incident sums: `≤ 2 ρ ≤ 1/8`
  have hinc : ∀ Z ∈ B, ∀ i : Fin N,
      ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i), w I Z * Kf I (fun a => Z (I a)) ≤
        1 / 8 := by
    intro Z hZ i
    set X : Fin N → Fin N → ℝ := fun a b =>
      (if a ∈ J ∧ b ∈ J then (1 : ℝ) else 0) * Hk (Z a) (Z b) with hX
    have hX0 : ∀ a b, 0 ≤ X a b := fun a b =>
      mul_nonneg (by split_ifs <;> norm_num) (hH0 _ _)
    have hrow1 : ∑ b ∈ Finset.univ.erase i, X i b ≤ 1 / 16 := by
      rw [hrowZ Z i]
      split_ifs with hi
      · exact (hZ i hi).trans (by linarith)
      · norm_num
    have hrow2 : ∑ a ∈ Finset.univ.erase i, X a i ≤ 1 / 16 := by
      have : ∀ a, X a i = X i a := fun a => by
        simp only [hX]
        rw [hHs]
        by_cases ha : a ∈ J <;> by_cases hi : i ∈ J <;> simp [ha, hi]
      simp only [this]
      exact hrow1
    rw [Finset.sum_filter]
    have hT : ∀ T : Fin 2 → Fin N,
        (if ∃ a, T a = i then w T Z * Kf T (fun a => Z (T a)) else 0) =
          (fun a b => if a = i ∨ b = i then X a b else 0) (T 0) (T 1) := by
      intro T
      simp only [Fin.exists_fin_two, hw, hKf, hX]
    rw [Finset.sum_congr rfl (fun T _ => hT T),
      sum_tuples_two (fun a b => if a = i ∨ b = i then X a b else 0)]
    calc ∑ a, ∑ b ∈ Finset.univ.erase a, (if a = i ∨ b = i then X a b else 0)
        ≤ ∑ a, ∑ b ∈ Finset.univ.erase a,
            ((if a = i then X a b else 0) + (if b = i then X a b else 0)) := by
          gcongr with a _ b _
          by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2, hX0]
      _ = ∑ b ∈ Finset.univ.erase i, X i b + ∑ a ∈ Finset.univ.erase i, X a i := by
          rw [Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single i
              (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
              (fun h => absurd (Finset.mem_univ i) h)]
            exact Finset.sum_congr rfl fun b _ => by simp
          · rw [Finset.sum_congr rfl fun a _ => Finset.sum_ite_eq' (Finset.univ.erase a) i
              (fun b => X a b), ← Finset.sum_filter]
            congr 1
            ext a
            simp [Finset.mem_erase, eq_comm]
      _ ≤ 1 / 8 := by linarith
  -- Lemma 10 at level `j`: `P(U ≥ j, rows) ≤ (2 e₁)^j`
  set e₁ : ℝ := max e₀ 0 with he₁
  have he₁0 : 0 ≤ e₁ := le_max_right _ _
  have hS : ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a))) ∂P ≤
      ENNReal.ofReal e₁ := by
    calc ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a))) ∂P
        = ∑ k, ∑ l ∈ Finset.univ.erase k, ∫⁻ Z, ENNReal.ofReal (Hk (Z k) (Z l)) ∂P :=
          sum_tuples_two (fun a b => ∫⁻ Z, ENNReal.ofReal (Hk (Z a) (Z b)) ∂P)
      _ ≤ ENNReal.ofReal e₀ := he
      _ ≤ ENNReal.ofReal e₁ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hj : ∀ j : ℕ, 1 ≤ j → P ({Z | (j : ℝ) ≤ U Z} ∩ B) ≤ ENNReal.ofReal (2 * e₁) ^ j := by
    intro j hj1
    have hu : (0 : ℝ) < j := by exact_mod_cast hj1
    refine (measure_mono ?_).trans ((disjoint_lemma μ (r := 2) (by norm_num) Kf hKm hK0 w hwm
      hw01 j hj1 j hu).trans ?_)
    · rintro Z ⟨hZU, hZB⟩
      refine ⟨by rw [hsumU]; exact hZU, fun i => ?_⟩
      have h1 := hinc Z hZB i
      have h0 : 0 ≤ ∑ I ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
          w I Z * Kf I (fun a => Z (I a)) :=
        Finset.sum_nonneg fun I _ => mul_nonneg (hw01 I Z).1 (hK0 I (fun a => Z (I a)))
      push_cast
      nlinarith
    · gcongr
      refine ENNReal.div_le_of_le_mul ?_
      calc 2 * ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a))) ∂P
          ≤ 2 * ENNReal.ofReal e₁ := by gcongr
        _ = ENNReal.ofReal (2 * e₁) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (2 * e₁) * ENNReal.ofReal j := by
            refine le_mul_of_one_le_right' ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hj1)
  -- pointwise: `e^{CU} ≤ e^C + ∑_{1 ≤ j ≤ N} e^{C(j+1)} 1_{U ≥ j}` on the row restriction
  have hmS : ∀ j : ℕ, MeasurableSet {Z | (j : ℝ) ≤ U Z} := fun j =>
    measurableSet_le measurable_const hUm
  set g : (Fin N → Phase) → ℝ≥0∞ := fun Z => ENNReal.ofReal (Real.exp C) +
    ∑ j ∈ Finset.Ico 1 (N + 1), {Z | (j : ℝ) ≤ U Z}.indicator
      (fun _ => ENNReal.ofReal (Real.exp (C * ((j : ℝ) + 1)))) Z with hg
  have hgm : Measurable g := by
    have h2 : Measurable fun Z => ∑ j ∈ Finset.Ico 1 (N + 1), {Z | (j : ℝ) ≤ U Z}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (C * ((j : ℝ) + 1)))) Z :=
      Finset.measurable_sum _ fun j _ => measurable_const.indicator (hmS j)
    exact measurable_const.add h2
  have hpt : ∀ Z ∈ B, ENNReal.ofReal (Real.exp (C * U Z)) ≤ g Z := by
    intro Z hZ
    by_cases h0 : ⌊U Z⌋₊ = 0
    · have hlt : U Z < 1 := by
        have := Nat.lt_floor_add_one (U Z)
        rw [h0] at this
        simpa using this
      refine le_trans ?_ le_self_add
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hU0 Z]))
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, j₀ = ⌊U Z⌋₊ := ⟨_, rfl⟩
      rw [← hj₀] at h0
      have hj₀1 : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.2 h0
      have hj₀N : j₀ ≤ N := by
        have := Nat.floor_le_floor (hUB Z hZ)
        rwa [Nat.floor_natCast, ← hj₀] at this
      have hmem : j₀ ∈ Finset.Ico 1 (N + 1) := Finset.mem_Ico.2 ⟨hj₀1, by omega⟩
      have hle : (j₀ : ℝ) ≤ U Z := hj₀ ▸ Nat.floor_le (hU0 Z)
      have hlt : U Z < j₀ + 1 := hj₀ ▸ Nat.lt_floor_add_one _
      calc ENNReal.ofReal (Real.exp (C * U Z))
          ≤ ENNReal.ofReal (Real.exp (C * ((j₀ : ℝ) + 1))) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlt.le hC))
        _ = {Z' | (j₀ : ℝ) ≤ U Z'}.indicator
              (fun _ => ENNReal.ofReal (Real.exp (C * ((j₀ : ℝ) + 1)))) Z :=
            (Set.indicator_of_mem (s := {Z' | (j₀ : ℝ) ≤ U Z'}) hle
              (fun _ : Fin N → Phase => ENNReal.ofReal (Real.exp (C * ((j₀ : ℝ) + 1))))).symm
        _ ≤ ∑ j ∈ Finset.Ico 1 (N + 1), {Z' | (j : ℝ) ≤ U Z'}.indicator
              (fun _ => ENNReal.ofReal (Real.exp (C * ((j : ℝ) + 1)))) Z :=
            Finset.single_le_sum (f := fun j : ℕ => {Z' | (j : ℝ) ≤ U Z'}.indicator
              (fun _ => ENNReal.ofReal (Real.exp (C * ((j : ℝ) + 1)))) Z)
              (fun j _ => zero_le) hmem
        _ ≤ g Z := le_add_self
  -- integrate
  set x : ℝ := 2 * e₁ * Real.exp C with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 2 := by
    rcases le_total 0 e₀ with h | h
    · have : e₁ = e₀ := max_eq_left h
      rw [hxdef, this]
      linarith
    · have : e₁ = 0 := max_eq_right h
      rw [hxdef, this]
      norm_num
  have hterm : ∀ j : ℕ, Real.exp (C * ((j : ℝ) + 1)) * (2 * e₁) ^ j = Real.exp C * x ^ j := by
    intro j
    rw [hxdef, show C * ((j : ℝ) + 1) = C + (j : ℝ) * C by ring, Real.exp_add, Real.exp_natCast_mul,
      mul_pow, mul_pow, mul_pow]
    ring
  have hgeom : ∑ j ∈ Finset.Ico 1 (N + 1), Real.exp C * x ^ j ≤ Real.exp C := by
    rw [← Finset.mul_sum]
    have h1 := geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) hx0 (by linarith)
    have h2 : x ^ 1 / (1 - x) ≤ 1 := by
      rw [pow_one, div_le_one (by linarith)]
      linarith
    calc Real.exp C * ∑ j ∈ Finset.Ico 1 (N + 1), x ^ j ≤ Real.exp C * 1 :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
      _ = Real.exp C := mul_one _
  calc ∫⁻ Z in B, ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l))) ∂P
      ≤ ∫⁻ Z in B, g Z ∂P := setLIntegral_mono hgm hpt
    _ = ENNReal.ofReal (Real.exp C) * P B + ∑ j ∈ Finset.Ico 1 (N + 1),
          ENNReal.ofReal (Real.exp (C * ((j : ℝ) + 1))) * P ({Z | (j : ℝ) ≤ U Z} ∩ B) := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hmS j))]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const (hmS j), Measure.restrict_apply (hmS j)]
    _ ≤ ENNReal.ofReal (Real.exp C) * 1 + ∑ j ∈ Finset.Ico 1 (N + 1),
          ENNReal.ofReal (Real.exp (C * ((j : ℝ) + 1))) * ENNReal.ofReal (2 * e₁) ^ j := by
        gcongr with j hj'
        · exact prob_le_one
        · exact hj j (Finset.mem_Ico.1 hj').1
    _ = ENNReal.ofReal (Real.exp C + ∑ j ∈ Finset.Ico 1 (N + 1), Real.exp C * x ^ j) := by
        rw [mul_one, ENNReal.ofReal_add (Real.exp_pos _).le
          (Finset.sum_nonneg fun j _ => by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hterm j, ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (2 * Real.exp C) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The abstract exponential estimate** (rev3 L1056-1067): decoupling, the diagonal bound
`H(y, y) ≤ d` (so `∑_{k∈J} H_{kk} ≤ N d`) and the off-diagonal tail. -/
theorem expLin_abstract (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (h b : Phase → Phase → ℝ) (hhm : Measurable (Function.uncurry h))
    (hbm : Measurable (Function.uncurry b)) (hb0 : ∀ z y, 0 ≤ b z y) {M : ℝ}
    (hbM : ∀ z y, b z y ≤ M) (hhb : ∀ z y, |h z y| ≤ b z y) (hcen : ∀ y, ∫ z, h z y ∂μ = 0)
    (c' ρ : ℝ) (A : Set (Fin N → Phase))
    (hA1 : ∀ Z ∈ A, ∀ i, 4 * |c'| * ∑ k ∈ Finset.univ.erase i, b (Z i) (Z k) ≤ 1)
    (hA2 : ∀ Z ∈ A, ∀ i, ∑ k ∈ Finset.univ.erase i,
      (N : ℝ) * ∫ z, b z (Z i) * b z (Z k) ∂μ ≤ ρ)
    (hρ : 16 * ρ ≤ 1) {dg e₀ : ℝ} (hdg : ∀ y, (N : ℝ) * ∫ z, b z y * b z y ∂μ ≤ dg)
    (he : ∑ k, ∑ l ∈ Finset.univ.erase k,
        ∫⁻ Z, ENNReal.ofReal ((N : ℝ) * ∫ z, b z (Z k) * b z (Z l) ∂μ)
          ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal e₀)
    (he₀ : 4 * e₀ * Real.exp (32 * c' ^ 2) ≤ 1) :
    ∫⁻ Z in A, ENNReal.ofReal (Real.exp (c' * ∑ i, ∑ k ∈ Finset.univ.erase i, h (Z i) (Z k)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤
      ENNReal.ofReal (2 * Real.exp (32 * c' ^ 2 * (1 + N * dg))) := by
  classical
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set Hk : Phase → Phase → ℝ := fun y y' => (N : ℝ) * ∫ z, b z y * b z y' ∂μ with hHk
  have hH0 : ∀ y y', 0 ≤ Hk y y' := fun y y' =>
    mul_nonneg (Nat.cast_nonneg N) (hrow_kernel_nonneg μ b hb0 y y')
  have hHs : ∀ y y', Hk y y' = Hk y' y := fun y y' => by
    simp only [hHk, mul_comm (b _ y) (b _ y')]
  have hHm : Measurable (Function.uncurry Hk) := by
    have := (hrow_measurable_kernel μ b hbm).const_mul (N : ℝ)
    exact this
  have hdg0 : 0 ≤ dg := (hH0 0 0).trans (hdg 0)
  set C : ℝ := 32 * c' ^ 2 with hCdef
  have hC : 0 ≤ C := by positivity
  refine (expLin_decouple μ h b hhm hbm hb0 hbM hhb hcen c' ρ A hA1 hA2).trans (iSup_le fun J => ?_)
  set B : Set (Fin N → Phase) := {Z | ∀ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l) ≤ ρ} with hB
  have htail := expLin_offdiag_tail μ Hk hHm hH0 hHs hρ hC he he₀ J
  have hpt : ∀ Z : Fin N → Phase,
      ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J, Hk (Z k) (Z l))) ≤
        ENNReal.ofReal (Real.exp (C * (N * dg))) *
          ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l))) := by
    intro Z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hsplit : ∑ k ∈ J, ∑ l ∈ J, Hk (Z k) (Z l) =
        ∑ k ∈ J, Hk (Z k) (Z k) + ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => (Finset.add_sum_erase J _ hk).symm
    rw [hsplit]
    have hdiag : ∑ k ∈ J, Hk (Z k) (Z k) ≤ N * dg := by
      calc ∑ k ∈ J, Hk (Z k) (Z k) ≤ ∑ _k ∈ J, dg := Finset.sum_le_sum fun k _ => hdg (Z k)
        _ = J.card * dg := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N * dg := by
            refine mul_le_mul_of_nonneg_right ?_ hdg0
            have := Finset.card_le_univ J
            rw [Fintype.card_fin] at this
            exact_mod_cast this
    linarith
  have hHZ : ∀ k l : Fin N, Measurable fun Z : Fin N → Phase => Hk (Z k) (Z l) := fun k l =>
    (hHm.comp ((measurable_pi_apply k).prodMk (measurable_pi_apply l)) :
      Measurable ((Function.uncurry Hk) ∘ fun Z : Fin N → Phase => (Z k, Z l)))
  have hmeasU : Measurable fun Z : Fin N → Phase =>
      ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => hHZ k l)))
  calc ∫⁻ Z in B, ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J, Hk (Z k) (Z l))) ∂P
      ≤ ∫⁻ Z in B, ENNReal.ofReal (Real.exp (C * (N * dg))) *
          ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J.erase k, Hk (Z k) (Z l))) ∂P :=
        lintegral_mono fun Z => hpt Z
    _ = ENNReal.ofReal (Real.exp (C * (N * dg))) *
          ∫⁻ Z in B, ENNReal.ofReal (Real.exp (C * ∑ k ∈ J, ∑ l ∈ J.erase k,
            Hk (Z k) (Z l))) ∂P := lintegral_const_mul _ hmeasU
    _ ≤ ENNReal.ofReal (Real.exp (C * (N * dg))) * ENNReal.ofReal (2 * Real.exp C) := by
        gcongr
    _ = ENNReal.ofReal (2 * Real.exp (C * (1 + N * dg))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [mul_add, mul_one, Real.exp_add]
        ring

/-- `ℝ≥0∞` integral of a function of two distinct coordinates under a product probability
measure: the pair `(Z_i, Z_j)`, `i ≠ j`, has law `μ ⊗ μ` (same proof as `lintegral_pi_pair` in
`Short/S4Average/CommonLabelAux.lean`, which is not upstream of this file). -/
theorem expLin_lintegral_pi_pair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} {i j : Fin N} (hij : i ≠ j) (F : α → α → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ W : Fin N → α, F (W i) (W j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫⁻ x, ∫⁻ y, F x y ∂μ ∂μ := by
  have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
    (X := fun _ => (id : α → α)) (fun _ => aemeasurable_id)).indepFun hij
  have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hind
  have h1 := (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq
  change Measure.map (fun W : Fin N → α => (W i, W j)) _ =
    Measure.prod (Measure.map (fun W : Fin N → α => W i) _)
      (Measure.map (fun W : Fin N → α => W j) _) at hmap
  rw [h1, h2] at hmap
  have hm : Measurable (fun W : Fin N → α => (W i, W j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have : ∫⁻ W : Fin N → α, F (W i) (W j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫⁻ p, Function.uncurry F p ∂(Measure.map (fun W : Fin N → α => (W i, W j))
        (Measure.pi fun _ : Fin N => μ)) := by
    rw [lintegral_map hF hm]; rfl
  rw [this, hmap, lintegral_prod _ hF.aemeasurable]
  rfl

/-- **Off-diagonal expectation, abstract form** (rev3 L1061-1066): for a nonnegative measurable
kernel `b` with rows `∫ b(z, ·) dμ ≤ R`, the kernel `H(y, y') = N ∫ (Λ b(z, y)) (Λ b(z, y')) dμ(z)`
satisfies `∑_k ∑_{l ≠ k} E[H(Z_k, Z_l)] ≤ N³ Λ² R²` under the product measure `μ^{⊗N}`.

Proof: `(Z_k, Z_l) ∼ μ ⊗ μ` (`expLin_lintegral_pi_pair`), `H ≤ N Λ² ∫⁻ b b`, Tonelli, and the row
bound twice (`μ` is a probability measure); `N (N - 1) ≤ N²`. -/
theorem expLin_offdiag_abstract {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (N : ℕ) (b : α → α → ℝ) (hbm : Measurable (Function.uncurry b))
    (hb0 : ∀ z w, 0 ≤ b z w) (Λ R : ℝ) (hR0 : 0 ≤ R)
    (hrow : ∀ z, ∫⁻ w, ENNReal.ofReal (b z w) ∂μ ≤ ENNReal.ofReal R) :
    ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k,
      ∫⁻ Z, ENNReal.ofReal ((N : ℝ) * ∫ z, Λ * b z (Z k) * (Λ * b z (Z l)) ∂μ)
        ∂Measure.pi (fun _ : Fin N => μ) ≤
      ENNReal.ofReal ((N : ℝ) ^ 3 * Λ ^ 2 * R ^ 2) := by
  classical
  set a : α → α → ℝ≥0∞ := fun z w => ENNReal.ofReal (b z w) with ha
  have ham : Measurable (Function.uncurry a) := ENNReal.measurable_ofReal.comp hbm
  have hNΛ : 0 ≤ (N : ℝ) * Λ ^ 2 := by positivity
  set F : α → α → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal ((N : ℝ) * Λ ^ 2) * ∫⁻ z, a z x * a z y ∂μ with hF
  -- pointwise: `H ≤ N Λ² ∫⁻ b b`
  have hpt : ∀ x y, ENNReal.ofReal ((N : ℝ) * ∫ z, Λ * b z x * (Λ * b z y) ∂μ) ≤ F x y := by
    intro x y
    have hmeas : Measurable fun z => b z x * b z y :=
      (hbm.comp (measurable_id.prodMk measurable_const)).mul
        (hbm.comp (measurable_id.prodMk measurable_const))
    have hI : ∫ z, Λ * b z x * (Λ * b z y) ∂μ = Λ ^ 2 * ∫ z, b z x * b z y ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext z
      ring
    rw [hI, ← mul_assoc, ENNReal.ofReal_mul hNΛ]
    refine mul_le_mul_right ?_ _
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => mul_nonneg (hb0 _ _) (hb0 _ _))
      hmeas.aestronglyMeasurable]
    refine ENNReal.ofReal_toReal_le.trans (le_of_eq (lintegral_congr fun z => ?_))
    exact ENNReal.ofReal_mul (hb0 _ _)
  have hFm : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun q : (α × α) × α => a q.2 q.1.1 * a q.2 q.1.2 :=
      (ham.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (ham.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (h1.lintegral_prod_right' (ν := μ)).const_mul _
  -- the double row bound
  have hcol : Measurable fun x => ∫⁻ z, a z x ∂μ :=
    (ham.comp measurable_swap).lintegral_prod_right' (ν := μ)
  have hin : ∀ x, ∫⁻ y, ∫⁻ z, a z x * a z y ∂μ ∂μ ≤ ENNReal.ofReal R * ∫⁻ z, a z x ∂μ := by
    intro x
    rw [lintegral_lintegral_swap (f := fun y z => a z x * a z y)
      ((ham.comp (measurable_snd.prodMk measurable_const)).mul
        (ham.comp (measurable_snd.prodMk measurable_fst))).aemeasurable]
    calc ∫⁻ z, ∫⁻ y, a z x * a z y ∂μ ∂μ = ∫⁻ z, a z x * ∫⁻ y, a z y ∂μ ∂μ := by
          refine lintegral_congr fun z => ?_
          exact lintegral_const_mul _
            (ham.comp (measurable_const.prodMk measurable_id) : Measurable fun y => a z y)
      _ ≤ ∫⁻ z, a z x * ENNReal.ofReal R ∂μ :=
          lintegral_mono fun z => mul_le_mul_right (hrow z) _
      _ = ENNReal.ofReal R * ∫⁻ z, a z x ∂μ := by
          have hmz : Measurable fun z => a z x :=
            (ham.comp (measurable_id.prodMk measurable_const) : _)
          rw [lintegral_mul_const _ hmz, mul_comm]
  have hdouble : ∫⁻ x, ∫⁻ y, ∫⁻ z, a z x * a z y ∂μ ∂μ ∂μ ≤
      ENNReal.ofReal R * ENNReal.ofReal R := by
    calc ∫⁻ x, ∫⁻ y, ∫⁻ z, a z x * a z y ∂μ ∂μ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal R * ∫⁻ z, a z x ∂μ ∂μ := lintegral_mono hin
      _ = ENNReal.ofReal R * ∫⁻ z, ∫⁻ x, a z x ∂μ ∂μ := by
          rw [lintegral_const_mul _ hcol,
            lintegral_lintegral_swap (f := fun x z => a z x) (ham.comp measurable_swap).aemeasurable]
      _ ≤ ENNReal.ofReal R * ∫⁻ z, ENNReal.ofReal R ∂μ := by
          gcongr with z
          exact hrow z
      _ = ENNReal.ofReal R * ENNReal.ofReal R := by
          rw [lintegral_const, measure_univ, mul_one]
  have hpair : ∀ k l : Fin N, k ≠ l →
      ∫⁻ Z, ENNReal.ofReal ((N : ℝ) * ∫ z, Λ * b z (Z k) * (Λ * b z (Z l)) ∂μ)
        ∂Measure.pi (fun _ : Fin N => μ) ≤
      ENNReal.ofReal ((N : ℝ) * Λ ^ 2) * (ENNReal.ofReal R * ENNReal.ofReal R) := by
    intro k l hkl
    calc ∫⁻ Z, ENNReal.ofReal ((N : ℝ) * ∫ z, Λ * b z (Z k) * (Λ * b z (Z l)) ∂μ)
          ∂Measure.pi (fun _ : Fin N => μ)
        ≤ ∫⁻ Z, F (Z k) (Z l) ∂Measure.pi (fun _ : Fin N => μ) :=
          lintegral_mono fun Z => hpt _ _
      _ = ∫⁻ x, ∫⁻ y, F x y ∂μ ∂μ := expLin_lintegral_pi_pair μ hkl F hFm
      _ = ENNReal.ofReal ((N : ℝ) * Λ ^ 2) * ∫⁻ x, ∫⁻ y, ∫⁻ z, a z x * a z y ∂μ ∂μ ∂μ := by
          simp only [hF]
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr
  calc ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k,
        ∫⁻ Z, ENNReal.ofReal ((N : ℝ) * ∫ z, Λ * b z (Z k) * (Λ * b z (Z l)) ∂μ)
          ∂Measure.pi (fun _ : Fin N => μ)
      ≤ ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k,
          ENNReal.ofReal ((N : ℝ) * Λ ^ 2) * (ENNReal.ofReal R * ENNReal.ofReal R) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l hl =>
          hpair k l (Finset.ne_of_mem_erase hl).symm
    _ ≤ ∑ k : Fin N, ∑ l : Fin N,
          ENNReal.ofReal ((N : ℝ) * Λ ^ 2) * (ENNReal.ofReal R * ENNReal.ofReal R) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = ENNReal.ofReal ((N : ℝ) ^ 3 * Λ ^ 2 * R ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_mul hNΛ, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring

end CoulombCutoff
