module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDatum
public import RieszChaos.Information.ShortDenseDefs
public import CoulombCutoff.Setting.Data

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exponential-type data (`DexDatum`) and the normalised exponential density

`DexDatum F` collects exactly the facts about a datum `F : Phase → ℝ` that the
α = 2 ladder, logarithm and strong-profile arguments use for `spExpDatum`:
positivity, `C^∞` smoothness, integrability with unit mass, exponential decay of
all derivatives, bounded positive-order derivatives of `log F`, and the Part A
short-datum property for `c = 1/2`.

`dex_normalizedExp u : DexDatum (normalizedExpDensity u)` for every `C_b^∞`
profile `u`, the density `Z_u⁻¹ exp(-⟨z⟩ + u(z))`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace RieszChaos.ProofsB

open RieszChaos

/-- The class of exponential-type data.  Every field is a fact about `F` that the
α = 2 ladder uses for `spExpDatum` (see `DexDefs`, `DexLadder`, `DexLog`). -/
structure DexDatum (F : Phase → ℝ) : Prop where
  /-- Positivity. -/
  pos : ∀ z : Phase, 0 < F z
  /-- Smoothness of all orders. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) F
  /-- Integrability on `Phase`. -/
  integrable : Integrable F (volume : Measure Phase)
  /-- Unit mass. -/
  integral_one : ∫ z : Phase, F z = 1
  /-- Exponential decay of every derivative: `‖D^j F z‖ ≤ C e^{-⟨z⟩}`. -/
  decay : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
    ‖iteratedFDeriv ℝ j F z‖ ≤ C * Real.exp (-(japaneseBracket z))
  /-- Bounded derivatives of every positive order of `log F`. -/
  logDeriv : ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
    ‖iteratedFDeriv ℝ n (fun z : Phase => Real.log (F z)) z‖ ≤ C
  /-- Part A short-datum property with `c = 1/2`. -/
  short : ∃ M B : ℝ, CoulombCutoff.IsShortDatum (1 / 2) M B F

/-- The logarithm of the normalised density up to a constant: `-⟨z⟩ + u(z)`. -/
noncomputable def dexG (u : CbSmoothProfile) : Phase → ℝ :=
  fun z => -(japaneseBracket z) + (u : Phase → ℝ) z

lemma dex_sup_cb (u : CbSmoothProfile) : ∃ C : ℝ, ∀ z : Phase, (u : Phase → ℝ) z ≤ C := by
  obtain ⟨C, _hC0, hC⟩ := u.2.2 0
  refine ⟨C, fun z => ?_⟩
  have h := hC z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

lemma dexG_contDiff (u : CbSmoothProfile) : ContDiff ℝ (⊤ : ℕ∞) (dexG u) :=
  (RieszChaos.I1.japaneseBracket_contDiff.neg).add u.2.1

lemma dexG_deriv (u : CbSmoothProfile) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ n (dexG u) z‖ ≤ C := by
  obtain ⟨C1, hC1⟩ := RieszChaos.I1.japaneseBracket_iteratedFDeriv_bound n hn
  obtain ⟨C2, _, hC2⟩ := u.2.2 n
  refine ⟨C1 + C2, fun z => ?_⟩
  have hadd : dexG u = (fun z : Phase => -(japaneseBracket z)) + (u : Phase → ℝ) := rfl
  have hneg : iteratedFDeriv ℝ n (fun z : Phase => -(japaneseBracket z)) z =
      -iteratedFDeriv ℝ n japaneseBracket z := iteratedFDeriv_neg_apply
  rw [hadd, iteratedFDeriv_add_apply
    ((RieszChaos.I1.japaneseBracket_contDiff.neg.contDiffAt).of_le (by exact_mod_cast le_top))
    ((u.2.1.contDiffAt).of_le (by exact_mod_cast le_top)), hneg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add (hC1 z) (hC2 z)

/-- Faà di Bruno for `exp ∘ g`: derivatives of `exp ∘ g` are bounded by
`j! e^{g} D^j` when `g` has bounded derivatives of all positive orders. -/
lemma dex_expComp_bound {g : Phase → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : ℕ)
    (hgD : ∀ i : ℕ, 1 ≤ i → ∃ C : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ i g z‖ ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun z => Real.exp (g z)) z‖ ≤
        (j.factorial : ℝ) * Real.exp (g z) * D ^ j := by
  have hex : ∀ i : ℕ, ∃ C : ℝ, 1 ≤ i → ∀ z : Phase, ‖iteratedFDeriv ℝ i g z‖ ≤ C := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨C, hC⟩ := hgD i hi
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using hex
  let D : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), max (C i) 0
  have hD1 : 1 ≤ D := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range (j + 1), max (C i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    simp only [D]
    linarith
  refine ⟨D, hD1, fun z => ?_⟩
  by_cases hcase : j = 0
  · subst hcase
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    rw [norm_iteratedFDeriv_zero]
    simp
  · have hDbound : ∀ i, 1 ≤ i → i ≤ j → ∀ z : Phase, ‖iteratedFDeriv ℝ i g z‖ ≤ D ^ i := by
      intro i hi hij z
      have hleD : max (C i) 0 ≤ D := by
        have hmem : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hij)
        calc max (C i) 0 ≤ ∑ k ∈ Finset.range (j + 1), max (C k) 0 :=
              Finset.single_le_sum (f := fun k => max (C k) 0)
                (fun k _ => le_max_right _ _) hmem
          _ ≤ D := by simp only [D]; linarith
      have hDpow : D ≤ D ^ i := le_self_pow₀ hD1 (by omega)
      exact (hC i hi z).trans ((le_max_left _ _).trans (hleD.trans hDpow))
    have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.exp) (f := g) (n := j)
      (N := ∞) (t := Set.univ)
      (subset_univ _) uniqueDiffOn_univ Real.contDiff_exp.contDiffOn hg
      (by exact_mod_cast le_top) z
      (C := Real.exp (g z)) (D := D)
      (by
        intro i _
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
      (by
        intro i hi1 hij
        exact hDbound i hi1 hij z)
    have hfun : (fun z => Real.exp (g z)) = Real.exp ∘ g := rfl
    rw [hfun]
    simpa [mul_assoc, mul_comm, mul_left_comm] using key


lemma dex_expG_le {u : CbSmoothProfile} {Cu : ℝ} (hCu : ∀ z : Phase, (u : Phase → ℝ) z ≤ Cu)
    (z : Phase) : Real.exp (dexG u z) ≤ Real.exp Cu * Real.exp (-(japaneseBracket z)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold dexG
  linarith [hCu z]

lemma dex_half_lt_inv_sqrt_two : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [lt_div_iff₀ hpos]
  nlinarith [hs, hpos]

lemma dex_normal_contDiff (u : CbSmoothProfile) :
    ContDiff ℝ (⊤ : ℕ∞) (normalizedExpDensity u) := by
  have hF : normalizedExpDensity u = fun z => (expPartition u)⁻¹ * Real.exp (dexG u z) := rfl
  rw [hF]
  exact contDiff_const.mul (Real.contDiff_exp.comp (dexG_contDiff u))

lemma dex_normal_decay (u : CbSmoothProfile) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (normalizedExpDensity u) z‖ ≤ C * Real.exp (-(japaneseBracket z)) := by
  obtain ⟨Cu, hCu⟩ := dex_sup_cb u
  obtain ⟨D, hD1, hD⟩ := dex_expComp_bound (dexG_contDiff u) j (fun i hi => dexG_deriv u i hi)
  have hFeq : normalizedExpDensity u = (expPartition u)⁻¹ • (fun z => Real.exp (dexG u z)) := rfl
  refine ⟨|(expPartition u)⁻¹| * ((j.factorial : ℝ) * D ^ j * Real.exp Cu), by positivity,
    fun z => ?_⟩
  have hcd : ContDiffAt ℝ (j : ℕ∞) (fun z => Real.exp (dexG u z)) z :=
    ((Real.contDiff_exp.comp (dexG_contDiff u)).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [hFeq, iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_eq_abs]
  calc |(expPartition u)⁻¹| * ‖iteratedFDeriv ℝ j (fun z => Real.exp (dexG u z)) z‖
      ≤ |(expPartition u)⁻¹| * ((j.factorial : ℝ) * Real.exp (dexG u z) * D ^ j) :=
        mul_le_mul_of_nonneg_left (hD z) (abs_nonneg _)
    _ ≤ |(expPartition u)⁻¹| * ((j.factorial : ℝ) * (Real.exp Cu * Real.exp (-(japaneseBracket z)))
          * D ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (dex_expG_le hCu z) (by positivity)) (by positivity))
          (abs_nonneg _)
    _ = |(expPartition u)⁻¹| * ((j.factorial : ℝ) * D ^ j * Real.exp Cu)
          * Real.exp (-(japaneseBracket z)) := by ring

lemma dex_normal_logDeriv (u : CbSmoothProfile) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (fun z : Phase => Real.log (normalizedExpDensity u z)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := dexG_deriv u n hn
  have hZ : 0 < (expPartition u)⁻¹ := inv_pos.mpr (expPartition_pos u)
  have hsplit : (fun z : Phase => Real.log (normalizedExpDensity u z)) =
      (fun _ : Phase => Real.log (expPartition u)⁻¹) + dexG u := by
    funext z
    show Real.log ((expPartition u)⁻¹ * Real.exp (dexG u z)) =
      Real.log (expPartition u)⁻¹ + dexG u z
    rw [Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  rw [hsplit, iteratedFDeriv_add_apply
    (contDiffAt_const.of_le (by exact_mod_cast le_top))
    ((dexG_contDiff u).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedFDeriv_const_of_ne (by omega : n ≠ 0)]
  simp only [Pi.zero_apply, zero_add]
  exact (hC z).trans (le_max_left _ _)

lemma dex_normal_short (u : CbSmoothProfile) :
    ∃ M B : ℝ, CoulombCutoff.IsShortDatum (1 / 2) M B (normalizedExpDensity u) := by
  obtain ⟨C1, _, hC1⟩ := dex_normal_logDeriv u 1 (by norm_num)
  obtain ⟨C2, _, hC2⟩ := dex_normal_logDeriv u 2 (by norm_num)
  obtain ⟨Cu, hCu⟩ := dex_sup_cb u
  have ha : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hb : (0 : ℝ) < 1 / Real.sqrt 2 - 1 / 2 := by linarith [dex_half_lt_inv_sqrt_two]
  have hprod : Integrable (fun z : Phase =>
      Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖)))
      volume :=
    (RieszChaos.I1.spExp_integrable_exp_neg_norm ha).mul_prod
      (RieszChaos.I1.spExp_integrable_exp_neg_norm hb)
  have hcont : Continuous (fun z : Phase =>
      Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * normalizedExpDensity u z) := by
    have h1 : Continuous (fun z : Phase => Real.exp ((1 / 2 : ℝ) * ‖z.2‖)) := by fun_prop
    exact h1.mul (dex_normal_contDiff u).continuous
  have hbr : ∀ z : Phase, Real.exp (-(japaneseBracket z)) ≤
      Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖)) := by
    intro z
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := RieszChaos.I1.japaneseBracket_ge_sum z
    have e : 1 / Real.sqrt 2 * ‖z.1‖ + 1 / Real.sqrt 2 * ‖z.2‖ = (‖z.1‖ + ‖z.2‖) / Real.sqrt 2 := by
      ring
    linarith
  have hkey : ∀ s : ℝ, Real.exp (1 / 2 * s) * Real.exp (-(1 / Real.sqrt 2 * s)) =
      Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * s)) := by
    intro s
    rw [← Real.exp_add]
    congr 1
    ring
  have hpt : ∀ z : Phase, Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * normalizedExpDensity u z ≤
      ((expPartition u)⁻¹ * Real.exp Cu) * (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) *
        Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖))) := by
    intro z
    have hZ0 : 0 ≤ (expPartition u)⁻¹ := (inv_pos.mpr (expPartition_pos u)).le
    have hF : normalizedExpDensity u z = (expPartition u)⁻¹ * Real.exp (dexG u z) := rfl
    have h1 := dex_expG_le hCu z
    have h2 := hbr z
    rw [hF]
    calc Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * ((expPartition u)⁻¹ * Real.exp (dexG u z))
        = (expPartition u)⁻¹ * (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * Real.exp (dexG u z)) := by ring
      _ ≤ (expPartition u)⁻¹ * (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) *
            (Real.exp Cu * Real.exp (-(japaneseBracket z)))) := by gcongr
      _ ≤ (expPartition u)⁻¹ * (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * (Real.exp Cu *
            (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖))))) := by
          gcongr
      _ = ((expPartition u)⁻¹ * Real.exp Cu) * (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) *
            (Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * Real.exp (-(1 / Real.sqrt 2 * ‖z.2‖)))) := by ring
      _ = ((expPartition u)⁻¹ * Real.exp Cu) * (Real.exp (-(1 / Real.sqrt 2 * ‖z.1‖)) *
            Real.exp (-((1 / Real.sqrt 2 - 1 / 2) * ‖z.2‖))) := by rw [hkey]
  have hint : Integrable (fun z : Phase =>
      Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * normalizedExpDensity u z) := by
    refine (hprod.const_mul ((expPartition u)⁻¹ * Real.exp Cu)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (normalizedExpDensity_pos u z).le)]
    exact hpt z
  refine ⟨∫ z : Phase, Real.exp ((1 / 2 : ℝ) * ‖z.2‖) * normalizedExpDensity u z,
    max C1 C2, by norm_num, normalizedExpDensity_pos u, (dex_normal_contDiff u).of_le (by simp),
    normalizedExpDensity_integrable u, normalizedExpDensity_integral_eq_one u, hint, le_rfl, ?_, ?_⟩
  · intro z
    have h1 : ‖fderiv ℝ (fun z : Phase => Real.log (normalizedExpDensity u z)) z‖ =
        ‖iteratedFDeriv ℝ 1 (fun z : Phase => Real.log (normalizedExpDensity u z)) z‖ := by
      rw [norm_iteratedFDeriv_one]
    rw [h1]
    exact (hC1 z).trans (le_max_left _ _)
  · intro z
    exact (hC2 z).trans (le_max_right _ _)

/-- The normalised exponential density `Z_u⁻¹ exp(-⟨z⟩ + u(z))` is a `DexDatum`
for every `C_b^∞` profile `u` (TeX 2788–2790, 123). -/
theorem dex_normalizedExp (u : CbSmoothProfile) : DexDatum (normalizedExpDensity u) where
  pos := fun z => normalizedExpDensity_pos u z
  contDiff := dex_normal_contDiff u
  integrable := normalizedExpDensity_integrable u
  integral_one := normalizedExpDensity_integral_eq_one u
  decay := dex_normal_decay u
  logDeriv := fun n hn => dex_normal_logDeriv u n hn
  short := dex_normal_short u

end RieszChaos.ProofsB
