module

public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoDefs
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoHolderJet
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelocity
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoKernel
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelIntegral
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGainWeight

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The α = 2 ladder for the Coulomb solution

For the non-Gaussian datum `spExpDatum z = Z⁻¹ exp(-⟨z⟩)` and a global classical
Coulomb solution `f` with characteristic flow `φ` on `[-1,2]`, we prove the
all-order `C^m` regularity ladder `LS f φ m` (`MS` plus a `1/2`-Hölder
`JetH` of the self-field), following Part F's `TheLadder` with new names.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.I1.AlphaTwo

open RieszChaos

/-- Setup: a global classical Coulomb solution with datum `spExpDatum`,
its characteristic flow, and the base `MS f φ 2` from Part A. -/
structure Setup (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) : Prop where
  sol : CoulombCutoff.IsClassicalVPSolution 1 f
  datum : f 0 = spExpDatum
  char : CoulombCutoff.IsVlasovCharacteristic 1 f φ
  base : MS f φ 2

lemma Setup.ms_one {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ) :
    MS f φ 1 := ms_le (by norm_num) hS.base

/-- `expW 1` derivative bounds of the datum for all orders. -/
lemma spExpDatum_expW_bounds (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j spExpDatum z‖ ≤ C * expW (1 : ℝ) z := by
  choose C hC0 hC using fun j : ℕ => spExpDatum_iteratedFDeriv_bound j
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, ?_, fun j hj z => ?_⟩
  · exact Finset.sum_nonneg fun j _ => hC0 j
  · have h1 := hC j z
    have h2 : Real.exp (-japaneseBracket z) ≤ expW (1 : ℝ) z := by
      simp only [expW]
      apply Real.exp_le_exp.mpr
      have := norm_le_japaneseBracket z
      linarith
    have hCjle : C j ≤ ∑ i ∈ Finset.range (m + 1), C i := by
      refine Finset.single_le_sum (f := C) (fun i _ => hC0 i) ?_
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    calc ‖iteratedFDeriv ℝ j spExpDatum z‖
        ≤ C j * Real.exp (-japaneseBracket z) := h1
      _ ≤ C j * expW (1 : ℝ) z := mul_le_mul_of_nonneg_left h2 (hC0 j)
      _ ≤ (∑ i ∈ Finset.range (m + 1), C i) * expW (1 : ℝ) z :=
          mul_le_mul_of_nonneg_right hCjle (Real.exp_pos _).le

/-- `f_t(z) = spExpDatum (φ_{0,t} z)`. -/
theorem f_eq_comp {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    (t : ℝ) (z : Phase) : f t z = spExpDatum (φ 0 t z) := by
  rw [← hS.datum, CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hS.sol hS.char 0 t z]

/-- Characteristics do not shrink too fast: `‖z‖ ≤ A (‖φ_{0,t} z‖ + 1)` on `[-1,2]`. -/
theorem tail_bound {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    (hM : MS f φ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ I2, ∀ z : Phase, ‖z‖ ≤ A * (‖φ 0 t z‖ + 1) := by
  obtain ⟨C, hC⟩ := hM
  have h0 : (0 : ℝ) ∈ I2 := mem_I2_zero
  obtain ⟨-, hφ⟩ := hC 0 h0
  have hcont := CoulombCutoff.IsVlasovCharacteristic.continuous (Or.inl rfl) hS.sol hS.char
  have hg : Continuous (fun t : ℝ => φ t 0 0) :=
    hcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨1 + |K| + |C|, ?_, fun t ht z => ?_⟩
  · have := abs_nonneg K
    have := abs_nonneg C
    linarith
  obtain ⟨hsm, hbd⟩ := hφ t ht
  have hlip : ∀ w, ‖φ t 0 w - φ t 0 0‖ ≤ C * ‖w - 0‖ := fun w =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ t 0) (s := univ)
      (fun x _ => (hsm.differentiable one_ne_zero) x)
      (fun x _ => by
        rw [← norm_iteratedFDeriv_one]
        exact hbd 1 le_rfl le_rfl x)
      convex_univ (mem_univ w) (mem_univ 0)
  have hz : φ t 0 (φ 0 t z) = z := by
    rw [CoulombCutoff.IsVlasovCharacteristic.comp (Or.inl rfl) hS.sol hS.char t 0 t z,
      hS.char.self]
  have h1 := hlip (φ 0 t z)
  rw [hz, sub_zero] at h1
  have hKt : ‖φ t 0 0‖ ≤ K := hK t ht
  have h2 : ‖z‖ ≤ ‖z - φ t 0 0‖ + ‖φ t 0 0‖ := by
    have := norm_add_le (z - φ t 0 0) (φ t 0 0)
    simpa using this
  have hw := norm_nonneg (φ 0 t z)
  have hCw : C * ‖φ 0 t z‖ ≤ |C| * ‖φ 0 t z‖ := mul_le_mul_of_nonneg_right (le_abs_self C) hw
  nlinarith [abs_nonneg K, abs_nonneg C, le_abs_self K, mul_nonneg (abs_nonneg K) hw,
    mul_nonneg (abs_nonneg C) hw]

/-- (V1) Density decay of `f_t` on `[-1,2]`, every order `m ≥ 1`. -/
theorem density_decay {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {m : ℕ} (hm1 : 1 ≤ m) (hM : MS f φ m) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ I2, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  obtain ⟨A, hA1, hA⟩ := tail_bound hS (ms_le hm1 hM)
  obtain ⟨C0, hC00, hD3⟩ := spExpDatum_expW_bounds m
  have hsm : ContDiff ℝ m spExpDatum := spExpDatum_contDiff.of_le (by simp)
  have h0 : (0 : ℝ) ∈ I2 := mem_I2_zero
  obtain ⟨Cm, hCm⟩ := hM
  set D : ℝ := max 1 Cm with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDC : Cm ≤ D := le_max_right _ _
  have hApos : 0 < A := by linarith
  have hft : ∀ t, f t = spExpDatum ∘ φ 0 t := fun t => funext fun z => f_eq_comp hS t z
  refine ⟨m.factorial * (|C0| * Real.exp 1) * D ^ m, 1 / A, div_pos one_pos hApos,
    fun t ht => ⟨?_, fun j hj z => ?_⟩⟩
  · rw [hft t]
    exact hsm.comp ((hCm t ht).2 0 h0).1
  · have hφ := ((hCm t ht).2 0 h0)
    have hcomp : ContDiff ℝ m (φ 0 t) := hφ.1
    have hC : ∀ i : ℕ, i ≤ j → ‖iteratedFDeriv ℝ i spExpDatum (φ 0 t z)‖ ≤
        |C0| * expW (1 : ℝ) (φ 0 t z) := by
      intro i hi
      refine (hD3 i (hi.trans hj) (φ 0 t z)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self C0) (Real.exp_pos _).le
    have hDb : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (φ 0 t) z‖ ≤ D ^ i := by
      intro i hi1 hi
      have hi' : i ≤ m := hi.trans hj
      exact (hφ.2 i hi1 hi' z).trans (hDC.trans (le_self_pow₀ hD1 (by omega)))
    have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := spExpDatum) (f := φ 0 t)
      hsm hcomp (by exact_mod_cast hj) z hC hDb
    have hexp : expW (1 : ℝ) (φ 0 t z) ≤ Real.exp 1 * expW (1 / A) z := by
      unfold expW
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h4 : 1 / A * ‖z‖ = 1 * (‖z‖ / A) := by ring
      have h5 : ‖z‖ / A ≤ ‖φ 0 t z‖ + 1 := by
        rw [div_le_iff₀ hApos]
        linarith [hA t ht z]
      have h6 := mul_le_mul_of_nonneg_left h5 (by norm_num : (0:ℝ) ≤ 1)
      nlinarith
    have h1 : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
    have h2 : D ^ j ≤ D ^ m := pow_le_pow_right₀ hD1 hj
    rw [hft t]
    calc ‖iteratedFDeriv ℝ j (spExpDatum ∘ φ 0 t) z‖
        ≤ (j.factorial : ℝ) * (|C0| * expW (1 : ℝ) (φ 0 t z)) * D ^ j := key
      _ ≤ (m.factorial : ℝ) * (|C0| * (Real.exp 1 * expW (1 / A) z)) * D ^ m := by
          have hX : 0 ≤ |C0| * expW (1 : ℝ) (φ 0 t z) :=
            mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
          have hXY : |C0| * expW (1 : ℝ) (φ 0 t z) ≤ |C0| * (Real.exp 1 * expW (1 / A) z) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          have hY : 0 ≤ (m.factorial : ℝ) * (|C0| * (Real.exp 1 * expW (1 / A) z)) :=
            mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
          exact mul_le_mul (mul_le_mul h1 hXY hX (Nat.cast_nonneg _)) h2
            (pow_nonneg (by linarith) _) hY
      _ = m.factorial * (|C0| * Real.exp 1) * D ^ m * expW (1 / A) z := by ring

/-- Density jets in the weighted Hölder class. -/
theorem density_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    (hM : MS f φ 1) {m : ℕ} (_hm1 : 1 ≤ m) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hφ : JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2)) :
    ∃ c : ℝ, 0 < c ∧ JetH (expW c) β m ℝ (fun t : TI => f t) ∧
      ∃ K : ℝ, ∀ (t : TI) (z : Phase), ‖f t z‖ ≤ K * expW c z := by
  obtain ⟨C0, hC00, hd0⟩ := spExpDatum_expW_bounds (m + 1)
  have hdb : ∀ w : Phase, ‖spExpDatum w‖ ≤ C0 * expW (1 : ℝ) w := fun w => by
    have := hd0 0 (Nat.zero_le _) w
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨A, hA1, hAt⟩ := tail_bound hS hM
  obtain ⟨C, hC⟩ := hM
  have hApos : 0 < A := by linarith
  have hc' : 0 < 1 / A := div_pos one_pos hApos
  have htailw : ∀ (t : ℝ), t ∈ I2 → ∀ z : Phase,
      expW (1 : ℝ) (φ 0 t z) ≤ Real.exp 1 * expW (1 / A) z := by
    intro t ht z
    have h := hAt t ht z
    have key : 1 / A * ‖z‖ ≤ 1 * (‖φ 0 t z‖ + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hApos]
      nlinarith [h]
    unfold expW
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine ⟨1 / A, hc', ?_, ?_⟩
  · have hφ' : JetH unitW β m Phase (fun (i : TI) (y : Phase) => φ 0 i.1 y) :=
      jet_reindex m hφ (h := fun t : TI => ((⟨0, by norm_num, by norm_num⟩ : TI), t)) (continuous_const.prodMk continuous_id)
    have hbase : JetH (expW (1 : ℝ)) β m ℝ (fun _ : Unit => spExpDatum) := by
      rcases hβ0.eq_or_lt with h0 | hpos
      · subst h0
        exact jet_of_contDiff_zero (ex_expW_slow (by norm_num : (0:ℝ) ≤ 1)) m
          (spExpDatum_contDiff.of_le (by simp))
          ⟨C0, fun j hj y => hd0 j (by omega) y⟩
      · exact jet_of_contDiff_succ (ex_expW_slow (by norm_num : (0:ℝ) ≤ 1)) hβ0 hβ1 m
          (spExpDatum_contDiff.of_le (by simp)) ⟨C0, fun j hj y => hd0 j hj y⟩
    have hg0 : ∃ K : ℝ, ∀ y, ‖spExpDatum y‖ ≤ K * expW (1 : ℝ) y :=
      ⟨C0, fun y => hdb y⟩
    have hφc : Continuous (fun p : TI × Phase => φ 0 p.1.1 p.2) :=
      (CoulombCutoff.IsVlasovCharacteristic.continuous_aux hS.sol hS.char).comp
        (continuous_const.prodMk ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
    have hL : ∃ L : ℝ, ∀ (i : TI) (y y' : Phase),
        ‖φ 0 i.1 y - φ 0 i.1 y'‖ ≤ L * ‖y - y'‖ := by
      refine ⟨C, fun i y y' => ?_⟩
      have hi := (hC i.1 i.2).2 0 ⟨by norm_num, by norm_num⟩
      have hdiff : ∀ x : Phase, DifferentiableAt ℝ (φ 0 i.1) x := fun x =>
        (hi.1.differentiable one_ne_zero x)
      have hbd : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (φ 0 i.1) x‖ ≤ C := fun x _ => by
        have := hi.2 1 le_rfl le_rfl x
        rwa [norm_iteratedFDeriv_one] at this
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x) hbd convex_univ
        (Set.mem_univ y') (Set.mem_univ y)
    have htail : ∃ A' : ℝ, ∀ (i : TI) (y : Phase),
        expW (1 : ℝ) (φ 0 i.1 y) ≤ A' * expW (1 / A) y :=
      ⟨Real.exp 1, fun i y => htailw i.1 i.2 y⟩
    have key := jet_comp (ex_expW_slow (by norm_num : (0:ℝ) ≤ 1)) (ex_expW_slow hc'.le)
      hβ0 hβ1 m hbase hg0
      (φ := fun (i : TI) (y : Phase) => φ 0 i.1 y) (fun _ => hφ') hφc hL htail
    have hfun : (fun t : TI => f t) = (fun (i : TI) (y : Phase) => spExpDatum (φ 0 i.1 y)) := by
      funext t z; exact f_eq_comp hS t.1 z
    rw [hfun]
    exact key
  · refine ⟨|C0| * Real.exp 1, fun t z => ?_⟩
    rw [f_eq_comp hS t.1 z]
    have h2 : C0 * expW (1 : ℝ) (φ 0 t.1 z) ≤
        |C0| * (Real.exp 1 * expW (1 / A) z) :=
      mul_le_mul (le_abs_self C0) (htailw t.1 t.2 z) (Real.exp_pos _).le (abs_nonneg _)
    calc ‖spExpDatum (φ 0 t.1 z)‖ ≤ C0 * expW (1 : ℝ) (φ 0 t.1 z) := hdb _
      _ ≤ |C0| * (Real.exp 1 * expW (1 / A) z) := h2
      _ = (|C0| * Real.exp 1) * expW (1 / A) z := by ring

/-- Top field regularity at level `m ≥ 2`. -/
theorem field_jet_top {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hM : MS f φ m) :
    JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => selfE f t) := by
  obtain ⟨C, c, hc, hf⟩ := density_decay hS (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc
  obtain ⟨C₀, hC₀, hK⟩ := kernelConv_holder_top m
  have hEk : ∀ t : ℝ, selfE f t =
      CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) :=
    fun t => CoulombCutoff.selfField_eq_kernelConv 1 f t
  have hall : ∀ t ∈ Icc (-1 : ℝ) 2, ContDiff ℝ m (selfE f t) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (selfE f t) x‖ ≤ C₀ * (|C| * R₀)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (selfE f t) x - iteratedFDeriv ℝ m (selfE f t) y‖ ≤
          C₀ * (|C| * R₀) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hV C (f t) (hf t ht).1 (hf t ht).2
    obtain ⟨k1, k2, k3⟩ := hK _ _ h1 h3 h2 h4
    rw [hEk t]
    exact ⟨k1, fun j hj x => k2 j hj x, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => selfE f t) (a := -1) (b := 2) (by norm_num)
    (by norm_num) (by omega) hS.sol.field_continuous (C₀ * (|C| * R₀))
    (fun t ht => (hall t ht).1)
    (fun t ht j hj1 hj2 x => (hall t ht).2.1 j hj2 x)
    (fun t ht x y hxy => (hall t ht).2.2 x y hxy)

/-- One more derivative of the field. -/
theorem field_next {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hM : MS f φ m)
    (hφ : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2)) :
    JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => selfE f t) := by
  have hM1 : MS f φ 1 := ms_le (by omega) hM
  obtain ⟨c, hc, hfJ, Kd, hKd⟩ := density_jet hS hM1 (m := m) (by omega) (β := 1 / 2)
    (by norm_num) (by norm_num) hφ
  obtain ⟨Hv, hHv⟩ := ex_velocity_integral_holder m hc (β := 1 / 2) (by norm_num)
    (fun t : TI => f t) hfJ ⟨Kd, hKd⟩
  obtain ⟨C1, c1, hc1, hf⟩ := density_decay hS (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc1
  obtain ⟨C₀, hC₀, hKN⟩ := kernelConv_next m
  have hfull : ∀ t : TI, ContDiff ℝ (m + 1) (selfE f t.1) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (selfE f t.1) x‖ ≤
        C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀)))) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (selfE f t.1) x -
            iteratedFDeriv ℝ (m + 1) (selfE f t.1) y‖ ≤
          C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀))) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hV C1 (f t.1) (hf t.1 t.2).1 (hf t.1 t.2).2
    have hglob := kl_holder_global (A := iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, f t.1 (x, v)))
      (H := Hv) (R := |C1| * R₀) (fun x => h2 m le_rfl x) (fun x y hxy => hHv t x y hxy)
    obtain ⟨k1, k2, k3⟩ := hKN (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) (|C1| * R₀)
      (|Hv| + 2 * (|C1| * R₀)) h1 h3 h2 h4 hglob
    have hEk : selfE f t.1 = CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) :=
      CoulombCutoff.selfField_eq_kernelConv 1 f t.1
    rw [hEk]
    exact ⟨k1, k2, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => selfE f t) (a := -1) (b := 2) (by norm_num)
    (by norm_num) (by omega) hS.sol.field_continuous _
    (fun t ht => (hfull ⟨t, ht⟩).1)
    (fun t ht j hj1 hj2 x => (hfull ⟨t, ht⟩).2.1 j hj2 x)
    (fun t ht x y hxy => (hfull ⟨t, ht⟩).2.2 x y hxy)

/-- (F6) The Vlasov flow of the clamped field, reindexed on `[-1,2]²`. -/
theorem vlasov_flow_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW β m Pos (fun t : TI => selfE f t)) :
    JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2) := by
  let c : ℝ → TI := fun t => ⟨max (-1) (min 2 t), CoulombCutoff.clamp_mem_Icc (by norm_num) t⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hG := flow_jet_ops.reindex m hE hc
  have hG' : JetH unitW β m Pos (CoulombCutoff.clampedSelfField 1 f (-1) 2) := by
    have he : (fun t x => selfE f (c t) x) = CoulombCutoff.clampedSelfField 1 f (-1) 2 := by
      funext t x
      simp only [c, selfE, CoulombCutoff.clampedSelfField]
    rw [he] at hG
    exact hG
  let F := CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-1) 2)
  let L := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hvel : JetH unitW β m Phase (fun (_ : ℝ) y => L y) := flow_jet_ops.linear hβ0 hm L
  have hpos : JetH unitW β m Pos (fun t (y : Phase) =>
      CoulombCutoff.clampedSelfField 1 f (-1) 2 t y.1) := by
    simpa using flow_jet_ops.affine hβ0 m (ContinuousLinearMap.fst ℝ Pos Pos) 0 hG'
  have hForce := flow_jet_ops.postcomp m (ContinuousLinearMap.inr ℝ Pos Pos) hpos
  have hF : JetH unitW β m Phase F := by
    have h := flow_jet_ops.add m hvel hForce
    have he : (fun t (z : Phase) => L z + ContinuousLinearMap.inr ℝ Pos Pos
        (CoulombCutoff.clampedSelfField 1 f (-1) 2 t z.1)) = F := by
      funext t z
      simp [L, F, CoulombCutoff.vlasovField]
    rw [he] at h
    exact h
  obtain ⟨ψ, hψ, _⟩ := hS.sol.exists_clampedFlow (a := (-1)) (b := 2) (by norm_num)
  let S : Set (ℝ × ℝ) := Icc (-1) 2 ×ˢ Icc (-1) 2
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hJ := flow_jet_of flow_jet_ops hβ0 hβ1 m hm hF hψ S hSc.isBounded
  let q : TI × TI → S := fun p => ⟨(p.1, p.2), p.1.2, p.2.2⟩
  have hq : Continuous q :=
    Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)) _
  have hh := flow_jet_ops.reindex m hJ hq
  have he : (fun (p : TI × TI) y => ψ (q p).1.1 (q p).1.2 y) = (fun p y => φ p.1 p.2 y) := by
    funext p y
    exact congrFun (hS.char.eq_of_clampedFlow hS.sol hψ p.1.2 p.2.2).symm y
  rw [he] at hh
  exact hh

/-- Base level `2` of the ladder. -/
theorem ladder_base {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ) :
    LS f φ 2 :=
  ⟨hS.base, field_jet_top hS (le_refl 2) hS.base⟩

/-- One step of the ladder. -/
theorem ladder_step {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (h : LS f φ m) : LS f φ (m + 1) := by
  obtain ⟨hM, hE⟩ := h
  have hφ1 : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE
  have hE1 : JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => selfE f t) :=
    field_next hS hm2 hM hφ1
  have hφ2 : JetH unitW (1 / 2 : ℝ) (m + 1) Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE1
  obtain ⟨hcdE, ⟨KE, hKE⟩, -, -⟩ := jet_to_contDiff (m + 1) hE1
  obtain ⟨hcdφ, ⟨Kφ, hKφ⟩, -, -⟩ := jet_to_contDiff (m + 1) hφ2
  obtain ⟨C, hC⟩ := hM
  refine ⟨⟨max (max C KE) Kφ, fun t ht => ⟨⟨hcdE ⟨t, ht⟩, fun j hj x => ?_⟩,
    fun s hs => ⟨hcdφ (⟨s, hs⟩, ⟨t, ht⟩), fun j hj1 hj2 z => ?_⟩⟩⟩, hE1⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact ((hC t ht).1.2 0 (Nat.zero_le _) x).trans
        ((le_max_left C KE).trans (le_max_left _ _))
    · have h := hKE ⟨t, ht⟩ x j hpos hj
      rw [show unitW x = 1 from rfl, mul_one] at h
      exact h.trans ((le_max_right C KE).trans (le_max_left _ _))
  · have h := hKφ (⟨s, hs⟩, ⟨t, ht⟩) z j hj1 hj2
    rw [show unitW z = 1 from rfl, mul_one] at h
    exact h.trans (le_max_right _ _)

/-- The ladder for every order `m ≥ 2`. -/
theorem ladder {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ) :
    ∀ m, 2 ≤ m → LS f φ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ladder_base hS
  | succ k hk ih => exact ladder_step hS hk ih

lemma positive {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    (t : ℝ) (z : Phase) : 0 < f t z := by
  rw [f_eq_comp hS t z]
  exact spExpDatum_pos _

lemma density_decay_nonneg {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : Setup f φ)
    {m : ℕ} (hm1 : 1 ≤ m) (hM : MS f φ m) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t ∈ I2, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  obtain ⟨C, c, hc, hdec⟩ := density_decay hS hm1 hM
  have hC0 : 0 ≤ C := by
    have hpt := (hdec 0 mem_I2_zero).2 0 (Nat.zero_le _) 0
    rw [norm_iteratedFDeriv_zero] at hpt
    have hpos := positive hS 0 0
    have he := (Real.exp_pos (c * ‖(0 : Phase)‖)).le
    have hnn : 0 ≤ ‖f 0 0‖ := norm_nonneg _
    by_contra hneg
    push Not at hneg
    have : C * expW c (0 : Phase) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    linarith
  exact ⟨C, c, hC0, hc, hdec⟩


end RieszChaos.I1.AlphaTwo
