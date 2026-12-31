module

public import RieszChaos.ProofsB.DenseData.DexDefs
public import RieszChaos.ProofsB.DenseData.DexVelIntegral
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoHolderJet
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoVelocity
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoKernel
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGainWeight

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Port of `AlphaTwo.TwoLadder` (first half): setup, decay and jets

For a general datum `F` (a `DexDatum`) and a horizon `T ≥ 0`, a global classical
Coulomb solution `f` with datum `F` and characteristic flow `φ` on `[-1,T+1]` satisfies
the density decay and the jet bounds used by the all-order ladder.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open RepulsiveChaos.ExampleSplit

namespace RieszChaos.ProofsB

open RieszChaos

/-- Setup: a global classical Coulomb solution with `DexDatum` initial value `F`,
its characteristic flow, and the base `dexMS T f φ 2` from Part A. -/
structure DexSetup (T : ℝ) (F : Phase → ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : Prop where
  hT : 0 ≤ T
  dat : DexDatum F
  sol : CoulombCutoff.IsClassicalVPSolution 1 f
  datum : f 0 = F
  char : CoulombCutoff.IsVlasovCharacteristic 1 f φ
  base : dexMS T f φ 2

lemma DexSetup.ms_one {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) : dexMS T f φ 1 :=
  dexMS_le (by norm_num) hS.base

/-- `expW 1` derivative bounds of a `DexDatum` for all orders up to `m`. -/
lemma dex_expW_bounds {F : Phase → ℝ} (hF : DexDatum F) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j F z‖ ≤ C * expW (1 : ℝ) z := by
  choose C hC0 hC using fun j : ℕ => hF.decay j
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, ?_, fun j hj z => ?_⟩
  · exact Finset.sum_nonneg fun j _ => hC0 j
  · have h1 := hC j z
    have h2 : Real.exp (-japaneseBracket z) ≤ expW (1 : ℝ) z := by
      simp only [expW]
      apply Real.exp_le_exp.mpr
      have := RieszChaos.I1.norm_le_japaneseBracket z
      linarith
    have hCjle : C j ≤ ∑ i ∈ Finset.range (m + 1), C i := by
      refine Finset.single_le_sum (f := C) (fun i _ => hC0 i) ?_
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    calc ‖iteratedFDeriv ℝ j F z‖
        ≤ C j * Real.exp (-japaneseBracket z) := h1
      _ ≤ C j * expW (1 : ℝ) z := mul_le_mul_of_nonneg_left h2 (hC0 j)
      _ ≤ (∑ i ∈ Finset.range (m + 1), C i) * expW (1 : ℝ) z :=
          mul_le_mul_of_nonneg_right hCjle (Real.exp_pos _).le

/-- `f_t(z) = F (φ_{0,t} z)`. -/
theorem f_eq_comp {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) (t : ℝ) (z : Phase) : f t z = F (φ 0 t z) := by
  rw [← hS.datum, CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hS.sol hS.char 0 t z]

/-- Characteristics do not shrink too fast: `‖z‖ ≤ A (‖φ_{0,t} z‖ + 1)` on `[-1,T+1]`. -/
theorem tail_bound {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) (hM : dexMS T f φ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ dexI T, ∀ z : Phase, ‖z‖ ≤ A * (‖φ 0 t z‖ + 1) := by
  obtain ⟨C, hC⟩ := hM
  have h0 : (0 : ℝ) ∈ dexI T := mem_dexI_zero hS.hT
  obtain ⟨-, hφ⟩ := hC 0 h0
  have hcont := CoulombCutoff.IsVlasovCharacteristic.continuous (Or.inl rfl) hS.sol hS.char
  have hg : Continuous (fun t : ℝ => φ t 0 0) :=
    hcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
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

/-- (V1) Density decay of `f_t` on `[-1,T+1]`, every order `m ≥ 1`. -/
theorem density_decay {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) {m : ℕ} (hm1 : 1 ≤ m) (hM : dexMS T f φ m) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t ∈ dexI T, ContDiff ℝ m (f t) ∧
      ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * expW c z := by
  obtain ⟨A, hA1, hA⟩ := tail_bound hS (dexMS_le hm1 hM)
  obtain ⟨C0, hC00, hD3⟩ := dex_expW_bounds hS.dat m
  have hsm : ContDiff ℝ m F := hS.dat.contDiff.of_le (by simp)
  have h0 : (0 : ℝ) ∈ dexI T := mem_dexI_zero hS.hT
  obtain ⟨Cm, hCm⟩ := hM
  set D : ℝ := max 1 Cm with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDC : Cm ≤ D := le_max_right _ _
  have hApos : 0 < A := by linarith
  have hft : ∀ t, f t = F ∘ φ 0 t := fun t => funext fun z => f_eq_comp hS t z
  refine ⟨m.factorial * (|C0| * Real.exp 1) * D ^ m, 1 / A, div_pos one_pos hApos,
    fun t ht => ⟨?_, fun j hj z => ?_⟩⟩
  · rw [hft t]
    exact hsm.comp ((hCm t ht).2 0 h0).1
  · have hφ := ((hCm t ht).2 0 h0)
    have hcomp : ContDiff ℝ m (φ 0 t) := hφ.1
    have hC : ∀ i : ℕ, i ≤ j → ‖iteratedFDeriv ℝ i F (φ 0 t z)‖ ≤
        |C0| * expW (1 : ℝ) (φ 0 t z) := by
      intro i hi
      refine (hD3 i (hi.trans hj) (φ 0 t z)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self C0) (Real.exp_pos _).le
    have hDb : ∀ i : ℕ, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (φ 0 t) z‖ ≤ D ^ i := by
      intro i hi1 hi
      have hi' : i ≤ m := hi.trans hj
      exact (hφ.2 i hi1 hi' z).trans (hDC.trans (le_self_pow₀ hD1 (by omega)))
    have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := F) (f := φ 0 t)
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
    calc ‖iteratedFDeriv ℝ j (F ∘ φ 0 t) z‖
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
theorem density_jet {T : ℝ} {F : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hS : DexSetup T F f φ) (hM : dexMS T f φ 1) {m : ℕ} (_hm1 : 1 ≤ m) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hφ : JetH unitW β m Phase (fun p : DexTI T × DexTI T => φ p.1 p.2)) :
    ∃ c : ℝ, 0 < c ∧ JetH (expW c) β m ℝ (fun t : DexTI T => f t) ∧
      ∃ K : ℝ, ∀ (t : DexTI T) (z : Phase), ‖f t z‖ ≤ K * expW c z := by
  obtain ⟨C0, hC00, hd0⟩ := dex_expW_bounds hS.dat (m + 1)
  have hdb : ∀ w : Phase, ‖F w‖ ≤ C0 * expW (1 : ℝ) w := fun w => by
    have := hd0 0 (Nat.zero_le _) w
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨A, hA1, hAt⟩ := tail_bound hS hM
  obtain ⟨C, hC⟩ := hM
  have hApos : 0 < A := by linarith
  have hc' : 0 < 1 / A := div_pos one_pos hApos
  have htailw : ∀ (t : ℝ), t ∈ dexI T → ∀ z : Phase,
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
  · have hφ' : JetH unitW β m Phase (fun (i : DexTI T) (y : Phase) => φ 0 i.1 y) :=
      jet_reindex m hφ (h := fun t : DexTI T => ((⟨0, mem_dexI_zero hS.hT⟩ : DexTI T), t))
        (continuous_const.prodMk continuous_id)
    have hbase : JetH (expW (1 : ℝ)) β m ℝ (fun _ : Unit => F) := by
      rcases hβ0.eq_or_lt with h0 | hpos
      · subst h0
        exact jet_of_contDiff_zero (ex_expW_slow (by norm_num : (0:ℝ) ≤ 1)) m
          (hS.dat.contDiff.of_le (by simp))
          ⟨C0, fun j hj y => hd0 j (by omega) y⟩
      · exact jet_of_contDiff_succ (ex_expW_slow (by norm_num : (0:ℝ) ≤ 1)) hβ0 hβ1 m
          (hS.dat.contDiff.of_le (by simp)) ⟨C0, fun j hj y => hd0 j hj y⟩
    have hg0 : ∃ K : ℝ, ∀ y, ‖F y‖ ≤ K * expW (1 : ℝ) y :=
      ⟨C0, fun y => hdb y⟩
    have hφc : Continuous (fun p : DexTI T × Phase => φ 0 p.1.1 p.2) :=
      (CoulombCutoff.IsVlasovCharacteristic.continuous_aux hS.sol hS.char).comp
        (continuous_const.prodMk ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd))
    have hL : ∃ L : ℝ, ∀ (i : DexTI T) (y y' : Phase),
        ‖φ 0 i.1 y - φ 0 i.1 y'‖ ≤ L * ‖y - y'‖ := by
      refine ⟨C, fun i y y' => ?_⟩
      have hi := (hC i.1 i.2).2 0 (mem_dexI_zero hS.hT)
      have hdiff : ∀ x : Phase, DifferentiableAt ℝ (φ 0 i.1) x := fun x =>
        (hi.1.differentiable one_ne_zero x)
      have hbd : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (φ 0 i.1) x‖ ≤ C := fun x _ => by
        have := hi.2 1 le_rfl le_rfl x
        rwa [norm_iteratedFDeriv_one] at this
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x) hbd convex_univ
        (Set.mem_univ y') (Set.mem_univ y)
    have htail : ∃ A' : ℝ, ∀ (i : DexTI T) (y : Phase),
        expW (1 : ℝ) (φ 0 i.1 y) ≤ A' * expW (1 / A) y :=
      ⟨Real.exp 1, fun i y => htailw i.1 i.2 y⟩
    have key := jet_comp (ex_expW_slow (by norm_num : (0:ℝ) ≤ 1)) (ex_expW_slow hc'.le)
      hβ0 hβ1 m hbase hg0
      (φ := fun (i : DexTI T) (y : Phase) => φ 0 i.1 y) (fun _ => hφ') hφc hL htail
    have hfun : (fun t : DexTI T => f t) = (fun (i : DexTI T) (y : Phase) => F (φ 0 i.1 y)) := by
      funext t z; exact f_eq_comp hS t.1 z
    rw [hfun]
    exact key
  · refine ⟨|C0| * Real.exp 1, fun t z => ?_⟩
    rw [f_eq_comp hS t.1 z]
    have h2 : C0 * expW (1 : ℝ) (φ 0 t.1 z) ≤
        |C0| * (Real.exp 1 * expW (1 / A) z) :=
      mul_le_mul (le_abs_self C0) (htailw t.1 t.2 z) (Real.exp_pos _).le (abs_nonneg _)
    calc ‖F (φ 0 t.1 z)‖ ≤ C0 * expW (1 : ℝ) (φ 0 t.1 z) := hdb _
      _ ≤ |C0| * (Real.exp 1 * expW (1 / A) z) := h2
      _ = (|C0| * Real.exp 1) * expW (1 / A) z := by ring

end RieszChaos.ProofsB
