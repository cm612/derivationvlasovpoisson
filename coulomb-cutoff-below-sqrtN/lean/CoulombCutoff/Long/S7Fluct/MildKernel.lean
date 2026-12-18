module

public import CoulombCutoff.Long.S7Fluct.AdjointMild
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Integral

/-!
# Measure representation of the mild kernel equation (rev3 §7, B.7.4 support)

Support for `mild_kernel_measure` (rev3 L2258-2263, R3.7.4; node B.7.4): the solution at `(0, z)` of
the mild equation `b_s(y) = ζ(χ_{t,s} y) + ∫_s^t ∫ k_r(X_{r,s} y, z') b_r(z') dz' dr` is
`∫ ζ dμ⁺ - ∫ ζ dμ⁻` for finite measures `μ±` of total mass `≤ e^{C₀ t}` ("the iterated kernels
along the flow have the same property after summation, by the exponential series", L2261-2263).

Construction: on the state space `ℝ × ℝ⁶` the kernels `K±` have densities `1_{s < r < t, 0 ≤ r ≤ T}
k^±_r(X_{r,s} y, z')` with respect to `dr dz'` (`kerK`); with `E = δ_{χ_{t,s} y}` the pairs
`(P_n, N_n)` are `P_0 = E`, `N_0 = 0`, `P_{n+1} = P_n ∘ K⁺ + N_n ∘ K⁻`,
`N_{n+1} = N_n ∘ K⁺ + P_n ∘ K⁻` (`iter`). Their masses are `≤ (C₀ (t - s)₊)^n / n!`
(`iter_mass`), `φ_n = ∫ ζ dP_n - ∫ ζ dN_n` satisfies `φ_0 = ζ ∘ χ_{t,·}` and
`φ_{n+1}(s, y) = ∫_s^t ∫ k_r(X_{r,s} y, z') φ_n(r, z') dz' dr` (`phi_succ`), and iterating the
mild equation for `b` itself gives `|b_s(y) - ∑_{n<N} φ_n(s, y)| ≤ B (C₀ (t - s))^N / N!`; then
`μ± = ∑_n P_n, N_n` at `(0, z)`.

Differs from the paper: none in substance (uniqueness of the mild solution is not needed).

Main declarations: `MildKernel.kerK`, `MildKernel.iter`, `MildKernel.mild_kernel_measure_aux`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory

namespace MildKernel

/-- The state space `ℝ × ℝ⁶` (time, phase point) of the backward iteration (B.7.4 helper). -/
abbrev St := ℝ × Phase

/-- The integration region `{(a, b) : a.1 < b.1 < t, 0 ≤ b.1 ≤ T}` (B.7.4 helper). -/
def region (T t : ℝ) : Set (St × St) :=
  {p | p.1.1 < p.2.1} ∩ ({p | p.2.1 < t} ∩ ({p | 0 ≤ p.2.1} ∩ {p | p.2.1 ≤ T}))

theorem measurableSet_region (T t : ℝ) : MeasurableSet (region T t) := by
  have h1 : Measurable (fun p : St × St => p.1.1) := measurable_fst.comp measurable_fst
  have h2 : Measurable (fun p : St × St => p.2.1) := measurable_fst.comp measurable_snd
  exact (measurableSet_lt h1 h2).inter ((measurableSet_lt h2 measurable_const).inter
    ((measurableSet_le measurable_const h2).inter (measurableSet_le h2 measurable_const)))

theorem mem_region {T t : ℝ} {a b : St} :
    (a, b) ∈ region T t ↔ b.1 ∈ Set.Ioo a.1 t ∩ Set.Icc 0 T := by
  simp only [region, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Icc]
  tauto

/-- The kernel value `k_r(X_{r,s} y, z')` at `((s, y), (r, z'))` (B.7.4 helper). -/
noncomputable def kArg (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (p : St × St) : ℝ :=
  k p.2.1 (χ p.2.1 p.1.1 p.1.2).1 p.2.2

theorem measurable_kArg {k : ℝ → Pos → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2)) :
    Measurable (kArg k χ) := by
  have hm : Measurable (fun p : St × St => (p.2.1, (χ p.2.1 p.1.1 p.1.2).1, p.2.2)) := by
    refine (measurable_fst.comp measurable_snd).prodMk (Measurable.prodMk ?_
      (measurable_snd.comp measurable_snd))
    exact measurable_fst.comp (hχ.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))
  exact hkm.comp hm

/-- The density `1_{region} (σ k)₊` (B.7.4 helper). -/
noncomputable def dens (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (σ : ℝ)
    (a b : St) : NNReal :=
  (region T t).indicator (fun p => Real.toNNReal (σ * kArg k χ p)) (a, b)

theorem measurable_dens {T t : ℝ} {k : ℝ → Pos → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2)) (σ : ℝ) :
    Measurable (Function.uncurry (dens T t k χ σ)) := by
  have : Function.uncurry (dens T t k χ σ) =
      (region T t).indicator (fun p => Real.toNNReal (σ * kArg k χ p)) := by
    funext p; rfl
  rw [this]
  exact (measurable_real_toNNReal.comp (measurable_const.mul (measurable_kArg hχ hkm))).indicator
    (measurableSet_region T t)

theorem measurable_dens_coe {T t : ℝ} {k : ℝ → Pos → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2)) (σ : ℝ) :
    Measurable (Function.uncurry (fun a b => (dens T t k χ σ a b : ENNReal))) :=
  measurable_coe_nnreal_ennreal.comp (measurable_dens hχ hkm σ)

/-- `dens⁺ - dens⁻ = 1_{region} k` (B.7.4 helper). -/
theorem dens_sub (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (a b : St) :
    (dens T t k χ 1 a b : ℝ) - (dens T t k χ (-1) a b : ℝ) =
      (region T t).indicator (kArg k χ) (a, b) := by
  unfold dens
  by_cases h : (a, b) ∈ region T t
  · simp only [Set.indicator_of_mem h, one_mul, neg_one_mul, Real.coe_toNNReal']
    rcases le_total 0 (kArg k χ (a, b)) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  · simp [Set.indicator_of_notMem h]

/-- `dens⁺ + dens⁻ = 1_{region} |k|` (B.7.4 helper). -/
theorem dens_add (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (a b : St) :
    (dens T t k χ 1 a b : ENNReal) + (dens T t k χ (-1) a b : ENNReal) =
      (region T t).indicator (fun p => ENNReal.ofReal |kArg k χ p|) (a, b) := by
  unfold dens
  by_cases h : (a, b) ∈ region T t
  · simp only [Set.indicator_of_mem h, one_mul, neg_one_mul]
    rw [← ENNReal.coe_add, ENNReal.ofReal]
    congr 1
    rcases le_total 0 (kArg k χ (a, b)) with h0 | h0
    · rw [Real.toNNReal_of_nonpos (show -kArg k χ (a, b) ≤ 0 by linarith), add_zero,
        abs_of_nonneg h0]
    · rw [Real.toNNReal_of_nonpos h0, zero_add, abs_of_nonpos h0]
  · simp [Set.indicator_of_notMem h]

/-- The kernels `K±((s, y), ·) = 1_{s < r < t, 0 ≤ r ≤ T} k^±_r(X_{r,s} y, z') dr dz'`
(B.7.4 helper). -/
noncomputable def kerK (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (σ : ℝ) :
    Kernel St St :=
  Kernel.withDensity (Kernel.const St (volume : Measure St)) (fun a b => (dens T t k χ σ a b : ENNReal))

instance (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (σ : ℝ) :
    IsSFiniteKernel (kerK T t k χ σ) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ => ENNReal.coe_ne_top

/-- The iterated kernel pairs `(P_n, N_n)`: `P_0 = E`, `N_0 = 0`,
`P_{n+1} = P_n ∘ K⁺ + N_n ∘ K⁻`, `N_{n+1} = N_n ∘ K⁺ + P_n ∘ K⁻` (B.7.4 helper). -/
noncomputable def iter (E : Kernel St Phase) (Kp Km : Kernel St St) :
    ℕ → Kernel St Phase × Kernel St Phase
  | 0 => (E, 0)
  | n + 1 => ((iter E Kp Km n).1 ∘ₖ Kp + (iter E Kp Km n).2 ∘ₖ Km,
      (iter E Kp Km n).2 ∘ₖ Kp + (iter E Kp Km n).1 ∘ₖ Km)

theorem iter_zero (E : Kernel St Phase) (Kp Km : Kernel St St) :
    iter E Kp Km 0 = (E, 0) := rfl

theorem iter_succ (E : Kernel St Phase) (Kp Km : Kernel St St) (n : ℕ) :
    iter E Kp Km (n + 1) = ((iter E Kp Km n).1 ∘ₖ Kp + (iter E Kp Km n).2 ∘ₖ Km,
      (iter E Kp Km n).2 ∘ₖ Kp + (iter E Kp Km n).1 ∘ₖ Km) := rfl

/-- The iterated kernels are s-finite (B.7.4 helper). -/
theorem iter_sfinite (E : Kernel St Phase) (Kp Km : Kernel St St) [IsSFiniteKernel E]
    [IsSFiniteKernel Kp] [IsSFiniteKernel Km] :
    ∀ n, IsSFiniteKernel (iter E Kp Km n).1 ∧ IsSFiniteKernel (iter E Kp Km n).2
  | 0 => ⟨by rw [iter_zero]; infer_instance, by rw [iter_zero]; infer_instance⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := iter_sfinite E Kp Km n
    rw [iter_succ]
    exact ⟨inferInstance, inferInstance⟩

/-- Mass bound by induction (B.7.4 helper): if `E(a)(ℝ⁶) ≤ m_0(a)` and
`∫ m_n dK⁺(a) + ∫ m_n dK⁻(a) ≤ m_{n+1}(a)`, then `P_n(a)(ℝ⁶) + N_n(a)(ℝ⁶) ≤ m_n(a)`. -/
theorem iter_mass_generic (E : Kernel St Phase) (Kp Km : Kernel St St) [IsSFiniteKernel E]
    [IsSFiniteKernel Kp] [IsSFiniteKernel Km] (m : ℕ → St → ENNReal)
    (h0 : ∀ a, E a Set.univ ≤ m 0 a)
    (hs : ∀ n a, ∫⁻ b, m n b ∂(Kp a) + ∫⁻ b, m n b ∂(Km a) ≤ m (n + 1) a) :
    ∀ n a, (iter E Kp Km n).1 a Set.univ + (iter E Kp Km n).2 a Set.univ ≤ m n a
  | 0, a => by
    rw [iter_zero]
    simpa using h0 a
  | n + 1, a => by
    have ih := iter_mass_generic E Kp Km m h0 hs n
    obtain ⟨h1, h2⟩ := iter_sfinite E Kp Km n
    set P := (iter E Kp Km n).1
    set N := (iter E Kp Km n).2
    have hP : Measurable fun b => P b Set.univ := Kernel.measurable_coe _ MeasurableSet.univ
    have hN : Measurable fun b => N b Set.univ := Kernel.measurable_coe _ MeasurableSet.univ
    rw [iter_succ]
    simp only [add_apply]
    rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
      Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc ∫⁻ b, P b Set.univ ∂Kp a + ∫⁻ b, N b Set.univ ∂Km a +
          (∫⁻ b, N b Set.univ ∂Kp a + ∫⁻ b, P b Set.univ ∂Km a)
        = ∫⁻ b, (P b Set.univ + N b Set.univ) ∂Kp a +
            ∫⁻ b, (P b Set.univ + N b Set.univ) ∂Km a := by
          rw [lintegral_add_left hP, lintegral_add_left hP]
          ring
      _ ≤ ∫⁻ b, m n b ∂Kp a + ∫⁻ b, m n b ∂Km a :=
          add_le_add (lintegral_mono fun b => ih b) (lintegral_mono fun b => ih b)
      _ ≤ m (n + 1) a := hs n a

/-- The clipped remaining time `(t - s₊)₊` (B.7.4 helper). -/
noncomputable def clip (t s : ℝ) : ℝ := max (t - max s 0) 0

theorem clip_nonneg (t s : ℝ) : 0 ≤ clip t s := le_max_right _ _

theorem clip_le {t T : ℝ} (ht : t ≤ T) (s : ℝ) : clip t s ≤ max T 0 := by
  unfold clip
  exact max_le_max (by linarith [le_max_right s 0]) le_rfl

/-- The mass bound `(C₀ (t - s₊)₊)^n / n!` (B.7.4 helper). -/
noncomputable def massB (C0 t : ℝ) (n : ℕ) (a : St) : ENNReal :=
  ENNReal.ofReal ((C0 * clip t a.1) ^ n / n.factorial)

theorem measurable_massB (C0 t : ℝ) (n : ℕ) : Measurable (massB C0 t n) := by
  unfold massB clip
  exact ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))

/-- `∫ g dK±(a) = ∫ dens±(a, ·) g` (B.7.4 helper). -/
theorem lintegral_kerK {T t : ℝ} {k : ℝ → Pos → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2)) (σ : ℝ) (a : St)
    {g : St → ENNReal} (hg : Measurable g) :
    ∫⁻ b, g b ∂(kerK T t k χ σ a) = ∫⁻ b, (dens T t k χ σ a b : ENNReal) * g b := by
  unfold kerK
  rw [Kernel.lintegral_withDensity _ (measurable_dens_coe hχ hkm σ) a hg, Kernel.const_apply]

/-- `∫_u^t C₀ (C₀ (t - r))^n / n! dr = (C₀ (t - u))^{n+1} / (n+1)!` (B.7.4 helper). -/
theorem integral_Icc_poly {C0 : ℝ} (hC0 : 0 ≤ C0) {u t : ℝ} (hut : u ≤ t) (n : ℕ) :
    ∫ r in Set.Icc u t, C0 * ((C0 * (t - r)) ^ n / (n.factorial : ℝ)) =
      (C0 * (t - u)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hut]
  have h1 : ∫ r in u..t, C0 * ((C0 * (t - r)) ^ n / (n.factorial : ℝ)) =
      C0 * ∫ r in u..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hut] at hr
    rw [abs_of_nonpos (by linarith [hr.2] : r - t ≤ 0), neg_sub]
  have h2 : 0 ≤ ∫ r in u..t, (C0 * |r - t|) ^ n / (n.factorial : ℝ) :=
    intervalIntegral.integral_nonneg hut fun r _ => by positivity
  have h3 := gronwall_term hC0 u t n
  rw [abs_of_nonneg h2, abs_of_nonpos (by linarith : u - t ≤ 0), neg_sub] at h3
  rw [h1, h3]

/-- **One step of the mass bound** (B.7.4 helper):
`∫ m_n dK⁺(a) + ∫ m_n dK⁻(a) ≤ m_{n+1}(a)` with `m_n = (C₀ (t - s₊)₊)^n / n!`. -/
theorem kerK_step {T t C0 : ℝ} (hC0 : 0 ≤ C0) {k : ℝ → Pos → Phase → ℝ}
    {χ : ℝ → ℝ → Phase → Phase} (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) (n : ℕ) (a : St) :
    ∫⁻ b, massB C0 t n b ∂(kerK T t k χ 1 a) + ∫⁻ b, massB C0 t n b ∂(kerK T t k χ (-1) a) ≤
      massB C0 t (n + 1) a := by
  have hm := measurable_massB C0 t n
  have hd1 := (measurable_dens_coe (T := T) (t := t) hχ hkm 1).of_uncurry_left (x := a)
  have hmul : Measurable (fun b => (dens T t k χ 1 a b : ENNReal) * massB C0 t n b) := hd1.mul hm
  rw [lintegral_kerK hχ hkm 1 a hm, lintegral_kerK hχ hkm (-1) a hm, ← lintegral_add_left hmul]
  simp_rw [← add_mul, dens_add]
  set F : St × St → ENNReal := (region T t).indicator (fun p => ENNReal.ofReal |kArg k χ p|)
    with hF
  have hFm : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_kArg hχ hkm).abs).indicator
      (measurableSet_region T t)
  set f : ℝ → ENNReal := (Set.Icc (max a.1 0) t).indicator
    (fun r => ENNReal.ofReal (C0 * ((C0 * (t - r)) ^ n / (n.factorial : ℝ)))) with hf
  have hinner : ∀ r : ℝ, ∫⁻ z' : Phase, F (a, (r, z')) * massB C0 t n (r, z') ≤ f r := by
    intro r
    by_cases hr : r ∈ Set.Ioo a.1 t ∩ Set.Icc 0 T
    · have hrT : r ∈ Set.Icc (0 : ℝ) T := hr.2
      have hcl : clip t r = t - r := by
        unfold clip
        rw [max_eq_left hr.2.1, max_eq_left (by linarith [hr.1.2])]
      have hmem : r ∈ Set.Icc (max a.1 0) t :=
        ⟨max_le hr.1.1.le hr.2.1, hr.1.2.le⟩
      rw [hf, Set.indicator_of_mem hmem]
      have e1 : ∀ z' : Phase, F (a, (r, z')) * massB C0 t n (r, z') =
          ENNReal.ofReal |k r (χ r a.1 a.2).1 z'| *
            ENNReal.ofReal ((C0 * (t - r)) ^ n / (n.factorial : ℝ)) := fun z' => by
        rw [hF, Set.indicator_of_mem (mem_region.2 hr), massB]
        simp only [hcl]
        rfl
      simp_rw [e1]
      have hkmz : Measurable fun z' : Phase => ENNReal.ofReal |k r (χ r a.1 a.2).1 z'| :=
        ENNReal.measurable_ofReal.comp ((hkm.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).abs)
      rw [lintegral_mul_const _ hkmz]
      have hI : ∫⁻ z', ENNReal.ofReal |k r (χ r a.1 a.2).1 z'| ≤ ENNReal.ofReal C0 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hki r hrT _).abs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hkb r hrT _)
      calc (∫⁻ z', ENNReal.ofReal |k r (χ r a.1 a.2).1 z'|) *
            ENNReal.ofReal ((C0 * (t - r)) ^ n / (n.factorial : ℝ))
          ≤ ENNReal.ofReal C0 * ENNReal.ofReal ((C0 * (t - r)) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_left hI _
        _ = _ := (ENNReal.ofReal_mul hC0).symm
    · have e0 : ∀ z' : Phase, F (a, (r, z')) * massB C0 t n (r, z') = 0 := fun z' => by
        rw [hF, Set.indicator_of_notMem (fun h => hr (mem_region.1 h)), zero_mul]
      simp_rw [e0, lintegral_zero]
      exact bot_le
  have hFa : Measurable (fun b : St => F (a, b) * massB C0 t n b) :=
    (hFm.comp (measurable_const.prodMk measurable_id)).mul hm
  rw [Measure.volume_eq_prod, lintegral_prod _ hFa.aemeasurable]
  refine (lintegral_mono hinner).trans ?_
  rw [hf, lintegral_indicator measurableSet_Icc]
  by_cases hu : max a.1 0 ≤ t
  · have hint : IntegrableOn (fun r => C0 * ((C0 * (t - r)) ^ n / (n.factorial : ℝ)))
        (Set.Icc (max a.1 0) t) :=
      (Continuous.integrableOn_Icc (by fun_prop))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun r hr =>
        mul_nonneg hC0 (div_nonneg (pow_nonneg (mul_nonneg hC0 (by linarith [hr.2])) _)
          (by positivity)))),
      integral_Icc_poly hC0 hu n, massB]
    have hcl : clip t a.1 = t - max a.1 0 := by unfold clip; rw [max_eq_left (by linarith)]
    rw [hcl]
  · rw [Set.Icc_eq_empty hu, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le

/-- The terminal kernel `E((s, y), ·) = δ_{χ_{t,s} y}` (B.7.4 helper). -/
noncomputable def kerE (t : ℝ) (χ : ℝ → ℝ → Phase → Phase)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2)) : Kernel St Phase :=
  Kernel.deterministic (fun a : St => χ t a.1 a.2)
    (hχ.measurable.comp (measurable_const.prodMk measurable_id))

instance (t : ℝ) (χ : ℝ → ℝ → Phase → Phase)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2)) :
    IsMarkovKernel (kerE t χ hχ) := by
  unfold kerE; infer_instance

/-- The iterated pairs for the concrete kernels (B.7.4 helper). -/
noncomputable def pairs (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2)) (n : ℕ) :
    Kernel St Phase × Kernel St Phase :=
  iter (kerE t χ hχ) (kerK T t k χ 1) (kerK T t k χ (-1)) n

section Concrete

variable {T t C0 : ℝ} {k : ℝ → Pos → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}

theorem massB_zero (C0 t : ℝ) (a : St) : massB C0 t 0 a = 1 := by
  simp [massB]

theorem massB_le (ht : t ≤ T) (hC0 : 0 ≤ C0) (n : ℕ) (a : St) :
    massB C0 t n a ≤ ENNReal.ofReal ((C0 * max T 0) ^ n / (n.factorial : ℝ)) := by
  unfold massB
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  exact pow_le_pow_left₀ (mul_nonneg hC0 (clip_nonneg _ _))
    (mul_le_mul_of_nonneg_left (clip_le ht _) hC0) n

theorem pairs_sfinite (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2)) (n : ℕ) :
    IsSFiniteKernel (pairs T t k χ hχ n).1 ∧ IsSFiniteKernel (pairs T t k χ hχ n).2 :=
  iter_sfinite _ _ _ n

/-- **Mass of the iterated kernels** (B.7.4 helper):
`P_n(a)(ℝ⁶) + N_n(a)(ℝ⁶) ≤ (C₀ (t - s₊)₊)^n / n!`. -/
theorem pairs_mass (hC0 : 0 ≤ C0)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) (n : ℕ) (a : St) :
    (pairs T t k χ hχ n).1 a Set.univ + (pairs T t k χ hχ n).2 a Set.univ ≤ massB C0 t n a := by
  refine iter_mass_generic _ _ _ (massB C0 t) (fun a => ?_)
    (fun n a => kerK_step hC0 hχ hkm hki hkb n a) n a
  rw [massB_zero, kerE, Kernel.deterministic_apply, measure_univ]

/-- The kernels `K±` have mass `≤ C₀ T₊` (B.7.4 helper). -/
theorem kerK_mass (hC0 : 0 ≤ C0) (ht : t ≤ T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) (a : St) :
    kerK T t k χ 1 a Set.univ + kerK T t k χ (-1) a Set.univ ≤ ENNReal.ofReal (C0 * max T 0) := by
  have h := kerK_step (t := t) hC0 hχ hkm hki hkb 0 a
  simp only [massB_zero, lintegral_one] at h
  refine h.trans ((massB_le ht hC0 1 a).trans (le_of_eq ?_))
  simp

theorem kerK_finite (hC0 : 0 ≤ C0) (ht : t ≤ T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    IsFiniteKernel (kerK T t k χ σ) := by
  refine ⟨⟨ENNReal.ofReal (C0 * max T 0), ENNReal.ofReal_lt_top, fun a => ?_⟩⟩
  have h := kerK_mass (k := k) (χ := χ) hC0 ht hχ hkm hki hkb a
  rcases hσ with rfl | rfl
  · exact le_trans (le_add_right le_rfl) h
  · exact le_trans (le_add_left le_rfl) h

theorem pairs_finite (hC0 : 0 ≤ C0) (ht : t ≤ T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) (n : ℕ) :
    IsFiniteKernel (pairs T t k χ hχ n).1 ∧ IsFiniteKernel (pairs T t k χ hχ n).2 := by
  have hb : ∀ a, (pairs T t k χ hχ n).1 a Set.univ + (pairs T t k χ hχ n).2 a Set.univ ≤
      ENNReal.ofReal ((C0 * max T 0) ^ n / (n.factorial : ℝ)) := fun a =>
    (pairs_mass hC0 hχ hkm hki hkb n a).trans (massB_le ht hC0 n a)
  exact ⟨⟨⟨_, ENNReal.ofReal_lt_top, fun a => le_trans (le_add_right le_rfl) (hb a)⟩⟩,
    ⟨⟨_, ENNReal.ofReal_lt_top, fun a => le_trans (le_add_left le_rfl) (hb a)⟩⟩⟩

end Concrete

/-- `|∫ ζ dμ| ≤ B M` for `|ζ| ≤ B` and `μ(ℝ⁶) ≤ M` (B.7.4 helper). -/
theorem abs_integral_le_of_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {ζ : X → ℝ} {B M : ℝ} (hB0 : 0 ≤ B) (hB : ∀ w, |ζ w| ≤ B) (hM : 0 ≤ M)
    (hμ : μ Set.univ ≤ ENNReal.ofReal M) : |∫ w, ζ w ∂μ| ≤ B * M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]; exact hB w)).trans ?_
  rw [measureReal_def]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hM hμ) hB0

/-- `φ_n = ∫ ζ dP_n - ∫ ζ dN_n` (B.7.4 helper). -/
noncomputable def phi (T t : ℝ) (k : ℝ → Pos → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2)) (ζ : Phase → ℝ) (n : ℕ)
    (a : St) : ℝ :=
  ∫ w, ζ w ∂((pairs T t k χ hχ n).1 a) - ∫ w, ζ w ∂((pairs T t k χ hχ n).2 a)

section Phi

variable {T t C0 : ℝ} {k : ℝ → Pos → Phase → ℝ} {χ : ℝ → ℝ → Phase → Phase}

theorem phi_zero (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (ζ : Phase → ℝ) (a : St) : phi T t k χ hχ ζ 0 a = ζ (χ t a.1 a.2) := by
  unfold phi pairs
  rw [iter_zero]
  simp only [kerE, Kernel.deterministic_apply, integral_dirac, zero_apply, integral_zero_measure,
    sub_zero]

theorem stronglyMeasurable_phi (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    {ζ : Phase → ℝ} (hζ : StronglyMeasurable ζ) (n : ℕ) :
    StronglyMeasurable (phi T t k χ hχ ζ n) := by
  obtain ⟨h1, h2⟩ := pairs_sfinite (T := T) (t := t) (k := k) hχ n
  have hf : StronglyMeasurable (Function.uncurry (fun (_ : St) (w : Phase) => ζ w)) :=
    hζ.comp_measurable measurable_snd
  exact (StronglyMeasurable.integral_kernel_prod_right hf).sub
    (StronglyMeasurable.integral_kernel_prod_right hf)

theorem abs_phi_le (hC0 : 0 ≤ C0) (ht : t ≤ T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) {ζ : Phase → ℝ} {B : ℝ}
    (hB : ∀ w, |ζ w| ≤ B) (n : ℕ) (a : St) :
    |phi T t k χ hχ ζ n a| ≤ B * ((C0 * max T 0) ^ n / (n.factorial : ℝ)) := by
  obtain ⟨h1, h2⟩ := pairs_finite hC0 ht hχ hkm hki hkb n
  have hM : 0 ≤ (C0 * max T 0) ^ n / (n.factorial : ℝ) := by positivity
  have hm := (pairs_mass hC0 hχ hkm hki hkb n a).trans (massB_le ht hC0 n a)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set P := (pairs T t k χ hχ n).1 a
  set N := (pairs T t k χ hχ n).2 a
  unfold phi
  refine (abs_sub _ _).trans ?_
  have hP : |∫ w, ζ w ∂P| ≤ B * P.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hB w)
  have hN : |∫ w, ζ w ∂N| ≤ B * N.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hB w)
  have hsum : P.real Set.univ + N.real Set.univ ≤ (C0 * max T 0) ^ n / (n.factorial : ℝ) := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal hM hm
  calc |∫ w, ζ w ∂P| + |∫ w, ζ w ∂N| ≤ B * P.real Set.univ + B * N.real Set.univ :=
        add_le_add hP hN
    _ = B * (P.real Set.univ + N.real Set.univ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hB0

/-- **One step of the iteration, kernel form** (B.7.4 helper):
`φ_{n+1}(a) = ∫ φ_n dK⁺(a) - ∫ φ_n dK⁻(a)`. -/
theorem phi_succ_kernel (hC0 : 0 ≤ C0) (ht : t ≤ T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) {ζ : Phase → ℝ}
    (hζ : StronglyMeasurable ζ) {B : ℝ} (hB : ∀ w, |ζ w| ≤ B) (n : ℕ) (a : St) :
    phi T t k χ hχ ζ (n + 1) a =
      ∫ b, phi T t k χ hχ ζ n b ∂(kerK T t k χ 1 a) -
        ∫ b, phi T t k χ hχ ζ n b ∂(kerK T t k χ (-1) a) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨hPf, hNf⟩ := pairs_finite hC0 ht hχ hkm hki hkb n
  obtain ⟨hPs, hNs⟩ := pairs_sfinite (T := T) (t := t) (k := k) hχ n
  have hKp := kerK_finite (k := k) (χ := χ) hC0 ht hχ hkm hki hkb 1 (Or.inl rfl)
  have hKm := kerK_finite (k := k) (χ := χ) hC0 ht hχ hkm hki hkb (-1) (Or.inr rfl)
  have hint : ∀ (μ : Measure Phase) [IsFiniteMeasure μ], Integrable ζ μ := fun μ _ =>
    Integrable.of_bound hζ.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hB w)
  have hf : StronglyMeasurable (Function.uncurry (fun (_ : St) (w : Phase) => ζ w)) :=
    hζ.comp_measurable measurable_snd
  have hIPm : StronglyMeasurable (fun b => ∫ w, ζ w ∂((pairs T t k χ hχ n).1 b)) :=
    StronglyMeasurable.integral_kernel_prod_right hf
  have hINm : StronglyMeasurable (fun b => ∫ w, ζ w ∂((pairs T t k χ hχ n).2 b)) :=
    StronglyMeasurable.integral_kernel_prod_right hf
  have hMn : 0 ≤ (C0 * max T 0) ^ n / (n.factorial : ℝ) := by positivity
  have hmass := fun b => (pairs_mass hC0 hχ hkm hki hkb n b).trans (massB_le ht hC0 n b)
  have hIi : ∀ (μ : Measure St) [IsFiniteMeasure μ],
      Integrable (fun b => ∫ w, ζ w ∂((pairs T t k χ hχ n).1 b)) μ ∧
        Integrable (fun b => ∫ w, ζ w ∂((pairs T t k χ hχ n).2 b)) μ := fun μ _ =>
    ⟨Integrable.of_bound hIPm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_of_mass hB0 hB hMn (le_trans (le_add_right le_rfl) (hmass b))),
      Integrable.of_bound hINm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_of_mass hB0 hB hMn (le_trans (le_add_left le_rfl) (hmass b)))⟩
  have e : pairs T t k χ hχ (n + 1) =
      ((pairs T t k χ hχ n).1 ∘ₖ kerK T t k χ 1 + (pairs T t k χ hχ n).2 ∘ₖ kerK T t k χ (-1),
        (pairs T t k χ hχ n).2 ∘ₖ kerK T t k χ 1 + (pairs T t k χ hχ n).1 ∘ₖ kerK T t k χ (-1)) :=
    rfl
  unfold phi
  rw [e]
  simp only [add_apply]
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _),
    Kernel.integral_comp (hint _), Kernel.integral_comp (hint _), Kernel.integral_comp (hint _),
    Kernel.integral_comp (hint _), integral_sub (hIi _).1 (hIi _).2,
    integral_sub (hIi _).1 (hIi _).2]
  ring

/-- `∫ g dK±(a) = ∫ dens±(a, ·) g dvol` (B.7.4 helper). -/
theorem integral_kerK (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2)) (σ : ℝ) (a : St)
    (g : St → ℝ) :
    ∫ b, g b ∂(kerK T t k χ σ a) = ∫ b, (dens T t k χ σ a b : ℝ) * g b := by
  unfold kerK
  rw [Kernel.integral_withDensity (measurable_dens hχ hkm σ), Kernel.const_apply]
  simp only [NNReal.smul_def, smul_eq_mul]

/-- Integrability transfer for `K±` (B.7.4 helper). -/
theorem integrable_kerK_iff (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2)) (σ : ℝ) (a : St)
    {g : St → ℝ} :
    Integrable g (kerK T t k χ σ a) ↔ Integrable (fun b => (dens T t k χ σ a b : ℝ) * g b) := by
  unfold kerK
  rw [Kernel.withDensity_apply _ (measurable_dens_coe hχ hkm σ), Kernel.const_apply,
    integrable_withDensity_iff_integrable_smul ((measurable_dens hχ hkm σ).of_uncurry_left)]
  simp only [NNReal.smul_def, smul_eq_mul]

/-- **One step of the iteration, mild form** (B.7.4 helper): for `0 ≤ s ≤ t ≤ T`,
`φ_{n+1}(s, y) = ∫_s^t ∫ k_r(X_{r,s} y, z') φ_n(r, z') dz' dr`. -/
theorem phi_succ (hC0 : 0 ≤ C0) (ht : t ≤ T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) {ζ : Phase → ℝ}
    (hζ : StronglyMeasurable ζ) {B : ℝ} (hB : ∀ w, |ζ w| ≤ B) (n : ℕ) {s : ℝ} (y : Phase)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    phi T t k χ hχ ζ (n + 1) (s, y) =
      ∫ r in s..t, ∫ z', k r (χ r s y).1 z' * phi T t k χ hχ ζ n (r, z') := by
  rw [phi_succ_kernel hC0 ht hχ hkm hki hkb hζ hB n]
  have hKp := kerK_finite (k := k) (χ := χ) hC0 ht hχ hkm hki hkb 1 (Or.inl rfl)
  have hKm := kerK_finite (k := k) (χ := χ) hC0 ht hχ hkm hki hkb (-1) (Or.inr rfl)
  have hφm : StronglyMeasurable (phi T t k χ hχ ζ n) := stronglyMeasurable_phi hχ hζ n
  have hφi : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → Integrable (phi T t k χ hχ ζ n) (kerK T t k χ σ (s, y)) :=
    fun σ hσ => by
      have := kerK_finite (k := k) (χ := χ) hC0 ht hχ hkm hki hkb σ hσ
      exact Integrable.of_bound hφm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs]; exact abs_phi_le hC0 ht hχ hkm hki hkb hB n b)
  have hi1 := (integrable_kerK_iff hχ hkm 1 (s, y)).1 (hφi 1 (Or.inl rfl))
  have hi2 := (integrable_kerK_iff hχ hkm (-1) (s, y)).1 (hφi (-1) (Or.inr rfl))
  rw [integral_kerK hχ hkm 1, integral_kerK hχ hkm (-1), ← integral_sub hi1 hi2]
  have e1 : ∀ b : St, (dens T t k χ 1 (s, y) b : ℝ) * phi T t k χ hχ ζ n b -
      (dens T t k χ (-1) (s, y) b : ℝ) * phi T t k χ hχ ζ n b =
      (region T t).indicator (kArg k χ) ((s, y), b) * phi T t k χ hχ ζ n b := fun b => by
    rw [← sub_mul, dens_sub]
  have hFi : Integrable (fun b : St =>
      (region T t).indicator (kArg k χ) ((s, y), b) * phi T t k χ hχ ζ n b) :=
    (hi1.sub hi2).congr (Filter.Eventually.of_forall fun b => e1 b)
  rw [integral_congr_ae (Filter.Eventually.of_forall e1)]
  rw [Measure.volume_eq_prod, integral_prod _ hFi]
  have e2 : ∀ r : ℝ, ∫ z' : Phase, (region T t).indicator (kArg k χ) ((s, y), (r, z')) *
      phi T t k χ hχ ζ n (r, z') = (Set.Ioo s t).indicator
        (fun r => ∫ z', k r (χ r s y).1 z' * phi T t k χ hχ ζ n (r, z')) r := by
    intro r
    by_cases hr : r ∈ Set.Ioo s t
    · have hreg : r ∈ Set.Ioo s t ∩ Set.Icc 0 T :=
        ⟨hr, by linarith [hr.1], by linarith [hr.2]⟩
      rw [Set.indicator_of_mem hr]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      simp only
      rw [Set.indicator_of_mem (mem_region.2 hreg)]
      rfl
    · rw [Set.indicator_of_notMem hr]
      have h0 : ∀ z' : Phase, (region T t).indicator (kArg k χ) ((s, y), (r, z')) *
          phi T t k χ hχ ζ n (r, z') = 0 := fun z' => by
        rw [Set.indicator_of_notMem (fun h => hr (mem_region.1 h).1), zero_mul]
      simp_rw [h0, integral_zero]
  simp_rw [e2]
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hst,
    integral_Ioc_eq_integral_Ioo]

/-- `|∫ k_r(x, z') g(z') dz'| ≤ C₀ D` for `|g| ≤ D`, with integrability (B.7.4 helper). -/
theorem kernel_mul_bound
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) T) (x : Pos) {g : Phase → ℝ} {D : ℝ}
    (hg : AEStronglyMeasurable g volume) (hgD : ∀ z', |g z'| ≤ D) :
    Integrable (fun z' => k r x z' * g z') ∧ |∫ z', k r x z' * g z'| ≤ C0 * D := by
  have hi : Integrable (fun z' => k r x z' * g z') :=
    (hki r hr x).mul_bdd hg (Filter.Eventually.of_forall fun z' => by
      rw [Real.norm_eq_abs]; exact hgD z')
  refine ⟨hi, ?_⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (hgD 0)
  rw [← Real.norm_eq_abs]
  calc ‖∫ z', k r x z' * g z'‖ ≤ ∫ z', |k r x z'| * D :=
        norm_integral_le_of_norm_le ((hki r hr x).abs.mul_const D)
          (Filter.Eventually.of_forall fun z' => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hgD z') (abs_nonneg _))
    _ = (∫ z', |k r x z'|) * D := integral_mul_const D _
    _ ≤ C0 * D := mul_le_mul_of_nonneg_right (hkb r hr x) hD

/-- **Remainder of the iterated mild equation** (B.7.4 helper): for a bounded solution `b` of the
mild equation and `0 ≤ s ≤ t`, `|b_s(y) - ∑_{n<M} φ_n(s, y)| ≤ B (C₀ (t - s))^M / M!`. -/
theorem remainder_bound (hC0 : 0 ≤ C0) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0)
    {ζ : Phase → ℝ} {b : ℝ → Phase → ℝ} {B : ℝ} (hζ : Continuous ζ) (hB : ∀ y, |ζ y| ≤ B)
    (hbc : ContinuousOn (fun p : ℝ × Phase => b p.1 p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hbB : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y, |b s y| ≤ B)
    (hmild : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y,
      b s y = ζ (χ t s y) + ∫ r in s..t, ∫ z', k r (χ r s y).1 z' * b r z') (M : ℕ) :
    ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ y,
      |b s y - ∑ n ∈ Finset.range M, phi T t k χ hχ ζ n (s, y)| ≤
        B * ((C0 * (t - s)) ^ M / (M.factorial : ℝ)) := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hζs : StronglyMeasurable ζ := hζ.stronglyMeasurable
  have htT : t ≤ T := ht.2
  have hbr : ∀ r ∈ Set.Icc (0 : ℝ) T, Continuous (b r) := fun r hr =>
    hbc.comp_continuous (continuous_const.prodMk continuous_id) (fun z' => ⟨hr, Set.mem_univ _⟩)
  have hφm : ∀ n, Measurable (phi T t k χ hχ ζ n) := fun n =>
    (stronglyMeasurable_phi hχ hζs n).measurable
  obtain ⟨bt, hbt, hbt_eq⟩ : ∃ bt : ℝ × Phase → ℝ, Measurable bt ∧
      ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ z', bt (r, z') = b r z' :=
    ⟨_, hbc.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const
      (measurableSet_Icc.prod MeasurableSet.univ),
      fun r hr z' => Set.piecewise_eq_of_mem _ _ _ ⟨hr, Set.mem_univ _⟩⟩
  induction M with
  | zero =>
    intro s hs y
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one]
    exact hbB s ⟨hs.1, hs.2.trans htT⟩ y
  | succ M ih =>
    intro s hs y
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
    have hst : s ≤ t := hs.2
    have hsub : ∀ r ∈ Set.uIoc s t, r ∈ Set.Icc (0 : ℝ) T ∧ r ∈ Set.Icc (0 : ℝ) t := by
      intro r hr
      rw [Set.uIoc_of_le hst] at hr
      exact ⟨⟨hs.1.trans hr.1.le, hr.2.trans htT⟩, ⟨hs.1.trans hr.1.le, hr.2⟩⟩
    have hfin : volume (Set.uIoc s t) ≠ ⊤ := by
      rw [Set.uIoc_of_le hst]; exact measure_Ioc_lt_top.ne
    have hkm' : Measurable (fun p : ℝ × Phase => k p.1 (χ p.1 s y).1 p.2) :=
      (measurable_kArg hχ hkm).comp (measurable_prodMk_left (x := ((s, y) : St)))
    set F : ℕ → ℝ → ℝ := fun n r => ∫ z', k r (χ r s y).1 z' * phi T t k χ hχ ζ n (r, z')
      with hF
    set G : ℝ → ℝ := fun r => ∫ z', k r (χ r s y).1 z' * b r z' with hG
    have hFi : ∀ n, IntervalIntegrable (F n) volume s t := by
      intro n
      rw [intervalIntegrable_iff]
      have hsm : StronglyMeasurable (F n) :=
        StronglyMeasurable.integral_prod_right'
          (f := fun p : ℝ × Phase => k p.1 (χ p.1 s y).1 p.2 * phi T t k χ hχ ζ n p)
          (hkm'.mul (hφm n)).stronglyMeasurable
      refine Measure.integrableOn_of_bounded
        (M := C0 * (B * ((C0 * max T 0) ^ n / (n.factorial : ℝ)))) hfin hsm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun r hr => ?_)
      rw [Real.norm_eq_abs]
      exact (kernel_mul_bound hki hkb (hsub r hr).1 _
        ((hφm n).comp measurable_prodMk_left).aestronglyMeasurable
        (fun z' => abs_phi_le hC0 htT hχ hkm hki hkb hB n _)).2
    have hGi : IntervalIntegrable G volume s t := by
      rw [intervalIntegrable_iff]
      have hsm : StronglyMeasurable (fun r => ∫ z', k r (χ r s y).1 z' * bt (r, z')) :=
        StronglyMeasurable.integral_prod_right'
          (f := fun p : ℝ × Phase => k p.1 (χ p.1 s y).1 p.2 * bt p)
          (hkm'.mul hbt).stronglyMeasurable
      have h1 : IntegrableOn (fun r => ∫ z', k r (χ r s y).1 z' * bt (r, z')) (Set.uIoc s t) := by
        refine Measure.integrableOn_of_bounded (M := C0 * B) hfin hsm.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun r hr => ?_)
        rw [Real.norm_eq_abs]
        exact (kernel_mul_bound hki hkb (hsub r hr).1 _
          (hbt.comp measurable_prodMk_left).aestronglyMeasurable
          (fun z' => by
            simp only [Function.comp_apply]
            rw [hbt_eq r (hsub r hr).1]; exact hbB r (hsub r hr).1 z')).2
      refine h1.congr_fun (fun r hr => ?_) measurableSet_uIoc
      simp only [hG, hbt_eq r (hsub r hr).1]
    have hSi : IntervalIntegrable (fun r => ∑ n ∈ Finset.range M, F n r) volume s t := by
      have := IntervalIntegrable.sum (Finset.range M) (fun n _ => hFi n)
      simpa only [Finset.sum_fn] using this
    have e0 : phi T t k χ hχ ζ 0 (s, y) = ζ (χ t s y) := phi_zero hχ ζ (s, y)
    have hφs : ∀ n ∈ Finset.range M, phi T t k χ hχ ζ (n + 1) (s, y) = ∫ r in s..t, F n r :=
      fun n _ => phi_succ hC0 htT hχ hkm hki hkb hζs hB n y hs.1 hst
    have key : b s y - ∑ n ∈ Finset.range (M + 1), phi T t k χ hχ ζ n (s, y) =
        ∫ r in s..t, (G r - ∑ n ∈ Finset.range M, F n r) := by
      rw [Finset.sum_range_succ', e0, Finset.sum_congr rfl hφs,
        intervalIntegral.integral_sub hGi hSi,
        intervalIntegral.integral_finsetSum (fun n _ => hFi n), hmild s hsT y]
      ring
    have hpt : ∀ r ∈ Set.uIoc s t, |G r - ∑ n ∈ Finset.range M, F n r| ≤
        (B * C0) * ((C0 * |r - t|) ^ M / (M.factorial : ℝ)) := by
      intro r hr
      obtain ⟨hrT, hrt⟩ := hsub r hr
      have hgm : AEStronglyMeasurable
          (fun z' => b r z' - ∑ n ∈ Finset.range M, phi T t k χ hχ ζ n (r, z')) volume :=
        ((hbr r hrT).measurable.sub (Finset.measurable_sum _ fun n _ =>
          (hφm n).comp measurable_prodMk_left)).aestronglyMeasurable
      have hbd := (kernel_mul_bound hki hkb hrT (χ r s y).1 hgm (fun z' => ih r hrt z')).2
      have hbi := (kernel_mul_bound hki hkb hrT (χ r s y).1 (hbr r hrT).aestronglyMeasurable
        (hbB r hrT)).1
      have hφi : ∀ n ∈ Finset.range M,
          Integrable (fun z' => k r (χ r s y).1 z' * phi T t k χ hχ ζ n (r, z')) := fun n _ =>
        (kernel_mul_bound hki hkb hrT _ ((hφm n).comp measurable_prodMk_left).aestronglyMeasurable
          (fun z' => abs_phi_le hC0 htT hχ hkm hki hkb hB n _)).1
      have e : G r - ∑ n ∈ Finset.range M, F n r = ∫ z', k r (χ r s y).1 z' *
          (b r z' - ∑ n ∈ Finset.range M, phi T t k χ hχ ζ n (r, z')) := by
        simp only [hF, hG]
        rw [← integral_finsetSum _ hφi, ← integral_sub hbi (integrable_finsetSum _ hφi)]
        congr 1
        funext z'
        rw [mul_sub, Finset.mul_sum]
      rw [e]
      have hrt' : |r - t| = t - r := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hrt.2])]
      rw [hrt']
      calc _ ≤ C0 * (B * ((C0 * (t - r)) ^ M / (M.factorial : ℝ))) := hbd
        _ = _ := by ring
    rw [key]
    have hGb : IntervalIntegrable (fun r => (B * C0) * ((C0 * |r - t|) ^ M / (M.factorial : ℝ)))
        volume s t :=
      (by fun_prop : Continuous fun r : ℝ =>
        (B * C0) * ((C0 * |r - t|) ^ M / (M.factorial : ℝ))).intervalIntegrable s t
    refine (abs_intervalIntegral_le_of_le hGb hpt).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (mul_nonneg hB0 hC0), mul_assoc,
      gronwall_term hC0, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]

end Phi

/-- **Measure representation of the mild solution** (rev3 L2258-2263, R3.7.4; node B.7.4):
the value at `(0, z)` of any bounded continuous solution of the mild equation
`b_s(y) = ζ(χ_{t,s} y) + ∫_s^t ∫ k_r(X_{r,s} y, z') b_r(z') dz' dr` is `∫ ζ dμ⁺ - ∫ ζ dμ⁻`
for finite measures `μ± = ∑_n P_n, N_n` at `(0, z)` with `μ⁺(ℝ⁶) + μ⁻(ℝ⁶) ≤ e^{C₀ T}`.
Statement identical to `mild_kernel_measure`. -/
theorem mild_kernel_measure_aux {T C0 : ℝ} (hT : 0 < T) (hC0 : 0 ≤ C0)
    {χ : ℝ → ℝ → Phase → Phase} (hχ : Continuous (fun p : ℝ × ℝ × Phase => χ p.1 p.2.1 p.2.2))
    {k : ℝ → Pos → Phase → ℝ} (hkm : Measurable (fun p : ℝ × Pos × Phase => k p.1 p.2.1 p.2.2))
    (hki : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, Integrable (k r x))
    (hkb : ∀ r ∈ Set.Icc (0 : ℝ) T, ∀ x, ∫ z', |k r x z'| ≤ C0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    ∃ μp μn : Measure Phase, IsFiniteMeasure μp ∧ IsFiniteMeasure μn ∧
      μp Set.univ + μn Set.univ ≤ ENNReal.ofReal (Real.exp (C0 * T)) ∧
      ∀ (ζ : Phase → ℝ) (b : ℝ → Phase → ℝ) (B : ℝ), Continuous ζ → (∀ y, |ζ y| ≤ B) →
        ContinuousOn (fun p : ℝ × Phase => b p.1 p.2) (Set.Icc (0 : ℝ) T ×ˢ Set.univ) →
        (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y, |b s y| ≤ B) →
        (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ y,
          b s y = ζ (χ t s y) + ∫ r in s..t, ∫ z', k r (χ r s y).1 z' * b r z') →
        b 0 z = ∫ w, ζ w ∂μp - ∫ w, ζ w ∂μn := by
  have _hT := hT
  let P : ℕ → Measure Phase := fun n => (pairs T t k χ hχ n).1 ((0 : ℝ), z)
  let N : ℕ → Measure Phase := fun n => (pairs T t k χ hχ n).2 ((0 : ℝ), z)
  have hclip : clip t 0 = t := by
    unfold clip; rw [max_self, sub_zero, max_eq_left ht.1]
  have hmass : ∀ n, P n Set.univ + N n Set.univ ≤
      ENNReal.ofReal ((C0 * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    have h := pairs_mass (t := t) hC0 hχ hkm hki hkb n ((0 : ℝ), z)
    simpa only [massB, hclip] using h
  have hexp : ∑' n : ℕ, ENNReal.ofReal ((C0 * t) ^ n / (n.factorial : ℝ)) =
      ENNReal.ofReal (Real.exp (C0 * t)) := by
    have h0 : 0 ≤ C0 * t := mul_nonneg hC0 ht.1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (Real.summable_pow_div_factorial _), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htot : Measure.sum P Set.univ + Measure.sum N Set.univ ≤
      ENNReal.ofReal (Real.exp (C0 * T)) := by
    rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ,
      ← tsum_add]
    calc ∑' n, (P n Set.univ + N n Set.univ)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((C0 * t) ^ n / (n.factorial : ℝ)) := tsum_le_tsum hmass
      _ = _ := hexp
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hC0))
  have hPfin : IsFiniteMeasure (Measure.sum P) :=
    ⟨lt_of_le_of_lt (le_trans (le_add_right le_rfl) htot) ENNReal.ofReal_lt_top⟩
  have hNfin : IsFiniteMeasure (Measure.sum N) :=
    ⟨lt_of_le_of_lt (le_trans (le_add_left le_rfl) htot) ENNReal.ofReal_lt_top⟩
  refine ⟨Measure.sum P, Measure.sum N, hPfin, hNfin, htot, ?_⟩
  intro ζ b B hζ hB hbc hbB hmild
  have hζs : StronglyMeasurable ζ := hζ.stronglyMeasurable
  have hint : ∀ (μ : Measure Phase) [IsFiniteMeasure μ], Integrable ζ μ := fun μ _ =>
    Integrable.of_bound hζs.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]; exact hB w)
  have hsum : HasSum (fun n => phi T t k χ hχ ζ n ((0 : ℝ), z))
      (∫ w, ζ w ∂(Measure.sum P) - ∫ w, ζ w ∂(Measure.sum N)) :=
    (hasSum_integral_measure (hint _)).sub (hasSum_integral_measure (hint _))
  have hlim : Filter.Tendsto (fun M => ∑ n ∈ Finset.range M, phi T t k χ hχ ζ n ((0 : ℝ), z))
      Filter.atTop (nhds (b 0 z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun M : ℕ => B * ((C0 * (t - 0)) ^ M / (M.factorial : ℝ)))
      (fun _ => norm_nonneg _) (fun M => ?_) ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]
      exact remainder_bound hC0 ht hχ hkm hki hkb hζ hB hbc hbB hmild M 0
        ⟨le_rfl, ht.1⟩ z
    · simpa only [mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (C0 * (t - 0))).const_mul B
  exact tendsto_nhds_unique hlim hsum.tendsto_sum_nat

end MildKernel

end CoulombCutoff
