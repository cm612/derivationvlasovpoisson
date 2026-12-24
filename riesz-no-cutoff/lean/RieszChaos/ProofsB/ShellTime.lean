module

public import RieszChaos.Infra.Schatten
public import RieszChaos.ProofsB.TimeIntegralKernel
public import RieszChaos.ProofsB.ShellVisitsAux
public import RieszChaos.ProofsB.ShellSum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# ShellTime: time-integration and partition estimates for the shell kernel

This module proves the time-integration part of the shell estimate of
`eq:U` (TeX 383--455):

* `lintegral_timePair_le_of_min_bound_gen` and
  `integral_timePair_le_of_min_bound_gen`: on an interval `Ioc a0 b0`, a
  nonnegative function bounded by `C a^3` and off the diagonal by
  `C a^6 / |r-r'|^3` has double time integral at most `3 C (b0-a0) a^4`.
  This is the short-interval double-integral estimate from `eq:visits`.

* `intervalSum_uniform`, `norm_le_sqrt_mul_of_short`: an abstract partition
  lemma for an additive interval family in a normed group.  If every
  subinterval of length `≤ u` has `‖F a b‖ ≤ C √(b-a)`, then on `[0,S]`
  one has `‖F 0 s‖ ≤ C √(S/u + 1) √s`.  This is the `L²` triangle-inequality
  partition step which avoids the invalid `C s² a³` distant-time bound.

* `kernelHSNorm_eq_norm_toLp`, `kernelHSNorm_add_le`: identification of
  `kernelHSNorm` with the `L²` norm and the triangle inequality for it.

* `kernelHSNorm_timeIntegratedKernel_short_le`: the short-interval kernel
  Hilbert--Schmidt bound from a pointwise kernel domination by the visit
  indicator and one/two-time visit measure bounds.

* `kernelHSNorm_timeIntegratedKernel_le_of_short`: the concrete partition
  form for `timeIntegratedKernel`, turning short-interval kernel bounds into
  the `C √s` long-interval bound.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Abstract interval-partition lemma -/

lemma intervalSum_zero_of_hadd {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → ℝ → E)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → F a c = F a b + F b c) : F 0 0 = 0 := by
  have h : F 0 0 = F 0 0 + F 0 0 := hadd 0 0 0 le_rfl le_rfl
  have h2 : F 0 0 + F 0 0 = F 0 0 + 0 := by simpa using h.symm
  exact add_left_cancel h2

lemma intervalSum_uniform {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → ℝ → E)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → F a c = F a b + F b c)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, F 0 ((n : ℝ) * δ) =
      ∑ i ∈ Finset.range n, F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ) := by
  intro n
  induction n with
  | zero =>
      simp [intervalSum_zero_of_hadd F hadd]
  | succ n ih =>
      have h0le : (0 : ℝ) ≤ (n : ℝ) * δ := by positivity
      have hle : (n : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        exact mul_le_mul_of_nonneg_right this hδ
      have hcast : ((n + 1 : ℕ) : ℝ) * δ = ((n : ℝ) + 1) * δ := by push_cast; ring
      calc F 0 (((n + 1 : ℕ) : ℝ) * δ)
          = F 0 ((n : ℝ) * δ) + F ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) :=
              hadd 0 ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) h0le hle
        _ = (∑ i ∈ Finset.range n, F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)) +
              F ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ) := by rw [ih]
        _ = (∑ i ∈ Finset.range n, F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)) +
              F ((n : ℝ) * δ) (((n : ℝ) + 1) * δ) := by rw [hcast]
        _ = ∑ i ∈ Finset.range (n + 1), F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ) := by
              rw [Finset.sum_range_succ]

theorem norm_le_sqrt_mul_of_short {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → ℝ → E) {u S C : ℝ} (hu : 0 < u) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → F a c = F a b + F b c)
    (hshort : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S → b - a ≤ u →
      ‖F a b‖ ≤ C * Real.sqrt (b - a)) :
    ∀ s, 0 ≤ s → s ≤ S →
      ‖F 0 s‖ ≤ C * Real.sqrt (S / u + 1) * Real.sqrt s := by
  intro s hs0 hsS
  have hconst1 : (1 : ℝ) ≤ Real.sqrt (S / u + 1) := by
    have hnonneg : 0 ≤ S / u := div_nonneg hS hu.le
    have h1 : (1 : ℝ) ≤ S / u + 1 := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (S / u + 1) := Real.sqrt_le_sqrt h1
  by_cases hsu : s ≤ u
  · have h := hshort 0 s le_rfl hs0 hsS (by linarith)
    rw [sub_zero] at h
    calc ‖F 0 s‖ ≤ C * Real.sqrt s := h
      _ ≤ C * Real.sqrt (S / u + 1) * Real.sqrt s := by
          have hle : C * Real.sqrt s ≤ C * (Real.sqrt (S / u + 1) * Real.sqrt s) := by
            apply mul_le_mul_of_nonneg_left _ hC
            exact le_mul_of_one_le_left (Real.sqrt_nonneg s) hconst1
          linarith
  · have hspos : 0 < s := lt_of_lt_of_le hu (le_of_not_ge hsu)
    have hdiv_nonneg : 0 ≤ s / u := div_nonneg hs0 hu.le
    set n : ℕ := Nat.ceil (s / u) with hn_def
    have hn_pos : 0 < n := by
      rw [hn_def]
      by_contra h
      have h0 : Nat.ceil (s / u) = 0 := Nat.eq_zero_of_not_pos h
      have hz := (Nat.ceil_eq_zero).mp h0
      have hpos : 0 < s / u := div_pos hspos hu
      linarith
    have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    set δ : ℝ := s / (n : ℝ) with hδ_def
    have hδ0 : 0 ≤ δ := div_nonneg hs0 hn_cast_pos.le
    have hleceil : s / u ≤ (n : ℝ) := Nat.le_ceil (s / u)
    have hδu : δ ≤ u := by
      rw [hδ_def, div_le_iff₀ hn_cast_pos]
      have h1 : s ≤ (n : ℝ) * u := by
        have := (div_le_iff₀ hu).mp hleceil
        linarith
      linarith
    have hnδ : (n : ℝ) * δ = s := by
      rw [hδ_def]
      field_simp
    have hpart := intervalSum_uniform F hadd hδ0 n
    rw [hnδ] at hpart
    have hterm : ∀ i ∈ Finset.range n,
        ‖F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)‖ ≤ C * Real.sqrt δ := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hile : ((i : ℝ) + 1) * δ ≤ (n : ℝ) * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ0
        have : (i : ℝ) + 1 ≤ (n : ℝ) := by
          have : i + 1 ≤ n := Nat.succ_le_of_lt hi_lt
          exact_mod_cast this
        exact this
      rw [hnδ] at hile
      have hdiff : ((i : ℝ) + 1) * δ - (i : ℝ) * δ = δ := by ring
      have h := hshort ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)
        (mul_nonneg (Nat.cast_nonneg i) hδ0)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) i, hδ0])
        (hile.trans hsS)
        (by rw [hdiff]; exact hδu)
      simpa [hdiff] using h
    rw [hpart]
    calc ‖∑ i ∈ Finset.range n, F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)‖
        ≤ ∑ i ∈ Finset.range n, ‖F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ)‖ :=
          norm_sum_le (Finset.range n) (fun i => F ((i : ℝ) * δ) (((i : ℝ) + 1) * δ))
      _ ≤ ∑ i ∈ Finset.range n, C * Real.sqrt δ :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (C * Real.sqrt δ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = C * Real.sqrt ((n : ℝ) * s) := by
          have hsqrt : Real.sqrt δ = Real.sqrt s / Real.sqrt (n : ℝ) := by
            rw [hδ_def, Real.sqrt_div hs0]
          rw [hsqrt]
          have hsqn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_cast_pos)
          have hrew : (n : ℝ) * (C * (Real.sqrt s / Real.sqrt (n : ℝ))) =
              C * (Real.sqrt (n : ℝ) * Real.sqrt s) := by
            field_simp [hsqn]
            rw [Real.sq_sqrt (by positivity)]
            ring
          rw [hrew, Real.sqrt_mul (by positivity)]
      _ ≤ C * Real.sqrt ((S / u + 1) * s) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply Real.sqrt_le_sqrt
          have hnlt : (n : ℝ) < s / u + 1 := by
            have := Nat.ceil_lt_add_one hdiv_nonneg
            simpa [hn_def] using this
          have hdivle : s / u ≤ S / u := by
            apply div_le_div_of_nonneg_right hsS hu.le
          nlinarith [hs0]
      _ = C * (Real.sqrt (S / u + 1) * Real.sqrt s) := by
          rw [Real.sqrt_mul (by positivity)]
      _ = C * Real.sqrt (S / u + 1) * Real.sqrt s := by ring

/-! ## Triangle inequality for the Hilbert--Schmidt kernel norm -/

lemma kernelHSNorm_eq_norm_toLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hK : IsHilbertSchmidtKernel μ K) :
    kernelHSNorm μ K = ‖hK.toLp (Function.uncurry K)‖ := by
  have h2 : kernelHSNorm μ K ^ 2 = ‖hK.toLp (Function.uncurry K)‖ ^ 2 := by
    rw [kernelHSNorm_sq]
    have hinner : ‖hK.toLp (Function.uncurry K)‖ ^ 2 =
        ∫ p : X × X, ((hK.toLp (Function.uncurry K) : X × X → ℝ) p) ^ 2 ∂(μ.prod μ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards with p
      simp [sq]
    rw [hinner]
    unfold kernelHSNormSq
    apply integral_congr_ae
    filter_upwards [hK.coeFn_toLp] with p hp
    rw [hp]
    rfl
  have hnn1 : 0 ≤ kernelHSNorm μ K := kernelHSNorm_nonneg μ K
  have hnn2 : 0 ≤ ‖hK.toLp (Function.uncurry K)‖ := norm_nonneg _
  nlinarith

lemma kernelHSNorm_add_le_ae {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K1 K2 K : X → X → ℝ}
    (h1 : IsHilbertSchmidtKernel μ K1) (h2 : IsHilbertSchmidtKernel μ K2)
    (hK : Function.uncurry K =ᵐ[μ.prod μ]
      fun p : X × X => K1 p.1 p.2 + K2 p.1 p.2) :
    IsHilbertSchmidtKernel μ K ∧
      kernelHSNorm μ K ≤ kernelHSNorm μ K1 + kernelHSNorm μ K2 := by
  have hsum := kernelHSNorm_add_le h1 h2
  have hK' : (Function.uncurry (fun x y => K1 x y + K2 x y)) =ᵐ[μ.prod μ]
      Function.uncurry K := by
    filter_upwards [hK] with p hp
    simpa [Function.uncurry] using hp.symm
  have hKmem : IsHilbertSchmidtKernel μ K := by
    unfold IsHilbertSchmidtKernel at hsum ⊢
    exact MemLp.ae_eq hK' hsum.1
  refine ⟨hKmem, ?_⟩
  have hnorm_eq : kernelHSNorm μ K =
      kernelHSNorm μ (fun x y => K1 x y + K2 x y) := by
    unfold kernelHSNorm kernelHSNormSq
    congr 1
    apply integral_congr_ae
    filter_upwards [hK] with p hp
    change (K p.1 p.2) ^ 2 = (K1 p.1 p.2 + K2 p.1 p.2) ^ 2
    rw [show K p.1 p.2 = K1 p.1 p.2 + K2 p.1 p.2 by simpa [Function.uncurry] using hp]
  rw [hnorm_eq]
  exact hsum.2

/-- The pointwise time-integrated kernel over `[a,c]` splits at `b`. -/
lemma timeIntegratedKernel_add_adjacent (K : ℝ → Phase → Phase → ℝ) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hint : ∀ z z' : Phase, IntervalIntegrable (fun s => K s z z') volume a c) :
    timeIntegratedKernel K a c =
      fun z z' => timeIntegratedKernel K a b z z' + timeIntegratedKernel K b c z z' := by
  funext z z'
  have hac := hint z z'
  have hab_int : IntervalIntegrable (fun s => K s z z') volume a b :=
    hac.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (hab.trans hbc)]
      exact ⟨hab, hbc⟩))
  have hbc_int : IntervalIntegrable (fun s => K s z z') volume b c :=
    hac.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (hab.trans hbc)]
      exact ⟨hab, hbc⟩))
  exact (intervalIntegral.integral_add_adjacent_intervals hab_int hbc_int).symm

/-! ## Concrete kernel partition bound -/

theorem kernelHSNorm_timeIntegratedKernel_le_of_short_ae
    {μ : Measure Phase} [SFinite μ]
    {K : ℝ → Phase → Phase → ℝ} {u S C : ℝ}
    (hu : 0 < u) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hshort : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S → b - a ≤ u →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K a b) ∧
      kernelHSNorm μ (timeIntegratedKernel K a b) ≤ C * Real.sqrt (b - a))
    (hadd_ae : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ S →
      Function.uncurry (timeIntegratedKernel K a c) =ᵐ[μ.prod μ]
        fun p : Phase × Phase => timeIntegratedKernel K a b p.1 p.2 +
          timeIntegratedKernel K b c p.1 p.2) :
    ∀ s, 0 ≤ s → s ≤ S →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 s) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤
        C * Real.sqrt (S / u + 1) * Real.sqrt s := by
  -- uniform-grid induction: for m intervals of length δ
  have huniform : ∀ m : ℕ, ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ u →
      (m : ℝ) * δ ≤ S →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 ((m : ℝ) * δ)) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 ((m : ℝ) * δ)) ≤
        (m : ℝ) * (C * Real.sqrt δ) := by
    intro m
    induction m with
    | zero =>
        intro δ hδ0 hδu hδS
        constructor
        · have hzero : timeIntegratedKernel K 0 (((0 : ℕ) : ℝ) * δ) = fun _ _ => (0 : ℝ) := by
            funext z z'
            simp [timeIntegratedKernel]
          rw [hzero]
          exact isHilbertSchmidtKernel_zero μ
        · have hzero : timeIntegratedKernel K 0 (((0 : ℕ) : ℝ) * δ) = fun _ _ => (0 : ℝ) := by
            funext z z'
            simp [timeIntegratedKernel]
          rw [hzero, kernelHSNorm_zero]
          simp
    | succ m ih =>
        intro δ hδ0 hδu hδS
        set a : ℝ := (m : ℝ) * δ with ha_def
        set b : ℝ := ((m + 1 : ℕ) : ℝ) * δ with hb_def
        have h0a : 0 ≤ a := by rw [ha_def]; positivity
        have hab : a ≤ b := by
          rw [ha_def, hb_def]
          apply mul_le_mul_of_nonneg_right _ hδ0
          exact_mod_cast Nat.le_succ m
        have hbS : b ≤ S := hδS
        have hδb : b - a = δ := by
          rw [ha_def, hb_def]
          push_cast
          ring
        have haS : a ≤ S := hab.trans hbS
        have hIha := ih hδ0 hδu haS
        have hshort_ab := hshort a b h0a hab hbS (by rw [hδb]; exact hδu)
        have hshort_norm : kernelHSNorm μ (timeIntegratedKernel K a b) ≤ C * Real.sqrt δ := by
          simpa [hδb] using hshort_ab.2
        have heq := hadd_ae 0 a b le_rfl h0a hab hbS
        have hsum := kernelHSNorm_add_le_ae hIha.1 hshort_ab.1 heq
        refine ⟨hsum.1, ?_⟩
        refine hsum.2.trans ?_
        calc kernelHSNorm μ (timeIntegratedKernel K 0 a) +
                kernelHSNorm μ (timeIntegratedKernel K a b)
            ≤ (m : ℝ) * (C * Real.sqrt δ) + C * Real.sqrt δ :=
              add_le_add hIha.2 hshort_norm
          _ = ((m : ℝ) + 1) * (C * Real.sqrt δ) := by ring
          _ = ((m + 1 : ℕ) : ℝ) * (C * Real.sqrt δ) := by push_cast; ring
  intro s hs0 hsS
  by_cases hsu : s ≤ u
  · have h := hshort 0 s le_rfl hs0 hsS (by linarith)
    rw [sub_zero] at h
    refine ⟨h.1, ?_⟩
    have hconst1 : (1 : ℝ) ≤ Real.sqrt (S / u + 1) := by
      have hnonneg : 0 ≤ S / u := div_nonneg hS hu.le
      have h1 : (1 : ℝ) ≤ S / u + 1 := by linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (S / u + 1) := Real.sqrt_le_sqrt h1
    calc kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤ C * Real.sqrt s := h.2
      _ ≤ C * (Real.sqrt (S / u + 1) * Real.sqrt s) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact le_mul_of_one_le_left (Real.sqrt_nonneg s) hconst1
      _ = C * Real.sqrt (S / u + 1) * Real.sqrt s := by ring
  · have hspos : 0 < s := lt_of_lt_of_le hu (le_of_not_ge hsu)
    have hdiv_nonneg : 0 ≤ s / u := div_nonneg hs0 hu.le
    set n : ℕ := Nat.ceil (s / u) with hn_def
    have hn_pos : 0 < n := by
      rw [hn_def]
      by_contra h
      have h0 : Nat.ceil (s / u) = 0 := Nat.eq_zero_of_not_pos h
      have hz := (Nat.ceil_eq_zero).mp h0
      have hpos : 0 < s / u := div_pos hspos hu
      linarith
    have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    set δ : ℝ := s / (n : ℝ) with hδ_def
    have hδ0 : 0 ≤ δ := div_nonneg hs0 hn_cast_pos.le
    have hleceil : s / u ≤ (n : ℝ) := Nat.le_ceil (s / u)
    have hδu : δ ≤ u := by
      rw [hδ_def, div_le_iff₀ hn_cast_pos]
      have h1 : s ≤ (n : ℝ) * u := by
        have := (div_le_iff₀ hu).mp hleceil
        linarith
      linarith
    have hnδ : (n : ℝ) * δ = s := by
      rw [hδ_def]
      field_simp
    have hgrid := huniform n hδ0 hδu (by rw [hnδ]; exact hsS)
    rw [hnδ] at hgrid
    refine ⟨hgrid.1, ?_⟩
    calc kernelHSNorm μ (timeIntegratedKernel K 0 s)
        ≤ (n : ℝ) * (C * Real.sqrt δ) := hgrid.2
      _ = C * Real.sqrt ((n : ℝ) * s) := by
          have hsqrt : Real.sqrt δ = Real.sqrt s / Real.sqrt (n : ℝ) := by
            rw [hδ_def, Real.sqrt_div hs0]
          rw [hsqrt]
          have hsqn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_cast_pos)
          have hrew : (n : ℝ) * (C * (Real.sqrt s / Real.sqrt (n : ℝ))) =
              C * (Real.sqrt (n : ℝ) * Real.sqrt s) := by
            field_simp [hsqn]
            rw [Real.sq_sqrt (by positivity)]
            ring
          rw [hrew, Real.sqrt_mul (by positivity)]
      _ ≤ C * Real.sqrt ((S / u + 1) * s) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply Real.sqrt_le_sqrt
          have hnlt : (n : ℝ) < s / u + 1 := by
            have := Nat.ceil_lt_add_one hdiv_nonneg
            simpa [hn_def] using this
          have hdivle : s / u ≤ S / u := by
            apply div_le_div_of_nonneg_right hsS hu.le
          nlinarith [hs0]
      _ = C * Real.sqrt (S / u + 1) * Real.sqrt s := by
          rw [Real.sqrt_mul (by positivity)]
          ring



/-- A.e. version of `timeIntegratedKernel_add_adjacent`, derived from joint
measurability and a uniform bound on the kernel sections. -/
lemma timeIntegratedKernel_add_adjacent_ae
    {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {S M a b c : ℝ} (hM : 0 ≤ M)
    (hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ)))
    (hKbound : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M)
    (h0a : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcS : c ≤ S) :
    Function.uncurry (timeIntegratedKernel K a c) =ᵐ[μ.prod μ]
      fun p : Phase × Phase =>
        timeIntegratedKernel K a b p.1 p.2 + timeIntegratedKernel K b c p.1 p.2 := by
  have hac : a ≤ c := hab.trans hbc
  have hsec_ae := hKmeas.prodMk_right
  have hsub_u : volume.restrict (Set.uIoc a c) ≤
      volume.restrict (Set.Ioc (0 : ℝ) S) := by
    rw [Set.uIoc_of_le hac]
    refine Measure.restrict_mono ?_ le_rfl
    intro x hx
    exact ⟨by linarith [h0a, hx.1], hx.2.trans hcS⟩
  haveI hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a c)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  filter_upwards [hsec_ae] with p hp
  have hp_u : AEStronglyMeasurable (fun s => K s p.1 p.2)
      (volume.restrict (Set.uIoc a c)) := hp.mono_measure hsub_u
  have hbound_ae : ∀ᵐ s ∂(volume.restrict (Set.uIoc a c)), ‖K s p.1 p.2‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Real.norm_eq_abs]
    rw [Set.uIoc_of_le hac] at hs
    have hsI : s ∈ Set.Icc (0 : ℝ) S :=
      ⟨by linarith [h0a, hs.1], hs.2.trans hcS⟩
    exact hKbound s hsI p
  have hint_ac : IntervalIntegrable (fun s => K s p.1 p.2) volume a c := by
    rw [intervalIntegrable_iff]
    exact Integrable.of_bound hp_u M hbound_ae
  have hsub_ab : Set.uIcc a b ⊆ Set.uIcc a c := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hac]
    intro x hx
    exact ⟨hx.1, hx.2.trans hbc⟩
  have hsub_bc : Set.uIcc b c ⊆ Set.uIcc a c := by
    rw [Set.uIcc_of_le hbc, Set.uIcc_of_le hac]
    intro x hx
    exact ⟨hab.trans hx.1, hx.2⟩
  have hint_ab := hint_ac.mono_set hsub_ab
  have hint_bc := hint_ac.mono_set hsub_bc
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bc
  change (∫ s in a..c, K s p.1 p.2) =
    (∫ s in a..b, K s p.1 p.2) + (∫ s in b..c, K s p.1 p.2)
  exact hadd.symm

theorem kernelHSNorm_timeIntegratedKernel_le_of_short
    {μ : Measure Phase} [SFinite μ]
    {K : ℝ → Phase → Phase → ℝ} {u S C : ℝ}
    (hu : 0 < u) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hshort : ∀ a b, 0 ≤ a → a ≤ b → b ≤ S → b - a ≤ u →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K a b) ∧
      kernelHSNorm μ (timeIntegratedKernel K a b) ≤ C * Real.sqrt (b - a))
    (hint : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ S →
      ∀ z z' : Phase, IntervalIntegrable (fun s => K s z z') volume a c) :
    ∀ s, 0 ≤ s → s ≤ S →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 s) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤
        C * Real.sqrt (S / u + 1) * Real.sqrt s := by
  -- uniform-grid induction: for m intervals of length δ
  have huniform : ∀ m : ℕ, ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ u →
      (m : ℝ) * δ ≤ S →
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 ((m : ℝ) * δ)) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 ((m : ℝ) * δ)) ≤
        (m : ℝ) * (C * Real.sqrt δ) := by
    intro m
    induction m with
    | zero =>
        intro δ hδ0 hδu hδS
        constructor
        · have hzero : timeIntegratedKernel K 0 (((0 : ℕ) : ℝ) * δ) = fun _ _ => (0 : ℝ) := by
            funext z z'
            simp [timeIntegratedKernel]
          rw [hzero]
          exact isHilbertSchmidtKernel_zero μ
        · have hzero : timeIntegratedKernel K 0 (((0 : ℕ) : ℝ) * δ) = fun _ _ => (0 : ℝ) := by
            funext z z'
            simp [timeIntegratedKernel]
          rw [hzero, kernelHSNorm_zero]
          simp
    | succ m ih =>
        intro δ hδ0 hδu hδS
        set a : ℝ := (m : ℝ) * δ with ha_def
        set b : ℝ := ((m + 1 : ℕ) : ℝ) * δ with hb_def
        have h0a : 0 ≤ a := by rw [ha_def]; positivity
        have hab : a ≤ b := by
          rw [ha_def, hb_def]
          apply mul_le_mul_of_nonneg_right _ hδ0
          exact_mod_cast Nat.le_succ m
        have hbS : b ≤ S := hδS
        have hδb : b - a = δ := by
          rw [ha_def, hb_def]
          push_cast
          ring
        have haS : a ≤ S := hab.trans hbS
        have hIha := ih hδ0 hδu haS
        have hshort_ab := hshort a b h0a hab hbS (by rw [hδb]; exact hδu)
        have hshort_norm : kernelHSNorm μ (timeIntegratedKernel K a b) ≤ C * Real.sqrt δ := by
          simpa [hδb] using hshort_ab.2
        have hsum := kernelHSNorm_add_le hIha.1 hshort_ab.1
        have heq := timeIntegratedKernel_add_adjacent K h0a hab
          (fun z z' => hint 0 a b le_rfl h0a hab hbS z z')
        refine ⟨?_, ?_⟩
        · rw [heq]
          exact hsum.1
        · rw [heq]
          refine hsum.2.trans ?_
          calc kernelHSNorm μ (timeIntegratedKernel K 0 a) +
                  kernelHSNorm μ (timeIntegratedKernel K a b)
              ≤ (m : ℝ) * (C * Real.sqrt δ) + C * Real.sqrt δ :=
                add_le_add hIha.2 hshort_norm
            _ = ((m : ℝ) + 1) * (C * Real.sqrt δ) := by ring
            _ = ((m + 1 : ℕ) : ℝ) * (C * Real.sqrt δ) := by push_cast; ring
  intro s hs0 hsS
  by_cases hsu : s ≤ u
  · have h := hshort 0 s le_rfl hs0 hsS (by linarith)
    rw [sub_zero] at h
    refine ⟨h.1, ?_⟩
    have hconst1 : (1 : ℝ) ≤ Real.sqrt (S / u + 1) := by
      have hnonneg : 0 ≤ S / u := div_nonneg hS hu.le
      have h1 : (1 : ℝ) ≤ S / u + 1 := by linarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (S / u + 1) := Real.sqrt_le_sqrt h1
    calc kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤ C * Real.sqrt s := h.2
      _ ≤ C * (Real.sqrt (S / u + 1) * Real.sqrt s) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact le_mul_of_one_le_left (Real.sqrt_nonneg s) hconst1
      _ = C * Real.sqrt (S / u + 1) * Real.sqrt s := by ring
  · have hspos : 0 < s := lt_of_lt_of_le hu (le_of_not_ge hsu)
    have hdiv_nonneg : 0 ≤ s / u := div_nonneg hs0 hu.le
    set n : ℕ := Nat.ceil (s / u) with hn_def
    have hn_pos : 0 < n := by
      rw [hn_def]
      by_contra h
      have h0 : Nat.ceil (s / u) = 0 := Nat.eq_zero_of_not_pos h
      have hz := (Nat.ceil_eq_zero).mp h0
      have hpos : 0 < s / u := div_pos hspos hu
      linarith
    have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    set δ : ℝ := s / (n : ℝ) with hδ_def
    have hδ0 : 0 ≤ δ := div_nonneg hs0 hn_cast_pos.le
    have hleceil : s / u ≤ (n : ℝ) := Nat.le_ceil (s / u)
    have hδu : δ ≤ u := by
      rw [hδ_def, div_le_iff₀ hn_cast_pos]
      have h1 : s ≤ (n : ℝ) * u := by
        have := (div_le_iff₀ hu).mp hleceil
        linarith
      linarith
    have hnδ : (n : ℝ) * δ = s := by
      rw [hδ_def]
      field_simp
    have hgrid := huniform n hδ0 hδu (by rw [hnδ]; exact hsS)
    rw [hnδ] at hgrid
    refine ⟨hgrid.1, ?_⟩
    calc kernelHSNorm μ (timeIntegratedKernel K 0 s)
        ≤ (n : ℝ) * (C * Real.sqrt δ) := hgrid.2
      _ = C * Real.sqrt ((n : ℝ) * s) := by
          have hsqrt : Real.sqrt δ = Real.sqrt s / Real.sqrt (n : ℝ) := by
            rw [hδ_def, Real.sqrt_div hs0]
          rw [hsqrt]
          have hsqn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_cast_pos)
          have hrew : (n : ℝ) * (C * (Real.sqrt s / Real.sqrt (n : ℝ))) =
              C * (Real.sqrt (n : ℝ) * Real.sqrt s) := by
            field_simp [hsqn]
            rw [Real.sq_sqrt (by positivity)]
            ring
          rw [hrew, Real.sqrt_mul (by positivity)]
      _ ≤ C * Real.sqrt ((S / u + 1) * s) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply Real.sqrt_le_sqrt
          have hnlt : (n : ℝ) < s / u + 1 := by
            have := Nat.ceil_lt_add_one hdiv_nonneg
            simpa [hn_def] using this
          have hdivle : s / u ≤ S / u := by
            apply div_le_div_of_nonneg_right hsS hu.le
          nlinarith [hs0]
      _ = C * Real.sqrt (S / u + 1) * Real.sqrt s := by
          rw [Real.sqrt_mul (by positivity)]
          ring


lemma lintegral_Ioi_rpow_neg_three {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ)) =
      ENNReal.ofReal (a ^ (-2 : ℝ) / 2) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-3 : ℝ)) (Set.Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] (fun u : ℝ => u ^ (-3 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.rpow_nonneg (le_of_lt (lt_trans ha hu)) _
  have hconv := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [← hconv]
  congr 1
  rw [integral_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) ha]
  norm_num

lemma lintegral_Ioi_tail_translate (r a : ℝ) (ha : 0 < a) :
    ∫⁻ r' : ℝ, (Set.Ioi (r + a)).indicator
        (fun r' => ENNReal.ofReal (|r' - r| ^ (-3 : ℝ))) r' =
      ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ)) := by
  let F : ℝ → ℝ≥0∞ := fun u =>
    (Set.Ioi a).indicator (fun u => ENNReal.ofReal (|u| ^ (-3 : ℝ))) u
  calc ∫⁻ r' : ℝ, (Set.Ioi (r + a)).indicator
        (fun r' => ENNReal.ofReal (|r' - r| ^ (-3 : ℝ))) r'
      = ∫⁻ x : ℝ, F (x + -r) := by
          apply lintegral_congr
          intro x
          have hiff : a < x + -r ↔ r + a < x := by constructor <;> intro hx <;> linarith
          simp only [F, Set.indicator, Set.mem_Ioi, hiff]
          have hxr : x + -r = x - r := by ring
          rw [hxr, abs_sub_comm]
    _ = ∫⁻ u : ℝ, F u := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) F (-r)
    _ = ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ)) := by
          change ∫⁻ u : ℝ, (Set.Ioi a).indicator (fun u => ENNReal.ofReal (|u| ^ (-3 : ℝ))) u =
            ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ))
          rw [lintegral_indicator measurableSet_Ioi]
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [abs_of_pos (lt_trans ha hu)]

lemma lintegral_Ioi_tail_sub (r a : ℝ) (ha : 0 < a) :
    ∫⁻ r' : ℝ, (Set.Iio (r - a)).indicator
        (fun r' => ENNReal.ofReal (|r - r'| ^ (-3 : ℝ))) r' =
      ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ)) := by
  let F : ℝ → ℝ≥0∞ := fun u =>
    (Set.Ioi a).indicator (fun u => ENNReal.ofReal (|u| ^ (-3 : ℝ))) u
  have hmp : MeasurePreserving (fun x : ℝ => r - x) volume volume :=
    Measure.measurePreserving_sub_left volume r
  have hFmeas : Measurable F := by
    have h1 : Measurable (fun u : ℝ => ENNReal.ofReal (|u| ^ (-3 : ℝ))) := by
      fun_prop
    exact h1.indicator measurableSet_Ioi
  calc ∫⁻ r' : ℝ, (Set.Iio (r - a)).indicator
        (fun r' => ENNReal.ofReal (|r - r'| ^ (-3 : ℝ))) r'
      = ∫⁻ x : ℝ, F (r - x) := by
          apply lintegral_congr
          intro x
          have hiff : a < r - x ↔ x < r - a := by constructor <;> intro hx <;> linarith
          simp only [F, Set.indicator, Set.mem_Ioi, Set.mem_Iio, hiff]
    _ = ∫⁻ u : ℝ, F u := hmp.lintegral_comp hFmeas
    _ = ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ)) := by
          change ∫⁻ u : ℝ, (Set.Ioi a).indicator (fun u => ENNReal.ofReal (|u| ^ (-3 : ℝ))) u =
            ∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ))
          rw [lintegral_indicator measurableSet_Ioi]
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [abs_of_pos (lt_trans ha hu)]

lemma restrict_Ioc_abs_sub_le_gen {r a a0 b0 : ℝ} :
    (volume.restrict (Set.Ioc a0 b0)) {r' : ℝ | |r - r'| ≤ a} ≤
      ENNReal.ofReal (2 * a) := by
  have hmeas : MeasurableSet {r' : ℝ | |r - r'| ≤ a} := by
    have hm : Measurable (fun r' : ℝ => |r - r'|) :=
      continuous_abs.measurable.comp (measurable_const.sub measurable_id)
    exact measurableSet_le hm measurable_const
  rw [Measure.restrict_apply hmeas]
  have hsub : {r' : ℝ | |r - r'| ≤ a} ∩ Set.Ioc a0 b0 ⊆ Set.Icc (r - a) (r + a) := by
    intro x hx
    obtain ⟨hx2, hx1⟩ := hx
    rw [Set.mem_Icc]
    have hx2' : |r - x| ≤ a := hx2
    have h := abs_le.mp hx2'
    constructor <;> linarith [h.1, h.2]
  calc volume ({r' : ℝ | |r - r'| ≤ a} ∩ Set.Ioc a0 b0)
      ≤ volume (Set.Icc (r - a) (r + a)) := measure_mono hsub
    _ = ENNReal.ofReal ((r + a) - (r - a)) := Real.volume_Icc
    _ = ENNReal.ofReal (2 * a) := by congr 1; ring

lemma restrict_Ioc_rpow_strip_le_gen {r a a0 b0 : ℝ} (ha : 0 < a) :
    ∫⁻ r' in Set.Ioc a0 b0,
      (if a < |r - r'| then ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0)
    ≤ ENNReal.ofReal (a ^ (-2 : ℝ)) := by
  let F1 : ℝ → ℝ≥0∞ := fun r' =>
    (Set.Iio (r - a)).indicator (fun r' => ENNReal.ofReal (|r - r'| ^ (-3 : ℝ))) r'
  let F2 : ℝ → ℝ≥0∞ := fun r' =>
    (Set.Ioi (r + a)).indicator (fun r' => ENNReal.ofReal (|r - r'| ^ (-3 : ℝ))) r'
  have hiff : ∀ r' : ℝ, a < |r - r'| ↔ r' < r - a ∨ r + a < r' := by
    intro r'
    rw [abs_sub_comm, lt_abs]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hpt : ∀ r' : ℝ,
      (if a < |r - r'| then ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) =
        F1 r' + F2 r' := by
    intro r'
    by_cases hle : a < |r - r'|
    · rcases (hiff r').mp hle with hlt | hgt
      · have h1 : r' ∈ Set.Iio (r - a) := hlt
        have h2 : r' ∉ Set.Ioi (r + a) := by simp; linarith
        simp [F1, F2, hle, h1, h2]
      · have h1 : r' ∉ Set.Iio (r - a) := by simp; linarith
        have h2 : r' ∈ Set.Ioi (r + a) := hgt
        simp [F1, F2, hle, h1, h2]
    · have h1 : r' ∉ Set.Iio (r - a) := fun hmem =>
        hle ((hiff r').mpr (Or.inl hmem))
      have h2 : r' ∉ Set.Ioi (r + a) := fun hmem =>
        hle ((hiff r').mpr (Or.inr hmem))
      simp [F1, F2, hle, h1, h2]
  have hF1meas : Measurable F1 := by
    have h1 : Measurable (fun r' : ℝ => ENNReal.ofReal (|r - r'| ^ (-3 : ℝ))) := by
      fun_prop
    exact h1.indicator measurableSet_Iio
  calc ∫⁻ r' in Set.Ioc a0 b0,
        (if a < |r - r'| then ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0)
      = ∫⁻ r' in Set.Ioc a0 b0, (F1 r' + F2 r') := by
          apply lintegral_congr
          intro r'
          exact hpt r'
    _ = (∫⁻ r' in Set.Ioc a0 b0, F1 r') + (∫⁻ r' in Set.Ioc a0 b0, F2 r') := by
          rw [lintegral_add_left hF1meas]
    _ ≤ (∫⁻ r' : ℝ, F1 r') + (∫⁻ r' : ℝ, F2 r') := by
          have h1 := setLIntegral_le_lintegral (μ := volume) (Set.Ioc a0 b0) F1
          have h2 := setLIntegral_le_lintegral (μ := volume) (Set.Ioc a0 b0) F2
          exact add_le_add h1 h2
    _ = (∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ))) +
          (∫⁻ u in Set.Ioi a, ENNReal.ofReal (u ^ (-3 : ℝ))) := by
          congr 1
          · exact lintegral_Ioi_tail_sub r a ha
          · dsimp only [F2]
            simpa [abs_sub_comm] using lintegral_Ioi_tail_translate r a ha
    _ = ENNReal.ofReal (a ^ (-2 : ℝ)) := by
          rw [lintegral_Ioi_rpow_neg_three ha]
          rw [← two_mul]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring

lemma lintegral_timePair_le_of_min_bound_gen
    {p : ℝ → ℝ → ℝ} {a a0 b0 C : ℝ} (ha : 0 < a) (hab : a0 ≤ b0) (hC : 0 ≤ C)
    (hp_nonneg : ∀ r r', 0 ≤ p r r')
    (hp_cube : ∀ r ∈ Set.Ioc a0 b0, ∀ r' ∈ Set.Ioc a0 b0,
      p r r' ≤ C * a ^ 3)
    (hp_ratio : ∀ r ∈ Set.Ioc a0 b0, ∀ r' ∈ Set.Ioc a0 b0, r ≠ r' →
      p r r' ≤ C * (a ^ 6 / |r - r'| ^ 3)) :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (p q.1 q.2)
      ∂((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0)))
      ≤ ENNReal.ofReal (3 * C * (b0 - a0) * a ^ 4) := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioc a0 b0)
  let G : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if |q.1 - q.2| ≤ a then ENNReal.ofReal (C * a ^ 3)
    else ENNReal.ofReal (C * a ^ 6) * ENNReal.ofReal (|q.1 - q.2| ^ (-3 : ℝ))
  have ha0 : 0 ≤ a := ha.le
  have hCa3 : 0 ≤ C * a ^ 3 := by positivity
  have hCa6 : 0 ≤ C * a ^ 6 := by positivity
  have hGmeas : Measurable G := by
    have hmeas_abs : Measurable (fun q : ℝ × ℝ => |q.1 - q.2|) := by
      have hcont : Continuous (fun q : ℝ × ℝ => q.1 - q.2) := by fun_prop
      exact continuous_abs.measurable.comp hcont.measurable
    have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (|q.1 - q.2| ^ (-3 : ℝ))) := by
      fun_prop
    exact Measurable.ite (measurableSet_le hmeas_abs measurable_const) measurable_const
      (measurable_const.mul h1)
  have hae_mem : ∀ᵐ q ∂(ρ.prod ρ), q ∈ Set.Ioc a0 b0 ×ˢ Set.Ioc a0 b0 := by
    dsimp only [ρ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hdom : ∀ᵐ q ∂(ρ.prod ρ), ENNReal.ofReal (p q.1 q.2) ≤ G q := by
    filter_upwards [hae_mem] with q hq
    have hq1 : q.1 ∈ Set.Ioc a0 b0 := hq.1
    have hq2 : q.2 ∈ Set.Ioc a0 b0 := hq.2
    have hpnn : 0 ≤ p q.1 q.2 := hp_nonneg q.1 q.2
    simp only [G]
    by_cases h : |q.1 - q.2| ≤ a
    · rw [if_pos h]
      exact ENNReal.ofReal_le_ofReal (hp_cube q.1 hq1 q.2 hq2)
    · rw [if_neg h]
      have hlt : a < |q.1 - q.2| := lt_of_not_ge h
      have hne : q.1 ≠ q.2 := by
        intro heq
        rw [heq, sub_self, abs_zero] at hlt
        linarith
      have hbound := hp_ratio q.1 hq1 q.2 hq2 hne
      have hrpow : |q.1 - q.2| ^ (-3 : ℝ) = 1 / |q.1 - q.2| ^ 3 := by
        rw [Real.rpow_neg (abs_nonneg _)]
        norm_num [Real.rpow_natCast]
      have hbound' : p q.1 q.2 ≤ C * (a ^ 6 * |q.1 - q.2| ^ (-3 : ℝ)) := by
        calc p q.1 q.2 ≤ C * (a ^ 6 / |q.1 - q.2| ^ 3) := hbound
          _ = C * (a ^ 6 * |q.1 - q.2| ^ (-3 : ℝ)) := by
              rw [hrpow, one_div, div_eq_mul_inv]
      calc ENNReal.ofReal (p q.1 q.2)
          ≤ ENNReal.ofReal (C * (a ^ 6 * |q.1 - q.2| ^ (-3 : ℝ))) :=
              ENNReal.ofReal_le_ofReal hbound'
        _ = ENNReal.ofReal (C * a ^ 6) * ENNReal.ofReal (|q.1 - q.2| ^ (-3 : ℝ)) := by
              have hassoc : C * (a ^ 6 * |q.1 - q.2| ^ (-3 : ℝ)) =
                  (C * a ^ 6) * |q.1 - q.2| ^ (-3 : ℝ) := by ring
              rw [hassoc, ENNReal.ofReal_mul hCa6]
  have hinner_bound : ∀ r : ℝ, ∫⁻ r' : ℝ, G (r, r') ∂ρ ≤
      ENNReal.ofReal (3 * C * a ^ 4) := by
    intro r
    let E : Set ℝ := {r' : ℝ | |r - r'| ≤ a}
    have hEmeas : MeasurableSet E := by
      have hm : Measurable (fun r' : ℝ => |r - r'|) :=
        continuous_abs.measurable.comp (measurable_const.sub measurable_id)
      exact measurableSet_le hm measurable_const
    have hhmeas : Measurable (fun r' : ℝ =>
        if a < |r - r'| then ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) := by
      have hm : Measurable (fun r' : ℝ => |r - r'|) :=
        continuous_abs.measurable.comp (measurable_const.sub measurable_id)
      have h1 : Measurable (fun r' : ℝ => ENNReal.ofReal (|r - r'| ^ (-3 : ℝ))) := by
        fun_prop
      exact Measurable.ite (measurableSet_lt measurable_const hm) h1 measurable_const
    have hfun : (fun r' : ℝ => G (r, r')) =
        fun r' => ENNReal.ofReal (C * a ^ 3) * E.indicator (1 : ℝ → ℝ≥0∞) r' +
          ENNReal.ofReal (C * a ^ 6) *
            (if a < |r - r'| then ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) := by
      funext r'
      simp only [G]
      by_cases h : |r - r'| ≤ a
      · have hlt : ¬ a < |r - r'| := by linarith
        have hmem : r' ∈ E := h
        simp [h, hlt, E, hmem]
      · have hlt : a < |r - r'| := lt_of_not_ge h
        have hmem : r' ∉ E := h
        simp [h, hlt, E, hmem]
    have hf1 : Measurable (fun r' : ℝ =>
        ENNReal.ofReal (C * a ^ 3) * E.indicator (1 : ℝ → ℝ≥0∞) r') :=
      measurable_const.mul (measurable_const.indicator hEmeas)
    have h1 : ENNReal.ofReal (C * a ^ 3) * ρ E ≤ ENNReal.ofReal (2 * C * a ^ 4) := by
      have hE := restrict_Ioc_abs_sub_le_gen (r := r) (a := a) (a0 := a0) (b0 := b0)
      calc ENNReal.ofReal (C * a ^ 3) * ρ E
          ≤ ENNReal.ofReal (C * a ^ 3) * ENNReal.ofReal (2 * a) :=
              mul_le_mul_right hE _
        _ = ENNReal.ofReal (C * a ^ 3 * (2 * a)) := by
              rw [ENNReal.ofReal_mul hCa3]
        _ = ENNReal.ofReal (2 * C * a ^ 4) := by congr 1; ring
    have h2 : ENNReal.ofReal (C * a ^ 6) *
        (∫⁻ r' : ℝ, (if a < |r - r'| then
          ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) ∂ρ) ≤
        ENNReal.ofReal (C * a ^ 4) := by
      have hstrip := restrict_Ioc_rpow_strip_le_gen (r := r) (a := a) (a0 := a0) (b0 := b0) ha
      calc ENNReal.ofReal (C * a ^ 6) *
            (∫⁻ r' : ℝ, (if a < |r - r'| then
              ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) ∂ρ)
          ≤ ENNReal.ofReal (C * a ^ 6) * ENNReal.ofReal (a ^ (-2 : ℝ)) :=
              mul_le_mul_right hstrip _
        _ = ENNReal.ofReal (C * a ^ 6 * a ^ (-2 : ℝ)) := by
              rw [ENNReal.ofReal_mul hCa6]
        _ = ENNReal.ofReal (C * a ^ 4) := by
              congr 1
              have hr : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
                rw [Real.rpow_neg ha.le]
                norm_num [Real.rpow_natCast]
              rw [hr]
              field_simp [ne_of_gt ha]
    have h_first : ∫⁻ r' : ℝ, ENNReal.ofReal (C * a ^ 3) *
        E.indicator (1 : ℝ → ℝ≥0∞) r' ∂ρ =
        ENNReal.ofReal (C * a ^ 3) * ρ E := by
      have hm : Measurable (E.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hEmeas
      rw [lintegral_const_mul (ENNReal.ofReal (C * a ^ 3)) hm]
      congr 1
      exact lintegral_indicator_one hEmeas
    have h_second : ∫⁻ r' : ℝ, ENNReal.ofReal (C * a ^ 6) *
        (if a < |r - r'| then ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) ∂ρ =
        ENNReal.ofReal (C * a ^ 6) *
          (∫⁻ r' : ℝ, (if a < |r - r'| then
            ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) ∂ρ) := by
      rw [lintegral_const_mul (ENNReal.ofReal (C * a ^ 6)) hhmeas]
    calc ∫⁻ r' : ℝ, G (r, r') ∂ρ
        = ENNReal.ofReal (C * a ^ 3) * ρ E +
            ENNReal.ofReal (C * a ^ 6) *
              (∫⁻ r' : ℝ, (if a < |r - r'| then
                ENNReal.ofReal (|r - r'| ^ (-3 : ℝ)) else 0) ∂ρ) := by
          rw [hfun, lintegral_add_left hf1, h_first, h_second]
      _ ≤ ENNReal.ofReal (2 * C * a ^ 4) + ENNReal.ofReal (C * a ^ 4) :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (3 * C * a ^ 4) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  calc ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (p q.1 q.2) ∂(ρ.prod ρ)
      ≤ ∫⁻ q : ℝ × ℝ, G q ∂(ρ.prod ρ) := lintegral_mono_ae hdom
    _ = ∫⁻ r : ℝ, ∫⁻ r' : ℝ, G (r, r') ∂ρ ∂ρ :=
          lintegral_prod (μ := ρ) (ν := ρ) G hGmeas.aemeasurable
    _ ≤ ∫⁻ r : ℝ, ENNReal.ofReal (3 * C * a ^ 4) ∂ρ :=
          lintegral_mono hinner_bound
    _ = ENNReal.ofReal (3 * C * a ^ 4) * ρ Set.univ := lintegral_const _
    _ = ENNReal.ofReal (3 * C * a ^ 4) * ENNReal.ofReal (b0 - a0) := by
          congr 2
          dsimp only [ρ]
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    _ = ENNReal.ofReal (3 * C * a ^ 4 * (b0 - a0)) := by
          exact (ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * C * a ^ 4)).symm
    _ = ENNReal.ofReal (3 * C * (b0 - a0) * a ^ 4) := by congr 1; ring


lemma integral_timePair_le_of_min_bound_gen
    {p : ℝ → ℝ → ℝ} {a a0 b0 C : ℝ} (ha : 0 < a) (hab : a0 ≤ b0) (hC : 0 ≤ C)
    (hp_meas : AEStronglyMeasurable (Function.uncurry p)
      ((volume.restrict (Set.Ioc a0 b0)).prod (volume.restrict (Set.Ioc a0 b0))))
    (hp_nonneg : ∀ r r', 0 ≤ p r r')
    (hp_cube : ∀ r ∈ Set.Ioc a0 b0, ∀ r' ∈ Set.Ioc a0 b0,
      p r r' ≤ C * a ^ 3)
    (hp_ratio : ∀ r ∈ Set.Ioc a0 b0, ∀ r' ∈ Set.Ioc a0 b0, r ≠ r' →
      p r r' ≤ C * (a ^ 6 / |r - r'| ^ 3)) :
    ∫ r in a0..b0, ∫ r' in a0..b0, p r r' ≤ 3 * C * (b0 - a0) * a ^ 4 := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioc a0 b0)
  have hae_mem : ∀ᵐ q ∂(ρ.prod ρ), q ∈ Set.Ioc a0 b0 ×ˢ Set.Ioc a0 b0 := by
    dsimp only [ρ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hmeas' : AEStronglyMeasurable (Function.uncurry p) (ρ.prod ρ) := by
    dsimp only [ρ]; exact hp_meas
  have hbound_ae : ∀ᵐ q ∂(ρ.prod ρ), ‖Function.uncurry p q‖ ≤ C * a ^ 3 := by
    filter_upwards [hae_mem] with q hq
    change ‖p q.1 q.2‖ ≤ C * a ^ 3
    rw [Real.norm_eq_abs, abs_of_nonneg (hp_nonneg q.1 q.2)]
    exact hp_cube q.1 hq.1 q.2 hq.2
  have hint : Integrable (Function.uncurry p) (ρ.prod ρ) :=
    Integrable.of_bound hmeas' (C * a ^ 3) hbound_ae
  have hconv := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun q => hp_nonneg q.1 q.2)
  have hlin := lintegral_timePair_le_of_min_bound_gen
    (p := p) (a := a) (a0 := a0) (b0 := b0) (C := C) ha hab hC
      hp_nonneg hp_cube hp_ratio
  have hle_enn : ENNReal.ofReal (∫ q : ℝ × ℝ, p q.1 q.2 ∂(ρ.prod ρ)) ≤
      ENNReal.ofReal (3 * C * (b0 - a0) * a ^ 4) := by
    change ENNReal.ofReal (∫ q : ℝ × ℝ, Function.uncurry p q ∂(ρ.prod ρ)) ≤
      ENNReal.ofReal (3 * C * (b0 - a0) * a ^ 4)
    rw [hconv]
    exact hlin
  have hreal : ∫ q : ℝ × ℝ, p q.1 q.2 ∂(ρ.prod ρ) ≤
      3 * C * (b0 - a0) * a ^ 4 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
  have hprod : ∫ q : ℝ × ℝ, p q.1 q.2 ∂(ρ.prod ρ) =
      ∫ r in a0..b0, ∫ r' in a0..b0, p r r' := by
    rw [integral_prod (fun q : ℝ × ℝ => p q.1 q.2) hint]
    simp only [ρ]
    rw [intervalIntegral.integral_of_le hab]
    congr 1
    funext r
    rw [intervalIntegral.integral_of_le hab]
  rwa [hprod] at hreal


lemma measurable_measure_inter_of_joint {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] {E : ℝ → Set X}
    (hEjoint : MeasurableSet {q : ℝ × X | q.2 ∈ E q.1}) :
    Measurable (fun q : ℝ × ℝ => ν (E q.1 ∩ E q.2)) := by
  let S : Set (ℝ × X) := {q | q.2 ∈ E q.1}
  have hSmeas : MeasurableSet S := hEjoint
  have hind : Measurable (fun q : ℝ × X => S.indicator (1 : ℝ × X → ℝ≥0∞) q) :=
    measurable_const.indicator hSmeas
  let G : (ℝ × ℝ) × X → ℝ≥0∞ := fun r =>
    S.indicator (1 : ℝ × X → ℝ≥0∞) (r.1.1, r.2) *
      S.indicator (1 : ℝ × X → ℝ≥0∞) (r.1.2, r.2)
  have hGmeas : Measurable G := by
    have hp1 : Measurable (fun r : (ℝ × ℝ) × X => (r.1.1, r.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hp2 : Measurable (fun r : (ℝ × ℝ) × X => (r.1.2, r.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact (hind.comp hp1).mul (hind.comp hp2)
  have hEs : ∀ s : ℝ, MeasurableSet (E s) := by
    intro s
    have hpre : Measurable (fun p : X => (s, p)) := measurable_const.prodMk measurable_id
    have := hSmeas.preimage hpre
    simpa [S, Set.mem_preimage] using this
  have hformula : ∀ s s' : ℝ, ν (E s ∩ E s') =
      ∫⁻ p : X, G ((s, s'), p) ∂ν := by
    intro s s'
    have hfun : (fun p : X => G ((s, s'), p)) =
        (E s ∩ E s').indicator (1 : X → ℝ≥0∞) := by
      funext p
      simp only [G, S, Set.indicator]
      by_cases h1 : p ∈ E s <;> by_cases h2 : p ∈ E s' <;>
        simp [h1, h2, Set.mem_inter_iff]
    rw [hfun]
    exact (lintegral_indicator_one ((hEs s).inter (hEs s'))).symm
  have h := Measurable.lintegral_prod_right' (ν := ν) hGmeas
  convert h using 1
  funext q
  simpa using (hformula q.1 q.2)

/-- Triangle-inequality bound for the intersection measures in terms of the
visit minimum: cube and ratio branches. -/
lemma measure_inter_le_cube_and_ratio
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {E : ℝ → Set X} {a0 b0 a CV : ℝ}
    (hCV : 0 ≤ CV) (ha : 0 < a)
    (hone : ∀ s ∈ Set.Icc a0 b0, ν (E s) ≤ ENNReal.ofReal (CV * a ^ 3))
    (htwo : ∀ s ∈ Set.Icc a0 b0, ∀ s' ∈ Set.Icc a0 b0, s ≠ s' →
      ν (E s ∩ E s') ≤ ENNReal.ofReal (CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3))) :
    (∀ s ∈ Set.Ioc a0 b0, ∀ s' ∈ Set.Ioc a0 b0,
      (ν (E s ∩ E s')).toReal ≤ CV * a ^ 3) ∧
    (∀ s ∈ Set.Ioc a0 b0, ∀ s' ∈ Set.Ioc a0 b0, s ≠ s' →
      (ν (E s ∩ E s')).toReal ≤ CV * (a ^ 6 / |s - s'| ^ 3)) := by
  have hIoc_sub : ∀ s ∈ Set.Ioc a0 b0, s ∈ Set.Icc a0 b0 :=
    fun s hs => ⟨hs.1.le, hs.2⟩
  constructor
  · intro s hs s' hs'
    by_cases hss : s = s'
    · subst hss
      have hν : ν (E s ∩ E s) = ν (E s) := by rw [Set.inter_self]
      rw [hν]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hone s (hIoc_sub s hs))
    · have h := htwo s (hIoc_sub s hs) s' (hIoc_sub s' hs') hss
      have hle : CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3) ≤ CV * a ^ 3 := by
        apply mul_le_mul_of_nonneg_left (min_le_left _ _) hCV
      calc (ν (E s ∩ E s')).toReal
          ≤ CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3) :=
            ENNReal.toReal_le_of_le_ofReal (by positivity) h
        _ ≤ CV * a ^ 3 := hle
  · intro s hs s' hs' hss
    have h := htwo s (hIoc_sub s hs) s' (hIoc_sub s' hs') hss
    have hle : CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3) ≤
        CV * (a ^ 6 / |s - s'| ^ 3) := by
      apply mul_le_mul_of_nonneg_left (min_le_right _ _) hCV
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h).trans hle


/-- Short-interval Hilbert--Schmidt bound for a kernel dominated by the
indicator of a visit event `E s`, using the two-time visit measure bound. -/
theorem kernelHSNorm_timeIntegratedKernel_short_le
    {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {E : ℝ → Set (Phase × Phase)}
    {a0 b0 M a CV : ℝ} (hab : a0 ≤ b0) (hM : 0 ≤ M) (ha : 0 < a) (hCV : 0 ≤ CV)
    (hEmes : ∀ s ∈ Set.Icc a0 b0, MeasurableSet (E s))
    (hEjoint : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1})
    (hKbound : ∀ s ∈ Set.Icc a0 b0, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p)
    (hKs_meas : ∀ s ∈ Set.Icc a0 b0,
      AEStronglyMeasurable (Function.uncurry (K s)) (μ.prod μ))
    (hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ)))
    (hone : ∀ s ∈ Set.Icc a0 b0, (μ.prod μ) (E s) ≤ ENNReal.ofReal (CV * a ^ 3))
    (htwo : ∀ s ∈ Set.Icc a0 b0, ∀ s' ∈ Set.Icc a0 b0, s ≠ s' →
      (μ.prod μ) (E s ∩ E s') ≤
        ENNReal.ofReal (CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3))) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel K a0 b0) ∧
      kernelHSNorm μ (timeIntegratedKernel K a0 b0) ≤
        M * a ^ 2 * Real.sqrt (3 * CV * (b0 - a0)) := by
  let ν : Measure (Phase × Phase) := μ.prod μ
  let I : Set ℝ := Set.Ioc a0 b0
  let ρ : Measure ℝ := volume.restrict I
  let F : ℝ × (Phase × Phase) → ℝ := fun q => K q.1 q.2.1 q.2.2
  let T : Phase × Phase → ℝ := fun p => ∫ s, F (s, p) ∂ρ
  have hI_sub : I ⊆ Set.Icc a0 b0 := fun s hs => ⟨hs.1.le, hs.2⟩
  haveI : IsFiniteMeasure ρ := by
    constructor
    dsimp only [ρ, I]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hIoc_ae : ∀ᵐ s ∂ρ, s ∈ I := by
    dsimp only [ρ, I]
    exact ae_restrict_mem measurableSet_Ioc
  -- joint measurability on the time-restricted product and time integral
  have hKmeas' : AEStronglyMeasurable F (ρ.prod ν) := by
    dsimp only [ρ, ν, F, I]
    have heq : Set.uIoc a0 b0 = Set.Ioc a0 b0 := Set.uIoc_of_le hab
    rwa [heq] at hKmeas
  have hTmeas : AEStronglyMeasurable T ν := by
    have hsw : AEStronglyMeasurable
        (fun r : (Phase × Phase) × ℝ => F (r.2, r.1)) (ν.prod ρ) := by
      simpa [Function.comp_def, Prod.swap] using hKmeas'.prod_swap
    have h := hsw.integral_prod_right'
    refine h.congr ?_
    filter_upwards with p
    rfl
  have hFsec : ∀ᵐ p ∂ν, AEStronglyMeasurable (fun s => F (s, p)) ρ :=
    hKmeas'.prodMk_right
  -- pointwise bound on the kernel
  have hFbd : ∀ s ∈ I, ∀ p : Phase × Phase, |F (s, p)| ≤ M := by
    intro s hs p
    have hsI : s ∈ Set.Icc a0 b0 := hI_sub hs
    have h := hKbound s hsI p
    have hind_le : (E s).indicator (1 : Phase × Phase → ℝ) p ≤ 1 := by
      by_cases hp : p ∈ E s <;> simp [Set.indicator, hp]
    calc |F (s, p)| = |K s p.1 p.2| := rfl
      _ ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p := h
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hind_le hM
      _ = M := by ring
  -- pointwise bound on the time integral T
  have hT_eq_interval : ∀ p : Phase × Phase,
      T p = ∫ s in a0..b0, K s p.1 p.2 := by
    intro p
    dsimp only [T, F, ρ, I]
    rw [intervalIntegral.integral_of_le hab]
  have hTbd : ∀ p : Phase × Phase, |T p| ≤ M * (b0 - a0) := by
    intro p
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a0) (b := b0) (C := M) (f := fun s : ℝ => K s p.1 p.2) ?_
    · have h' : |∫ s in a0..b0, K s p.1 p.2| ≤ M * |b0 - a0| := by
        rw [← Real.norm_eq_abs]
        exact h
      rw [hT_eq_interval p]
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h'
    · intro s hs
      rw [Set.uIoc_of_le hab] at hs
      rw [Real.norm_eq_abs]
      exact (hFbd s hs p)
  have hTmemLp : MemLp T 2 ν :=
    MemLp.of_bound hTmeas (M * (b0 - a0)) (by
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hTbd p)
  have huncurry : Function.uncurry (timeIntegratedKernel K a0 b0) = T := by
    funext p
    rw [Function.uncurry_apply_pair, timeIntegratedKernel]
    dsimp only [T, F, ρ, I]
    rw [intervalIntegral.integral_of_le hab]
  have hT_HS : IsHilbertSchmidtKernel μ (timeIntegratedKernel K a0 b0) := by
    unfold IsHilbertSchmidtKernel
    rw [huncurry]
    exact hTmemLp
  refine ⟨hT_HS, ?_⟩
  -- the visit-intersection function
  let q : ℝ → ℝ → ℝ := fun s s' => (ν (E s ∩ E s')).toReal
  have hq_meas_vol : Measurable (fun q' : ℝ × ℝ => ν (E q'.1 ∩ E q'.2)) :=
    measurable_measure_inter_of_joint (ν := ν) (E := E) hEjoint
  have hq_meas : Measurable (fun q' : ℝ × ℝ => q q'.1 q'.2) :=
    hq_meas_vol.ennreal_toReal
  have hq_bound := measure_inter_le_cube_and_ratio
    (ν := ν) (E := E) (a0 := a0) (b0 := b0) (a := a) (CV := CV) hCV ha hone htwo
  have hq_cube := hq_bound.1
  have hq_ratio := hq_bound.2
  have hq_nonneg : ∀ s s', 0 ≤ q s s' := fun s s' => ENNReal.toReal_nonneg
  have hprod_ae : ∀ᵐ r ∂(ρ.prod ρ), r ∈ I ×ˢ I := by
    dsimp only [ρ, I]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hq_meas_ae : AEStronglyMeasurable (Function.uncurry q) (ρ.prod ρ) := by
    have hmono : ρ.prod ρ ≤ volume.prod volume := by
      dsimp only [ρ]
      rw [Measure.prod_restrict]
      exact Measure.restrict_le_self
    have h : AEStronglyMeasurable (fun r : ℝ × ℝ => q r.1 r.2) (ρ.prod ρ) :=
      hq_meas.aestronglyMeasurable.mono_measure hmono
    have hfun : Function.uncurry q = fun r : ℝ × ℝ => q r.1 r.2 := by
      funext r; rfl
    rw [hfun]
    exact h
  -- the scalar double-integral bound for q
  have hq_double : ∫ s in a0..b0, ∫ s' in a0..b0, q s s' ≤
      3 * CV * (b0 - a0) * a ^ 4 := by
    exact integral_timePair_le_of_min_bound_gen
      (p := q) (a := a) (a0 := a0) (b0 := b0) (C := CV)
      ha hab hCV
      (by simpa [Function.uncurry] using hq_meas_ae)
      hq_nonneg hq_cube hq_ratio
  -- rewriting the squared HS norm
  have hksq_eq : kernelHSNormSq μ (timeIntegratedKernel K a0 b0) =
      ∫ p : Phase × Phase, T p ^ 2 ∂ν := by
    unfold kernelHSNormSq
    apply integral_congr_ae
    filter_upwards with p
    have hp := congrFun huncurry p
    simpa [Function.uncurry] using congrArg (fun x : ℝ => x ^ 2) hp
  -- main squared estimate
  have hsq_bound : kernelHSNormSq μ (timeIntegratedKernel K a0 b0) ≤
      M ^ 2 * (3 * CV * (b0 - a0) * a ^ 4) := by
    let F1 : ℝ × (Phase × Phase) → ℝ := fun r => F (r.1, r.2) * T r.2
    have hF1_eq : (fun p : Phase × Phase => T p ^ 2) =
        fun p => ∫ s, F1 (s, p) ∂ρ := by
      funext p
      have hT_p : T p = ∫ s in a0..b0, K s p.1 p.2 := hT_eq_interval p
      have h1 : ∫ s, F1 (s, p) ∂ρ = ∫ s in a0..b0, K s p.1 p.2 * T p := by
        dsimp only [F1, F, ρ, I]
        rw [intervalIntegral.integral_of_le hab]
      rw [h1, intervalIntegral.integral_mul_const, ← hT_p]
      ring
    -- integrability of F1 on ν × ρ (swapped)
    have hswap_ae : AEStronglyMeasurable
        (fun r : (Phase × Phase) × ℝ => F1 (r.2, r.1)) (ν.prod ρ) := by
      have h1 : AEStronglyMeasurable
          (fun r : (Phase × Phase) × ℝ => F (r.2, r.1)) (ν.prod ρ) := by
        simpa [Function.comp_def, Prod.swap] using hKmeas'.prod_swap
      have h2 : AEStronglyMeasurable
          (fun r : (Phase × Phase) × ℝ => T r.1) (ν.prod ρ) := hTmeas.comp_fst
      exact h1.mul h2
    have hae_ρ_I : ∀ᵐ r ∂(ν.prod ρ), r.2 ∈ I := by
      have hmeas : MeasurableSet {r : (Phase × Phase) × ℝ | r.2 ∈ I} :=
        measurable_snd (by dsimp only [I]; exact measurableSet_Ioc)
      have hae_set : ∀ᵐ r ∂(ν.prod ρ), r ∈ {r : (Phase × Phase) × ℝ | r.2 ∈ I} := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem hmeas]
        filter_upwards with p
        filter_upwards [hIoc_ae] with s hs
        exact hs
      simpa using hae_set
    have hF1_int : Integrable
        (Function.uncurry (fun p s => F1 (s, p))) (ν.prod ρ) := by
      have hfun : Function.uncurry (fun p s => F1 (s, p)) =
          fun r : (Phase × Phase) × ℝ => F1 (r.2, r.1) := by funext r; rfl
      rw [hfun]
      refine Integrable.of_bound hswap_ae (M * (M * (b0 - a0))) ?_
      filter_upwards [hae_ρ_I] with r hr
      change ‖F (r.2, r.1) * T r.1‖ ≤ M * (M * (b0 - a0))
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |F (r.2, r.1)| ≤ M := hFbd r.2 hr r.1
      have h2 : |T r.1| ≤ M * (b0 - a0) := hTbd r.1
      exact mul_le_mul h1 h2 (abs_nonneg _) hM
    -- first swap: ∫ p ∫ s = ∫ s ∫ p
    have hstep1 : ∫ p : Phase × Phase, (∫ s, F1 (s, p) ∂ρ) ∂ν =
        ∫ s, (∫ p : Phase × Phase, F1 (s, p) ∂ν) ∂ρ := by
      simpa [Function.uncurry] using
        (integral_integral_swap (μ := ν) (ν := ρ)
          (f := fun p s => F1 (s, p)) hF1_int)
    -- second step: ∫ p F1(s,p) = ∫ s' ∫ p K_s K_s' for a.e. s
    let H : ℝ → ℝ → ℝ := fun s s' =>
      ∫ p : Phase × Phase, K s p.1 p.2 * K s' p.1 p.2 ∂ν
    have hF1_ss : ∀ᵐ s ∂ρ,
        ∫ p : Phase × Phase, F1 (s, p) ∂ν = ∫ s', H s s' ∂ρ := by
      filter_upwards [hIoc_ae] with s hs
      have hsI : s ∈ Set.Icc a0 b0 := hI_sub hs
      -- integrability on ν × ρ of (p, s') ↦ K_s p * K_{s'} p
      have hKs_ae : AEStronglyMeasurable (fun p : Phase × Phase => K s p.1 p.2) ν :=
        hKs_meas s hsI
      have hG_ae : AEStronglyMeasurable
          (fun r : (Phase × Phase) × ℝ => K s r.1.1 r.1.2 * F (r.2, r.1)) (ν.prod ρ) := by
        have h1 : AEStronglyMeasurable
            (fun r : (Phase × Phase) × ℝ => K s r.1.1 r.1.2) (ν.prod ρ) :=
          hKs_ae.comp_fst
        have h2 : AEStronglyMeasurable
            (fun r : (Phase × Phase) × ℝ => F (r.2, r.1)) (ν.prod ρ) := by
          simpa [Function.comp_def, Prod.swap] using hKmeas'.prod_swap
        exact h1.mul h2
      have hG_int : Integrable
          (Function.uncurry (fun p s' => K s p.1 p.2 * F (s', p))) (ν.prod ρ) := by
        have hfun : Function.uncurry (fun p s' => K s p.1 p.2 * F (s', p)) =
            fun r : (Phase × Phase) × ℝ => K s r.1.1 r.1.2 * F (r.2, r.1) := by
          funext r; rfl
        rw [hfun]
        refine Integrable.of_bound hG_ae (M * M) ?_
        filter_upwards [hae_ρ_I] with r hr
        change ‖K s r.1.1 r.1.2 * F (r.2, r.1)‖ ≤ M * M
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |K s r.1.1 r.1.2| ≤ M := hFbd s hs r.1
        have h2 : |F (r.2, r.1)| ≤ M := hFbd r.2 hr r.1
        exact mul_le_mul h1 h2 (abs_nonneg _) hM
      have hint_pt : ∀ p : Phase × Phase, F1 (s, p) =
          ∫ s', K s p.1 p.2 * F (s', p) ∂ρ := by
        intro p
        dsimp only [F1]
        rw [show T p = ∫ s', F (s', p) ∂ρ from rfl]
        exact (integral_const_mul (K s p.1 p.2) (fun s' => F (s', p))).symm
      calc ∫ p : Phase × Phase, F1 (s, p) ∂ν
          = ∫ p : Phase × Phase, (∫ s', K s p.1 p.2 * F (s', p) ∂ρ) ∂ν := by
              apply integral_congr_ae
              filter_upwards with p
              exact hint_pt p
        _ = ∫ s', (∫ p : Phase × Phase, K s p.1 p.2 * F (s', p) ∂ν) ∂ρ := by
              simpa [Function.uncurry] using
                (integral_integral_swap (μ := ν) (ν := ρ)
                  (f := fun p s' => K s p.1 p.2 * F (s', p)) hG_int)
        _ = ∫ s', H s s' ∂ρ := by
              apply integral_congr_ae
              filter_upwards with s'
              rfl
    -- bound H by M² q a.e. on ρ × ρ
    have hH_meas_ae : AEStronglyMeasurable (Function.uncurry H) (ρ.prod ρ) := by
      -- measurability from the parameter integral over p
      let J : (ℝ × ℝ) × (Phase × Phase) → ℝ := fun r =>
        F (r.1.1, r.2) * F (r.1.2, r.2)
      have hproj1 : QuasiMeasurePreserving
          (fun r : (ℝ × ℝ) × (Phase × Phase) => (r.1.1, r.2)) ((ρ.prod ρ).prod ν) (ρ.prod ν) :=
        (Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := ρ)).prodMap
          (QuasiMeasurePreserving.id ν)
      have hproj2 : QuasiMeasurePreserving
          (fun r : (ℝ × ℝ) × (Phase × Phase) => (r.1.2, r.2)) ((ρ.prod ρ).prod ν) (ρ.prod ν) :=
        (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := ρ)).prodMap
          (QuasiMeasurePreserving.id ν)
      have hF1p : AEStronglyMeasurable
          (fun r : (ℝ × ℝ) × (Phase × Phase) => F (r.1.1, r.2)) ((ρ.prod ρ).prod ν) :=
        hKmeas'.comp_quasiMeasurePreserving hproj1
      have hF2p : AEStronglyMeasurable
          (fun r : (ℝ × ℝ) × (Phase × Phase) => F (r.1.2, r.2)) ((ρ.prod ρ).prod ν) :=
        hKmeas'.comp_quasiMeasurePreserving hproj2
      have hJmeas : AEStronglyMeasurable J ((ρ.prod ρ).prod ν) := hF1p.mul hF2p
      have h := hJmeas.integral_prod_right'
      -- h : AEStronglyMeasurable (fun q : ℝ×ℝ => ∫ p, J (q,p) ∂ν) (ρ.prod ρ)
      refine h.congr ?_
      filter_upwards with r
      rfl
    have hH_abs_le : ∀ᵐ r ∂(ρ.prod ρ), |H r.1 r.2| ≤ M ^ 2 * q r.1 r.2 := by
      filter_upwards [hprod_ae] with r hr
      have hr1 : r.1 ∈ I := hr.1
      have hr2 : r.2 ∈ I := hr.2
      -- pointwise domination
      have hpt : ∀ p : Phase × Phase, |K r.1 p.1 p.2 * K r.2 p.1 p.2| ≤
          M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p := by
        intro p
        have h1 := hFbd r.1 hr1 p
        have h2 := hFbd r.2 hr2 p
        have hind1 : 0 ≤ (E r.1).indicator (1 : Phase × Phase → ℝ) p := by
          by_cases hp : p ∈ E r.1 <;> simp [Set.indicator, hp]
        have h1' : |K r.1 p.1 p.2| ≤
            M * (E r.1).indicator (1 : Phase × Phase → ℝ) p := hKbound r.1 (hI_sub hr1) p
        have h2' : |K r.2 p.1 p.2| ≤
            M * (E r.2).indicator (1 : Phase × Phase → ℝ) p := hKbound r.2 (hI_sub hr2) p
        have hind2 : 0 ≤ (E r.2).indicator (1 : Phase × Phase → ℝ) p := by
          by_cases hp : p ∈ E r.2 <;> simp [Set.indicator, hp]
        have hkind : (E r.1).indicator (1 : Phase × Phase → ℝ) p *
            (E r.2).indicator (1 : Phase × Phase → ℝ) p =
            (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p := by
          by_cases hp1 : p ∈ E r.1 <;> by_cases hp2 : p ∈ E r.2 <;>
            simp [Set.indicator, hp1, hp2, Set.mem_inter_iff]
        have hprod_le : |K r.1 p.1 p.2| * |K r.2 p.1 p.2| ≤
            M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p := by
          calc |K r.1 p.1 p.2| * |K r.2 p.1 p.2|
              ≤ (M * (E r.1).indicator (1 : Phase × Phase → ℝ) p) *
                (M * (E r.2).indicator (1 : Phase × Phase → ℝ) p) := by
                  exact mul_le_mul h1' h2' (abs_nonneg _) (mul_nonneg hM hind1)
            _ = M ^ 2 * ((E r.1).indicator (1 : Phase × Phase → ℝ) p *
                (E r.2).indicator (1 : Phase × Phase → ℝ) p) := by ring
            _ = M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p := by
                  rw [hkind]
        simpa [abs_mul] using hprod_le
      have hK_int : Integrable (fun p : Phase × Phase => K r.1 p.1 p.2 * K r.2 p.1 p.2) ν := by
        have hmeas_prod : AEStronglyMeasurable
            (fun p : Phase × Phase => K r.1 p.1 p.2 * K r.2 p.1 p.2) ν :=
          (hKs_meas r.1 (hI_sub hr1)).mul (hKs_meas r.2 (hI_sub hr2))
        refine Integrable.of_bound hmeas_prod (M ^ 2) ?_
        filter_upwards with p
        rw [Real.norm_eq_abs]
        calc |K r.1 p.1 p.2 * K r.2 p.1 p.2|
            ≤ M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p := hpt p
          _ ≤ M ^ 2 * 1 := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
              by_cases hp : p ∈ E r.1 ∩ E r.2 <;> simp [Set.indicator, hp]
          _ = M ^ 2 := by ring
      have hind_int : Integrable (fun p : Phase × Phase =>
          M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p) ν := by
        have hm : MeasurableSet (E r.1 ∩ E r.2) :=
          (hEmes r.1 (hI_sub hr1)).inter (hEmes r.2 (hI_sub hr2))
        have hmeas : AEStronglyMeasurable
            (fun p : Phase × Phase => M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p) ν :=
          aestronglyMeasurable_const.mul (measurable_const.indicator hm).aestronglyMeasurable
        refine Integrable.of_bound hmeas (M ^ 2) ?_
        filter_upwards with p
        have hind_nn : 0 ≤ (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p := by
          by_cases hp : p ∈ E r.1 ∩ E r.2 <;> simp [Set.indicator, hp]
        have hind_le : (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p ≤ 1 := by
          by_cases hp : p ∈ E r.1 ∩ E r.2 <;> simp [Set.indicator, hp]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg M) hind_nn)]
        calc M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p
            ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hind_le (sq_nonneg M)
          _ = M ^ 2 := by ring
      have habs_int : Integrable (fun p : Phase × Phase =>
          |K r.1 p.1 p.2 * K r.2 p.1 p.2|) ν := hK_int.abs
      have hH_le_abs : |H r.1 r.2| ≤ ∫ p : Phase × Phase,
          |K r.1 p.1 p.2 * K r.2 p.1 p.2| ∂ν := by
        dsimp only [H]
        exact abs_integral_le_integral_abs
      have habs_le : ∫ p : Phase × Phase,
          |K r.1 p.1 p.2 * K r.2 p.1 p.2| ∂ν ≤
          ∫ p : Phase × Phase,
            M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p ∂ν :=
        integral_mono habs_int hind_int hpt
      have hind_val : ∫ p : Phase × Phase,
          M ^ 2 * (E r.1 ∩ E r.2).indicator (1 : Phase × Phase → ℝ) p ∂ν =
          M ^ 2 * q r.1 r.2 := by
        have hm : MeasurableSet (E r.1 ∩ E r.2) :=
          (hEmes r.1 (hI_sub hr1)).inter (hEmes r.2 (hI_sub hr2))
        rw [integral_const_mul, integral_indicator_one hm]
        rfl
      exact hH_le_abs.trans (habs_le.trans (le_of_eq hind_val))
    have hH_int : Integrable (Function.uncurry H) (ρ.prod ρ) := by
      have hbound_ae : ∀ᵐ r ∂(ρ.prod ρ),
          ‖Function.uncurry H r‖ ≤ M ^ 2 * (CV * a ^ 3) := by
        filter_upwards [hH_abs_le, hprod_ae] with r hr habs
        change ‖H r.1 r.2‖ ≤ M ^ 2 * (CV * a ^ 3)
        rw [Real.norm_eq_abs]
        calc |H r.1 r.2| ≤ M ^ 2 * q r.1 r.2 := hr
          _ ≤ M ^ 2 * (CV * a ^ 3) :=
              mul_le_mul_of_nonneg_left (hq_cube r.1 habs.1 r.2 habs.2) (sq_nonneg M)
      exact Integrable.of_bound hH_meas_ae (M ^ 2 * (CV * a ^ 3)) hbound_ae
    have hq_int : Integrable (fun q' : ℝ × ℝ => q q'.1 q'.2) (ρ.prod ρ) := by
      refine Integrable.of_bound hq_meas_ae (CV * a ^ 3) ?_
      filter_upwards [hprod_ae] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (hq_nonneg r.1 r.2)]
      exact hq_cube r.1 hr.1 r.2 hr.2
    have hMq_int : Integrable (fun q' : ℝ × ℝ => M ^ 2 * q q'.1 q'.2) (ρ.prod ρ) :=
      hq_int.const_mul (M ^ 2)
    have hH_prod_le : ∫ r : ℝ × ℝ, H r.1 r.2 ∂(ρ.prod ρ) ≤
        ∫ r : ℝ × ℝ, M ^ 2 * q r.1 r.2 ∂(ρ.prod ρ) := by
      refine integral_mono_ae hH_int hMq_int ?_
      filter_upwards [hH_abs_le] with r hr
      exact (le_abs_self (H r.1 r.2)).trans hr
    have hq_prod_eq : ∫ r : ℝ × ℝ, q r.1 r.2 ∂(ρ.prod ρ) =
        ∫ s in a0..b0, ∫ s' in a0..b0, q s s' := by
      rw [integral_prod (fun r : ℝ × ℝ => q r.1 r.2) hq_int]
      dsimp only [ρ, I]
      rw [intervalIntegral.integral_of_le hab]
      congr 1
      funext s
      rw [intervalIntegral.integral_of_le hab]
    have hstep2 : ∫ s, (∫ p : Phase × Phase, F1 (s, p) ∂ν) ∂ρ =
        ∫ s, (∫ s', H s s' ∂ρ) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hF1_ss] with s hs
      exact hs
    calc kernelHSNormSq μ (timeIntegratedKernel K a0 b0)
        = ∫ p : Phase × Phase, T p ^ 2 ∂ν := hksq_eq
      _ = ∫ p : Phase × Phase, (∫ s, F1 (s, p) ∂ρ) ∂ν := by rw [hF1_eq]
      _ = ∫ s, (∫ p : Phase × Phase, F1 (s, p) ∂ν) ∂ρ := hstep1
      _ = ∫ s, (∫ s', H s s' ∂ρ) ∂ρ := hstep2
      _ = ∫ r : ℝ × ℝ, H r.1 r.2 ∂(ρ.prod ρ) :=
            (integral_prod (fun r : ℝ × ℝ => H r.1 r.2) hH_int).symm
      _ ≤ ∫ r : ℝ × ℝ, M ^ 2 * q r.1 r.2 ∂(ρ.prod ρ) := hH_prod_le
      _ = M ^ 2 * ∫ r : ℝ × ℝ, q r.1 r.2 ∂(ρ.prod ρ) :=
            integral_const_mul (M ^ 2) (fun r : ℝ × ℝ => q r.1 r.2)
      _ = M ^ 2 * (∫ s in a0..b0, ∫ s' in a0..b0, q s s') := by rw [hq_prod_eq]
      _ ≤ M ^ 2 * (3 * CV * (b0 - a0) * a ^ 4) :=
            mul_le_mul_of_nonneg_left hq_double (sq_nonneg M)
  -- final norm bound from squared bound
  have hsqrt_le : kernelHSNorm μ (timeIntegratedKernel K a0 b0) ≤
      Real.sqrt (M ^ 2 * (3 * CV * (b0 - a0) * a ^ 4)) := by
    rw [kernelHSNorm]
    exact Real.sqrt_le_sqrt hsq_bound
  have hsqrt_eq : Real.sqrt (M ^ 2 * (3 * CV * (b0 - a0) * a ^ 4)) =
      M * a ^ 2 * Real.sqrt (3 * CV * (b0 - a0)) := by
    have hrew : M ^ 2 * (3 * CV * (b0 - a0) * a ^ 4) =
        (M * a ^ 2) ^ 2 * (3 * CV * (b0 - a0)) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg hM (sq_nonneg a))]
  exact hsqrt_le.trans (le_of_eq hsqrt_eq)



/-! ## Combined long-interval shell time bound from visit estimates -/

theorem kernelHSNorm_timeIntegratedKernel_le_of_visits
    {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {E : ℝ → Set (Phase × Phase)}
    {S u M a CV : ℝ} (hS : 0 ≤ S) (hu : 0 < u)
    (hM : 0 ≤ M) (ha : 0 < a) (hCV : 0 ≤ CV)
    (hEmes : ∀ s ∈ Set.Icc (0 : ℝ) S, MeasurableSet (E s))
    (hEjoint : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1})
    (hKbound : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p)
    (hKs_meas : ∀ s ∈ Set.Icc (0 : ℝ) S,
      AEStronglyMeasurable (Function.uncurry (K s)) (μ.prod μ))
    (hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ)))
    (hone : ∀ s ∈ Set.Icc (0 : ℝ) S,
      (μ.prod μ) (E s) ≤ ENNReal.ofReal (CV * a ^ 3))
    (htwo : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ s' ∈ Set.Icc (0 : ℝ) S, s ≠ s' →
      (μ.prod μ) (E s ∩ E s') ≤
        ENNReal.ofReal (CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3)))
    (hint : ∀ z z' : Phase,
      IntervalIntegrable (fun s => K s z z') volume (0 : ℝ) S) :
    ∀ s ∈ Set.Icc (0 : ℝ) S,
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 s) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤
        (M * a ^ 2 * Real.sqrt (3 * CV)) * Real.sqrt (S / u + 1) * Real.sqrt s := by
  have hC : 0 ≤ M * a ^ 2 * Real.sqrt (3 * CV) := by positivity
  intro s hs
  refine kernelHSNorm_timeIntegratedKernel_le_of_short
    (μ := μ) (K := K) (u := u) (S := S) (C := M * a ^ 2 * Real.sqrt (3 * CV))
    hu hS hC ?_ ?_ s hs.1 hs.2
  · intro a0 b0 h0a hab hbS hlen
    have hIcc_sub : ∀ s ∈ Set.Icc a0 b0, s ∈ Set.Icc (0 : ℝ) S := by
      intro s hs
      exact ⟨h0a.trans hs.1, hs.2.trans hbS⟩
    have hmeas_sub : (volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ) ≤
        (volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ) := by
      apply Measure.prod_mono _ le_rfl
      apply Measure.restrict_mono _ le_rfl
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact ⟨by linarith [h0a, hx.1], hx.2.trans hbS⟩
    have hKmeas_sub : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ)) :=
      hKmeas.mono_measure hmeas_sub
    have hshort := kernelHSNorm_timeIntegratedKernel_short_le
      (μ := μ) (K := K) (E := E) (a0 := a0) (b0 := b0)
      (M := M) (a := a) (CV := CV) hab hM ha hCV
      (fun s hs => hEmes s (hIcc_sub s hs))
      hEjoint
      (fun s hs p => hKbound s (hIcc_sub s hs) p)
      (fun s hs => hKs_meas s (hIcc_sub s hs))
      hKmeas_sub
      (fun s hs => hone s (hIcc_sub s hs))
      (fun s hs s' hs' hne => htwo s (hIcc_sub s hs) s' (hIcc_sub s' hs') hne)
    refine ⟨hshort.1, ?_⟩
    have hsqrt : Real.sqrt (3 * CV * (b0 - a0)) =
        Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by
      rw [Real.sqrt_mul (by positivity)]
    rw [hsqrt] at hshort
    calc kernelHSNorm μ (timeIntegratedKernel K a0 b0)
        ≤ M * a ^ 2 * (Real.sqrt (3 * CV) * Real.sqrt (b0 - a0)) := hshort.2
      _ = M * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by ring
  · intro a0 b0 c h0a hab hbc hcS z z'
    have hsub : Set.uIcc a0 c ⊆ Set.uIcc (0 : ℝ) S := by
      intro x hx
      rw [Set.mem_uIcc] at hx ⊢
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> left <;>
        constructor <;> linarith [h0a, hcS]
    exact (hint z z').mono_set hsub

/-- `ShellTime` combined estimate without a pointwise section-integrability
hypothesis: joint measurability and the pointwise bound imply a.e. additivity
of the time integrals and hence the partition argument. -/
theorem kernelHSNorm_timeIntegratedKernel_le_of_visits_ae
    {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {E : ℝ → Set (Phase × Phase)}
    {S u M a CV : ℝ} (hS : 0 ≤ S) (hu : 0 < u)
    (hM : 0 ≤ M) (ha : 0 < a) (hCV : 0 ≤ CV)
    (hEmes : ∀ s ∈ Set.Icc (0 : ℝ) S, MeasurableSet (E s))
    (hEjoint : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1})
    (hKbound : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p)
    (hKs_meas : ∀ s ∈ Set.Icc (0 : ℝ) S,
      AEStronglyMeasurable (Function.uncurry (K s)) (μ.prod μ))
    (hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ)))
    (hone : ∀ s ∈ Set.Icc (0 : ℝ) S,
      (μ.prod μ) (E s) ≤ ENNReal.ofReal (CV * a ^ 3))
    (htwo : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ s' ∈ Set.Icc (0 : ℝ) S, s ≠ s' →
      (μ.prod μ) (E s ∩ E s') ≤
        ENNReal.ofReal (CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3))) :
    ∀ s ∈ Set.Icc (0 : ℝ) S,
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 s) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤
        (M * a ^ 2 * Real.sqrt (3 * CV)) * Real.sqrt (S / u + 1) * Real.sqrt s := by
  have hC : 0 ≤ M * a ^ 2 * Real.sqrt (3 * CV) := by positivity
  have hKpoint : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M := by
    intro s hs p
    have h := hKbound s hs p
    have hind : (E s).indicator (1 : Phase × Phase → ℝ) p ≤ 1 := by
      by_cases hp : p ∈ E s <;> simp [Set.indicator, hp]
    calc |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p := h
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hind hM
      _ = M := by ring
  intro s hs
  refine kernelHSNorm_timeIntegratedKernel_le_of_short_ae
    (μ := μ) (K := K) (u := u) (S := S) (C := M * a ^ 2 * Real.sqrt (3 * CV))
    hu hS hC ?_ ?_ s hs.1 hs.2
  · intro a0 b0 h0a hab hbS hlen
    have hIcc_sub : ∀ s ∈ Set.Icc a0 b0, s ∈ Set.Icc (0 : ℝ) S := by
      intro s hs
      exact ⟨h0a.trans hs.1, hs.2.trans hbS⟩
    have hmeas_sub : (volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ) ≤
        (volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ) := by
      apply Measure.prod_mono _ le_rfl
      apply Measure.restrict_mono _ le_rfl
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact ⟨by linarith [h0a, hx.1], hx.2.trans hbS⟩
    have hKmeas_sub : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ)) :=
      hKmeas.mono_measure hmeas_sub
    have hshort := kernelHSNorm_timeIntegratedKernel_short_le
      (μ := μ) (K := K) (E := E) (a0 := a0) (b0 := b0)
      (M := M) (a := a) (CV := CV) hab hM ha hCV
      (fun s hs => hEmes s (hIcc_sub s hs))
      hEjoint
      (fun s hs p => hKbound s (hIcc_sub s hs) p)
      (fun s hs => hKs_meas s (hIcc_sub s hs))
      hKmeas_sub
      (fun s hs => hone s (hIcc_sub s hs))
      (fun s hs s' hs' hne => htwo s (hIcc_sub s hs) s' (hIcc_sub s' hs') hne)
    refine ⟨hshort.1, ?_⟩
    have hsqrt : Real.sqrt (3 * CV * (b0 - a0)) =
        Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by
      rw [Real.sqrt_mul (by positivity)]
    rw [hsqrt] at hshort
    calc kernelHSNorm μ (timeIntegratedKernel K a0 b0)
        ≤ M * a ^ 2 * (Real.sqrt (3 * CV) * Real.sqrt (b0 - a0)) := hshort.2
      _ = M * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by ring
  · intro a0 b0 c h0a hab hbc hcS
    exact timeIntegratedKernel_add_adjacent_ae
      (μ := μ) (K := K) (S := S) (M := M) hM hKmeas
      hKpoint h0a hab hbc hcS

/-- `ShellTime` estimate consuming directly the `visitBound`-form short-time
pair visit bound of `ShellVisitsAux`/`ShellVisits` (no global two-time bound
needed).  This is the intended bridge from `ShellVisits` to `ShellNorm`. -/
theorem kernelHSNorm_timeIntegratedKernel_le_of_short_visitBound_ae
    {μ : Measure Phase} [IsFiniteMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {E : ℝ → Set (Phase × Phase)}
    {S u M a CV : ℝ} (hS : 0 ≤ S) (hu : 0 < u)
    (hM : 0 ≤ M) (ha : 0 < a) (ha1 : a ≤ 1) (hCV : 0 ≤ CV)
    (hEmes : ∀ s ∈ Set.Icc (0 : ℝ) S, MeasurableSet (E s))
    (hEjoint : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1})
    (hKbound : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p)
    (hKs_meas : ∀ s ∈ Set.Icc (0 : ℝ) S,
      AEStronglyMeasurable (Function.uncurry (K s)) (μ.prod μ))
    (hKmeas : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ)))
    (hvisit : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ s' ∈ Set.Icc (0 : ℝ) S,
      |s' - s| ≤ u →
        (μ.prod μ) (E s ∩ E s') ≤ ENNReal.ofReal (CV * visitBound a |s' - s|)) :
    ∀ s ∈ Set.Icc (0 : ℝ) S,
      IsHilbertSchmidtKernel μ (timeIntegratedKernel K 0 s) ∧
      kernelHSNorm μ (timeIntegratedKernel K 0 s) ≤
        (M * a ^ 2 * Real.sqrt (3 * CV)) * Real.sqrt (S / u + 1) * Real.sqrt s := by
  have hC : 0 ≤ M * a ^ 2 * Real.sqrt (3 * CV) := by positivity
  have hKpoint : ∀ s ∈ Set.Icc (0 : ℝ) S, ∀ p : Phase × Phase,
      |K s p.1 p.2| ≤ M := by
    intro s hs p
    have h := hKbound s hs p
    have hind : (E s).indicator (1 : Phase × Phase → ℝ) p ≤ 1 := by
      by_cases hp : p ∈ E s <;> simp [Set.indicator, hp]
    calc |K s p.1 p.2| ≤ M * (E s).indicator (1 : Phase × Phase → ℝ) p := h
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hind hM
      _ = M := by ring
  intro s hs
  refine kernelHSNorm_timeIntegratedKernel_le_of_short_ae
    (μ := μ) (K := K) (u := u) (S := S) (C := M * a ^ 2 * Real.sqrt (3 * CV))
    hu hS hC ?_ ?_ s hs.1 hs.2
  · intro a0 b0 h0a hab hbS hlen
    have hIcc_sub : ∀ s ∈ Set.Icc a0 b0, s ∈ Set.Icc (0 : ℝ) S := by
      intro s hs
      exact ⟨h0a.trans hs.1, hs.2.trans hbS⟩
    have hmeas_sub : (volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ) ≤
        (volume.restrict (Set.Ioc (0 : ℝ) S)).prod (μ.prod μ) := by
      apply Measure.prod_mono _ le_rfl
      apply Measure.restrict_mono _ le_rfl
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      exact ⟨by linarith [h0a, hx.1], hx.2.trans hbS⟩
    have hKmeas_sub : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.uIoc a0 b0)).prod (μ.prod μ)) :=
      hKmeas.mono_measure hmeas_sub
    have hlocal_cube : ∀ s ∈ Set.Icc a0 b0,
        (μ.prod μ) (E s) ≤ ENNReal.ofReal (CV * a ^ 3) := by
      intro s hs
      have hsI := hIcc_sub s hs
      have h := hvisit s hsI s hsI (by simpa using hu.le)
      rw [Set.inter_self, sub_self, abs_zero, visitBound_zero] at h
      exact h
    have hlocal_ratio : ∀ s ∈ Set.Icc a0 b0, ∀ s' ∈ Set.Icc a0 b0, s ≠ s' →
        (μ.prod μ) (E s ∩ E s') ≤
          ENNReal.ofReal (CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3)) := by
      intro s hs s' hs' hne
      have hsI := hIcc_sub s hs
      have hs'I := hIcc_sub s' hs'
      have hdist : |s' - s| ≤ u := by
        rw [abs_sub_comm]
        have hsub_abs : |s - s'| ≤ b0 - a0 := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hab]
        linarith [hlen]
      have h := hvisit s hsI s' hs'I hdist
      have hne_abs : |s' - s| ≠ 0 := by
        rw [abs_ne_zero]
        exact sub_ne_zero.mpr (Ne.symm hne)
      rw [visitBound_of_ne hne_abs] at h
      simpa [abs_sub_comm s' s] using h
    have hshort := kernelHSNorm_timeIntegratedKernel_short_le
      (μ := μ) (K := K) (E := E) (a0 := a0) (b0 := b0)
      (M := M) (a := a) (CV := CV) hab hM ha hCV
      (fun s hs => hEmes s (hIcc_sub s hs))
      hEjoint
      (fun s hs p => hKbound s (hIcc_sub s hs) p)
      (fun s hs => hKs_meas s (hIcc_sub s hs))
      hKmeas_sub hlocal_cube hlocal_ratio
    refine ⟨hshort.1, ?_⟩
    have hsqrt : Real.sqrt (3 * CV * (b0 - a0)) =
        Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by
      rw [Real.sqrt_mul (by positivity)]
    rw [hsqrt] at hshort
    calc kernelHSNorm μ (timeIntegratedKernel K a0 b0)
        ≤ M * a ^ 2 * (Real.sqrt (3 * CV) * Real.sqrt (b0 - a0)) := hshort.2
      _ = M * a ^ 2 * Real.sqrt (3 * CV) * Real.sqrt (b0 - a0) := by ring
  · intro a0 b0 c h0a hab hbc hcS
    exact timeIntegratedKernel_add_adjacent_ae
      (μ := μ) (K := K) (S := S) (M := M) hM hKmeas
      hKpoint h0a hab hbc hcS

end RieszChaos.ProofsB
