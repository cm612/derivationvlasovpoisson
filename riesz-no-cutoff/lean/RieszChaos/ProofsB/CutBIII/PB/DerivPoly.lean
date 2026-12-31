module

public import RieszChaos.ProofsB.CutBIII.PB.DerivTrial
public import RieszChaos.ProofsB.CutBIII.PB.TrialBounds
public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly

/-!
# Polynomial bound on the base-time derivative constant

The explicit constant in `DerivTrial` is a finite iteration of `max` and
multiplication in the polynomial quantity `qLipConst`.  Hence it is bounded
by a single `C * N^K` eventually, giving the flow-analytic input needed by
the general-`D` crude majorant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

noncomputable def derivConst (D : CutTrial) (n N : ℕ) : ℝ :=
  let H : ℝ := signH D.row N
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  let K0 : ℝ := (1 + trialM D) * (1 + trialCE D)
  let Cstep : ℝ := 2 * Lq * H
  KTsSeq K0 Cstep (KBgSeq K0 Cstep n) n

lemma derivConst_nonneg (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ derivConst D n N := by
  dsimp [derivConst]
  have hM := (trialM_spec D).1
  have hCE := (trialCE_spec D).1
  have hK0 : 0 ≤ (1 + trialM D) * (1 + trialCE D) := by positivity
  have hH : 0 ≤ signH D.row N := (signH_pos'' D.row hN).le
  have hLq0 : 0 ≤ qLipConst D.α D.row D.χ D.hχ N :=
    (predictionQ_lipschitz_lval_const D.hα D.hχ D.hrow hN).1
  have hCstep : 0 ≤ 2 * qLipConst D.α D.row D.χ D.hχ N * signH D.row N := by
    positivity
  exact KTsSeq_nonneg hK0 hCstep (KBgSeq_nonneg hK0 hCstep n) n

lemma polyBounded_max {A B : ℕ → ℝ} (hA : PolyBounded A) (hB : PolyBounded B) :
    PolyBounded (fun N => max (A N) (B N)) := by
  have hBound : PolyBounded (fun N => |A N| + |B N|) :=
    (PolyBounded.abs_nonneg hA).add (PolyBounded.abs_nonneg hB)
  refine PolyBounded.of_bound hBound ?_
  filter_upwards with N
  rcases le_total (A N) (B N) with hle | hle
  · rw [max_eq_right hle]
    have hAabs := abs_nonneg (A N)
    have hBabs := abs_nonneg (B N)
    have hsum0 : 0 ≤ |A N| + |B N| := add_nonneg hAabs hBabs
    rw [abs_of_nonneg hsum0]
    have hleabs := le_abs_self (B N)
    linarith
  · rw [max_eq_left hle]
    have hAabs := abs_nonneg (A N)
    have hBabs := abs_nonneg (B N)
    have hsum0 : 0 ≤ |A N| + |B N| := add_nonneg hAabs hBabs
    rw [abs_of_nonneg hsum0]
    have hleabs := le_abs_self (A N)
    linarith

lemma polyBounded_signH_trial (D : CutTrial) :
    PolyBounded (fun N : ℕ => signH D.row N) := by
  refine PolyBounded.of_bound (PolyBounded.const (1 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have h0 : 0 ≤ signH D.row N := (signH_pos'' D.row hN).le
  have h1 : signH D.row N ≤ 1 := signH_le_one'' D.row D.hrow hN
  rw [abs_of_nonneg h0, abs_of_nonneg zero_le_one]
  simpa using h1

lemma polyBounded_KBgSeq_comp (K0 : ℝ) {c : ℕ → ℝ} (hc : PolyBounded c) :
    ∀ t : ℕ, PolyBounded (fun N => KBgSeq K0 (c N) t)
  | 0 => by
      simpa [KBgSeq] using PolyBounded.const K0
  | t + 1 => by
      have ih := polyBounded_KBgSeq_comp K0 hc t
      have hmul : PolyBounded (fun N => c N * KBgSeq K0 (c N) t) := hc.mul ih
      simpa [KBgSeq] using polyBounded_max (PolyBounded.const K0) hmul

lemma polyBounded_KTsSeq_comp (K0 : ℝ) {c B : ℕ → ℝ}
    (hc : PolyBounded c) (hB : PolyBounded B) :
    ∀ t : ℕ, PolyBounded (fun N => KTsSeq K0 (c N) (B N) t)
  | 0 => by
      simpa [KTsSeq] using PolyBounded.const K0
  | t + 1 => by
      have ih := polyBounded_KTsSeq_comp K0 hc hB t
      have hsum : PolyBounded (fun N => KTsSeq K0 (c N) (B N) t + B N) :=
        ih.add hB
      have hmul : PolyBounded
          (fun N => c N * (KTsSeq K0 (c N) (B N) t + B N)) := hc.mul hsum
      simpa [KTsSeq] using polyBounded_max (PolyBounded.const K0) hmul

lemma polyBounded_derivConst (D : CutTrial) (n : ℕ) :
    PolyBounded (fun N : ℕ => derivConst D n N) := by
  let K0 : ℝ := (1 + trialM D) * (1 + trialCE D)
  let Lq : ℕ → ℝ := fun N => qLipConst D.α D.row D.χ D.hχ N
  let H : ℕ → ℝ := fun N => signH D.row N
  let c : ℕ → ℝ := fun N => 2 * Lq N * H N
  have hLq : PolyBounded Lq := qLipConst_poly D.α (row := D.row) D.hχ
  have hH : PolyBounded H := polyBounded_signH_trial D
  have hc : PolyBounded c := by
    simpa [c, Lq, H, mul_assoc] using (PolyBounded.const (2 : ℝ)).mul (hLq.mul hH)
  have hKBg : PolyBounded (fun N => KBgSeq K0 (c N) n) :=
    polyBounded_KBgSeq_comp K0 hc n
  have hKTs : PolyBounded
      (fun N => KTsSeq K0 (c N) (KBgSeq K0 (c N) n) n) :=
    polyBounded_KTsSeq_comp K0 hc hKBg n
  simpa [derivConst, K0, Lq, H, c] using hKTs

/-- Explicit bound version of `m1_derivWithin_testedPath_bound_trial`, with
the constant written in terms of the chosen `trialCE` and `trialM`. -/
theorem derivWithin_testedPath_bound_explicit
    (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) :
    ∀ (i j : Fin N), i ≠ j → ∀ (start : Fin N) (u : ℝ),
      u ∈ Set.Icc (0 : ℝ) (signH D.row N) → ∀ Z : Config N,
        ∀ s ∈ Set.Icc (0 : ℝ) D.T,
          ‖derivWithin
            (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
            (profileTimeInterval D.T) s‖ ≤
            derivConst D n N * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := by
  have hT : 0 < D.T := (trialCore D).hT
  have hfield : ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)) :=
    (trialCore D).riesz_cont
  have hCEspec := trialCE_spec D
  have hMspec := trialM_spec D
  have hCE0 : 0 ≤ trialCE D := hCEspec.1
  have hCEbound := hCEspec.2
  have hM0 : 0 ≤ trialM D := hMspec.1
  have hM := hMspec.2
  let H : ℝ := signH D.row N
  let Lq : ℝ := qLipConst D.α D.row D.χ D.hχ N
  let K0 : ℝ := (1 + trialM D) * (1 + trialCE D)
  let Cstep : ℝ := 2 * Lq * H
  let C : ℝ := KTsSeq K0 Cstep (KBgSeq K0 Cstep n) n
  have hHpos : 0 < H := signH_pos'' D.row hN
  have hHle : H ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hHlt : H < 1 := signH_lt_one_of_two_le D.row D.hrow hN2
  have hLq0 : 0 ≤ Lq := (predictionQ_lipschitz_lval_const D.hα D.hχ D.hrow hN).1
  have hK00 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hCstep0 : 0 ≤ Cstep := by dsimp [Cstep]; positivity
  have hBgn0 : 0 ≤ KBgSeq K0 Cstep n := KBgSeq_nonneg hK00 hCstep0 n
  have hC0 : 0 ≤ C := KTsSeq_nonneg hK00 hCstep0 hBgn0 n
  intro i j _ start u hu Z s hs
  have hsGap : s ∈ m1Gap D.T H := by
    refine ⟨hs.1, ?_⟩
    have hhalf : (1 - H) / 2 ≥ 0 := by linarith
    dsimp [H]; linarith [hs.2]
  have hts := m1_deriv_bounds_tested_S (α := D.α) (T := D.T) (f := D.g)
    (Φ := D.flow.Φ) D.hT D.flow.characteristic D.hα D.hχ D.hrow hN hN2 n i j Z
    hCE0 hCEbound hM0 hM hfield
  have hts' := hts start n u hu s hsGap
  have hsP : s ∈ profileTimeInterval D.T :=
    m1Gap_subset_profile hHpos.le hHle hsGap
  have huniqP : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s := by
    have hpos : (0 : ℝ) < D.T + 1 := by linarith
    exact (uniqueDiffOn_Icc (a := (0 : ℝ)) (b := D.T + 1) hpos) s
      ⟨hs.1, by linarith [hs.2]⟩
  have hmem : m1Gap D.T H ∈ 𝓝[profileTimeInterval D.T] s :=
    m1Gap_mem_nhdsWithin D.hT hHpos.le hHlt hs
  have hderP := hts'.1.mono_of_mem_nhdsWithin hmem
  have hderiv_eq : derivWithin
      (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
      (profileTimeInterval D.T) s =
      derivWithin
        (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
        (m1Gap D.T H) s := by
    rw [hderP.derivWithin huniqP]
  rw [hderiv_eq]
  simpa [derivConst, C, KTsSeq, KBgSeq] using hts'.2

/-- Uniform polynomial-in-`N` bound on the base-time derivative of the tested
paths, in the form consumed by the crude majorant (`CutTsDerivativeBound`
shape, with `N^K * (1 + crudeH)`). -/
theorem derivWithin_testedPath_bound_poly (D : CutTrial) (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        ∀ (i j : Fin N), i ≠ j → ∀ (start : Fin N) (u : ℝ),
          u ∈ Set.Icc (0 : ℝ) (signH D.row N) → ∀ Z : Config N,
            ‖derivWithin
              (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
              (profileTimeInterval D.T) s‖ ≤
              C * (N : ℝ) ^ K * crudeH D.α Z := by
  obtain ⟨C0, K, hC0, hCev⟩ := polyBounded_derivConst D n
  refine ⟨C0, K, hC0, ?_⟩
  filter_upwards [hCev, eventually_ge_atTop (2 : ℕ)] with N hCN hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN1)
  have hderNn : 0 ≤ derivConst D n N := derivConst_nonneg D n hN1
  have hCabs : derivConst D n N ≤ C0 * (N : ℝ) ^ K := by
    have h := hCN
    rwa [abs_of_nonneg hderNn] at h
  intro s hs i j hij start u hu Z
  have hbound := derivWithin_testedPath_bound_explicit D n hN1 hN2
    i j hij start u hu Z s hs
  have hsum : 1 + ∑ l : Fin N, ‖velocity (Z l)‖ ≤ crudeH D.α Z := by
    unfold crudeH
    have hsumv : ∑ l : Fin N, ‖velocity (Z l)‖ ≤
        ∑ l : Fin N, (‖velocity (Z l)‖ + ‖newtonAccel D.α N Z l‖) :=
      Finset.sum_le_sum fun l _ => le_add_of_nonneg_right (norm_nonneg _)
    linarith
  calc ‖derivWithin
        (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
        (profileTimeInterval D.T) s‖
      ≤ derivConst D n N * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := hbound
    _ ≤ derivConst D n N * crudeH D.α Z :=
        mul_le_mul_of_nonneg_left hsum hderNn
    _ ≤ (C0 * (N : ℝ) ^ K) * crudeH D.α Z :=
        mul_le_mul_of_nonneg_right hCabs (crudeH_nonneg D.α Z)
    _ = C0 * (N : ℝ) ^ K * crudeH D.α Z := by ring

end RieszChaos.ProofsB.CutBIII.PB
