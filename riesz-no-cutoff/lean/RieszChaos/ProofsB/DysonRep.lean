module

public import RieszChaos.Main.ProcessData
public import RieszChaos.Proofs.Dyson
public import RieszChaos.ProofsB.GenAct
public import RieszChaos.ProofsB.ContIntegral

/-!
# Backward Dyson series with variable terminal time

For a `ProcessTest φ`, the terms below are the Picard iterates of the
transposed pulled-back kernel flow integrated backwards from the variable
terminal time `t₀` to `0`.  They are jointly continuous in `(t₀, r, z)` and
uniformly summable; their sum at `r = 0` is the candidate adjoint
representative.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology

namespace RieszChaos.ProofsB

open RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The `n`-th Picard term with terminal time `t₀` and evaluation time `r`. -/
noncomputable def dysonF (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (φ : ProcessTest f T) :
    ℕ → ℝ → ℝ → Phase → ℝ
  | 0 => fun t0 _ z => φ.toFun t0 z
  | n + 1 => fun t0 r z =>
      ∫ s in t0..r,
        genAct α f Φ s (fun y : Phase => dysonF α f Φ φ n t0 s y) z
        ∂(volume : Measure ℝ)

lemma dysonF_zero (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (φ : ProcessTest f T)
    (t0 r : ℝ) (z : Phase) :
    dysonF α f Φ φ 0 t0 r z = φ.toFun t0 z := rfl

lemma dysonF_succ (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (φ : ProcessTest f T)
    (n : ℕ) (t0 r : ℝ) (z : Phase) :
    dysonF α f Φ φ (n + 1) t0 r z =
      ∫ s in t0..r,
        genAct α f Φ s (fun y : Phase => dysonF α f Φ φ n t0 s y) z
        ∂(volume : Measure ℝ) := rfl

/-- Uniform bound on the Picard terms: `B (M |r-t₀|)^n / n!`. -/
lemma dysonF_bound (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (t0 : ℝ), t0 ∈ Set.Icc (0 : ℝ) T →
        ∀ (r : ℝ), r ∈ Set.Icc (0 : ℝ) T → ∀ z : Phase,
          |dysonF α f Φ φ n t0 r z| ≤
            B * (M * |r - t0|) ^ n / (n.factorial : ℝ) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨B, hB0, hB⟩ := φ.bound_value
  obtain ⟨M, hM0, hM⟩ := genAct_bound_uniform (α := α) (T := T) (f := f) (Φ := Φ)
    hbase.toC2 hα hframe
  refine ⟨B, M, hB0, hM0, ?_⟩
  intro n
  induction n with
  | zero =>
    intro t0 ht0 r hr z
    rw [dysonF_zero]
    simpa using hB t0 ht0 z
  | succ n ih =>
    intro t0 ht0 r hr z
    rw [dysonF_succ]
    have hmem_prof : ∀ s ∈ Set.uIcc t0 r, s ∈ profileTimeInterval T := by
      intro s hs
      have ht0' : t0 ∈ processTimeInterval T := ht0
      have hr' : r ∈ processTimeInterval T := hr
      have hsQ : s ∈ Set.Icc (0 : ℝ) T := by
        have hpos := ht0.1
        have hneg := hr.1
        have hsub : Set.uIcc t0 r ⊆ Set.Icc (0 : ℝ) T :=
          Set.uIcc_subset_Icc ht0 hr
        exact hsub hs
      exact mem_profileTimeInterval_of_mem_processTimeInterval hsQ
    have hpoint : ∀ᵐ s ∂(volume.restrict (Set.uIoc t0 r)),
        ‖genAct α f Φ s (fun y : Phase => dysonF α f Φ φ n t0 s y) z‖ ≤
          (B * M ^ (n + 1) / (n.factorial : ℝ)) * |s - t0| ^ n := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc ?_
      intro s hs
      have hsI : s ∈ Set.uIcc t0 r := Set.uIoc_subset_uIcc hs
      have hsQ : s ∈ Set.Icc (0 : ℝ) T := Set.uIcc_subset_Icc ht0 hr hsI
      have hinstant : ∀ y : Phase,
          |dysonF α f Φ φ n t0 s y| ≤ B * (M * |s - t0|) ^ n / (n.factorial : ℝ) :=
        fun y => ih t0 ht0 s hsQ y
      have hA0 : 0 ≤ B * (M * |s - t0|) ^ n / (n.factorial : ℝ) := by
        have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
        have hpow : 0 ≤ (M * |s - t0|) ^ n := pow_nonneg (mul_nonneg hM0 (abs_nonneg _)) n
        exact div_nonneg (mul_nonneg hB0 hpow) hfac
      have hgen := hM (fun y : Phase => dysonF α f Φ φ n t0 s y)
        (B * (M * |s - t0|) ^ n / (n.factorial : ℝ)) hA0 hinstant
        s (hmem_prof s hsI) z
      refine hgen.trans_eq ?_
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc]
      ring_nf
    have hbound_int : ‖∫ s in t0..r,
        genAct α f Φ s (fun y : Phase => dysonF α f Φ φ n t0 s y) z
        ∂(volume : Measure ℝ)‖ ≤
        |∫ s in t0..r,
          (B * M ^ (n + 1) / (n.factorial : ℝ)) * |s - t0| ^ n
          ∂(volume : Measure ℝ)| := by
      refine intervalIntegral.norm_integral_le_abs_of_norm_le (E := ℝ)
        (f := fun s : ℝ => genAct α f Φ s
          (fun y : Phase => dysonF α f Φ φ n t0 s y) z)
        (μ := volume) ?_ ?_
      · exact hpoint
      · exact (continuous_const.mul
          ((continuous_id.sub continuous_const).abs.pow n)).intervalIntegrable _ _
    refine hbound_int.trans_eq ?_
    rw [RieszChaos.Proofs.pr_abs_integral_pow_eq _ t0 r n (by positivity)]
    rw [Nat.factorial_succ, mul_pow]
    push_cast
    field_simp

set_option maxHeartbeats 790000 in
/-- Joint continuity of each Picard term on `[0,T] × [0,T] × Phase`. -/
lemma dysonF_continuous (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ∀ n : ℕ,
      ContinuousOn (fun q : ℝ × ℝ × Phase =>
        dysonF α f Φ φ n q.1 q.2.1 q.2.2)
        ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨B, hB0, hB⟩ := φ.bound_value
  obtain ⟨M, hM0, _hM⟩ := genAct_bound_uniform (α := α) (T := T) (f := f) (Φ := Φ)
    hbase.toC2 hα hframe
  intro n
  induction n with
  | zero =>
    have hcomp : ContinuousOn (fun q : ℝ × ℝ × Phase => φ.toFun q.1 q.2.2)
        ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
      have hφ := φ.contDiff.continuousOn
      have hmap : Continuous (fun q : ℝ × ℝ × Phase => (q.1, q.2.2)) := by
        have h1 : Continuous (fun q : ℝ × ℝ × Phase => q.1) := continuous_fst
        have h2 : Continuous (fun q : ℝ × ℝ × Phase => q.2.2) :=
          continuous_snd.comp continuous_snd
        exact h1.prodMk h2
      exact ContinuousOn.comp
        (f := fun q : ℝ × ℝ × Phase => (q.1, q.2.2))
        (s := (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
        (t := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
        (g := fun p : ℝ × Phase => φ.toFun p.1 p.2)
        hφ hmap.continuousOn (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    simpa [dysonF_zero] using hcomp
  | succ n ih =>
    have hbound_n := dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
    obtain ⟨B0, M0, hB00, hM00, hbound⟩ := hbound_n
    -- the integrand is jointly continuous on `[0,T] × [0,T] × Phase`
    let g : ℝ → ℝ → Phase → ℝ :=
      fun t0 s y => dysonF α f Φ φ n t0 s y
    have hgcont : ContinuousOn (fun q : ℝ × ℝ × Phase => g q.1 q.2.1 q.2.2)
        ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := ih
    have hgbd : ∀ t0 ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ y : Phase, |g t0 s y| ≤
          B0 * (M0 * |s - t0|) ^ n / (n.factorial : ℝ) :=
      fun t0 ht0 s hs y => hbound n t0 ht0 s hs y
    -- bound uniformly by a constant in the application of `genAct_param_continuous_Icc`
    -- (we only need continuity, so extend the scalar bound on the compact square)
    let A : ℝ := B0 * (M0 * T) ^ n / (n.factorial : ℝ)
    have hA0 : 0 ≤ A := by
      dsimp [A]
      have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
      have hpow : 0 ≤ (M0 * T) ^ n := pow_nonneg (mul_nonneg hM00 hT0) n
      exact div_nonneg (mul_nonneg hB00 hpow) hfac
    have hgbdA : ∀ t0 ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ y : Phase, |g t0 s y| ≤ A := by
      intro t0 ht0 s hs y
      have h1 := hgbd t0 ht0 s hs y
      refine h1.trans ?_
      have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
      have hle : |s - t0| ≤ T := by
        have hs0 : 0 ≤ s := hs.1
        have ht1 : t0 ≤ T := ht0.2
        have h0 : 0 ≤ t0 := ht0.1
        have hs1 : s ≤ T := hs.2
        rw [abs_le]
        constructor <;> linarith
      have hpowle : (M0 * |s - t0|) ^ n ≤ (M0 * T) ^ n := by
        refine pow_le_pow_left₀ (mul_nonneg hM00 (abs_nonneg _)) ?_ n
        exact mul_le_mul_of_nonneg_left hle hM00
      dsimp [A]
      gcongr
    have hHcont : ContinuousOn (fun q : ℝ × ℝ × Phase =>
        genAct α f Φ q.2.1 (fun y : Phase => g q.1 q.2.1 y) q.2.2)
        ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) :=
      genAct_param_continuous_Icc (α := α) (T := T) (f := f) (Φ := Φ)
        (P := ℝ) hbase.toC2 hα hframe hT0 (S := Set.Icc (0 : ℝ) T)
        (g := g) hA0 hgcont hgbdA
    have hintcont := continuousOn_intervalIntegral_param (T := T) hT0
      (H := fun q : ℝ × ℝ × Phase =>
        genAct α f Φ q.2.1 (fun y : Phase => g q.1 q.2.1 y) q.2.2)
      (by
        -- the domain shape in the lemma is `(Q × Q) × univ` vs `Q × (Q × univ)`
        -- convert through the definitional product associativity
        exact hHcont)
    simpa [dysonF_succ, g] using hintcont

/-- The sum of the Picard terms (the backward Dyson series). -/
noncomputable def dysonRep (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (φ : ProcessTest f T) (t : ℝ) (z : Phase) : ℝ :=
  ∑' n : ℕ, dysonF α f Φ φ n t 0 z

lemma dysonRep_continuous (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ContinuousOn (fun p : ℝ × Phase => dysonRep α f Φ φ p.1 p.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
  obtain ⟨B, M, hB0, hM0, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  let u : ℕ → ℝ := fun n => B * (M * T) ^ n / (n.factorial : ℝ)
  have hu0 : 0 ≤ B := hB0
  have hu_summable : Summable u := by
    have h := (Real.summable_pow_div_factorial (M * T)).mul_left B
    simpa [u, mul_div_assoc] using h
  let fterm : ℕ → ℝ × Phase → ℝ := fun n p =>
    dysonF α f Φ φ n p.1 0 p.2
  have hterm_cont : ∀ n, ContinuousOn (fterm n)
      ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) := by
    intro n
    have hc := dysonF_continuous (hbase := hbase) (hα1 := hα1)
      (hαmax := hαmax) (hframe := hframe) (φ := φ) n
    have hmap : Continuous (fun p : ℝ × Phase => (p.1, (0 : ℝ), p.2)) := by
      have h1 : Continuous (fun p : ℝ × Phase => p.1) := continuous_fst
      have h2 : Continuous (fun p : ℝ × Phase => p.2) := continuous_snd
      exact h1.prodMk (continuous_const.prodMk h2)
    exact ContinuousOn.comp
      (f := fun p : ℝ × Phase => (p.1, (0 : ℝ), p.2))
      (s := (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))
      (t := (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)))
      (g := fun q : ℝ × ℝ × Phase => dysonF α f Φ φ n q.1 q.2.1 q.2.2)
      hc hmap.continuousOn (fun p hp => ⟨hp.1, hzero_mem, Set.mem_univ _⟩)
  have hterm_bound : ∀ n, ∀ p ∈ (Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase),
      ‖fterm n p‖ ≤ u n := by
    intro n p hp
    have ht : p.1 ∈ Set.Icc (0 : ℝ) T := hp.1
    have hb := hbound n p.1 ht 0 hzero_mem p.2
    have hle_abs' : |p.1| ≤ T := by
      rw [abs_of_nonneg ht.1]; exact ht.2
    have hpowle : (M * |0 - p.1|) ^ n ≤ (M * T) ^ n := by
      have hm : |0 - p.1| = |p.1| := by rw [zero_sub, abs_neg]
      rw [hm]
      exact pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hle_abs' hM0) n
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    have hnn : 0 ≤ B * (M * T) ^ n / (n.factorial : ℝ) :=
      div_nonneg (mul_nonneg hB0 (pow_nonneg (mul_nonneg hM0 hT0) n)) hfac
    calc ‖fterm n p‖ = |dysonF α f Φ φ n p.1 0 p.2| := Real.norm_eq_abs _
      _ ≤ B * (M * |0 - p.1|) ^ n / (n.factorial : ℝ) := hb
      _ ≤ u n := by
          dsimp [u]
          gcongr
  exact continuousOn_tsum hterm_cont hu_summable hterm_bound

lemma dysonRep_bound (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      |dysonRep α f Φ φ t z| ≤ C := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
  obtain ⟨B, M, hB0, hM0, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  refine ⟨B * Real.exp (M * T), by positivity, fun t ht z => ?_⟩
  let a : ℕ → ℝ := fun n => dysonF α f Φ φ n t 0 z
  have habs : Summable (fun n : ℕ => |a n|) := by
    have hu : Summable (fun n : ℕ => B * (M * T) ^ n / (n.factorial : ℝ)) := by
      have h := (Real.summable_pow_div_factorial (M * T)).mul_left B
      simpa [mul_div_assoc] using h
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hu
    have hb := hbound n t ht 0 hzero_mem z
    have hle_abs : |0 - t| ≤ T := by
      rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
      exact ht.2
    have hm : M * |0 - t| ≤ M * T := mul_le_mul_of_nonneg_left hle_abs hM0
    have hpowle : (M * |0 - t|) ^ n ≤ (M * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hm n
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    calc |dysonF α f Φ φ n t 0 z|
        ≤ B * (M * |0 - t|) ^ n / (n.factorial : ℝ) := hb
      _ ≤ B * (M * T) ^ n / (n.factorial : ℝ) := by gcongr
  have hsum : Summable a := habs.of_abs
  calc |dysonRep α f Φ φ t z|
      = |∑' n : ℕ, a n| := rfl
    _ ≤ ∑' n : ℕ, |a n| := by
        simpa using norm_tsum_le_tsum_norm (f := a) (by
          -- norm on ℝ equals abs
          have : Summable (fun n => ‖a n‖) := by simpa [Real.norm_eq_abs] using habs
          exact this)
    _ ≤ ∑' n : ℕ, B * (M * T) ^ n / (n.factorial : ℝ) := by
        have hu : Summable (fun n : ℕ => B * (M * T) ^ n / (n.factorial : ℝ)) := by
          have h := (Real.summable_pow_div_factorial (M * T)).mul_left B
          simpa [mul_div_assoc] using h
        refine Summable.tsum_le_tsum (fun n => ?_) habs hu
        have hb := hbound n t ht 0 hzero_mem z
        have hle_abs : |0 - t| ≤ T := by
          rw [zero_sub, abs_neg, abs_of_nonneg ht.1]
          exact ht.2
        have hm : M * |0 - t| ≤ M * T := mul_le_mul_of_nonneg_left hle_abs hM0
        have hpowle : (M * |0 - t|) ^ n ≤ (M * T) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hm n
        have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
        calc |a n| = |dysonF α f Φ φ n t 0 z| := rfl
          _ ≤ B * (M * |0 - t|) ^ n / (n.factorial : ℝ) := hb
          _ ≤ B * (M * T) ^ n / (n.factorial : ℝ) := by gcongr
    _ = B * Real.exp (M * T) := by
        have hexp : Real.exp (M * T) = ∑' n : ℕ, (M * T) ^ n / (n.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hexp, ← tsum_mul_left]
        congr 1
        funext n
        rw [← mul_div_assoc]

/-- The full backward Dyson sum with terminal time `t0` and evaluation
time `s`. -/
noncomputable def dysonSol (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (φ : ProcessTest f T) (t0 s : ℝ) (z : Phase) : ℝ :=
  ∑' n : ℕ, dysonF α f Φ φ n t0 s z

lemma dysonRep_eq_dysonSol_zero (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (φ : ProcessTest f T) (t : ℝ) (z : Phase) :
    dysonRep α f Φ φ t z = dysonSol α f Φ φ t 0 z := rfl

/-- Uniform bound for the full Dyson sum on `[0,T]^2 × Phase`. -/
lemma dysonSol_bound (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t0 ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ z : Phase, |dysonSol α f Φ φ t0 s z| ≤ C := by
  have hT0 : 0 ≤ T := hbase.hT.le
  obtain ⟨B, M, hB0, hM0, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  refine ⟨B * Real.exp (M * T), by positivity, fun t0 ht0 s hs z => ?_⟩
  let a : ℕ → ℝ := fun n => dysonF α f Φ φ n t0 s z
  have hu : Summable (fun n : ℕ => B * (M * T) ^ n / (n.factorial : ℝ)) := by
    have h := (Real.summable_pow_div_factorial (M * T)).mul_left B
    simpa [mul_div_assoc] using h
  have habs : Summable (fun n : ℕ => |a n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hu
    have hb := hbound n t0 ht0 s hs z
    have hle_abs : |s - t0| ≤ T := by
      rw [abs_le]
      constructor <;> linarith [ht0.1, ht0.2, hs.1, hs.2]
    have hm : M * |s - t0| ≤ M * T := mul_le_mul_of_nonneg_left hle_abs hM0
    have hpowle : (M * |s - t0|) ^ n ≤ (M * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hm n
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    calc |dysonF α f Φ φ n t0 s z|
        ≤ B * (M * |s - t0|) ^ n / (n.factorial : ℝ) := hb
      _ ≤ B * (M * T) ^ n / (n.factorial : ℝ) := by gcongr
  calc |dysonSol α f Φ φ t0 s z|
      = |∑' n : ℕ, a n| := rfl
    _ ≤ ∑' n : ℕ, |a n| := by
        simpa using norm_tsum_le_tsum_norm (f := a) (by
          have : Summable (fun n => ‖a n‖) := by simpa [Real.norm_eq_abs] using habs
          exact this)
    _ ≤ ∑' n : ℕ, B * (M * T) ^ n / (n.factorial : ℝ) := by
        refine Summable.tsum_le_tsum (fun n => ?_) habs hu
        have hb := hbound n t0 ht0 s hs z
        have hle_abs : |s - t0| ≤ T := by
          rw [abs_le]
          constructor <;> linarith [ht0.1, ht0.2, hs.1, hs.2]
        have hm : M * |s - t0| ≤ M * T := mul_le_mul_of_nonneg_left hle_abs hM0
        have hpowle : (M * |s - t0|) ^ n ≤ (M * T) ^ n :=
          pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hm n
        have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
        calc |a n| = |dysonF α f Φ φ n t0 s z| := rfl
          _ ≤ B * (M * |s - t0|) ^ n / (n.factorial : ℝ) := hb
          _ ≤ B * (M * T) ^ n / (n.factorial : ℝ) := by gcongr
    _ = B * Real.exp (M * T) := by
        have hexp : Real.exp (M * T) = ∑' n : ℕ, (M * T) ^ n / (n.factorial : ℝ) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hexp, ← tsum_mul_left]
        congr 1
        funext n
        rw [← mul_div_assoc]

/-- Joint continuity of the full Dyson sum on `[0,T]^2 × Phase`. -/
lemma dysonSol_continuous (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ContinuousOn (fun q : ℝ × ℝ × Phase =>
      dysonSol α f Φ φ q.1 q.2.1 q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  obtain ⟨B, M, hB0, hM0, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  let u : ℕ → ℝ := fun n => B * (M * T) ^ n / (n.factorial : ℝ)
  have hu : Summable u := by
    have h := (Real.summable_pow_div_factorial (M * T)).mul_left B
    simpa [u, mul_div_assoc] using h
  have hterm_cont : ∀ n : ℕ,
      ContinuousOn (fun q : ℝ × ℝ × Phase => dysonF α f Φ φ n q.1 q.2.1 q.2.2)
        ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) :=
    dysonF_continuous (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  have hterm_bound : ∀ (n : ℕ) (q : ℝ × ℝ × Phase),
      q ∈ (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase)) →
      ‖dysonF α f Φ φ n q.1 q.2.1 q.2.2‖ ≤ u n := by
    intro n q hq
    have ht0 : q.1 ∈ Set.Icc (0 : ℝ) T := hq.1
    have hs : q.2.1 ∈ Set.Icc (0 : ℝ) T := hq.2.1
    rw [Real.norm_eq_abs]
    have hb := hbound n q.1 ht0 q.2.1 hs q.2.2
    have hle_abs : |q.2.1 - q.1| ≤ T := by
      rw [abs_le]
      constructor <;> linarith [ht0.1, ht0.2, hs.1, hs.2]
    have hm : M * |q.2.1 - q.1| ≤ M * T := mul_le_mul_of_nonneg_left hle_abs hM0
    have hpowle : (M * |q.2.1 - q.1|) ^ n ≤ (M * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hm n
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    calc |dysonF α f Φ φ n q.1 q.2.1 q.2.2|
        ≤ B * (M * |q.2.1 - q.1|) ^ n / (n.factorial : ℝ) := hb
      _ ≤ u n := by
          dsimp [u]
          gcongr
  exact continuousOn_tsum hterm_cont hu hterm_bound

lemma dysonF_summable (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    Summable (fun n : ℕ => dysonF α f Φ φ n t0 s z) := by
  obtain ⟨B, M, hB0, hM0, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  have hu : Summable (fun n : ℕ => B * (M * T) ^ n / (n.factorial : ℝ)) := by
    have h := (Real.summable_pow_div_factorial (M * T)).mul_left B
    simpa [mul_div_assoc] using h
  refine Summable.of_norm_bounded hu (fun n => ?_)
  have hb := hbound n t0 ht0 s hs z
  have hle_abs : |s - t0| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [ht0.1, ht0.2, hs.1, hs.2]
  have hm : M * |s - t0| ≤ M * T := mul_le_mul_of_nonneg_left hle_abs hM0
  have hpowle : (M * |s - t0|) ^ n ≤ (M * T) ^ n :=
    pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) hm n
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs]
  calc |dysonF α f Φ φ n t0 s z|
      ≤ B * (M * |s - t0|) ^ n / (n.factorial : ℝ) := hb
    _ ≤ B * (M * T) ^ n / (n.factorial : ℝ) := by gcongr

set_option maxHeartbeats 790000 in
lemma dyson_integrand_continuous (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) (n : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ × Phase =>
      genAct α f Φ q.2.1
        (fun y : Phase => dysonF α f Φ φ n q.1 q.2.1 y) q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨B, hB0, hB⟩ := φ.bound_value
  obtain ⟨M, hM0, _hM⟩ := genAct_bound_uniform (α := α) (T := T) (f := f) (Φ := Φ)
    hbase.toC2 hα hframe
  obtain ⟨B0, M0, hB00, hM00, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  have hni := dysonF_continuous (hbase := hbase) (hα1 := hα1)
    (hαmax := hαmax) (hframe := hframe) (φ := φ) n
  let g : ℝ → ℝ → Phase → ℝ := fun t0 s y => dysonF α f Φ φ n t0 s y
  have hgcont : ContinuousOn (fun q : ℝ × ℝ × Phase => g q.1 q.2.1 q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := hni
  let A : ℝ := B0 * (M0 * T) ^ n / (n.factorial : ℝ)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    have hpow : 0 ≤ (M0 * T) ^ n := pow_nonneg (mul_nonneg hM00 hT0) n
    exact div_nonneg (mul_nonneg hB00 hpow) hfac
  have hgbdA : ∀ t0 ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ y : Phase, |g t0 s y| ≤ A := by
    intro t0 ht0 s hs y
    have h1 := hbound n t0 ht0 s hs y
    refine h1.trans ?_
    have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
    have hle : |s - t0| ≤ T := by
      rw [abs_le]
      constructor <;> linarith [ht0.1, ht0.2, hs.1, hs.2]
    have hpowle : (M0 * |s - t0|) ^ n ≤ (M0 * T) ^ n := by
      refine pow_le_pow_left₀ (mul_nonneg hM00 (abs_nonneg _)) ?_ n
      exact mul_le_mul_of_nonneg_left hle hM00
    dsimp [A]
    gcongr
  exact genAct_param_continuous_Icc (α := α) (T := T) (f := f) (Φ := Φ)
    (P := ℝ) hbase.toC2 hα hframe hT0 (S := Set.Icc (0 : ℝ) T)
    (g := g) hA0 hgcont hgbdA

lemma dysonFullIntegrand_continuous (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) :
    ContinuousOn (fun q : ℝ × ℝ × Phase =>
      genAct α f Φ q.2.1
        (fun y : Phase => dysonSol α f Φ φ q.1 q.2.1 y) q.2.2)
      ((Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.univ : Set Phase))) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨C, hC0, hCbound⟩ :=
    dysonSol_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  exact genAct_param_continuous_Icc (α := α) (T := T) (f := f) (Φ := Φ)
    (P := ℝ) hbase.toC2 hα hframe hT0 (S := Set.Icc (0 : ℝ) T)
    (g := fun t0 s y => dysonSol α f Φ φ t0 s y) hC0
    (dysonSol_continuous (hbase := hbase) (hα1 := hα1)
      (hαmax := hαmax) (hframe := hframe) (φ := φ))
    hCbound

lemma dysonSol_integral_eq (hbase : BaseProfile α T f) (hα1 : 1 < α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hframe : IsVlasovFrame α T f Φ)
    (φ : ProcessTest f T) {t0 s : ℝ} (ht0 : t0 ∈ Set.Icc (0 : ℝ) T)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hst : s ≤ t0) (z : Phase) :
    dysonSol α f Φ φ t0 s z =
      φ.toFun t0 z - ∫ r in s..t0,
        genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z
        ∂(volume : Measure ℝ) := by
  have hT0 : 0 ≤ T := hbase.hT.le
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨B, hB0, hB⟩ := φ.bound_value
  obtain ⟨Mgen, hMgen0, hMgen⟩ := genAct_bound_uniform (α := α) (T := T)
    (f := f) (Φ := Φ) hbase.toC2 hα hframe
  obtain ⟨B0, M0, hB00, hM00, hbound⟩ :=
    dysonF_bound (hbase := hbase) (hα1 := hα1) (hαmax := hαmax)
      (hframe := hframe) (φ := φ)
  let u : ℕ → ℝ := fun n => B0 * (M0 * T) ^ n / (n.factorial : ℝ)
  have hu0 : ∀ n, 0 ≤ u n := by
    intro n
    dsimp [u]
    exact div_nonneg (mul_nonneg hB00 (pow_nonneg (mul_nonneg hM00 hT0) n))
      (by positivity)
  have husum : Summable u := by
    have h := (Real.summable_pow_div_factorial (M0 * T)).mul_left B0
    simpa [u, mul_div_assoc] using h
  -- sum of the successor terms
  let G : ℕ → ℝ → ℝ := fun n r =>
    genAct α f Φ r (fun y : Phase => dysonF α f Φ φ n t0 r y) z
  have hFsum := dysonF_summable (hbase := hbase) (hα1 := hα1)
    (hαmax := hαmax) (hframe := hframe) (φ := φ) ht0 hs z
  have hstep : (∑' n : ℕ, dysonF α f Φ φ (n + 1) t0 s z) =
      - ∫ r in s..t0,
          genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z
          ∂(volume : Measure ℝ) := by
    have hterm : ∀ n : ℕ, dysonF α f Φ φ (n + 1) t0 s z =
        - ∫ r in s..t0, G n r ∂(volume : Measure ℝ) := by
      intro n
      rw [dysonF_succ]
      rw [intervalIntegral.integral_symm s t0]
    have hsum_neg : (∑' n : ℕ, dysonF α f Φ φ (n + 1) t0 s z) =
        - ∑' n : ℕ, ∫ r in s..t0, G n r ∂(volume : Measure ℝ) := by
      calc (∑' n : ℕ, dysonF α f Φ φ (n + 1) t0 s z)
          = ∑' n : ℕ, (-∫ r in s..t0, G n r ∂(volume : Measure ℝ)) := by
              congr 1; funext n; exact hterm n
        _ = - ∑' n : ℕ, ∫ r in s..t0, G n r ∂(volume : Measure ℝ) := by
              rw [tsum_neg]
    rw [hsum_neg]
    congr 1
    -- interchange sum and interval integral
    have hIoc_sub : Set.Ioc s t0 ⊆ Set.Icc (0 : ℝ) T := by
      intro r hr
      exact ⟨le_trans hs.1 hr.1.le, le_trans hr.2 ht0.2⟩
    have hGcont : ∀ n : ℕ, ContinuousOn (fun r : ℝ => G n r) (Set.Icc (0 : ℝ) T) := by
      intro n
      have hc := dyson_integrand_continuous (hbase := hbase) (hα1 := hα1)
        (hαmax := hαmax) (hframe := hframe) (φ := φ) n
      -- restrict to fixed t0 and z
      have hmap : Continuous (fun r : ℝ => (t0, r, z)) := by fun_prop
      have hcomp := hc.comp hmap.continuousOn (fun r hr => ⟨ht0, hr, Set.mem_univ _⟩)
      simpa [Function.comp_def, G] using hcomp
    have hGsum_cont : ContinuousOn (fun r : ℝ =>
        genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z)
        (Set.Icc (0 : ℝ) T) := by
      have hc := dysonFullIntegrand_continuous (hbase := hbase) (hα1 := hα1)
        (hαmax := hαmax) (hframe := hframe) (φ := φ)
      have hmap : Continuous (fun r : ℝ => (t0, r, z)) := by fun_prop
      have hcomp := hc.comp hmap.continuousOn (fun r hr => ⟨ht0, hr, Set.mem_univ _⟩)
      simpa [Function.comp_def] using hcomp
    have hGmeas : ∀ n, AEStronglyMeasurable (fun r : ℝ => G n r)
        (volume.restrict (Set.Ioc s t0)) :=
      fun n => ((hGcont n).mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
    have hGsum_meas : AEStronglyMeasurable (fun r : ℝ =>
        genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z)
        (volume.restrict (Set.Ioc s t0)) :=
      ((hGsum_cont.mono hIoc_sub)).aestronglyMeasurable measurableSet_Ioc
    have hboundG : ∀ n, ∀ r ∈ Set.Ioc s t0, |G n r| ≤ Mgen * u n := by
      intro n r hr
      have hrQ : r ∈ Set.Icc (0 : ℝ) T := hIoc_sub hr
      have hb : ∀ y : Phase, |dysonF α f Φ φ n t0 r y| ≤ u n := by
        intro y
        have h1 := hbound n t0 ht0 r hrQ y
        have hle : |r - t0| ≤ T := by
          rw [abs_le]
          constructor <;> linarith [ht0.1, ht0.2, hrQ.1, hrQ.2]
        have hpowle : (M0 * |r - t0|) ^ n ≤ (M0 * T) ^ n := by
          refine pow_le_pow_left₀ (mul_nonneg hM00 (abs_nonneg _)) ?_ n
          exact mul_le_mul_of_nonneg_left hle hM00
        calc |dysonF α f Φ φ n t0 r y|
            ≤ B0 * (M0 * |r - t0|) ^ n / (n.factorial : ℝ) := h1
          _ ≤ B0 * (M0 * T) ^ n / (n.factorial : ℝ) := by
              gcongr
      have hg := hMgen (fun y : Phase => dysonF α f Φ φ n t0 r y) (u n)
        (hu0 n) hb r (mem_profileTimeInterval_of_mem_processTimeInterval hrQ) z
      simpa [G, Real.norm_eq_abs] using hg
    have hlin_fin : ∑' n : ℕ, ∫⁻ r : ℝ, ‖G n r‖ₑ
        ∂(volume.restrict (Set.Ioc s t0)) ≠ ⊤ := by
      have hper : ∀ n, ∫⁻ r : ℝ, ‖G n r‖ₑ
          ∂(volume.restrict (Set.Ioc s t0)) ≤
          ENNReal.ofReal ((t0 - s) * (Mgen * u n)) := by
        intro n
        have hlen : (volume : Measure ℝ) (Set.Ioc s t0) = ENNReal.ofReal (t0 - s) := by
          simpa using Real.volume_Ioc (a := s) (b := t0)
        calc ∫⁻ r : ℝ, ‖G n r‖ₑ ∂(volume.restrict (Set.Ioc s t0))
            ≤ ∫⁻ _r : ℝ, ENNReal.ofReal (Mgen * u n)
                ∂(volume.restrict (Set.Ioc s t0)) := by
              refine lintegral_mono_ae ?_
              refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc ?_
              intro r hr
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (hboundG n r hr)
          _ = ENNReal.ofReal (Mgen * u n) * (volume : Measure ℝ) (Set.Ioc s t0) := by
              rw [lintegral_const]
              simp
          _ = ENNReal.ofReal ((t0 - s) * (Mgen * u n)) := by
              rw [hlen]
              have hnonneg1 : 0 ≤ Mgen * u n := mul_nonneg hMgen0 (hu0 n)
              have hnonneg2 : 0 ≤ t0 - s := sub_nonneg.mpr hst
              rw [mul_comm (ENNReal.ofReal (Mgen * u n)) (ENNReal.ofReal (t0 - s)),
                ← ENNReal.ofReal_mul hnonneg2]
      have hsum_le : (∑' n : ℕ, ∫⁻ r : ℝ, ‖G n r‖ₑ
          ∂(volume.restrict (Set.Ioc s t0))) ≤
          ∑' n : ℕ, ENNReal.ofReal ((t0 - s) * (Mgen * u n)) := by
        exact tsum_le_tsum hper
      have hsum_eq : (∑' n : ℕ, ENNReal.ofReal ((t0 - s) * (Mgen * u n))) =
          ENNReal.ofReal ((t0 - s) * Mgen * ∑' n : ℕ, u n) := by
        have hnonneg : ∀ n : ℕ, 0 ≤ (t0 - s) * (Mgen * u n) := by
          intro n
          exact mul_nonneg (sub_nonneg.mpr hst) (mul_nonneg hMgen0 (hu0 n))
        have hsumm : Summable (fun n : ℕ => (t0 - s) * (Mgen * u n)) := by
          simpa [mul_assoc] using husum.mul_left ((t0 - s) * Mgen)
        rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumm]
        congr 1
        rw [← tsum_mul_left]
        congr 1; funext n; ring
      have hlt : ENNReal.ofReal ((t0 - s) * Mgen * ∑' n : ℕ, u n) < ⊤ :=
        ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt (hsum_le.trans_eq hsum_eq) hlt)
    -- pointwise series identity on `Ioc s t0`
    have hpoint : ∀ᵐ r ∂(volume.restrict (Set.Ioc s t0)),
        (∑' n : ℕ, G n r) =
          genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro r hr
      have hrQ : r ∈ Set.Icc (0 : ℝ) T := hIoc_sub hr
      have hg : ∀ n : ℕ, Continuous (fun y : Phase => dysonF α f Φ φ n t0 r y) := by
        intro n
        have hc := dysonF_continuous (hbase := hbase) (hα1 := hα1)
          (hαmax := hαmax) (hframe := hframe) (φ := φ) n
        have hmap : Continuous (fun y : Phase => (t0, r, y)) := by fun_prop
        have hmapc : ContinuousOn (fun y : Phase => (t0, r, y)) (Set.univ : Set Phase) :=
          hmap.continuousOn
        have hcomp := hc.comp hmapc
          (fun y _ => ⟨ht0, hrQ, Set.mem_univ _⟩)
        exact continuousOn_univ.mp (by simpa [Function.comp_def] using hcomp)
      have hgb : ∀ n (y : Phase), |dysonF α f Φ φ n t0 r y| ≤ u n := by
        intro n y
        have h1 := hbound n t0 ht0 r hrQ y
        have hle : |r - t0| ≤ T := by
          rw [abs_le]
          constructor <;> linarith [ht0.1, ht0.2, hrQ.1, hrQ.2]
        have hpowle : (M0 * |r - t0|) ^ n ≤ (M0 * T) ^ n := by
          refine pow_le_pow_left₀ (mul_nonneg hM00 (abs_nonneg _)) ?_ n
          exact mul_le_mul_of_nonneg_left hle hM00
        calc |dysonF α f Φ φ n t0 r y|
            ≤ B0 * (M0 * |r - t0|) ^ n / (n.factorial : ℝ) := h1
          _ ≤ B0 * (M0 * T) ^ n / (n.factorial : ℝ) := by
              gcongr
      have hts := genAct_tsum (hbase := hbase) (hα := hα) (hframe := hframe)
        (s := r) (mem_profileTimeInterval_of_mem_processTimeInterval hrQ)
        (g := fun n y => dysonF α f Φ φ n t0 r y) (A := u) hu0 husum hg hgb z
      -- convert the RHS sum function to `dysonSol`
      simpa [G, dysonSol] using hts.symm
    have hint_tsum := MeasureTheory.integral_tsum (μ := volume.restrict (Set.Ioc s t0))
      (f := fun n r => G n r) hGmeas hlin_fin
    have hcongr_ae : (∫ r : ℝ, ∑' n : ℕ, G n r
        ∂(volume.restrict (Set.Ioc s t0))) =
        ∫ r : ℝ, genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z
          ∂(volume.restrict (Set.Ioc s t0)) := by
      exact integral_congr_ae hpoint
    have hrewrite : (∫ r in s..t0, genAct α f Φ r
          (fun y : Phase => dysonSol α f Φ φ t0 r y) z ∂(volume : Measure ℝ)) =
        ∫ r : ℝ, genAct α f Φ r
          (fun y : Phase => dysonSol α f Φ φ t0 r y) z
          ∂(volume.restrict (Set.Ioc s t0)) := by
      rw [intervalIntegral.integral_of_le hst]
    rw [hrewrite, ← hcongr_ae, hint_tsum]
    simp_rw [intervalIntegral.integral_of_le hst]
  -- now combine with n = 0
  calc dysonSol α f Φ φ t0 s z
      = ∑' n : ℕ, dysonF α f Φ φ n t0 s z := rfl
    _ = dysonF α f Φ φ 0 t0 s z +
          ∑' n : ℕ, dysonF α f Φ φ (n + 1) t0 s z := by
        rw [hFsum.tsum_eq_zero_add]
    _ = φ.toFun t0 z +
          (- ∫ r in s..t0,
            genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z
            ∂(volume : Measure ℝ)) := by
        rw [dysonF_zero, hstep]
    _ = φ.toFun t0 z - ∫ r in s..t0,
          genAct α f Φ r (fun y : Phase => dysonSol α f Φ φ t0 r y) z
          ∂(volume : Measure ℝ) := by ring

end RieszChaos.ProofsB
