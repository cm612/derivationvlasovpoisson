module

public import VPFPChaos.Tracking.R3.RavgTools
public import VPFPChaos.Tracking.R3.Pointwise
public import VPFPChaos.Tracking.R3.MeasurableForce
public import VPFPChaos.Tracking.S2.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Block R3: auxiliary continuity and Grönwall steps for the path estimate

Elementary continuity of finite sums, primitives of interval integrable functions and
the real normalized `ℓᵖ` norm of such primitives.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- Continuity of a finite sum of continuous functions on a set. -/
lemma trkR3_continuousOn_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuousOn_const (c := (0 : ℝ)) : ContinuousOn (fun _ : α => (0 : ℝ)) t)
  | insert a s ha ih =>
      have hfa : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, ContinuousOn (f i) t :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := ih hfs
      have hfa_sum : ContinuousOn (fun x => f a x + ∑ i ∈ s, f i x) t := hfa.add hsum
      convert hfa_sum using 1
      funext x
      rw [Finset.sum_insert ha]

/-- The primitive `t ↦ ∫_0^t g r` is continuous on `[0,T]` for `g` interval integrable. -/
lemma trkR3_primitive_continuousOn {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (0 : ℝ) T) :
    ContinuousOn (fun t : ℝ => ∫ r in (0 : ℝ)..t, g r) (Icc (0 : ℝ) T) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (μ := (volume : Measure ℝ))
    (f := g) (b₁ := (0 : ℝ)) (b₂ := T) (a := (0 : ℝ)) hg left_mem_uIcc
  rwa [uIcc_of_le hT] at h

/-- Continuity of `t ↦ ‖G(t)‖_{ℓᵖ}` for continuous nonnegative `G`. -/
lemma trkR3_ravg_continuousOn {N : ℕ} {p : ℝ} (hp : 0 < p)
    {G : Fin N → ℝ → ℝ} {s : Set ℝ}
    (hG : ∀ i, ContinuousOn (G i) s) (hG_nn : ∀ i, ∀ t ∈ s, 0 ≤ G i t) :
    ContinuousOn (fun t : ℝ => trkR3_ravg N p (fun i => G i t)) s := by
  have hsum : ContinuousOn (fun t : ℝ => ∑ i : Fin N, (G i t) ^ p) s := by
    refine trkR3_continuousOn_finset_sum (s := Finset.univ) (f := fun i t => (G i t) ^ p)
      (fun i _ => ?_)
    exact (hG i).rpow_const (fun t _ => Or.inr hp.le)
  have hmul : ContinuousOn (fun t : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N, (G i t) ^ p) s :=
    (continuousOn_const (c := (N : ℝ)⁻¹)).mul hsum
  have hroot : Continuous (fun x : ℝ => x ^ (1 / p)) :=
    Real.continuous_rpow_const (by positivity)
  have hformula : ContinuousOn (fun t : ℝ =>
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (G i t) ^ p) ^ (1 / p)) s :=
    hroot.comp_continuousOn hmul
  refine hformula.congr ?_
  intro t ht
  exact trkR3_ravg_nonneg_vec hp (fun i => hG_nn i t ht)

/-- Continuity on `[0,T]` of `M(t) = ‖∫_0^t g(·,i)‖_{ℓᵖ}` for nonnegative interval integrable `g`. -/
lemma trkR3_primitive_ravg_continuousOn {N : ℕ} {p : ℝ} (hp : 0 < p) {T : ℝ} (hT : 0 ≤ T)
    {g : Fin N → ℝ → ℝ} (hg : ∀ i, IntervalIntegrable (g i) volume (0 : ℝ) T)
    (hg_nn : ∀ i r, 0 ≤ g i r) :
    ContinuousOn (fun t : ℝ =>
      trkR3_ravg N p (fun i => ∫ r in (0 : ℝ)..t, g i r)) (Icc (0 : ℝ) T) := by
  refine trkR3_ravg_continuousOn hp (G := fun i t => ∫ r in (0 : ℝ)..t, g i r)
    (fun i => trkR3_primitive_continuousOn hT (hg i)) (fun i t ht => ?_)
  exact intervalIntegral.integral_nonneg ht.1 (fun r _ => hg_nn i r)

/-- On `[0,T]`, the clamped force discrepancy agrees with the original one, so its
primitive over `[0,t]` agrees as well. -/
lemma trkR3_gdiff_integral_eq_orig {N : ℕ} {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C0 m κ ν fIn W E γ)
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hsol : IsSol ν T ω.1 ω.2 (Z ω))
    (href : ∀ i : Fin N, IsRef ν E T (ω.1 i) (ω.2 i) (γ (ω.1 i, ω.2 i)))
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ r in (0 : ℝ)..t, trkR3_gdiff T E Z γ ω i r) =
      ∫ r in (0 : ℝ)..t,
        ‖forceC N (Z ω r) i - E r (γ (ω.1 i, ω.2 i) r).1‖ := by
  have hprops := trkR3_gdiff_props hT hD hsol href i
  have heq := hprops.2.2.2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with r hr
  rw [uIoc_of_le ht.1] at hr
  have hrIcc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.trans ht.2⟩
  exact heq r hrIcc

end VPFPChaos.Tracking.R3
