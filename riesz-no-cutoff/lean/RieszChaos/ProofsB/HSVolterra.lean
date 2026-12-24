module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Setting.Linearised
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Abstract Volterra-to-Hilbert--Schmidt lemma (`eq:U`, stage 2)

This module isolates the abstract implication used in the proof of `eq:U`
(TeX 455--470):

if `V(u) = 1`, `V(s) x = x - ∫_u^s T(r) (V(r) x) dr` on `[u,v]`, `T` is
bounded by `M`, and the primitive `F(s) = ∫_u^s T(r) dr` is Hilbert--Schmidt
with `‖F(s)‖_HS ≤ B`, then `V(v) - 1` is Hilbert--Schmidt, with an explicit
bound `‖V(v) - 1‖_HS ≤ √2 B exp(M^2 (v-u)^2)`.

The proof tests `V(s) - 1` on a finite family of vectors of a Hilbert basis,
squares the integral equation, uses Cauchy--Schwarz in the time integral and
applies a scalar Grönwall inequality to the finite sum. Passing to the
supremum over finite families gives summability along the basis. No
Hilbert--Schmidt space completeness or HS-valued Grönwall is used.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section BasisHelpers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Summability of `‖(A†) (b i)‖²` along a Hilbert basis follows from
summability of `‖A (b i)‖²` (double Parseval). -/
lemma hsvolterra_summable_adjoint_of_summable {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖(A†) (b i)‖ ^ 2 := by
  let f : ι × ι → ℝ := fun p => ‖⟪b p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    exact b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    have hfun : (fun i => ∑' j, f (i, j)) = fun i => ‖A (b i)‖ ^ 2 := by
      funext i
      exact b.tsum_norm_inner_sq (A (b i))
    rw [hfun]
    exact hA
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [ContinuousLinearMap.adjoint_inner_right A (b i) (b j), real_inner_comm]
      _ = ‖(A†) (b j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b j))
  have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b j)‖ ^ 2 := funext h_eq
  rwa [hfun] at hf_swap

/-- Summability of `‖A (b' i)‖²` along any Hilbert basis `b'`, assuming it
along one Hilbert basis `b`. -/
lemma hsvolterra_summable_along_of_summable {ι ι' : Type*}
    (b : HilbertBasis ι ℝ E) (b' : HilbertBasis ι' ℝ E)
    (A : E →L[ℝ] E) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i : ι' => ‖A (b' i)‖ ^ 2 := by
  let f : ι × ι' → ℝ := fun p => ‖⟪b' p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    exact b'.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    have hfun : (fun i => ∑' j, f (i, j)) = fun i => ‖A (b i)‖ ^ 2 := by
      funext i
      exact b'.tsum_norm_inner_sq (A (b i))
    rw [hfun]
    exact hA
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b' j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b' j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [ContinuousLinearMap.adjoint_inner_right A (b i) (b' j), real_inner_comm]
      _ = ‖(A†) (b' j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b' j))
  have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b' j)‖ ^ 2 := funext h_eq
  have hAadj : Summable fun j : ι' => ‖(A†) (b' j)‖ ^ 2 := by
    have hfun' : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b' j)‖ ^ 2 := hfun
    rwa [hfun'] at hf_swap
  have hAA : Summable fun j : ι' => ‖((A†)†) (b' j)‖ ^ 2 :=
    hsvolterra_summable_adjoint_of_summable b' (A†) hAadj
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hAA

/-- If `A` has a Hilbert--Schmidt witness with `‖A‖_HS ≤ B`, then along any
fixed Hilbert basis `b` the squared norms are summable with sum at most `B²`. -/
lemma hsvolterra_summable_and_tsum_le {ι : Type*} (b : HilbertBasis ι ℝ E)
    {A : E →L[ℝ] E} {B : ℝ}
    (hA : ∃ h : IsHilbertSchmidt A, hsNorm A h ≤ B) :
    Summable (fun i => ‖A (b i)‖ ^ 2) ∧ (∑' i, ‖A (b i)‖ ^ 2) ≤ B ^ 2 := by
  obtain ⟨h, hle⟩ := hA
  have hchosen : Summable (fun i : (hsBasisData A h).1 => ‖A (hsBasis A h i)‖ ^ 2) :=
    hsBasis_summable A h
  have hb : Summable (fun i => ‖A (b i)‖ ^ 2) :=
    hsvolterra_summable_along_of_summable (hsBasis A h) b A hchosen
  refine ⟨hb, ?_⟩
  have hbasiseq := hsNormSqAlong_eq_of_basis (hsBasis A h) b A hchosen hb
  have hsq : hsNormSq A h = ∑' i, ‖A (b i)‖ ^ 2 := by
    rw [hsNormSq_eq_tsum]
    exact hbasiseq
  calc
    ∑' i, ‖A (b i)‖ ^ 2 = hsNormSq A h := hsq.symm
    _ = hsNorm A h ^ 2 := (hsNorm_sq A h).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg A h) hle 2

end BasisHelpers

section Volterra

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Cauchy--Schwarz in the time integral on an interval:
`(∫_a^b h)^2 ≤ (b-a) ∫_a^b h^2` for continuous `h`. -/
lemma hsvolterra_intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc a b)) :
    (∫ r in a..b, h r) ^ 2 ≤ (b - a) * ∫ r in a..b, h r ^ 2 := by
  have hint : IntervalIntegrable h volume a b := hcont.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun r => h r ^ 2) volume a b := by
    have hcont2 : ContinuousOn (fun r => h r ^ 2) (Set.Icc a b) := hcont.pow 2
    exact hcont2.intervalIntegrable_of_Icc hab
  by_cases hba : b - a = 0
  · have hzero : a = b := by linarith
    subst hzero
    simp
  · have hLpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
    let L : ℝ := b - a
    let H : ℝ := ∫ r in a..b, h r
    let Q : ℝ := ∫ r in a..b, h r ^ 2
    let c : ℝ := H / L
    have hc : c * L = H := by
      simp only [c, L]
      field_simp [hba]
    have hnonneg : 0 ≤ ∫ r in a..b, (h r - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have h_expand : ∫ r in a..b, (h r - c) ^ 2 = Q - 2 * c * H + c ^ 2 * L := by
      have h1 : (fun r => (h r - c) ^ 2) =
          fun r => h r ^ 2 - 2 * c * h r + c ^ 2 := by
        funext r; ring
      rw [h1]
      have hintlin : IntervalIntegrable (fun r => h r ^ 2 - 2 * c * h r) volume a b :=
        hint2.sub (hint.const_mul (2 * c))
      have hintconst : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume a b :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add hintlin hintconst,
        intervalIntegral.integral_sub hint2 (hint.const_mul (2 * c)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul, H, Q, L]
      ring
    have hmain : 0 ≤ Q - 2 * c * H + c ^ 2 * L := by
      rwa [h_expand] at hnonneg
    have hmainL : 0 ≤ L * (Q - 2 * c * H + c ^ 2 * L) :=
      mul_nonneg hLpos.le hmain
    have hEQ : L * Q - H ^ 2 = L * (Q - 2 * c * H + c ^ 2 * L) := by
      rw [← hc]
      ring
    have hHsq : H ^ 2 ≤ L * Q := by linarith
    simpa [H, Q, L] using hHsq

/-- Elementary identity for the scalar Grönwall bound. -/
lemma hsvolterra_add_gronwallBound_zero {K : ℝ} (hK : 0 ≤ K) (A : ℝ) (t : ℝ) :
    A + K * gronwallBound 0 K A t = A * Real.exp (K * t) := by
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · simp [gronwallBound]
  · rw [gronwallBound_of_K_ne_0 (ne_of_gt hKpos)]
    field_simp [ne_of_gt hKpos]
    ring

/-- Scalar integral Grönwall inequality: if
`g(s) ≤ A + K ∫_a^s g(r) dr` on `[a,b]` for a continuous nonnegative `g`,
then `g(s) ≤ A exp(K (s-a))`. -/
lemma hsvolterra_integral_gronwall_bound {g : ℝ → ℝ} {a b A K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hgcont : ContinuousOn g (Set.Icc a b))
    (hg_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ g s)
    (hbound : ∀ s ∈ Set.Icc a b, g s ≤ A + K * ∫ r in a..s, g r) :
    ∀ s ∈ Set.Icc a b, g s ≤ A * Real.exp (K * (s - a)) := by
  let G : ℝ → ℝ := fun s => ∫ r in a..s, g r
  have hint : IntervalIntegrable g volume a b := hgcont.intervalIntegrable_of_Icc hab
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    have h0 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    simpa [G, Set.uIcc_of_le hab] using h0
  have hGderiv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt G (g x) (Set.Ici x) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    have hg_ax : IntervalIntegrable g volume a x := by
      have hcont_ax : ContinuousOn g (Set.Icc a x) :=
        hgcont.mono (Set.Icc_subset_Icc le_rfl hxIcc.2)
      exact hcont_ax.intervalIntegrable_of_Icc hx.1
    let _ : Fact (x ∈ Set.Icc a b) := ⟨hxIcc⟩
    have hstrong : StronglyMeasurableAtFilter g (𝓝[Set.Icc a b] x) :=
      hgcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    have hd : HasDerivWithinAt (fun u => ∫ r in a..u, g r) (g x) (Set.Icc a b) x :=
      intervalIntegral.integral_hasDerivWithinAt_right hg_ax hstrong
        (hgcont.continuousWithinAt hxIcc)
    exact HasDerivWithinAt.mono_of_mem_nhdsWithin hd (Icc_mem_nhdsGE_of_mem hx)
  have hGnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ G x := by
    intro x hx
    exact intervalIntegral.integral_nonneg hx.1
      (fun r hr => hg_nonneg r ⟨hr.1, hr.2.trans hx.2⟩)
  have hboundG : ∀ x ∈ Set.Icc a b, ‖G x‖ ≤ gronwallBound 0 K A (x - a) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le hGcont hGderiv ?_ ?_
    · simp [G]
    · intro x hx
      have hxIcc : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
      have hgx : 0 ≤ g x := hg_nonneg x hxIcc
      have hGx : 0 ≤ G x := hGnonneg x hxIcc
      rw [Real.norm_eq_abs, abs_of_nonneg hgx, Real.norm_eq_abs, abs_of_nonneg hGx]
      simpa [G, add_comm] using hbound x hxIcc
  intro s hs
  have hGs : G s ≤ gronwallBound 0 K A (s - a) := by
    have h := hboundG s hs
    rwa [Real.norm_eq_abs, abs_of_nonneg (hGnonneg s hs)] at h
  calc
    g s ≤ A + K * G s := hbound s hs
    _ ≤ A + K * gronwallBound 0 K A (s - a) := by
      have : K * G s ≤ K * gronwallBound 0 K A (s - a) :=
        mul_le_mul_of_nonneg_left hGs hK
      linarith
    _ = A * Real.exp (K * (s - a)) := hsvolterra_add_gronwallBound_zero hK A (s - a)

/-- Abstract Volterra-to-Hilbert--Schmidt estimate.

Let `V` solve the forward integral equation `V(s) x = x - ∫_u^s T(r) (V(r) x) dr`
on `[u,v]`, let `T` be continuous and bounded by `M`, and suppose the primitive
`F(s) = ∫_u^s T(r) dr` is Hilbert--Schmidt with `‖F(s)‖_HS ≤ B` for all
`s ∈ [u,v]`. Then `V(v) - 1` is Hilbert--Schmidt and
`‖V(v) - 1‖_HS ≤ √2 B exp(M² (v-u)²)`. -/
theorem hsvolterra_hsNorm_sub_one_le
    {u v : ℝ} (huv : u ≤ v)
    {T : ℝ → E →L[ℝ] E} {V : ℝ → E →L[ℝ] E}
    (hVint : ∀ s ∈ Set.Icc u v, ∀ x : E,
      V s x = x - ∫ r in u..s, T r (V r x))
    (hVint_int : ∀ s ∈ Set.Icc u v, ∀ x : E,
      IntervalIntegrable (fun r => T r (V r x)) volume u s)
    (hTcont : ContinuousOn T (Set.Icc u v))
    {M B : ℝ} (hM : ∀ r ∈ Set.Icc u v, ‖T r‖ ≤ M)
    (hB0 : 0 ≤ B)
    (hFB : ∀ s ∈ Set.Icc u v,
      ∃ h : IsHilbertSchmidt (∫ r in u..s, T r),
        hsNorm (∫ r in u..s, T r) h ≤ B) :
    ∃ h : IsHilbertSchmidt (V v - 1),
      hsNorm (V v - 1) h ≤
        Real.sqrt 2 * B * Real.exp (M ^ 2 * (v - u) ^ 2) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let F : ℝ → E →L[ℝ] E := fun s => ∫ r in u..s, T r
  let H : ℝ → E →L[ℝ] E := fun s => V s - 1
  have hFdata : ∀ s ∈ Set.Icc u v,
      Summable (fun i : w => ‖F s (b i)‖ ^ 2) ∧
        (∑' i : w, ‖F s (b i)‖ ^ 2) ≤ B ^ 2 := by
    intro s hs
    simpa [F] using hsvolterra_summable_and_tsum_le b (hFB s hs)
  have hHcont_fun : ∀ x : E, ContinuousOn (fun s => H s x) (Set.Icc u v) := by
    intro x
    have hint : IntervalIntegrable (fun r => T r (V r x)) volume u v :=
      hVint_int v ⟨huv, le_rfl⟩ x
    have hprim : ContinuousOn (fun s => ∫ r in u..s, T r (V r x)) (Set.Icc u v) := by
      have h0 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
      simpa [Set.uIcc_of_le huv] using h0
    have heq : Set.EqOn (fun s => H s x) (fun s => -(∫ r in u..s, T r (V r x)))
        (Set.Icc u v) := by
      intro s hs
      have h1 := hVint s hs x
      simp [H, h1]
    exact hprim.neg.congr heq
  have hTint_s : ∀ s ∈ Set.Icc u v, IntervalIntegrable T volume u s := by
    intro s hs
    have hcont_us : ContinuousOn T (Set.uIcc u s) := by
      rw [Set.uIcc_of_le hs.1]
      exact hTcont.mono (Set.Icc_subset_Icc le_rfl hs.2)
    exact hcont_us.intervalIntegrable
  have hpoint_bound : ∀ (s : ℝ) (hs : s ∈ Set.Icc u v) (x : E),
      ‖H s x‖ ≤ ‖F s x‖ + M * ∫ r in u..s, ‖H r x‖ := by
    intro s hs x
    have hTx_cont : ContinuousOn (fun r => T r x) (Set.Icc u v) :=
      hTcont.clm_apply continuousOn_const
    have hTx_int : IntervalIntegrable (fun r => T r x) volume u s := by
      have hcont_us : ContinuousOn (fun r => T r x) (Set.Icc u s) :=
        hTx_cont.mono (Set.Icc_subset_Icc le_rfl hs.2)
      exact hcont_us.intervalIntegrable_of_Icc hs.1
    have hTV_int : IntervalIntegrable (fun r => T r (V r x)) volume u s :=
      hVint_int s hs x
    have hTH_int : IntervalIntegrable (fun r => T r (H r x)) volume u s := by
      have hsub := hTV_int.sub hTx_int
      refine hsub.congr ?_
      intro r hr
      simp [H, map_sub]
    have hsplit : ∫ r in u..s, T r (V r x) = F s x + ∫ r in u..s, T r (H r x) := by
      have hpoint : (fun r => T r (V r x)) = fun r => T r x + T r (H r x) := by
        funext r
        have hxV : x + H r x = V r x := by simp [H]
        rw [← hxV, map_add]
      rw [hpoint, intervalIntegral.integral_add hTx_int hTH_int]
      congr 1
      exact (ContinuousLinearMap.intervalIntegral_apply (hTint_s s hs) x).symm
    have hHform : H s x = -(F s x) - ∫ r in u..s, T r (H r x) := by
      have h1 : H s x = -(∫ r in u..s, T r (V r x)) := by
        have h2 := hVint s hs x
        simp [H, h2]
      rw [h1, hsplit]
      abel
    have hHcont_x : ContinuousOn (fun r => ‖H r x‖) (Set.Icc u v) :=
      (hHcont_fun x).norm
    have hnorm_int : IntervalIntegrable (fun r => ‖T r (H r x)‖) volume u s :=
      hTH_int.norm
    have hbound_int : IntervalIntegrable (fun r => M * ‖H r x‖) volume u s := by
      have hcont_us : ContinuousOn (fun r => M * ‖H r x‖) (Set.Icc u s) :=
        continuousOn_const.mul (hHcont_x.mono (Set.Icc_subset_Icc le_rfl hs.2))
      exact hcont_us.intervalIntegrable_of_Icc hs.1
    have hstep1 : ‖H s x‖ = ‖F s x + ∫ r in u..s, T r (H r x)‖ := by
      rw [hHform]
      have : -(F s x) - (∫ r in u..s, T r (H r x)) =
          -(F s x + ∫ r in u..s, T r (H r x)) := by abel
      rw [this, norm_neg]
    have hstep2 : ‖F s x + ∫ r in u..s, T r (H r x)‖ ≤
        ‖F s x‖ + ∫ r in u..s, ‖T r (H r x)‖ := by
      calc
        ‖F s x + ∫ r in u..s, T r (H r x)‖
            ≤ ‖F s x‖ + ‖∫ r in u..s, T r (H r x)‖ := norm_add_le _ _
        _ ≤ ‖F s x‖ + ∫ r in u..s, ‖T r (H r x)‖ := by
          simpa using add_le_add_left
            (intervalIntegral.norm_integral_le_integral_norm
              (f := fun r : ℝ => T r (H r x)) hs.1) ‖F s x‖
    have hstep3 : ∫ r in u..s, ‖T r (H r x)‖ ≤
        ∫ r in u..s, M * ‖H r x‖ := by
      refine intervalIntegral.integral_mono_on hs.1 hnorm_int hbound_int ?_
      intro r hr
      calc ‖T r (H r x)‖ ≤ ‖T r‖ * ‖H r x‖ := (T r).le_opNorm _
        _ ≤ M * ‖H r x‖ :=
          mul_le_mul_of_nonneg_right (hM r ⟨hr.1, hr.2.trans hs.2⟩) (norm_nonneg _)
    calc
      ‖H s x‖ = ‖F s x + ∫ r in u..s, T r (H r x)‖ := hstep1
      _ ≤ ‖F s x‖ + ∫ r in u..s, ‖T r (H r x)‖ := hstep2
      _ ≤ ‖F s x‖ + ∫ r in u..s, M * ‖H r x‖ := by linarith
      _ = ‖F s x‖ + M * ∫ r in u..s, ‖H r x‖ := by
        rw [intervalIntegral.integral_const_mul]
  have hg_bound : ∀ K : Finset w, ∀ s ∈ Set.Icc u v,
      (∑ i ∈ K, ‖H s (b i)‖ ^ 2) ≤
        2 * B ^ 2 + 2 * M ^ 2 * (v - u) *
          ∫ r in u..s, ∑ i ∈ K, ‖H r (b i)‖ ^ 2 := by
    intro K s hs
    have hterm : ∀ i ∈ K,
        ‖H s (b i)‖ ^ 2 ≤ 2 * ‖F s (b i)‖ ^ 2 +
          2 * M ^ 2 * (v - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2 := by
      intro i _
      have hbnd := hpoint_bound s hs (b i)
      set a : ℝ := ‖F s (b i)‖ with ha_def
      set J : ℝ := ∫ r in u..s, ‖H r (b i)‖ with hJ_def
      have ha : 0 ≤ a := norm_nonneg _
      have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hs.1 (fun _ _ => norm_nonneg _)
      have hsq1 : ‖H s (b i)‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (M * J) ^ 2 := by
        have h0 : ‖H s (b i)‖ ≤ a + M * J := by simpa [a, J] using hbnd
        have h1 : ‖H s (b i)‖ ^ 2 ≤ (a + M * J) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h0 2
        nlinarith [sq_nonneg (a - M * J)]
      have hcont_i : ContinuousOn (fun r => ‖H r (b i)‖) (Set.Icc u s) :=
        (hHcont_fun (b i)).norm.mono (Set.Icc_subset_Icc le_rfl hs.2)
      have hcs : J ^ 2 ≤ (s - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2 := by
        simpa [J] using hsvolterra_intervalIntegral_sq_le hs.1 hcont_i
      have hint_nonneg : 0 ≤ ∫ r in u..s, ‖H r (b i)‖ ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 (fun _ _ => sq_nonneg _)
      have hcs' : J ^ 2 ≤ (v - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2 := by
        calc
          J ^ 2 ≤ (s - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2 := hcs
          _ ≤ (v - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [hs.2]) hint_nonneg
      calc
        ‖H s (b i)‖ ^ 2 ≤ 2 * a ^ 2 + 2 * (M * J) ^ 2 := hsq1
        _ = 2 * ‖F s (b i)‖ ^ 2 + 2 * M ^ 2 * J ^ 2 := by
          simp only [a]
          ring
        _ ≤ 2 * ‖F s (b i)‖ ^ 2 +
            2 * M ^ 2 * ((v - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2) := by
          have hcoef : 0 ≤ 2 * M ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left hcs' hcoef
          linarith
        _ = 2 * ‖F s (b i)‖ ^ 2 +
            2 * M ^ 2 * (v - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2 := by ring
    have hint_i : ∀ i ∈ K,
        IntervalIntegrable (fun r => ‖H r (b i)‖ ^ 2) volume u s := by
      intro i _
      have hcont_i : ContinuousOn (fun r => ‖H r (b i)‖ ^ 2) (Set.Icc u s) :=
        ((hHcont_fun (b i)).norm.pow 2).mono (Set.Icc_subset_Icc le_rfl hs.2)
      exact hcont_i.intervalIntegrable_of_Icc hs.1
    have hsum_int :
        (∑ i ∈ K, ∫ r in u..s, ‖H r (b i)‖ ^ 2) =
          ∫ r in u..s, ∑ i ∈ K, ‖H r (b i)‖ ^ 2 :=
      (intervalIntegral.integral_finsetSum hint_i).symm
    calc
      (∑ i ∈ K, ‖H s (b i)‖ ^ 2)
          ≤ ∑ i ∈ K, (2 * ‖F s (b i)‖ ^ 2 +
              2 * M ^ 2 * (v - u) * ∫ r in u..s, ‖H r (b i)‖ ^ 2) :=
            Finset.sum_le_sum hterm
      _ = 2 * (∑ i ∈ K, ‖F s (b i)‖ ^ 2) +
            2 * M ^ 2 * (v - u) *
              (∑ i ∈ K, ∫ r in u..s, ‖H r (b i)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (∑ i ∈ K, ‖F s (b i)‖ ^ 2) +
            2 * M ^ 2 * (v - u) *
              ∫ r in u..s, ∑ i ∈ K, ‖H r (b i)‖ ^ 2 := by
            rw [hsum_int]
      _ ≤ 2 * B ^ 2 + 2 * M ^ 2 * (v - u) *
              ∫ r in u..s, ∑ i ∈ K, ‖H r (b i)‖ ^ 2 := by
            have hFsum : ∑ i ∈ K, ‖F s (b i)‖ ^ 2 ≤ B ^ 2 := by
              have hsumm := (hFdata s hs).1
              exact (Summable.sum_le_tsum K (fun _ _ => sq_nonneg _) hsumm).trans
                (hFdata s hs).2
            have hset : 0 ≤ ∫ r in u..s, ∑ i ∈ K, ‖H r (b i)‖ ^ 2 := by
              refine intervalIntegral.integral_nonneg hs.1 ?_
              intro r _
              exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
            have h2 : 0 ≤ 2 * M ^ 2 * (v - u) := by
              have : 0 ≤ v - u := sub_nonneg.mpr huv
              positivity
            nlinarith [mul_le_mul_of_nonneg_left hFsum (by norm_num : (0:ℝ) ≤ 2),
              mul_le_mul_of_nonneg_left hset h2]
  have hg_cont : ∀ K : Finset w,
      ContinuousOn (fun r => ∑ i ∈ K, ‖H r (b i)‖ ^ 2) (Set.Icc u v) := by
    intro K
    have hterm_cont : ∀ i : w,
        ContinuousOn (fun r => ‖H r (b i)‖ ^ 2) (Set.Icc u v) :=
      fun i => (hHcont_fun (b i)).norm.pow 2
    induction K using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a K ha ih =>
        have hfun : (fun r => ∑ i ∈ insert a K, ‖H r (b i)‖ ^ 2) =
            fun r => ‖H r (b a)‖ ^ 2 + ∑ i ∈ K, ‖H r (b i)‖ ^ 2 := by
          funext r
          rw [Finset.sum_insert ha]
        rw [hfun]
        exact (hterm_cont a).add ih
  have hg_nonneg : ∀ K : Finset w, ∀ s ∈ Set.Icc u v,
      0 ≤ ∑ i ∈ K, ‖H s (b i)‖ ^ 2 := by
    intro K s _
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hKnonneg : 0 ≤ 2 * M ^ 2 * (v - u) := by
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    positivity
  have hg_gronwall : ∀ K : Finset w, ∀ s ∈ Set.Icc u v,
      (∑ i ∈ K, ‖H s (b i)‖ ^ 2) ≤
        2 * B ^ 2 * Real.exp ((2 * M ^ 2 * (v - u)) * (s - u)) := by
    intro K
    exact hsvolterra_integral_gronwall_bound huv hKnonneg
      (hg_cont K) (hg_nonneg K) (hg_bound K)
  let C2 : ℝ := 2 * B ^ 2 * Real.exp (2 * M ^ 2 * (v - u) ^ 2)
  have hK_bound : ∀ K : Finset w, (∑ i ∈ K, ‖H v (b i)‖ ^ 2) ≤ C2 := by
    intro K
    have h := hg_gronwall K v ⟨huv, le_rfl⟩
    have hexp : (2 * M ^ 2 * (v - u)) * (v - u) = 2 * M ^ 2 * (v - u) ^ 2 := by ring
    simpa [C2, hexp] using h
  have hsumm : Summable (fun i : w => ‖H v (b i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hK_bound
  have htsum_le : (∑' i : w, ‖H v (b i)‖ ^ 2) ≤ C2 :=
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hK_bound
  have hHS : IsHilbertSchmidt (V v - 1) := by
    have hH : IsHilbertSchmidt (H v) := ⟨w, b, hsumm⟩
    simpa [H] using hH
  refine ⟨hHS, ?_⟩
  have hSQ : hsNormSq (V v - 1) hHS ≤ C2 := by
    have hchosen := hsBasis_summable (H v) (by simpa [H] using hHS : IsHilbertSchmidt (H v))
    have hsummH : Summable (fun i : w => ‖H v (b i)‖ ^ 2) := hsumm
    have hbasiseq := hsNormSqAlong_eq_of_basis
      (hsBasis (H v) (by simpa [H] using hHS : IsHilbertSchmidt (H v))) b (H v) hchosen hsummH
    have hsq : hsNormSq (H v) (by simpa [H] using hHS : IsHilbertSchmidt (H v)) =
        ∑' i : w, ‖H v (b i)‖ ^ 2 := by
      rw [hsNormSq_eq_tsum]
      exact hbasiseq
    simpa [H, hsq] using htsum_le
  have hnsq : (hsNorm (V v - 1) hHS) ^ 2 ≤ C2 := by
    rw [hsNorm_sq (V v - 1) hHS]
    exact hSQ
  have hle_sqrt : hsNorm (V v - 1) hHS ≤ Real.sqrt C2 :=
    Real.le_sqrt_of_sq_le hnsq
  have hsqrtC2 : Real.sqrt C2 = Real.sqrt 2 * B * Real.exp (M ^ 2 * (v - u) ^ 2) := by
    have hC : C2 = 2 * B ^ 2 * (Real.exp (M ^ 2 * (v - u) ^ 2)) ^ 2 := by
      simp only [C2]
      rw [show 2 * M ^ 2 * (v - u) ^ 2 = M ^ 2 * (v - u) ^ 2 + M ^ 2 * (v - u) ^ 2 by ring,
        Real.exp_add]
      ring
    rw [hC, Real.sqrt_mul (by positivity : 0 ≤ 2 * B ^ 2)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (B ^ 2), Real.sqrt_sq hB0]
    rw [Real.sqrt_sq (Real.exp_pos _).le]
  rwa [hsqrtC2] at hle_sqrt


/-- The abstract contract with the interval-integrability hypothesis made
explicit (required by the Bochner interval equation; in the application it is
provided by `IsLinearisedPropagator.integrable` / `D.propagator.integrable`).
This is the form of `EqUInterfaces.HSVolterraStatement` with that missing
explicit hypothesis added. -/
theorem hsvolterra_statement_of_integral_eq
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℝ → E →L[ℝ] E) (U : ℝ → ℝ → E →L[ℝ] E) (u v M C : ℝ)
    (huv : u ≤ v) (_hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hTcont : ContinuousOn T (Set.Icc u v))
    (hM : ∀ s ∈ Set.Icc u v, ‖T s‖ ≤ M)
    (hVint : ∀ s ∈ Set.Icc u v, ∀ x : E,
      U s u x = x - ∫ r in u..s, T r (U r u x))
    (hVint_int : ∀ s ∈ Set.Icc u v, ∀ x : E,
      IntervalIntegrable (fun r => T r (U r u x)) volume u s)
    (hFB : ∀ s ∈ Set.Icc u v,
      ∃ h : IsHilbertSchmidt (∫ r in u..s, T r),
        hsNorm (∫ r in u..s, T r) h ≤ C) :
    IsHilbertSchmidt (U v u - 1) := by
  obtain ⟨h, -⟩ := hsvolterra_hsNorm_sub_one_le (E := E) huv
    (T := T) (V := fun s => U s u) hVint hVint_int hTcont hM hC0 hFB
  exact h


section LinearisedPropagatorWrapper

variable {μ : Measure Phase}

/-- Corollary of `hsvolterra_hsNorm_sub_one_le` for a linearised propagator
`IsLinearisedPropagator` on a time set `S`: if the time-integrated generator
is Hilbert--Schmidt with bound `B` on `[u,v] ⊆ S`, then `U_{v,u} - 1` is
Hilbert--Schmidt. -/
theorem hsvolterra_isLinearisedPropagator_sub_one
    {S : Set ℝ} {u v : ℝ} (huv : u ≤ v) (hI : Set.Icc u v ⊆ S)
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator S K T U)
    (hTcont : ContinuousOn T (Set.Icc u v))
    {M B : ℝ} (hM : ∀ r ∈ Set.Icc u v, ‖T r‖ ≤ M)
    (hB0 : 0 ≤ B)
    (hFB : ∀ s ∈ Set.Icc u v,
      ∃ h : IsHilbertSchmidt (∫ r in u..s, T r),
        hsNorm (∫ r in u..s, T r) h ≤ B) :
    ∃ h : IsHilbertSchmidt (U v u - 1),
      hsNorm (U v u - 1) h ≤
        Real.sqrt 2 * B * Real.exp (M ^ 2 * (v - u) ^ 2) := by
  have huS : u ∈ S := hI ⟨le_rfl, huv⟩
  refine hsvolterra_hsNorm_sub_one_le huv (V := fun s => U s u) ?_ ?_ hTcont hM hB0 hFB
  · intro s hs x
    exact hU.integral_eq u huS s (hI hs) x
  · intro s hs x
    exact hU.integrable u huS s (hI hs) x

/-- Version returning only the Hilbert--Schmidt predicate. -/
theorem hsvolterra_isLinearisedPropagator_isHilbertSchmidt
    {S : Set ℝ} {u v : ℝ} (huv : u ≤ v) (hI : Set.Icc u v ⊆ S)
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator S K T U)
    (hTcont : ContinuousOn T (Set.Icc u v))
    {M B : ℝ} (hM : ∀ r ∈ Set.Icc u v, ‖T r‖ ≤ M)
    (hB0 : 0 ≤ B)
    (hFB : ∀ s ∈ Set.Icc u v,
      ∃ h : IsHilbertSchmidt (∫ r in u..s, T r),
        hsNorm (∫ r in u..s, T r) h ≤ B) :
    IsHilbertSchmidt (U v u - 1) := by
  obtain ⟨h, -⟩ := hsvolterra_isLinearisedPropagator_sub_one huv hI hU hTcont hM hB0 hFB
  exact h

end LinearisedPropagatorWrapper


section DataWrapper

variable {α T0 : ℝ} {f : ℝ → Phase → ℝ}

/-- The abstract Volterra estimate applied to `LinearisedPropagatorData`:
if the time-integrated generator is Hilbert--Schmidt with bound `B` on an
interval `[u,v]` inside the profile interval, then `U_{v,u} - 1` is
Hilbert--Schmidt. -/
theorem hsvolterra_linearisedPropagatorData_sub_one
    (D : LinearisedPropagatorData α T0 f)
    {u v : ℝ} (hu : u ∈ profileTimeInterval T0) (hv : v ∈ profileTimeInterval T0)
    (huv : u ≤ v)
    {M B : ℝ} (hM : ∀ r ∈ Set.Icc u v, ‖D.Tfam r‖ ≤ M)
    (hB0 : 0 ≤ B)
    (hFB : ∀ s ∈ Set.Icc u v,
      ∃ h : IsHilbertSchmidt (∫ r in u..s, D.Tfam r),
        hsNorm (∫ r in u..s, D.Tfam r) h ≤ B) :
    ∃ h : IsHilbertSchmidt (D.Ufam v u - 1),
      hsNorm (D.Ufam v u - 1) h ≤
        Real.sqrt 2 * B * Real.exp (M ^ 2 * (v - u) ^ 2) := by
  have hI : Set.Icc u v ⊆ profileTimeInterval T0 := by
    intro r hr
    exact ⟨le_trans hu.1 hr.1, le_trans hr.2 hv.2⟩
  refine hsvolterra_isLinearisedPropagator_sub_one (μ := vlasovMeasure f 0)
    huv hI D.propagator (D.T_continuous.mono hI) hM hB0 hFB

/-- The abstract Volterra estimate applied to `isLinearisedPropagator` with
the shell-estimate input of `eq:U`: a `C √s` Hilbert--Schmidt bound for the
primitive `∫_0^s T_r dr` for `s ∈ [0,v]` gives a Hilbert--Schmidt bound
`O(√v)` for `U_{v,0} - 1`. -/
theorem hsvolterra_isLinearisedPropagator_sub_one_sqrt
    {S : Set ℝ} {v : ℝ} (hv0 : 0 ≤ v) (hI : Set.Icc 0 v ⊆ S)
    {μ : Measure Phase} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator S K T U)
    (hTcont : ContinuousOn T (Set.Icc 0 v))
    {M C : ℝ} (hM : ∀ r ∈ Set.Icc 0 v, ‖T r‖ ≤ M)
    (hC0 : 0 ≤ C)
    (hFB : ∀ s ∈ Set.Icc (0 : ℝ) v,
      ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, T r),
        hsNorm (∫ r in (0 : ℝ)..s, T r) h ≤ C * Real.sqrt s) :
    ∃ h : IsHilbertSchmidt (U v 0 - 1),
      hsNorm (U v 0 - 1) h ≤
        Real.sqrt 2 * (C * Real.sqrt v) * Real.exp (M ^ 2 * v ^ 2) := by
  have hB0 : 0 ≤ C * Real.sqrt v := mul_nonneg hC0 (Real.sqrt_nonneg v)
  have hFB' : ∀ s ∈ Set.Icc (0 : ℝ) v,
      ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, T r),
        hsNorm (∫ r in (0 : ℝ)..s, T r) h ≤ C * Real.sqrt v := by
    intro s hs
    obtain ⟨h, hle⟩ := hFB s hs
    refine ⟨h, hle.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) hC0
  have h := hsvolterra_isLinearisedPropagator_sub_one (μ := μ) hv0 hI hU hTcont hM hB0 hFB'
  simpa [sub_zero] using h

/-- `eq:U` interface for `LinearisedPropagatorData`, with the shell input
stated as a `C √s` Hilbert--Schmidt bound for the primitive from the initial
time `0`. -/
theorem hsvolterra_linearisedPropagatorData_sub_one_sqrt
    (D : LinearisedPropagatorData α T0 f)
    {v : ℝ} (hv0 : 0 ≤ v) (hv : v ∈ profileTimeInterval T0)
    {M C : ℝ} (hM : ∀ r ∈ Set.Icc (0 : ℝ) v, ‖D.Tfam r‖ ≤ M)
    (hC0 : 0 ≤ C)
    (hFB : ∀ s ∈ Set.Icc (0 : ℝ) v,
      ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, D.Tfam r),
        hsNorm (∫ r in (0 : ℝ)..s, D.Tfam r) h ≤ C * Real.sqrt s) :
    ∃ h : IsHilbertSchmidt (D.Ufam v 0 - 1),
      hsNorm (D.Ufam v 0 - 1) h ≤
        Real.sqrt 2 * (C * Real.sqrt v) * Real.exp (M ^ 2 * v ^ 2) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T0 := ⟨le_rfl, by linarith [hv0, hv.2]⟩
  have hI : Set.Icc (0 : ℝ) v ⊆ profileTimeInterval T0 := by
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hv.2⟩
  obtain ⟨h, hle⟩ := hsvolterra_isLinearisedPropagator_sub_one_sqrt
    (μ := vlasovMeasure f 0) hv0 hI D.propagator (D.T_continuous.mono hI) hM hC0 hFB
  exact ⟨h, hle⟩

end DataWrapper


end Volterra

end RieszChaos.ProofsB
