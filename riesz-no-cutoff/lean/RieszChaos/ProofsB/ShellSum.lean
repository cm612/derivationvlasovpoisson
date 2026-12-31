module

public import RieszChaos.ProofsB.EqUAssembly
public import RieszChaos.ProofsB.ShellNormFar
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Shell summation, measurability of the limit, and `ShellKernelBound`

This file contains the dyadic summation layer of `eq:U` (TeX 383--470).
It is independent of the concrete shell definitions used in `ShellNorm.lean`:
given any decomposition of the time-integrated pulled-back kernel into a
far/centring part `F` and a sequence of shells `S j`, with Hilbert--Schmidt
norm bounds `C √s 2^{-j(2-α)}` and `C s` respectively, and almost-everywhere
convergence of the finite partial sums to the full time-integrated kernel,
we obtain `ShellKernelBound D t`.

The two measure-theoretic inputs are proved here from Mathlib:
* finite sums of Hilbert--Schmidt kernels are Hilbert--Schmidt with the
  triangle inequality for `kernelHSNorm`;
* an almost-everywhere limit of Hilbert--Schmidt kernels with uniformly
  bounded Hilbert--Schmidt norms is Hilbert--Schmidt with the same bound
  (this is the measurability and limit closure used in TeX 440--460).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

section KernelNormLemmas

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a Hilbert--Schmidt kernel, the real `L²` seminorm of its uncurried form
equals `kernelHSNorm`. -/
lemma kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) :
    kernelHSNorm μ K = lpNorm (Function.uncurry K) 2 (μ.prod μ) := by
  unfold kernelHSNorm kernelHSNormSq
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hK.aestronglyMeasurable]
  have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [h2]
  rw [Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards with p
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  · norm_num

/-- A finite sum of `MemLp` functions is `MemLp`. -/
lemma memLp_finset_sum' {E : Type*} [NormedAddCommGroup E] {α : Type*} {m : MeasurableSpace α}
    {ν : Measure α} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι)
    (f : ι → α → E) (hf : ∀ i ∈ s, MemLp (f i) p ν) :
    MemLp (fun x => ∑ i ∈ s, f i x) p ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      have hsum : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
        funext x
        simp [Finset.sum_insert ha]
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A finite sum of Hilbert--Schmidt kernels is a Hilbert--Schmidt kernel. -/
lemma isHilbertSchmidtKernel_finset_sum {ι : Type*} (s : Finset ι)
    (K : ι → X → X → ℝ)
    (hK : ∀ i ∈ s, IsHilbertSchmidtKernel μ (K i)) :
    IsHilbertSchmidtKernel μ (fun x y => ∑ i ∈ s, K i x y) := by
  have hfun : Function.uncurry (fun x y => ∑ i ∈ s, K i x y) =
      fun p : X × X => ∑ i ∈ s, Function.uncurry (K i) p := by
    funext p
    simp [Function.uncurry]
  rw [IsHilbertSchmidtKernel, hfun]
  exact memLp_finset_sum' s (fun i p => Function.uncurry (K i) p)
    (fun i hi => hK i hi)

/-- Triangle inequality for `kernelHSNorm` on a finite sum of Hilbert--Schmidt
kernels. -/
lemma kernelHSNorm_finset_sum_le {ι : Type*} (s : Finset ι)
    (K : ι → X → X → ℝ)
    (hK : ∀ i ∈ s, IsHilbertSchmidtKernel μ (K i)) :
    kernelHSNorm μ (fun x y => ∑ i ∈ s, K i x y) ≤
      ∑ i ∈ s, kernelHSNorm μ (K i) := by
  have hsum : IsHilbertSchmidtKernel μ (fun x y => ∑ i ∈ s, K i x y) :=
    isHilbertSchmidtKernel_finset_sum s K hK
  rw [kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel hsum]
  have hfun : Function.uncurry (fun x y => ∑ i ∈ s, K i x y) =
      fun p : X × X => ∑ i ∈ s, Function.uncurry (K i) p := by
    funext p
    simp [Function.uncurry]
  rw [hfun]
  have hfunsum : (∑ i ∈ s, (fun p : X × X => Function.uncurry (K i) p)) =
      fun p : X × X => ∑ i ∈ s, Function.uncurry (K i) p := by
    funext p
    simp [Finset.sum_apply]
  rw [← hfunsum]
  have hnormle := lpNorm_sum_le (μ := μ.prod μ) (p := (2 : ℝ≥0∞))
    (s := s) (f := fun i p => Function.uncurry (K i) p)
    (fun i hi => hK i hi) (by norm_num)
  refine hnormle.trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  rw [kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel (hK i hi)]

/-- An almost-everywhere limit of Hilbert--Schmidt kernels with uniformly
bounded `kernelHSNorm` is a Hilbert--Schmidt kernel with the same bound.
This is the measurability/limit-closure step used when summing the dyadic
shells. -/
lemma isHilbertSchmidtKernel_of_ae_tendsto
    {K : X → X → ℝ} {Kn : ℕ → X → X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hKn : ∀ n, IsHilbertSchmidtKernel μ (Kn n))
    (hbound : ∀ n, kernelHSNorm μ (Kn n) ≤ B)
    (hconv : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun n => Kn n p.1 p.2) atTop (𝓝 (K p.1 p.2))) :
    IsHilbertSchmidtKernel μ K ∧ kernelHSNorm μ K ≤ B := by
  have hmeas_n : ∀ n, AEStronglyMeasurable (Function.uncurry (Kn n)) (μ.prod μ) :=
    fun n => (hKn n).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_n hconv
  have hlp_n : ∀ n, lpNorm (Function.uncurry (Kn n)) 2 (μ.prod μ) ≤ B := by
    intro n
    rw [← kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel (hKn n)]
    exact hbound n
  have hof_n : ∀ n, eLpNorm (Function.uncurry (Kn n)) 2 (μ.prod μ) ≤ ENNReal.ofReal B := by
    intro n
    rw [← ofReal_lpNorm (hKn n)]
    exact ENNReal.ofReal_le_ofReal (hlp_n n)
  have hconv' : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun n => Function.uncurry (Kn n) p) atTop
        (𝓝 (Function.uncurry K p)) := hconv
  have hlimit : eLpNorm (Function.uncurry K) 2 (μ.prod μ) ≤ ENNReal.ofReal B :=
    MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (p := (2 : ℝ≥0∞))
      (Eventually.of_forall hof_n) hmeas_n hmeas hconv'
  have hlt : eLpNorm (Function.uncurry K) 2 (μ.prod μ) < ∞ :=
    hlimit.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp (Function.uncurry K) 2 (μ.prod μ) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hlt
  unfold IsHilbertSchmidtKernel
  refine ⟨hmem, ?_⟩
  rw [kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel hmem]
  have hof_le : ENNReal.ofReal (lpNorm (Function.uncurry K) 2 (μ.prod μ)) ≤ ENNReal.ofReal B := by
    rw [ofReal_lpNorm hmem]
    exact hlimit
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hof_le

/-- Agreement almost everywhere preserves `IsHilbertSchmidtKernel`. -/
lemma isHilbertSchmidtKernel_congr_ae {K1 K2 : X → X → ℝ}
    (h : Function.uncurry K1 =ᵐ[μ.prod μ] Function.uncurry K2) :
    IsHilbertSchmidtKernel μ K1 ↔ IsHilbertSchmidtKernel μ K2 := by
  unfold IsHilbertSchmidtKernel
  exact memLp_congr_ae h

/-- Agreement almost everywhere preserves `kernelHSNorm`. -/
lemma kernelHSNorm_congr_ae {K1 K2 : X → X → ℝ}
    (h : Function.uncurry K1 =ᵐ[μ.prod μ] Function.uncurry K2) :
    kernelHSNorm μ K1 = kernelHSNorm μ K2 := by
  unfold kernelHSNorm kernelHSNormSq
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with p hp
  change Function.uncurry K1 p ^ 2 = Function.uncurry K2 p ^ 2
  rw [hp]

/-- Triangle inequality for `kernelHSNorm` for the sum of two Hilbert--Schmidt
kernels. -/
lemma kernelHSNorm_add_le {K1 K2 : X → X → ℝ}
    (h1 : IsHilbertSchmidtKernel μ K1) (h2 : IsHilbertSchmidtKernel μ K2) :
    IsHilbertSchmidtKernel μ (fun x y => K1 x y + K2 x y) ∧
    kernelHSNorm μ (fun x y => K1 x y + K2 x y) ≤
      kernelHSNorm μ K1 + kernelHSNorm μ K2 := by
  have hfun : Function.uncurry (fun x y => K1 x y + K2 x y) =
      Function.uncurry K1 + Function.uncurry K2 := by
    funext p
    rfl
  have hsum_mem : MemLp (Function.uncurry (fun x y => K1 x y + K2 x y)) 2 (μ.prod μ) := by
    rw [hfun]
    exact h1.add h2
  have hsum : IsHilbertSchmidtKernel μ (fun x y => K1 x y + K2 x y) := hsum_mem
  refine ⟨hsum, ?_⟩
  rw [kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel hsum, hfun]
  have hlp := lpNorm_add_le (μ := μ.prod μ) (p := (2 : ℝ≥0∞))
    (f := Function.uncurry K1) (g := Function.uncurry K2) h1 (by norm_num)
  refine hlp.trans ?_
  rw [← kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel h1,
      ← kernelHSNorm_eq_lpNorm_of_isHilbertSchmidtKernel h2]

end KernelNormLemmas

section GeometricSummation

/-- The geometric ratio `2^{-d}` associated with a positive exponent `d`. -/
noncomputable def dyadicGeomRatio (d : ℝ) : ℝ := (2 : ℝ) ^ (-d)

lemma dyadicGeomRatio_nonneg (d : ℝ) : 0 ≤ dyadicGeomRatio d :=
  Real.rpow_nonneg (by norm_num) _

lemma dyadicGeomRatio_lt_one {d : ℝ} (hd : 0 < d) : dyadicGeomRatio d < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma summable_dyadicGeomRatio_pow {d : ℝ} (hd : 0 < d) :
    Summable (fun j : ℕ => (dyadicGeomRatio d) ^ j) :=
  summable_geometric_of_lt_one (dyadicGeomRatio_nonneg d)
    (dyadicGeomRatio_lt_one hd)

lemma tsum_dyadicGeomRatio_pow {d : ℝ} (hd : 0 < d) :
    (∑' j : ℕ, (dyadicGeomRatio d) ^ j) = (1 - dyadicGeomRatio d)⁻¹ :=
  tsum_geometric_of_lt_one (dyadicGeomRatio_nonneg d)
    (dyadicGeomRatio_lt_one hd)

lemma sum_range_dyadicGeomRatio_pow_le {d : ℝ} (hd : 0 < d) (N : ℕ) :
    ∑ j ∈ Finset.range N, (dyadicGeomRatio d) ^ j ≤ (1 - dyadicGeomRatio d)⁻¹ := by
  have hsumm := summable_dyadicGeomRatio_pow hd
  have hle := hsumm.sum_le_tsum (Finset.range N)
    (fun j _ => pow_nonneg (dyadicGeomRatio_nonneg d) j)
  rwa [tsum_dyadicGeomRatio_pow hd] at hle

lemma one_sub_dyadicGeomRatio_pos {d : ℝ} (hd : 0 < d) :
    0 < 1 - dyadicGeomRatio d :=
  sub_pos.mpr (dyadicGeomRatio_lt_one hd)

lemma dyadicGeomRatio_pow_eq_neg_mul (d : ℝ) (j : ℕ) :
    (dyadicGeomRatio d) ^ j = (2 : ℝ) ^ (-(j * d)) := by
  unfold dyadicGeomRatio
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-d)) j, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

end GeometricSummation

section PartialSums

variable {μ : Measure Phase}

/-- Partial kernel: the far/centring part plus the first `N` dyadic shells. -/
noncomputable def shellPartialKernel
    (F : ℝ → Phase → Phase → ℝ) (S : ℕ → ℝ → Phase → Phase → ℝ) (N : ℕ) :
    ℝ → Phase → Phase → ℝ :=
  fun r z z' => F r z z' + ∑ j ∈ Finset.range N, S j r z z'

/-- Hilbert--Schmidt membership and norm bound for a partial sum kernel from
the bounds on its finitely many summands. -/
lemma isHilbertSchmidtKernel_shellPartialKernel
    {F : ℝ → Phase → Phase → ℝ} {S : ℕ → ℝ → Phase → Phase → ℝ}
    {s : ℝ} {N : ℕ}
    (hF : IsHilbertSchmidtKernel μ (timeIntegratedKernel F 0 s))
    (hS : ∀ j ∈ Finset.range N,
      IsHilbertSchmidtKernel μ (timeIntegratedKernel (S j) 0 s))
    (hadd : Function.uncurry (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
      =ᵐ[μ.prod μ] fun p : Phase × Phase =>
        timeIntegratedKernel F 0 s p.1 p.2 +
          ∑ j ∈ Finset.range N, timeIntegratedKernel (S j) 0 s p.1 p.2) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel (shellPartialKernel F S N) 0 s) ∧
    kernelHSNorm μ (timeIntegratedKernel (shellPartialKernel F S N) 0 s) ≤
      kernelHSNorm μ (timeIntegratedKernel F 0 s) +
        ∑ j ∈ Finset.range N, kernelHSNorm μ (timeIntegratedKernel (S j) 0 s) := by
  let KF : Phase → Phase → ℝ := timeIntegratedKernel F 0 s
  let KS : ℕ → Phase → Phase → ℝ := fun j => timeIntegratedKernel (S j) 0 s
  let KSsum : Phase → Phase → ℝ := fun z z' => ∑ j ∈ Finset.range N, KS j z z'
  have hKSsum : IsHilbertSchmidtKernel μ KSsum :=
    isHilbertSchmidtKernel_finset_sum (Finset.range N) KS hS
  have hKSsum_norm : kernelHSNorm μ KSsum ≤
      ∑ j ∈ Finset.range N, kernelHSNorm μ (KS j) :=
    kernelHSNorm_finset_sum_le (Finset.range N) KS hS
  have hG := kernelHSNorm_add_le hF hKSsum
  refine ⟨?_, ?_⟩
  · exact (isHilbertSchmidtKernel_congr_ae hadd).2 hG.1
  · calc kernelHSNorm μ (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
        = kernelHSNorm μ (fun z z' => KF z z' + KSsum z z') :=
          kernelHSNorm_congr_ae hadd
      _ ≤ kernelHSNorm μ KF + kernelHSNorm μ KSsum := hG.2
      _ ≤ kernelHSNorm μ KF + ∑ j ∈ Finset.range N, kernelHSNorm μ (KS j) := by
          gcongr

end PartialSums

section DominatedTimeIntegration

variable {μ : Measure Phase} [SFinite μ]

/-- Slicewise dominated convergence: if `K N` converges pointwise in time and
space to `L`, uniformly dominated by an integrable `G` on
`(uIoc a b) × (μ × μ)`, then the time-integrated kernels converge
`μ × μ`-almost everywhere. -/
lemma tendsto_timeIntegratedKernel_ae_of_dominated
    {K : ℕ → ℝ → Phase → Phase → ℝ} {L : ℝ → Phase → Phase → ℝ}
    {a b : ℝ} (hab : a ≤ b) (G : ℝ → Phase → Phase → ℝ)
    (hGint : Integrable (fun q : ℝ × (Phase × Phase) =>
        G q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (hmeas : ∀ N : ℕ, ∀ z z' : Phase,
      AEStronglyMeasurable (fun r => K N r z z')
        (volume.restrict (Set.uIoc a b)))
    (hbound : ∀ N : ℕ, ∀ z z' : Phase, ∀ r : ℝ,
      ‖K N r z z'‖ ≤ G r z z')
    (hlim : ∀ z z' : Phase, ∀ r : ℝ,
      Tendsto (fun N : ℕ => K N r z z') atTop (𝓝 (L r z z'))) :
    ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun N : ℕ => timeIntegratedKernel (K N) a b p.1 p.2) atTop
        (𝓝 (timeIntegratedKernel L a b p.1 p.2)) := by
  filter_upwards [hGint.prod_left_ae] with p hp
  have htend : Tendsto
      (fun N : ℕ => ∫ r, K N r p.1 p.2 ∂(volume.restrict (Set.uIoc a b)))
      atTop
      (𝓝 (∫ r, L r p.1 p.2 ∂(volume.restrict (Set.uIoc a b)))) :=
    tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.uIoc a b))
      (F := fun N r => K N r p.1 p.2)
      (f := fun r => L r p.1 p.2)
      (bound := fun r => G r p.1 p.2)
      (fun N => hmeas N p.1 p.2)
      hp
      (fun N => Eventually.of_forall (hbound N p.1 p.2))
      (Eventually.of_forall (hlim p.1 p.2))
  simpa only [timeIntegratedKernel, intervalIntegral.integral_of_le hab,
    Set.uIoc_of_le hab] using htend

/-- Finite sums commute with the pointwise time integral almost everywhere,
under a common time–space integrable domination. -/
lemma timeIntegratedKernel_finset_sum_ae {ι : Type*} (s : Finset ι)
    (K : ι → ℝ → Phase → Phase → ℝ)
    {a b : ℝ} (hab : a ≤ b) (G : ℝ → Phase → Phase → ℝ)
    (hGint : Integrable (fun q : ℝ × (Phase × Phase) =>
        G q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (hmeas : ∀ i ∈ s, ∀ z z' : Phase,
      AEStronglyMeasurable (fun r => K i r z z')
        (volume.restrict (Set.uIoc a b)))
    (hbound : ∀ i ∈ s, ∀ z z' : Phase, ∀ r : ℝ,
      ‖K i r z z'‖ ≤ G r z z') :
    ∀ᵐ p ∂(μ.prod μ),
      timeIntegratedKernel (fun r z z' => ∑ i ∈ s, K i r z z') a b p.1 p.2
        = ∑ i ∈ s, timeIntegratedKernel (K i) a b p.1 p.2 := by
  filter_upwards [hGint.prod_left_ae] with p hp
  have hint : ∀ i ∈ s, IntervalIntegrable (fun r => K i r p.1 p.2) volume a b := by
    intro i hi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hInt : Integrable (fun r => K i r p.1 p.2) (volume.restrict (Set.Ioc a b)) := by
      have h := hp.mono' (hmeas i hi p.1 p.2) (Eventually.of_forall (hbound i hi p.1 p.2))
      rwa [Set.uIoc_of_le hab] at h
    exact hInt
  have hsum_int : IntervalIntegrable
      (fun r => ∑ i ∈ s, K i r p.1 p.2) volume a b := by
    have h := IntervalIntegrable.sum s hint
    have heq : (∑ i ∈ s, (fun r => K i r p.1 p.2)) =
        (fun r => ∑ i ∈ s, K i r p.1 p.2) := by
      funext r
      simp [Finset.sum_apply]
    rw [← heq]
    exact h
  have hlin : (∫ r in a..b, ∑ i ∈ s, K i r p.1 p.2)
      = ∑ i ∈ s, ∫ r in a..b, K i r p.1 p.2 :=
    intervalIntegral.integral_finsetSum hint
  simp only [timeIntegratedKernel, hlin]

end DominatedTimeIntegration

section SmoothShellDecomposition

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The `K`-part of the pulled-back linearised kernel: the velocity score
tested against the Riesz kernel of the physical relative position. -/
noncomputable def pulledBackRawKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f r (Φ r 0 z),
    rieszKernel α ((Φ r 0 z).1 - (Φ r 0 z').1)⟫_ℝ

/-- The centring part `-ψ_t · E_t` of the pulled-back linearised kernel. -/
noncomputable def pulledBackFieldKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z _z' : Phase) : ℝ :=
  ⟪velocityScore f r (Φ r 0 z),
    rieszField α f r (Φ r 0 z).1⟫_ℝ

lemma pulledBackKernel_eq_raw_sub_field {Φ : ℝ → ℝ → Phase → Phase}
    (r : ℝ) (z z' : Phase) :
    pulledBackKernel α f Φ r z z' =
      pulledBackRawKernel α f Φ r z z' - pulledBackFieldKernel α f Φ r z z' := by
  simp [pulledBackKernel, linearisedKernel, linearisedForceKernel, position,
    pulledBackRawKernel, pulledBackFieldKernel, inner_sub_right]

/-- Smooth dyadic shell weight `χ(2^j |h|) - χ(2^{j+1} |h|)`. -/
noncomputable def dyadicShellWeight (χ : ℝ → ℝ) (j : ℕ) (h : Pos) : ℝ :=
  χ ((2 : ℝ) ^ j * ‖h‖) - χ ((2 : ℝ) ^ (j + 1) * ‖h‖)

/-- Weight of the far/`|h| ≥ 1` part. -/
noncomputable def farWeight (χ : ℝ → ℝ) (h : Pos) : ℝ :=
  1 - χ ‖h‖

/-- Weight of the truncated kernel `(1 - χ(2^N |h|))`. -/
noncomputable def cutoffWeight (χ : ℝ → ℝ) (N : ℕ) (h : Pos) : ℝ :=
  1 - χ ((2 : ℝ) ^ N * ‖h‖)

/-- The `j`-th dyadic shell of the pulled-back kernel. -/
noncomputable def pulledBackShellKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (j : ℕ) :
    ℝ → Phase → Phase → ℝ :=
  fun r z z' =>
    dyadicShellWeight χ j ((Φ r 0 z).1 - (Φ r 0 z').1) *
      pulledBackRawKernel α f Φ r z z'

/-- The far part (`|h| ≥ 1`) plus the centring term. -/
noncomputable def pulledBackFarKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) :
    ℝ → Phase → Phase → ℝ :=
  fun r z z' =>
    farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1) *
        pulledBackRawKernel α f Φ r z z' -
      pulledBackFieldKernel α f Φ r z z'

/-- The truncated pulled-back kernel `(1 - χ(2^N |h|)) K - E`. -/
noncomputable def pulledBackPartialKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (N : ℕ) :
    ℝ → Phase → Phase → ℝ :=
  fun r z z' =>
    cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1) *
        pulledBackRawKernel α f Φ r z z' -
      pulledBackFieldKernel α f Φ r z z'

/-- Telescoping of the dyadic shell weights. -/
lemma sum_range_dyadicShellWeight (χ : ℝ → ℝ) (N : ℕ) (h : Pos) :
    ∑ j ∈ Finset.range N, dyadicShellWeight χ j h =
      χ ‖h‖ - χ ((2 : ℝ) ^ N * ‖h‖) := by
  induction N with
  | zero => simp [dyadicShellWeight]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, dyadicShellWeight]
      ring

/-- The partial kernel built from the far part and the first `N` shells equals
the truncated kernel. -/
lemma shellPartialKernel_pulledBack
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} (N : ℕ) :
    shellPartialKernel (pulledBackFarKernel α f Φ χ)
        (pulledBackShellKernel α f Φ χ) N =
      pulledBackPartialKernel α f Φ χ N := by
  funext r z z'
  simp only [shellPartialKernel, pulledBackFarKernel, pulledBackShellKernel]
  have hsum : ∑ j ∈ Finset.range N,
      (dyadicShellWeight χ j ((Φ r 0 z).1 - (Φ r 0 z').1) *
        pulledBackRawKernel α f Φ r z z') =
      (χ ‖(Φ r 0 z).1 - (Φ r 0 z').1‖ -
          χ ((2 : ℝ) ^ N * ‖(Φ r 0 z).1 - (Φ r 0 z').1‖)) *
        pulledBackRawKernel α f Φ r z z' := by
    rw [← Finset.sum_mul, sum_range_dyadicShellWeight]
  rw [hsum]
  simp only [pulledBackPartialKernel, cutoffWeight, farWeight]
  ring

/-- Pointwise convergence of the truncated kernels to the full pulled-back
kernel (both at `h = 0`, where `K 0 = 0`, and for `h ≠ 0`, where the cutoff
vanishes eventually). -/
lemma tendsto_pulledBackPartialKernel
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (r : ℝ) (z z' : Phase) :
    Tendsto (fun N : ℕ => pulledBackPartialKernel α f Φ χ N r z z') atTop
      (𝓝 (pulledBackKernel α f Φ r z z')) := by
  have hdiff : ∀ N : ℕ,
      pulledBackKernel α f Φ r z z' - pulledBackPartialKernel α f Φ χ N r z z' =
        χ ((2 : ℝ) ^ N * ‖(Φ r 0 z).1 - (Φ r 0 z').1‖) *
          pulledBackRawKernel α f Φ r z z' := by
    intro N
    rw [pulledBackKernel_eq_raw_sub_field]
    simp only [pulledBackPartialKernel, cutoffWeight]
    ring
  rcases eq_or_ne ((Φ r 0 z).1 - (Φ r 0 z').1) (0 : Pos) with hzero | hne
  · -- at zero separation the raw kernel vanishes
    have hraw0 : pulledBackRawKernel α f Φ r z z' = 0 := by
      simp [pulledBackRawKernel, hzero, rieszKernel_zero]
    have hconst : (fun N : ℕ => pulledBackPartialKernel α f Φ χ N r z z') =
        fun _ : ℕ => pulledBackKernel α f Φ r z z' := by
      funext N
      have h := hdiff N
      rw [hraw0, mul_zero] at h
      exact (sub_eq_zero.mp h).symm
    rw [hconst]
    exact tendsto_const_nhds
  · -- eventually the cutoff vanishes
    have hpos : 0 < ‖(Φ r 0 z).1 - (Φ r 0 z').1‖ := norm_pos_iff.mpr hne
    have htop : Tendsto (fun N : ℕ => (2 : ℝ) ^ N *
        ‖(Φ r 0 z).1 - (Φ r 0 z').1‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hpos
    have hev : ∀ᶠ N : ℕ in atTop,
        χ ((2 : ℝ) ^ N * ‖(Φ r 0 z).1 - (Φ r 0 z').1‖) = 0 := by
      filter_upwards [htop.eventually_ge_atTop (2 : ℝ)] with N hN
      exact hχ.eq_zero _ hN
    have heq : ∀ᶠ N : ℕ in atTop,
        pulledBackPartialKernel α f Φ χ N r z z' =
          pulledBackKernel α f Φ r z z' := by
      filter_upwards [hev] with N hN
      have h := hdiff N
      rw [hN, zero_mul] at h
      exact (sub_eq_zero.mp h).symm
    have heq' : (fun _ : ℕ => pulledBackKernel α f Φ r z z') =ᶠ[atTop]
        (fun N : ℕ => pulledBackPartialKernel α f Φ χ N r z z') := by
      filter_upwards [heq] with N hN
      exact hN.symm
    exact Tendsto.congr' heq' tendsto_const_nhds

end SmoothShellDecomposition

section ContinuityAndMeasurability

variable {α T : ℝ} {f : ℝ → Phase → ℝ}
variable {Φ : ℝ → ℝ → Phase → Phase}

lemma continuousOn_score_comp (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (z : Phase) :
    ContinuousOn (fun r : ℝ => velocityScore f r (Φ r 0 z)) (profileTimeInterval T) := by
  have h1 : ContinuousOn (fun r : ℝ => (r, Φ r 0 z)) (profileTimeInterval T) :=
    continuousOn_id.prodMk (pr_flow_time_continuousOn hframe z)
  exact (pr_score_continuousOn hbase.toC2).comp h1 (fun r hr => ⟨hr, mem_univ _⟩)

lemma continuousOn_field_comp (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) (z : Phase) :
    ContinuousOn (fun r : ℝ => rieszField α f r (Φ r 0 z).1) (profileTimeInterval T) := by
  have h1 : ContinuousOn (fun r : ℝ => (r, (Φ r 0 z).1)) (profileTimeInterval T) :=
    continuousOn_id.prodMk
      (continuous_fst.comp_continuousOn (pr_flow_time_continuousOn hframe z))
  exact (rieszField_continuousOn hα hbase).comp h1 (fun r hr => ⟨hr, mem_univ _⟩)

lemma continuousOn_pos_diff (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => (Φ r 0 z).1 - (Φ r 0 z').1) (profileTimeInterval T) :=
  (continuous_fst.comp_continuousOn (pr_flow_time_continuousOn hframe z)).sub
    (continuous_fst.comp_continuousOn (pr_flow_time_continuousOn hframe z'))

lemma continuousOn_cutoff_comp {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (c : ℝ) (hc : 0 ≤ c)
    (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => χ (c * ‖(Φ r 0 z).1 - (Φ r 0 z').1‖))
      (profileTimeInterval T) := by
  refine hχ.contDiffOn.continuousOn.comp ?_ ?_
  · exact continuousOn_const.mul (continuousOn_pos_diff hframe z z').norm
  · intro r _
    exact Set.mem_Ici.mpr (mul_nonneg hc (norm_nonneg _))

lemma continuousOn_dyadicShellWeight_comp {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f Φ) (j : ℕ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ =>
      dyadicShellWeight χ j ((Φ r 0 z).1 - (Φ r 0 z').1))
      (profileTimeInterval T) := by
  have h1 := continuousOn_cutoff_comp (α := α) (T := T) (f := f)
    (hχ := hχ) (c := (2 : ℝ) ^ j) (by positivity) hframe z z'
  have h2 := continuousOn_cutoff_comp (α := α) (T := T) (f := f)
    (hχ := hχ) (c := (2 : ℝ) ^ (j + 1)) (by positivity) hframe z z'
  have h := h1.sub h2
  convert h using 1
  funext r
  simp [dyadicShellWeight]

lemma continuousOn_farWeight_comp {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1))
      (profileTimeInterval T) := by
  have h1 := continuousOn_cutoff_comp (α := α) (T := T) (f := f)
    (hχ := hχ) (c := (1 : ℝ)) (by norm_num) hframe z z'
  have hconst : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (profileTimeInterval T) :=
    continuousOn_const
  have h := hconst.sub h1
  convert h using 1
  funext r
  simp [farWeight]

lemma continuousOn_cutoffWeight_comp {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f Φ) (N : ℕ) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1))
      (profileTimeInterval T) := by
  have h1 := continuousOn_cutoff_comp (α := α) (T := T) (f := f)
    (hχ := hχ) (c := (2 : ℝ) ^ N) (by positivity) hframe z z'
  have hconst : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (profileTimeInterval T) :=
    continuousOn_const
  have h := hconst.sub h1
  convert h using 1
  funext r
  simp [cutoffWeight]

/-- Continuity on the profile interval implies a.e. strong measurability on any
measurable subset of the profile interval. -/
lemma aeStronglyMeasurable_of_continuousOn_profile {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {g : ℝ → E}
    (hg : ContinuousOn g (profileTimeInterval T)) {a b : ℝ}
    (hab : Set.uIoc a b ⊆ profileTimeInterval T) :
    AEStronglyMeasurable g (volume.restrict (Set.uIoc a b)) :=
  ((hg.mono hab).aemeasurable (μ := volume) measurableSet_uIoc).aestronglyMeasurable

lemma aeStronglyMeasurable_slice_pulledBackRawKernel
    (hbase : BaseProfile α T f) (_hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) {a b : ℝ}
    (hab : Set.uIoc a b ⊆ profileTimeInterval T) :
    AEStronglyMeasurable (fun r : ℝ => pulledBackRawKernel α f Φ r z z')
      (volume.restrict (Set.uIoc a b)) := by
  have hscore : AEStronglyMeasurable
      (fun r : ℝ => velocityScore f r (Φ r 0 z))
      (volume.restrict (Set.uIoc a b)) :=
    aeStronglyMeasurable_of_continuousOn_profile (T := T)
      (g := fun r : ℝ => velocityScore f r (Φ r 0 z))
      (continuousOn_score_comp hbase hframe z) hab
  have hpos : AEMeasurable
      (fun r : ℝ => (Φ r 0 z).1 - (Φ r 0 z').1)
      (volume.restrict (Set.uIoc a b)) :=
    (continuousOn_pos_diff hframe z z').mono hab |>.aemeasurable
      (μ := volume) measurableSet_uIoc
  have hK : AEStronglyMeasurable
      (fun r : ℝ => rieszKernel α ((Φ r 0 z).1 - (Φ r 0 z').1))
      (volume.restrict (Set.uIoc a b)) :=
    ((pr_rieszKernel_measurable α).comp_aemeasurable hpos).aestronglyMeasurable
  simpa only [pulledBackRawKernel] using hscore.inner hK

lemma aeStronglyMeasurable_slice_pulledBackFieldKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) {a b : ℝ}
    (hab : Set.uIoc a b ⊆ profileTimeInterval T) :
    AEStronglyMeasurable (fun r : ℝ => pulledBackFieldKernel α f Φ r z z')
      (volume.restrict (Set.uIoc a b)) := by
  have hscore : AEStronglyMeasurable
      (fun r : ℝ => velocityScore f r (Φ r 0 z))
      (volume.restrict (Set.uIoc a b)) :=
    aeStronglyMeasurable_of_continuousOn_profile (T := T)
      (g := fun r : ℝ => velocityScore f r (Φ r 0 z))
      (continuousOn_score_comp hbase hframe z) hab
  have hfield : AEStronglyMeasurable
      (fun r : ℝ => rieszField α f r (Φ r 0 z).1)
      (volume.restrict (Set.uIoc a b)) :=
    aeStronglyMeasurable_of_continuousOn_profile (T := T)
      (g := fun r : ℝ => rieszField α f r (Φ r 0 z).1)
      (continuousOn_field_comp hbase hα hframe z) hab
  simpa only [pulledBackFieldKernel] using hscore.inner hfield

lemma aeStronglyMeasurable_slice_pulledBackShellKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (j : ℕ) (z z' : Phase) {a b : ℝ}
    (hab : Set.uIoc a b ⊆ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun r : ℝ => pulledBackShellKernel α f Φ χ j r z z')
      (volume.restrict (Set.uIoc a b)) := by
  have hw : AEStronglyMeasurable
      (fun r : ℝ => dyadicShellWeight χ j ((Φ r 0 z).1 - (Φ r 0 z').1))
      (volume.restrict (Set.uIoc a b)) :=
    aeStronglyMeasurable_of_continuousOn_profile (T := T)
      (g := fun r : ℝ =>
        dyadicShellWeight χ j ((Φ r 0 z).1 - (Φ r 0 z').1))
      (continuousOn_dyadicShellWeight_comp hχ hframe j z z') hab
  have hraw := aeStronglyMeasurable_slice_pulledBackRawKernel
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe z z' hab
  have h := hw.mul hraw
  convert h using 1
  funext r
  simp [pulledBackShellKernel]

lemma aeStronglyMeasurable_slice_pulledBackFarKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (z z' : Phase) {a b : ℝ}
    (hab : Set.uIoc a b ⊆ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun r : ℝ => pulledBackFarKernel α f Φ χ r z z')
      (volume.restrict (Set.uIoc a b)) := by
  have hw : AEStronglyMeasurable
      (fun r : ℝ => farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1))
      (volume.restrict (Set.uIoc a b)) :=
    aeStronglyMeasurable_of_continuousOn_profile (T := T)
      (g := fun r : ℝ => farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1))
      (continuousOn_farWeight_comp hχ hframe z z') hab
  have hraw := aeStronglyMeasurable_slice_pulledBackRawKernel
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe z z' hab
  have hfield := aeStronglyMeasurable_slice_pulledBackFieldKernel
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe z z' hab
  have h := (hw.mul hraw).sub hfield
  convert h using 1
  funext r
  simp [pulledBackFarKernel]

lemma aeStronglyMeasurable_slice_pulledBackPartialKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (N : ℕ) (z z' : Phase) {a b : ℝ}
    (hab : Set.uIoc a b ⊆ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun r : ℝ => pulledBackPartialKernel α f Φ χ N r z z')
      (volume.restrict (Set.uIoc a b)) := by
  have hw : AEStronglyMeasurable
      (fun r : ℝ => cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1))
      (volume.restrict (Set.uIoc a b)) :=
    aeStronglyMeasurable_of_continuousOn_profile (T := T)
      (g := fun r : ℝ => cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1))
      (continuousOn_cutoffWeight_comp hχ hframe N z z') hab
  have hraw := aeStronglyMeasurable_slice_pulledBackRawKernel
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe z z' hab
  have hfield := aeStronglyMeasurable_slice_pulledBackFieldKernel
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe z z' hab
  have h := (hw.mul hraw).sub hfield
  convert h using 1
  funext r
  simp [pulledBackPartialKernel]

end ContinuityAndMeasurability

section IntegrabilityAndMajorant

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- `uIoc a b` lies in the profile interval when both endpoints do. -/
lemma uIoc_subset_profileTimeInterval {T : ℝ} {a b : ℝ}
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    Set.uIoc a b ⊆ profileTimeInterval T := by
  intro x hx
  rw [Set.mem_uIoc] at hx
  rcases hx with ⟨hax, hxb⟩ | ⟨hbx, hxa⟩
  · exact ⟨le_trans ha.1 hax.le, hxb.trans hb.2⟩
  · exact ⟨le_trans hb.1 hbx.le, hxa.trans ha.2⟩

/-- Joint a.e. strong measurability of the field/centring kernel on
`(uIoc a b) × (μ₀ × μ₀)`. -/
lemma aeStronglyMeasurable_pulledBackFieldKernel_joint
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ}
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackFieldKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) :=
    (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S2 : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hframe.characteristics.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hΦzC : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S3 :=
    hΦC2.comp hproj1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hmapVel : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦzC
  have hvelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (pr_score_continuousOn hbase.toC2).comp hmapVel
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hmapField : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, (Φ q.1 0 q.2.1).1)) S3 :=
    continuousOn_fst.prodMk
      (continuous_fst.comp_continuousOn hΦzC)
  have hfieldC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        rieszField α f q.1 (Φ q.1 0 q.2.1).1) S3 :=
    (rieszField_continuousOn hα hbase).comp hmapField
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hinnerC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackFieldKernel α f Φ q.1 q.2.1 q.2.2) S3 := by
    simpa only [pulledBackFieldKernel] using hvelC.inner hfieldC
  have hAE_S3 : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackFieldKernel α f Φ q.1 q.2.1 q.2.2) (μ3.restrict S3) :=
    hinnerC.aemeasurable hS3meas
  have htarget : (volume.restrict (Set.uIoc a b)).prod ρ =
      μ3.restrict ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [μ3, ρ] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.uIoc a b))
  have hsub : ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    exact ⟨uIoc_subset_profileTimeInterval ha hb hq.1, mem_univ _⟩
  have hAE_target := hAE_S3.mono_measure (Measure.restrict_mono_set μ3 hsub)
  rw [← htarget] at hAE_target
  exact hAE_target.aestronglyMeasurable

/-- Integrability of the centring kernel on `(uIoc a b) × (μ₀ × μ₀)`. -/
lemma integrable_pulledBackFieldKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ}
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    Integrable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackFieldKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let μ : Measure Phase := vlasovMeasure f 0
  let ρ : Measure (Phase × Phase) := μ.prod μ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hbase
  haveI hfin_time : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨C, hC0, hC⟩ := pr_field_bounded hbase.toC2
  have hAE := aeStronglyMeasurable_pulledBackFieldKernel_joint
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe ha hb
  have hq_prof : ∀ᵐ q ∂((volume.restrict (Set.uIoc a b)).prod ρ),
      q.1 ∈ profileTimeInterval T := by
    have hmem : ∀ᵐ q ∂((volume : Measure ℝ).prod ρ).restrict
        ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))),
        q ∈ (Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase)) :=
      ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)
    have htarget : (volume.restrict (Set.uIoc a b)).prod ρ =
        ((volume : Measure ℝ).prod ρ).restrict
          ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) := by
      simpa only [ρ] using
        (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.uIoc a b))
    rw [htarget]
    filter_upwards [hmem] with q hq
    exact uIoc_subset_profileTimeInterval ha hb hq.1
  refine Integrable.of_bound hAE (B * C) ?_
  filter_upwards [hq_prof] with q hq
  have hscore : ‖velocityScore f q.1 (Φ q.1 0 q.2.1)‖ ≤ B := hB q.1 hq (Φ q.1 0 q.2.1)
  have hfield : ‖rieszField α f q.1 (Φ q.1 0 q.2.1).1‖ ≤ C :=
    hC q.1 hq (Φ q.1 0 q.2.1).1
  calc ‖pulledBackFieldKernel α f Φ q.1 q.2.1 q.2.2‖
      = ‖⟪velocityScore f q.1 (Φ q.1 0 q.2.1),
          rieszField α f q.1 (Φ q.1 0 q.2.1).1⟫_ℝ‖ := rfl
    _ ≤ ‖velocityScore f q.1 (Φ q.1 0 q.2.1)‖ *
          ‖rieszField α f q.1 (Φ q.1 0 q.2.1).1‖ := norm_inner_le_norm _ _
    _ ≤ B * C := mul_le_mul hscore hfield (norm_nonneg _) hB0

/-- Joint integrability of the full pulled-back kernel against `μ₀ × μ₀`,
extracted from `pulledBackKernel_jointIntegrable` with the constant test
classes. -/
lemma integrable_pulledBackKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ}
    (hab : a ≤ b) (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    Integrable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let μ : Measure Phase := vlasovMeasure f 0
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hbase
  let one : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hone : (fun _ : Phase => (1 : ℝ)) =ᵐ[μ] (one : Phase → ℝ) :=
    (Lp.coeFn_const 2 μ (1 : ℝ)).symm
  have hfst : (fun _ : Phase × Phase => (1 : ℝ)) =ᵐ[μ.prod μ]
      (fun p : Phase × Phase => (one : Phase → ℝ) p.1) := by
    simpa only [Function.comp_def] using
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae_eq_comp hone
  have hsnd : (fun _ : Phase × Phase => (1 : ℝ)) =ᵐ[μ.prod μ]
      (fun p : Phase × Phase => (one : Phase → ℝ) p.2) := by
    simpa only [Function.comp_def] using
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae_eq_comp hone
  have hcoef_ρ : (fun p : Phase × Phase =>
      (one : Phase → ℝ) p.2 * (one : Phase → ℝ) p.1) =ᵐ[μ.prod μ]
        fun _ : Phase × Phase => (1 : ℝ) := by
    filter_upwards [hfst.symm, hsnd.symm] with p h1 h2
    rw [h1, h2]
    ring
  have hcoef : (fun q : ℝ × (Phase × Phase) =>
      (one : Phase → ℝ) q.2.2 * (one : Phase → ℝ) q.2.1) =ᵐ[
        (volume.restrict (Set.uIoc a b)).prod (μ.prod μ)]
        fun _ : ℝ × (Phase × Phase) => (1 : ℝ) := by
    have h := (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Set.uIoc a b)) (ν := μ.prod μ)).ae_eq_comp hcoef_ρ
    simpa only [Function.comp_def] using h
  have hJ := pulledBackKernel_jointIntegrable hbase hα hframe hab ha hb one one
  have hJ' : Integrable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2 *
          ((one : Phase → ℝ) q.2.2 * (one : Phase → ℝ) q.2.1))
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    refine hJ.congr ?_
    filter_upwards with q
    ring
  refine hJ'.congr ?_
  filter_upwards [hcoef] with q hq
  rw [hq, mul_one]

/-- Integrability of the `K`-part of the pulled-back kernel. -/
lemma integrable_pulledBackRawKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ}
    (hab : a ≤ b) (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    Integrable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackRawKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hIpull := integrable_pulledBackKernel hbase hα hframe hab ha hb
  have hfield := integrable_pulledBackFieldKernel hbase hα hframe ha hb
  have hsum := hIpull.add hfield
  refine hsum.congr ?_
  filter_upwards with q
  have h := pulledBackKernel_eq_raw_sub_field (α := α) (f := f) (Φ := Φ)
    q.1 q.2.1 q.2.2
  simp only [Pi.add_apply]
  linarith

/-- Pointwise majorant of all dyadic-shell, far and truncated kernels. -/
noncomputable def pulledBackMajorant (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) : ℝ :=
  ‖pulledBackRawKernel α f Φ r z z'‖ +
    ‖pulledBackFieldKernel α f Φ r z z'‖

lemma integrable_pulledBackMajorant
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ}
    (hab : a ≤ b) (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    Integrable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackMajorant α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hraw := integrable_pulledBackRawKernel hbase hα hframe hab ha hb
  have hfield := integrable_pulledBackFieldKernel hbase hα hframe ha hb
  have hsum := hraw.norm.add hfield.norm
  refine hsum.congr ?_
  filter_upwards with q
  rfl

end IntegrabilityAndMajorant

section WeightBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma abs_dyadicShellWeight_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (j : ℕ) (h : Pos) :
    |dyadicShellWeight χ j h| ≤ 1 := by
  have h1n : 0 ≤ χ ((2 : ℝ) ^ j * ‖h‖) :=
    hχ.nonneg (mul_nonneg (by positivity) (norm_nonneg h))
  have h1o : χ ((2 : ℝ) ^ j * ‖h‖) ≤ 1 :=
    hχ.le_one (mul_nonneg (by positivity) (norm_nonneg h))
  have h2n : 0 ≤ χ ((2 : ℝ) ^ (j + 1) * ‖h‖) :=
    hχ.nonneg (mul_nonneg (by positivity) (norm_nonneg h))
  have h2o : χ ((2 : ℝ) ^ (j + 1) * ‖h‖) ≤ 1 :=
    hχ.le_one (mul_nonneg (by positivity) (norm_nonneg h))
  rw [dyadicShellWeight, abs_le]
  constructor <;> linarith

lemma abs_farWeight_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (h : Pos) :
    |farWeight χ h| ≤ 1 := by
  have h1n : 0 ≤ χ ‖h‖ := hχ.nonneg (norm_nonneg h)
  have h1o : χ ‖h‖ ≤ 1 := hχ.le_one (norm_nonneg h)
  rw [farWeight, abs_le]
  constructor <;> linarith

lemma abs_cutoffWeight_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (N : ℕ) (h : Pos) :
    |cutoffWeight χ N h| ≤ 1 := by
  have h1n : 0 ≤ χ ((2 : ℝ) ^ N * ‖h‖) :=
    hχ.nonneg (mul_nonneg (by positivity) (norm_nonneg h))
  have h1o : χ ((2 : ℝ) ^ N * ‖h‖) ≤ 1 :=
    hχ.le_one (mul_nonneg (by positivity) (norm_nonneg h))
  rw [cutoffWeight, abs_le]
  constructor <;> linarith

lemma norm_pulledBackShellKernel_le_majorant {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (j : ℕ) (r : ℝ) (z z' : Phase) :
    ‖pulledBackShellKernel α f Φ χ j r z z'‖ ≤
      pulledBackMajorant α f Φ r z z' := by
  have hw := abs_dyadicShellWeight_le hχ j ((Φ r 0 z).1 - (Φ r 0 z').1)
  simp only [pulledBackShellKernel, Real.norm_eq_abs, abs_mul]
  calc |dyadicShellWeight χ j ((Φ r 0 z).1 - (Φ r 0 z').1)| *
        |pulledBackRawKernel α f Φ r z z'|
      ≤ 1 * |pulledBackRawKernel α f Φ r z z'| :=
        mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = |pulledBackRawKernel α f Φ r z z'| := one_mul _
    _ ≤ |pulledBackRawKernel α f Φ r z z'| +
          |pulledBackFieldKernel α f Φ r z z'| :=
        le_add_of_nonneg_right (abs_nonneg _)
    _ = pulledBackMajorant α f Φ r z z' := by
        simp [pulledBackMajorant, Real.norm_eq_abs]

lemma norm_pulledBackFarKernel_le_majorant {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (r : ℝ) (z z' : Phase) :
    ‖pulledBackFarKernel α f Φ χ r z z'‖ ≤
      pulledBackMajorant α f Φ r z z' := by
  have hw := abs_farWeight_le hχ ((Φ r 0 z).1 - (Φ r 0 z').1)
  simp only [pulledBackFarKernel, Real.norm_eq_abs]
  calc |farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1) *
          pulledBackRawKernel α f Φ r z z' -
        pulledBackFieldKernel α f Φ r z z'|
      ≤ |farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1) *
          pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := abs_sub _ _
    _ = |farWeight χ ((Φ r 0 z).1 - (Φ r 0 z').1)| *
          |pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := by rw [abs_mul]
    _ ≤ 1 * |pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := by
        gcongr
    _ = |pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := by rw [one_mul]
    _ = pulledBackMajorant α f Φ r z z' := by
        simp [pulledBackMajorant, Real.norm_eq_abs]

lemma norm_pulledBackPartialKernel_le_majorant {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (N : ℕ) (r : ℝ) (z z' : Phase) :
    ‖pulledBackPartialKernel α f Φ χ N r z z'‖ ≤
      pulledBackMajorant α f Φ r z z' := by
  have hw := abs_cutoffWeight_le hχ N ((Φ r 0 z).1 - (Φ r 0 z').1)
  simp only [pulledBackPartialKernel, Real.norm_eq_abs]
  calc |cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1) *
          pulledBackRawKernel α f Φ r z z' -
        pulledBackFieldKernel α f Φ r z z'|
      ≤ |cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1) *
          pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := abs_sub _ _
    _ = |cutoffWeight χ N ((Φ r 0 z).1 - (Φ r 0 z').1)| *
          |pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := by rw [abs_mul]
    _ ≤ 1 * |pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := by
        gcongr
    _ = |pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := by rw [one_mul]
    _ = pulledBackMajorant α f Φ r z z' := by
        simp [pulledBackMajorant, Real.norm_eq_abs]

lemma norm_pulledBackKernel_le_majorant (r : ℝ) (z z' : Phase) :
    ‖pulledBackKernel α f Φ r z z'‖ ≤ pulledBackMajorant α f Φ r z z' := by
  rw [pulledBackKernel_eq_raw_sub_field, Real.norm_eq_abs]
  have h := abs_sub (pulledBackRawKernel α f Φ r z z')
    (pulledBackFieldKernel α f Φ r z z')
  simpa [pulledBackMajorant, Real.norm_eq_abs] using h

/-- Pointwise convergence in time of the truncated kernels implies a.e.
convergence of their time integrals. -/
lemma tendsto_timeIntegratedKernel_pulledBackPartial
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      Tendsto (fun N : ℕ =>
          timeIntegratedKernel (pulledBackPartialKernel α f Φ χ N) 0 s p.1 p.2)
        atTop
        (𝓝 (timeIntegratedKernel (pulledBackKernel α f Φ) 0 s p.1 p.2)) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, le_trans hs.2 ht.2⟩
  have hab : (0 : ℝ) ≤ s := hs.1
  have hGint := integrable_pulledBackMajorant
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe hab h0 hsp
  have hsub := uIoc_subset_profileTimeInterval (T := T) (a := 0) (b := s) h0 hsp
  exact tendsto_timeIntegratedKernel_ae_of_dominated
    (μ := vlasovMeasure f 0)
    (K := fun N => pulledBackPartialKernel α f Φ χ N)
    (L := fun r z z' => pulledBackKernel α f Φ r z z')
    hab (pulledBackMajorant α f Φ) hGint
    (fun N z z' =>
      aeStronglyMeasurable_slice_pulledBackPartialKernel
        hbase hα hframe hχ N z z' hsub)
    (fun N z z' r => norm_pulledBackPartialKernel_le_majorant hχ N r z z')
    (fun z z' r => tendsto_pulledBackPartialKernel hχ r z z')

/-- Finite-sum time-integral identity for the far part plus the first `N`
smooth dyadic shells. -/
lemma timeIntegratedKernel_shellPartial_pulledBack_ae
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) (N : ℕ) :
    Function.uncurry
        (timeIntegratedKernel
          (shellPartialKernel (pulledBackFarKernel α f Φ χ)
            (pulledBackShellKernel α f Φ χ) N) 0 s)
      =ᵐ[((vlasovMeasure f 0).prod (vlasovMeasure f 0))]
        fun p : Phase × Phase =>
          timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s p.1 p.2 +
            ∑ j ∈ Finset.range N,
              timeIntegratedKernel (pulledBackShellKernel α f Φ χ j) 0 s p.1 p.2 := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, le_trans hs.2 ht.2⟩
  have hab : (0 : ℝ) ≤ s := hs.1
  have hGint := integrable_pulledBackMajorant
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe hab h0 hsp
  have hsub := uIoc_subset_profileTimeInterval (T := T) (a := 0) (b := s) h0 hsp
  let K : Option (Fin N) → ℝ → Phase → Phase → ℝ := fun o =>
    o.elim (pulledBackFarKernel α f Φ χ)
      (fun j => pulledBackShellKernel α f Φ χ j.val)
  have hkernel_eq : shellPartialKernel (pulledBackFarKernel α f Φ χ)
        (pulledBackShellKernel α f Φ χ) N =
      fun r z z' => ∑ o : Option (Fin N), K o r z z' := by
    funext r z z'
    simp only [shellPartialKernel]
    rw [Fintype.sum_option]
    simp only [K, Option.elim]
    congr 1
    rw [Fin.sum_univ_eq_sum_range
      (fun j => pulledBackShellKernel α f Φ χ j r z z') N]
  have hmeas : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))),
      ∀ z z' : Phase, AEStronglyMeasurable (fun r => K o r z z')
        (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
    intro o _ z z'
    cases o with
    | none =>
        exact aeStronglyMeasurable_slice_pulledBackFarKernel
          hbase hα hframe hχ z z' hsub
    | some j =>
        exact aeStronglyMeasurable_slice_pulledBackShellKernel
          hbase hα hframe hχ j.val z z' hsub
  have hbound : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))),
      ∀ z z' : Phase, ∀ r : ℝ, ‖K o r z z'‖ ≤
        pulledBackMajorant α f Φ r z z' := by
    intro o _ z z' r
    cases o with
    | none =>
        exact norm_pulledBackFarKernel_le_majorant hχ r z z'
    | some j =>
        exact norm_pulledBackShellKernel_le_majorant hχ j.val r z z'
  have hae := timeIntegratedKernel_finset_sum_ae
    (μ := vlasovMeasure f 0) (s := (Finset.univ : Finset (Option (Fin N))))
    K hab (pulledBackMajorant α f Φ) hGint hmeas hbound
  filter_upwards [hae] with p hp
  simp only [Function.uncurry]
  rw [hkernel_eq, hp, Fintype.sum_option]
  simp only [K, Option.elim]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => timeIntegratedKernel (pulledBackShellKernel α f Φ χ j) 0 s p.1 p.2) N]

end WeightBounds







section ShellKernelBoundAssembly

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- **Shell summation theorem.** If the time-integrated pulled-back kernel is
decomposed into a far/centring kernel `F` and dyadic shells `S j`, where the
`j`-th shell has Hilbert--Schmidt norm `≤ C_sh √s 2^{-j(2-α)}`, the far part
has norm `≤ C_far s`, the finite partial sums satisfy the linearity of time
integration, and the partial sums converge a.e. to the full kernel, then
`ShellKernelBound D t` holds, with the geometric constant
`C_far √(T+1) + C_sh / (1 - 2^{-(2-α)})`. -/
theorem shellKernelBound_of_shell_decomposition
    (D : LinearisedData α T f) (hα2 : α < 2) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    (S : ℕ → ℝ → Phase → Phase → ℝ) (F : ℝ → Phase → Phase → ℝ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (S j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel (S j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ≤ Cfar * s)
    (hadd : ∀ N : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      Function.uncurry
          (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
        =ᵐ[((vlasovMeasure f 0).prod (vlasovMeasure f 0))]
          fun p : Phase × Phase =>
            timeIntegratedKernel F 0 s p.1 p.2 +
              ∑ j ∈ Finset.range N,
                timeIntegratedKernel (S j) 0 s p.1 p.2)
    (hconv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        Tendsto (fun N : ℕ =>
            timeIntegratedKernel (shellPartialKernel F S N) 0 s p.1 p.2) atTop
          (𝓝 (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s p.1 p.2))) :
    ShellKernelBound D t := by
  let μ : Measure Phase := vlasovMeasure f 0
  let d : ℝ := 2 - α
  have hd : 0 < d := by dsimp [d]; linarith
  let q : ℝ := dyadicGeomRatio d
  have hq0 : 0 ≤ q := dyadicGeomRatio_nonneg d
  have hq1 : q < 1 := dyadicGeomRatio_lt_one hd
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hinv_nonneg : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr h1q.le
  have hT1 : 0 ≤ T + 1 := by
    have := ht.1
    have := ht.2
    linarith
  let C : ℝ := Cfar * Real.sqrt (T + 1) + Csh * (1 - q)⁻¹
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ T + 1 := le_trans hs.2 ht.2
  have hsqrt_nonneg : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  -- `s ≤ √(T+1) √s`
  have hs_le : s ≤ Real.sqrt (T + 1) * Real.sqrt s := by
    have hsq : s ^ 2 ≤ (T + 1) * s := by
      nlinarith [hs0, hst]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_mul hT1] at hsqrt
  have hFmem := (hFar s hs).1
  have hFnorm := (hFar s hs).2
  have hSnorm_le : ∀ N : ℕ,
      kernelHSNorm μ (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
        ≤ C * Real.sqrt s := by
    intro N
    have hP := isHilbertSchmidtKernel_shellPartialKernel
      (μ := μ) (F := F) (S := S) (s := s) (N := N)
      hFmem (fun j _ => (hShell j s hs).1) (hadd N s hs)
    refine hP.2.trans ?_
    have hsumBound : ∑ j ∈ Finset.range N,
        kernelHSNorm μ (timeIntegratedKernel (S j) 0 s) ≤
        Csh * Real.sqrt s * (1 - q)⁻¹ := by
      calc ∑ j ∈ Finset.range N, kernelHSNorm μ (timeIntegratedKernel (S j) 0 s)
          ≤ ∑ j ∈ Finset.range N,
              (Csh * Real.sqrt s * q ^ j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact (hShell j s hs).2
        _ = Csh * Real.sqrt s * ∑ j ∈ Finset.range N, q ^ j := by
            rw [Finset.mul_sum]
        _ ≤ Csh * Real.sqrt s * (1 - q)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ ?_
            · exact sum_range_dyadicGeomRatio_pow_le hd N
            · exact mul_nonneg hCsh hsqrt_nonneg
    have hFbound : kernelHSNorm μ (timeIntegratedKernel F 0 s) ≤
        Cfar * Real.sqrt (T + 1) * Real.sqrt s := by
      calc kernelHSNorm μ (timeIntegratedKernel F 0 s)
          ≤ Cfar * s := hFnorm
        _ ≤ Cfar * (Real.sqrt (T + 1) * Real.sqrt s) :=
            mul_le_mul_of_nonneg_left hs_le hCfar
        _ = Cfar * Real.sqrt (T + 1) * Real.sqrt s := by ring
    calc kernelHSNorm μ (timeIntegratedKernel F 0 s) +
            ∑ j ∈ Finset.range N,
              kernelHSNorm μ (timeIntegratedKernel (S j) 0 s)
        ≤ Cfar * Real.sqrt (T + 1) * Real.sqrt s +
            Csh * Real.sqrt s * (1 - q)⁻¹ := add_le_add hFbound hsumBound
      _ = C * Real.sqrt s := by
          dsimp [C]
          ring
  have hconv_s := hconv s hs
  have hlimit := isHilbertSchmidtKernel_of_ae_tendsto
    (μ := μ)
    (K := timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s)
    (Kn := fun N => timeIntegratedKernel (shellPartialKernel F S N) 0 s)
    (B := C * Real.sqrt s)
    (mul_nonneg hC hsqrt_nonneg)
    (fun N => (isHilbertSchmidtKernel_shellPartialKernel
      (μ := μ) (F := F) (S := S) (s := s) (N := N)
      hFmem (fun j _ => (hShell j s hs).1) (hadd N s hs)).1)
    hSnorm_le
    hconv_s
  exact hlimit

/-- Helper: `α ≤ maxSubcriticalAlpha` implies `α < 2`. -/
lemma lt_two_of_le_maxSubcriticalAlpha {α : ℝ} (h : α ≤ maxSubcriticalAlpha) : α < 2 := by
  unfold maxSubcriticalAlpha at h
  linarith

/-- Frozen `A_t` closing term from a shell decomposition of the
time-integrated kernel. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_shell_decomposition
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (S : ℕ → ℝ → Phase → Phase → ℝ) (F : ℝ → Phase → Phase → ℝ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (S j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel (S j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ≤ Cfar * s)
    (hadd : ∀ N : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      Function.uncurry
          (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
        =ᵐ[((vlasovMeasure f 0).prod (vlasovMeasure f 0))]
          fun p : Phase × Phase =>
            timeIntegratedKernel F 0 s p.1 p.2 +
              ∑ j ∈ Finset.range N,
                timeIntegratedKernel (S j) 0 s p.1 p.2)
    (hconv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        Tendsto (fun N : ℕ =>
            timeIntegratedKernel (shellPartialKernel F S N) 0 s p.1 p.2) atTop
          (𝓝 (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s p.1 p.2))) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D ht
    (shellKernelBound_of_shell_decomposition D
      (lt_two_of_le_maxSubcriticalAlpha hαmax) ht S F hCsh hCfar
      hShell hFar hadd hconv)

/-- Frozen `sigma_sub_one` closing term from a shell decomposition of the
time-integrated kernel. -/
theorem sigma_sub_one_hilbertSchmidt_of_shell_decomposition
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (S : ℕ → ℝ → Phase → Phase → ℝ) (F : ℝ → Phase → Phase → ℝ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (S j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel (S j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ≤ Cfar * s)
    (hadd : ∀ N : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      Function.uncurry
          (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
        =ᵐ[((vlasovMeasure f 0).prod (vlasovMeasure f 0))]
          fun p : Phase × Phase =>
            timeIntegratedKernel F 0 s p.1 p.2 +
              ∑ j ∈ Finset.range N,
                timeIntegratedKernel (S j) 0 s p.1 p.2)
    (hconv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        Tendsto (fun N : ℕ =>
            timeIntegratedKernel (shellPartialKernel F S N) 0 s p.1 p.2) atTop
          (𝓝 (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s p.1 p.2))) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht
    (shellKernelBound_of_shell_decomposition D
      (lt_two_of_le_maxSubcriticalAlpha hαmax) ht S F hCsh hCfar
      hShell hFar hadd hconv)

end ShellKernelBoundAssembly

section FarFieldBound

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Uniform absolute bound of `kernelHSNorm` for a uniformly bounded kernel on
a probability space. -/
lemma farWeight_eq_zero_of_norm_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {h : Pos} (hh : ‖h‖ ≤ 1) : farWeight χ h = 0 := by
  simp [farWeight, hχ.eq_one ‖h‖ (norm_nonneg h) hh]

lemma continuousOn_farWeight_pos {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ContinuousOn (fun h : Pos => farWeight χ h) Set.univ := by
  have hχc : ContinuousOn χ (Set.Ici (0 : ℝ)) := hχ.contDiffOn.continuousOn
  have hnorm : ContinuousOn (fun h : Pos => ‖h‖) Set.univ := continuous_norm.continuousOn
  have h1 : ContinuousOn (fun h : Pos => χ ‖h‖) Set.univ :=
    hχc.comp hnorm (fun h _ => Set.mem_Ici.mpr (norm_nonneg h))
  have h2 : ContinuousOn (fun _ : Pos => (1 : ℝ)) Set.univ := continuousOn_const
  have h := h2.sub h1
  convert h using 1
  funext h
  simp [farWeight]

/-- Joint a.e. strong measurability of the smooth far cutoff weight. -/
lemma aeStronglyMeasurable_farWeight_joint
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a b : ℝ} (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        farWeight χ ((Φ q.1 0 q.2.1).1 - (Φ q.1 0 q.2.2).1))
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) :=
    (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S2 : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hframe.characteristics.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hΦzC : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S3 :=
    hΦC2.comp hproj1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hproj2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hΦz'C : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2) S3 :=
    hΦC2.comp hproj2 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hrelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        (Φ q.1 0 q.2.1).1 - (Φ q.1 0 q.2.2).1) S3 :=
    (continuous_fst.comp_continuousOn hΦzC).sub
      (continuous_fst.comp_continuousOn hΦz'C)
  have hwC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        farWeight χ ((Φ q.1 0 q.2.1).1 - (Φ q.1 0 q.2.2).1)) S3 :=
    (continuousOn_farWeight_pos hχ).comp hrelC (fun q _ => mem_univ _)
  have hAE_S3 : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        farWeight χ ((Φ q.1 0 q.2.1).1 - (Φ q.1 0 q.2.2).1)) (μ3.restrict S3) :=
    hwC.aemeasurable hS3meas
  have htarget : (volume.restrict (Set.uIoc a b)).prod ρ =
      μ3.restrict ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [μ3, ρ] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.uIoc a b))
  have hsub : ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    exact ⟨uIoc_subset_profileTimeInterval ha hb hq.1, mem_univ _⟩
  have hAE_target := hAE_S3.mono_measure (Measure.restrict_mono_set μ3 hsub)
  rw [← htarget] at hAE_target
  exact hAE_target.aestronglyMeasurable

/-- Joint a.e. strong measurability of the smooth far/centring kernel. -/
lemma aeStronglyMeasurable_pulledBackFarKernel_joint
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a b : ℝ} (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackFarKernel α f Φ χ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hw := aeStronglyMeasurable_farWeight_joint
    (α := α) (T := T) (f := f) (Φ := Φ) hframe hχ ha hb
  have hpull := aeStronglyMeasurable_pulledBackKernel_joint
    (α := α) (T := T) (f := f) hbase hα hframe ha hb
  have hfield := aeStronglyMeasurable_pulledBackFieldKernel_joint
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe ha hb
  have hraw : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackRawKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    have hsum := hpull.add hfield
    convert hsum using 1
    funext q
    have h := pulledBackKernel_eq_raw_sub_field (α := α) (f := f) (Φ := Φ)
      q.1 q.2.1 q.2.2
    simp only [Pi.add_apply]
    linarith
  have h := (hw.mul hraw).sub hfield
  convert h using 1
  funext q
  rfl

/-- Pointwise bound of the smooth far/centring kernel: on `|h| ≤ 1` the
cutoff vanishes, and on `|h| > 1` the Riesz kernel has norm at most one. -/
lemma norm_pulledBackFarKernel_le
    {B C : ℝ} (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (hB : ∀ r ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hC : ∀ r ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f r x‖ ≤ C)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (z z' : Phase) :
    ‖pulledBackFarKernel α f Φ χ r z z'‖ ≤ B * (1 + C) := by
  set h : Pos := (Φ r 0 z).1 - (Φ r 0 z').1 with hhdef
  have hψ : ‖velocityScore f r (Φ r 0 z)‖ ≤ B := hB r hr _
  have hE : ‖rieszField α f r (Φ r 0 z).1‖ ≤ C := hC r hr _
  have hprod : |farWeight χ h * pulledBackRawKernel α f Φ r z z'| ≤ B := by
    by_cases hsmall : ‖h‖ ≤ 1
    · rw [farWeight_eq_zero_of_norm_le_one hχ hsmall, zero_mul, abs_zero]
      exact hB0
    · have hgt : 1 < ‖h‖ := lt_of_not_ge hsmall
      have hne : h ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hgt
        norm_num at hgt
      have hKle : ‖rieszKernel α h‖ ≤ 1 := by
        rw [norm_rieszKernel α hne]
        exact Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by linarith [hα.pos])
      have hraw : ‖pulledBackRawKernel α f Φ r z z'‖ ≤ B := by
        unfold pulledBackRawKernel
        change ‖⟪velocityScore f r (Φ r 0 z), rieszKernel α h⟫_ℝ‖ ≤ B
        refine (norm_inner_le_norm _ _).trans ?_
        simpa only [mul_one] using mul_le_mul hψ hKle (norm_nonneg _) hB0
      calc |farWeight χ h * pulledBackRawKernel α f Φ r z z'|
          = |farWeight χ h| * |pulledBackRawKernel α f Φ r z z'| := abs_mul _ _
        _ ≤ 1 * ‖pulledBackRawKernel α f Φ r z z'‖ := by
            rw [← Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (abs_farWeight_le hχ h)
              (abs_nonneg (pulledBackRawKernel α f Φ r z z'))
        _ = ‖pulledBackRawKernel α f Φ r z z'‖ := one_mul _
        _ ≤ B := hraw
  have hfield : ‖pulledBackFieldKernel α f Φ r z z'‖ ≤ B * C := by
    unfold pulledBackFieldKernel
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hψ hE (norm_nonneg _) hB0)
  have hfar_eq : pulledBackFarKernel α f Φ χ r z z' =
      farWeight χ h * pulledBackRawKernel α f Φ r z z' -
        pulledBackFieldKernel α f Φ r z z' := rfl
  rw [hfar_eq, Real.norm_eq_abs]
  calc |farWeight χ h * pulledBackRawKernel α f Φ r z z' -
        pulledBackFieldKernel α f Φ r z z'|
      ≤ |farWeight χ h * pulledBackRawKernel α f Φ r z z'| +
        |pulledBackFieldKernel α f Φ r z z'| := abs_sub _ _
    _ ≤ B + B * C := by
        refine add_le_add hprod ?_
        rwa [Real.norm_eq_abs] at hfield
    _ = B * (1 + C) := by ring

/-- Strong measurability in the phase pair of the time-integrated smooth far
kernel. -/
lemma aeStronglyMeasurable_timeIntegrated_pulledBackFarKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s : ℝ} (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (Function.uncurry
        (timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  let ρ : Measure (Phase × Phase) :=
    (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let m : Measure ℝ := volume.restrict (Set.uIoc 0 s)
  have hjoint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackFarKernel α f Φ χ q.1 q.2.1 q.2.2) (m.prod ρ) :=
    aeStronglyMeasurable_pulledBackFarKernel_joint hbase hα hframe hχ h0 hs
  have hswap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ =>
        pulledBackFarKernel α f Φ χ q.2 q.1.1 q.1.2) (ρ.prod m) := by
    simpa [Function.comp_def] using hjoint.prod_swap
  have hint : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ t, pulledBackFarKernel α f Φ χ t p.1 p.2 ∂m) ρ := by
    simpa [Function.comp_def] using hswap.integral_prod_right'
  have hEq : Function.uncurry
        (timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s) =
      fun p : Phase × Phase =>
        ∫ t, pulledBackFarKernel α f Φ χ t p.1 p.2 ∂m := by
    funext p
    simp only [Function.uncurry, timeIntegratedKernel]
    rw [intervalIntegral.integral_of_le hs.1]
    change (∫ t in Set.Ioc 0 s, pulledBackFarKernel α f Φ χ t p.1 p.2 ∂volume) =
      ∫ t, pulledBackFarKernel α f Φ χ t p.1 p.2 ∂(volume.restrict (Set.uIoc 0 s))
    rw [Set.uIoc_of_le hs.1]
  rw [hEq]
  exact hint

/-- The smooth far/centring part of `ShellNorm`: its time-integrated kernel is
Hilbert--Schmidt with norm at most `C s` (constant from bounded score and
field). -/
theorem pulledBackFarKernel_timeIntegrated_bound
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s) ≤ C * s := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨C, hC0, hC⟩ := pr_field_bounded hbase.toC2
  refine ⟨B * (1 + C), by positivity, fun s hs => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, le_trans hs.2 ht.2⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have hAE := aeStronglyMeasurable_timeIntegrated_pulledBackFarKernel
    (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe hχ h0 hsp
  have hfarBound : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖pulledBackFarKernel α f Φ χ r z z'‖ ≤ B * (1 + C) :=
    fun r hr z z' => norm_pulledBackFarKernel_le hB0 hC0 hB hC hα hχ hr z z'
  have hsub := uIoc_subset_profileTimeInterval (T := T) (a := 0) (b := s) h0 hsp
  have hpt : ∀ z z' : Phase,
      |timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s z z'| ≤
        (B * (1 + C)) * s := by
    intro z z'
    haveI hfin_time : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
      constructor
      rw [Measure.restrict_apply_univ, Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top
    let M : ℝ := B * (1 + C)
    have hslice := aeStronglyMeasurable_slice_pulledBackFarKernel
      (α := α) (T := T) (f := f) (Φ := Φ) hbase hα hframe hχ z z' hsub
    have hint_abs_uIoc : Integrable (fun r : ℝ =>
        |pulledBackFarKernel α f Φ χ r z z'|) (volume.restrict (Set.uIoc 0 s)) := by
      have hnorm_meas : AEStronglyMeasurable
          (fun r : ℝ => ‖pulledBackFarKernel α f Φ χ r z z'‖)
          (volume.restrict (Set.uIoc 0 s)) := hslice.norm
      refine Integrable.of_bound hnorm_meas M ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      have h := hfarBound r (hsub hr) z z'
      simpa [Real.norm_eq_abs, abs_abs] using h
    have hint_abs : IntervalIntegrable
        (fun r : ℝ => |pulledBackFarKernel α f Φ χ r z z'|) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      rwa [Set.uIoc_of_le hs.1] at hint_abs_uIoc
    have hint_const : IntervalIntegrable (fun _ : ℝ => M) volume 0 s :=
      intervalIntegrable_const
    have hae_le : (fun r : ℝ => |pulledBackFarKernel α f Φ χ r z z'|)
        ≤ᵐ[volume.restrict (Set.Icc 0 s)] fun _ : ℝ => M := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      exact hfarBound r ⟨hr.1, le_trans hr.2 (le_trans hs.2 ht.2)⟩ z z'
    have hmono : (∫ r in (0 : ℝ)..s,
          |pulledBackFarKernel α f Φ χ r z z'|) ≤
        ∫ r in (0 : ℝ)..s, M :=
      intervalIntegral.integral_mono_ae_restrict
        (μ := volume) (f := fun r : ℝ => |pulledBackFarKernel α f Φ χ r z z'|)
        (g := fun _ : ℝ => M) hs.1 hint_abs hint_const hae_le
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := fun r : ℝ => pulledBackFarKernel α f Φ χ r z z') hs.1
    have hint_const_eval : (∫ r in (0 : ℝ)..s, M) = M * s := by
      rw [intervalIntegral.integral_const]
      simp
      ring
    calc |timeIntegratedKernel (pulledBackFarKernel α f Φ χ) 0 s z z'|
        = |∫ r in (0 : ℝ)..s, pulledBackFarKernel α f Φ χ r z z'| := rfl
      _ ≤ ∫ r in (0 : ℝ)..s, |pulledBackFarKernel α f Φ χ r z z'| := habs
      _ ≤ ∫ r in (0 : ℝ)..s, M := hmono
      _ = M * s := hint_const_eval
      _ = (B * (1 + C)) * s := rfl
  have hKmem := isHilbertSchmidtKernel_of_ae_abs_le
    (μ := vlasovMeasure f 0) (K := timeIntegratedKernel
      (pulledBackFarKernel α f Φ χ) 0 s) (M := (B * (1 + C)) * s)
    hAE hpt
  refine ⟨hKmem, ?_⟩
  exact kernelHSNorm_le_of_abs_le (μ := vlasovMeasure f 0)
    (mul_nonneg (by positivity) hs.1) hKmem hpt


end FarFieldBound

section ConcreteShellKernelBound

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- **`ShellKernelBound` from the two analytic shell estimates.** The
decomposition, a.e. convergence of the finite partial sums, and linearity of
the time integrals are all proved above, so the analytic bounds used next are the
Hilbert--Schmidt norm bounds for the smooth dyadic shells and for the
far/centring part (the outputs of `ShellTime`/`ShellNorm`). -/
theorem shellKernelBound_proof_of_shells_and_far
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackFarKernel α f D.Φ χ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackFarKernel α f D.Φ χ) 0 s) ≤ Cfar * s) :
    ShellKernelBound D t := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := lt_two_of_le_maxSubcriticalAlpha hαmax
  refine shellKernelBound_of_shell_decomposition D hα2 ht
    (pulledBackShellKernel α f D.Φ χ)
    (pulledBackFarKernel α f D.Φ χ)
    hCsh hCfar hShell hFar ?_ ?_
  · intro N s hs
    exact timeIntegratedKernel_shellPartial_pulledBack_ae
      hbase hα D.frame hχ ht hs N
  · intro s hs
    have h := tendsto_timeIntegratedKernel_pulledBackPartial
      hbase hα D.frame hχ ht hs
    simpa only [shellPartialKernel_pulledBack] using h

/-- **`ShellKernelBound` from the dyadic-shell estimate alone.** For the smooth
cutoff decomposition of TeX 383--455, the far/centring part is proved bounded
here (`pulledBackFarKernel_timeIntegrated_bound`), so the only remaining
analytic input is the dyadic-shell Hilbert--Schmidt bound `hShell`. -/
theorem shellKernelBound_proof
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Csh : ℝ} (hCsh : 0 ≤ Csh)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j) :
    ShellKernelBound D t := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  obtain ⟨Cfar, hCfar0, hFar⟩ :=
    pulledBackFarKernel_timeIntegrated_bound
      (α := α) (T := T) (f := f) (Φ := D.Φ) hbase hα D.frame hχ ht
  exact shellKernelBound_proof_of_shells_and_far hα1 hαmax hbase D ht hχ
    hCsh hCfar0 hShell hFar

/-- Frozen `A_t` closing term from the smooth dyadic-shell estimate alone
(the far/centring part is discharged internally). -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_shellNorm
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Csh : ℝ} (hCsh : 0 ≤ Csh)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D ht
    (shellKernelBound_proof hα1 hαmax hbase D ht hχ hCsh hShell)

/-- Frozen `sigma_sub_one` closing term from the smooth dyadic-shell estimate
alone. -/
theorem sigma_sub_one_hilbertSchmidt_of_shellNorm
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ)
    (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Csh : ℝ} (hCsh : 0 ≤ Csh)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht
    (shellKernelBound_proof hα1 hαmax hbase D ht hχ hCsh hShell)

/-- Frozen `A_t` closing term with only the analytic shell estimates as
inputs (no manual joint-integrability, no manual time-integration linearity,
no manual convergence hypothesis). -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_shellBounds
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackFarKernel α f D.Φ χ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackFarKernel α f D.Φ χ) 0 s) ≤ Cfar * s) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D ht
    (shellKernelBound_proof_of_shells_and_far hα1 hαmax hbase D ht hχ hCsh hCfar hShell hFar)

/-- Frozen `sigma_sub_one` closing term with only the analytic shell estimates
as inputs. -/
theorem sigma_sub_one_hilbertSchmidt_of_shellBounds
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ)
    (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackShellKernel α f D.Φ χ j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackFarKernel α f D.Φ χ) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackFarKernel α f D.Φ χ) 0 s) ≤ Cfar * s) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht
    (shellKernelBound_proof_of_shells_and_far hα1 hαmax hbase D ht hχ hCsh hCfar hShell hFar)

end ConcreteShellKernelBound


section PointwiseShellDecomposition

variable {μ : Measure Phase}

/-- A.e. strong measurability of a finite partial sum slice from the slices of
its components. -/
lemma aeStronglyMeasurable_slice_shellPartialKernel
    {F : ℝ → Phase → Phase → ℝ} {S : ℕ → ℝ → Phase → Phase → ℝ}
    {a b : ℝ}
    (hF : ∀ z z' : Phase,
      AEStronglyMeasurable (fun r : ℝ => F r z z')
        (volume.restrict (Set.uIoc a b)))
    (hS : ∀ (j : ℕ) (z z' : Phase),
      AEStronglyMeasurable (fun r : ℝ => S j r z z')
        (volume.restrict (Set.uIoc a b)))
    (N : ℕ) (z z' : Phase) :
    AEStronglyMeasurable
      (fun r : ℝ => shellPartialKernel F S N r z z')
      (volume.restrict (Set.uIoc a b)) := by
  induction N with
  | zero =>
      simpa [shellPartialKernel] using hF z z'
  | succ N ih =>
      have hstep : (fun r : ℝ => shellPartialKernel F S (N + 1) r z z') =
          (fun r : ℝ => shellPartialKernel F S N r z z') +
            (fun r : ℝ => S N r z z') := by
        funext r
        simp only [shellPartialKernel, Finset.sum_range_succ, Pi.add_apply]
        ring
      rw [hstep]
      exact ih.add (hS N z z')

/-- **Pointwise shell decomposition to `ShellKernelBound`.** Any decomposition
`pulledBackKernel = F + ∑_j S_j` (pointwise in time and phase) whose finite
partial sums are uniformly dominated by an integrable majorant `G`, and whose
time-integrated far part and shells satisfy the `ShellNorm` bounds, yields
`ShellKernelBound D t`. This covers in particular the disjoint indicator
shells of `ShellNorm`/`ShellNormFar`. -/
theorem shellKernelBound_of_pointwise_shell_decomposition
    {α T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedData α T f)
    (hα2 : α < 2) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (S : ℕ → ℝ → Phase → Phase → ℝ) (F : ℝ → Phase → Phase → ℝ)
    (G : ℝ → Phase → Phase → ℝ)
    {Csh Cfar : ℝ} (hCsh : 0 ≤ Csh) (hCfar : 0 ≤ Cfar)
    (hShell : ∀ j, ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (S j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel (S j) 0 s) ≤
          Csh * Real.sqrt s * (dyadicGeomRatio (2 - α)) ^ j)
    (hFar : ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0) (timeIntegratedKernel F 0 s) ≤ Cfar * s)
    (hGint : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun q : ℝ × (Phase × Phase) => G q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.uIoc (0 : ℝ) s)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))))
    (hmeasF : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ z z' : Phase,
      AEStronglyMeasurable (fun r : ℝ => F r z z')
        (volume.restrict (Set.uIoc (0 : ℝ) s)))
    (hmeasS : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ j : ℕ, ∀ z z' : Phase,
      AEStronglyMeasurable (fun r : ℝ => S j r z z')
        (volume.restrict (Set.uIoc (0 : ℝ) s)))
    (hboundF : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ r z z',
      ‖F r z z'‖ ≤ G r z z')
    (hboundS : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ j : ℕ, ∀ r z z',
      ‖S j r z z'‖ ≤ G r z z')
    (hboundP : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ N : ℕ, ∀ r z z',
      ‖shellPartialKernel F S N r z z'‖ ≤ G r z z')
    (hpoint : ∀ r z z',
      Tendsto (fun N : ℕ => shellPartialKernel F S N r z z') atTop
        (𝓝 (pulledBackKernel α f D.Φ r z z'))) :
    ShellKernelBound D t := by
  have hconv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        Tendsto (fun N : ℕ =>
            timeIntegratedKernel (shellPartialKernel F S N) 0 s p.1 p.2) atTop
          (𝓝 (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s p.1 p.2)) := by
    intro s hs
    exact tendsto_timeIntegratedKernel_ae_of_dominated
      (μ := vlasovMeasure f 0)
      (K := fun N => shellPartialKernel F S N)
      (L := fun r z z' => pulledBackKernel α f D.Φ r z z')
      hs.1 G (hGint s hs)
      (fun N z z' => aeStronglyMeasurable_slice_shellPartialKernel
        (hmeasF s hs) (hmeasS s hs) N z z')
      (fun N z z' r => hboundP s hs N r z z')
      (fun z z' r => hpoint r z z')
  have hadd : ∀ N : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      Function.uncurry
          (timeIntegratedKernel (shellPartialKernel F S N) 0 s)
        =ᵐ[((vlasovMeasure f 0).prod (vlasovMeasure f 0))]
          fun p : Phase × Phase =>
            timeIntegratedKernel F 0 s p.1 p.2 +
              ∑ j ∈ Finset.range N,
                timeIntegratedKernel (S j) 0 s p.1 p.2 := by
    intro N s hs
    let K : Option (Fin N) → ℝ → Phase → Phase → ℝ := fun o =>
      o.elim F (fun j => S j.val)
    have hkernel_eq : shellPartialKernel F S N =
        fun r z z' => ∑ o : Option (Fin N), K o r z z' := by
      funext r z z'
      simp only [shellPartialKernel]
      rw [Fintype.sum_option]
      simp only [K, Option.elim]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => S j r z z') N]
    have hmeas : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))),
        ∀ z z' : Phase, AEStronglyMeasurable (fun r => K o r z z')
          (volume.restrict (Set.uIoc (0 : ℝ) s)) := by
      intro o _ z z'
      cases o with
      | none => exact hmeasF s hs z z'
      | some j => exact hmeasS s hs j.val z z'
    have hbound : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))),
        ∀ z z' : Phase, ∀ r : ℝ, ‖K o r z z'‖ ≤ G r z z' := by
      intro o _ z z' r
      cases o with
      | none => exact hboundF s hs r z z'
      | some j => exact hboundS s hs j.val r z z'
    have hae := timeIntegratedKernel_finset_sum_ae
      (μ := vlasovMeasure f 0) (s := (Finset.univ : Finset (Option (Fin N))))
      K hs.1 G (hGint s hs) hmeas hbound
    filter_upwards [hae] with p hp
    simp only [Function.uncurry]
    rw [hkernel_eq, hp, Fintype.sum_option]
    simp only [K, Option.elim]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => timeIntegratedKernel (S j) 0 s p.1 p.2) N]
  exact shellKernelBound_of_shell_decomposition D hα2 ht S F hCsh hCfar
    hShell hFar hadd hconv

end PointwiseShellDecomposition



end RieszChaos.ProofsB
