module

public import RieszChaos.Estimates.MicroDefs
public import RieszChaos.ProofsB.TailLocalization
public import RieszChaos.ProofsB.IndGTel

@[expose] public section

/-!
# IndG closure properties of finite sums of corrections

Abstract (observable-level) closure statements for finite sums `Σ_{k<n} P_k` of
corrections: smooth symmetric correction, transport derivative of a sum, almost sure
collision-freeness under the product law, micro-integrability and `L¹` bounds of the
residual, and the sup norm. Nothing here unfolds the shell operators.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- A sum of two smooth symmetric corrections is one. -/
theorem indg_ssc_add {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    {P Q : ConfigObservable N} (hP : SmoothSymmetricCorrection T S P)
    (hQ : SmoothSymmetricCorrection T S Q) :
    SmoothSymmetricCorrection T S (fun r Z => P r Z + Q r Z) := by
  obtain ⟨⟨hm1, ⟨C1, hC1, hb1⟩, ht1⟩, hs1, hsym1⟩ := hP
  obtain ⟨⟨hm2, ⟨C2, hC2, hb2⟩, ht2⟩, hs2, hsym2⟩ := hQ
  refine ⟨⟨?_, ⟨C1 + C2, by linarith, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact hm1.add hm2
  · intro s hs Z
    calc |P s Z + Q s Z| ≤ |P s Z| + |Q s Z| := abs_add_le _ _
      _ ≤ C1 + C2 := add_le_add (hb1 s hs Z) (hb2 s hs Z)
  · intro s hs Z hZ
    exact (ht1 s hs Z hZ).add (ht2 s hs Z hZ)
  · exact ContDiffOn.add hs1 hs2
  · intro s σ Z
    simp only [hsym1, hsym2]

/-- A finite sum of smooth symmetric corrections is one. -/
theorem indg_ssc_sum {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N} (n : ℕ)
    (P : ℕ → ConfigObservable N) (hP : ∀ k < n, SmoothSymmetricCorrection T S (P k)) :
    SmoothSymmetricCorrection T S (fun r Z => ∑ k ∈ Finset.range n, P k r Z) := by
  induction n with
  | zero => simpa using zero_smoothSymmetricCorrection T S
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact indg_ssc_add (ih fun k hk => hP k (by omega)) (hP n (by omega))

/-- Transport derivative of a finite sum of observables is the sum of the transport
derivatives, at every collision-free configuration. -/
theorem indg_particleDeriv_sum {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N} (n : ℕ)
    (P : ℕ → ConfigObservable N) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {Z : Config N} (hZ : IsCollisionFree Z)
    (hP : ∀ k < n, TransportDifferentiable T S (P k)) :
    particleTransportDerivative T S (fun r Z => ∑ k ∈ Finset.range n, P k r Z) s Z =
      ∑ k ∈ Finset.range n, particleTransportDerivative T S (P k) s Z := by
  unfold particleTransportDerivative
  have hfun : (fun t : ℝ => ∑ k ∈ Finset.range n, P k t (S (t - s) Z)) =
      ∑ k ∈ Finset.range n, (fun t : ℝ => P k t (S (t - s) Z)) := by
    funext t
    simp [Finset.sum_apply]
  show derivWithin (fun t : ℝ => ∑ k ∈ Finset.range n, P k t (S (t - s) Z))
      (profileTimeInterval T) s = _
  rw [hfun, derivWithin_sum]
  intro k hk
  exact hP k (Finset.mem_range.mp hk) s hs Z hZ

/-- Almost every configuration under the product law is collision-free. -/
theorem indg_ae_collisionFree {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
  have hfs : Measurable (f s) := (hbase.schwartz.contDiff s hs).continuous.measurable
  have hnull : productLaw f s N (collisionSet N) = 0 :=
    productMeasure_collisionSet_eq_zero hfs N
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ
  by_contra h
  exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr h)

/-- Micro-integrability of a finite sum of corrections, with the summed pair kernel. -/
theorem indg_micro_sum {N : ℕ} {T s : ℝ} {f : ℝ → Phase → ℝ} {S : ℝ → Config N → Config N}
    (n : ℕ) (P : ℕ → ConfigObservable N) (β : ℕ → ℝ → Phase → Phase → ℝ)
    (q : ℝ → Phase → Phase → ℝ) (hs : s ∈ profileTimeInterval T)
    (hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z)
    (hP : ∀ k < n, TransportDifferentiable T S (P k))
    (hMI : ∀ k < n, MicroIntegrable T f S (P k) (β k) s)
    (hq : Integrable (fun Z : Config N => pairKernelAverage (q s) Z) (productLaw f s N)) :
    MicroIntegrable T f S (fun r Z => ∑ k ∈ Finset.range n, P k r Z)
      (fun r z z' => ∑ k ∈ Finset.range n, β k r z z' + q r z z') s := by
  refine ⟨?_, ?_⟩
  · exact integrable_finsetSum _ (fun k hk => (hMI k (Finset.mem_range.mp hk)).1)
  · have hint : Integrable (fun Z : Config N => ∑ k ∈ Finset.range n,
        (particleTransportDerivative T S (P k) s Z + pairKernelAverage (β k s) Z))
        (productLaw f s N) :=
      integrable_finsetSum _ (fun k hk => (hMI k (Finset.mem_range.mp hk)).2)
    refine (hint.add hq).congr ?_
    filter_upwards [hae] with Z hZ
    have h2 : pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z' + q s z z') Z =
        ∑ k ∈ Finset.range n, pairKernelAverage (β k s) Z + pairKernelAverage (q s) Z := by
      rw [indg_pairAvg_add, indg_pairAvg_sum]
    simp only [Pi.add_apply]
    rw [indg_particleDeriv_sum n P hs hZ hP, h2, Finset.sum_add_distrib]
    ring

/-- `L¹` bound for the residual of a finite sum of corrections. -/
theorem indg_L1_sum {N : ℕ} {T s : ℝ} {f : ℝ → Phase → ℝ} {S : ℝ → Config N → Config N}
    (n : ℕ) (P : ℕ → ConfigObservable N) (β : ℕ → ℝ → Phase → Phase → ℝ)
    (q : ℝ → Phase → Phase → ℝ) (hs : s ∈ profileTimeInterval T)
    (hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z)
    (hP : ∀ k < n, TransportDifferentiable T S (P k))
    (hMI : ∀ k < n, MicroIntegrable T f S (P k) (β k) s)
    (hq : Integrable (fun Z : Config N => pairKernelAverage (q s) Z) (productLaw f s N))
    (e : ℕ → ℝ)
    (he : ∀ k < n, configL1Norm f s (fun Z : Config N =>
      particleTransportDerivative T S (P k) s Z + pairKernelAverage (β k s) Z) ≤ e k)
    (Y : ℝ) (hY : configL1Norm f s (fun Z : Config N => pairKernelAverage (q s) Z) ≤ Y) :
    configL1Norm f s (fun Z : Config N =>
      particleTransportDerivative T S (fun r Z => ∑ k ∈ Finset.range n, P k r Z) s Z +
        pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z' + q s z z') Z) ≤
      (∑ k ∈ Finset.range n, e k) + Y := by
  have hA : ∀ k ∈ Finset.range n, Integrable (fun Z : Config N =>
      |particleTransportDerivative T S (P k) s Z + pairKernelAverage (β k s) Z|)
      (productLaw f s N) := fun k hk => ((hMI k (Finset.mem_range.mp hk)).2).abs
  have hint : Integrable (fun Z : Config N => ∑ k ∈ Finset.range n,
      |particleTransportDerivative T S (P k) s Z + pairKernelAverage (β k s) Z|)
      (productLaw f s N) := integrable_finsetSum _ hA
  have hB : Integrable (fun Z : Config N => |pairKernelAverage (q s) Z|)
      (productLaw f s N) := hq.abs
  have hpt : ∀ᵐ Z ∂(productLaw f s N),
      |particleTransportDerivative T S (fun r Z => ∑ k ∈ Finset.range n, P k r Z) s Z +
        pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z' + q s z z') Z| ≤
      (∑ k ∈ Finset.range n, |particleTransportDerivative T S (P k) s Z +
          pairKernelAverage (β k s) Z|) + |pairKernelAverage (q s) Z| := by
    filter_upwards [hae] with Z hZ
    have h2 : pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z' + q s z z') Z =
        ∑ k ∈ Finset.range n, pairKernelAverage (β k s) Z + pairKernelAverage (q s) Z := by
      rw [indg_pairAvg_add, indg_pairAvg_sum]
    rw [indg_particleDeriv_sum n P hs hZ hP, h2]
    have key : (∑ k ∈ Finset.range n, particleTransportDerivative T S (P k) s Z) +
        (∑ k ∈ Finset.range n, pairKernelAverage (β k s) Z + pairKernelAverage (q s) Z) =
        (∑ k ∈ Finset.range n, (particleTransportDerivative T S (P k) s Z +
          pairKernelAverage (β k s) Z)) + pairKernelAverage (q s) Z := by
      rw [Finset.sum_add_distrib]
      ring
    rw [key]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  calc configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S (fun r Z => ∑ k ∈ Finset.range n, P k r Z) s Z +
          pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z' + q s z z') Z)
      = ∫ Z : Config N, |particleTransportDerivative T S (fun r Z => ∑ k ∈ Finset.range n, P k r Z) s Z +
          pairKernelAverage (fun z z' => ∑ k ∈ Finset.range n, β k s z z' + q s z z') Z|
          ∂(productLaw f s N) := rfl
    _ ≤ ∫ Z : Config N, ((∑ k ∈ Finset.range n, |particleTransportDerivative T S (P k) s Z +
          pairKernelAverage (β k s) Z|) + |pairKernelAverage (q s) Z|) ∂(productLaw f s N) :=
        integral_mono_of_nonneg (Eventually.of_forall fun Z => abs_nonneg _)
          (hint.add hB) hpt
    _ = (∑ k ∈ Finset.range n, ∫ Z : Config N, |particleTransportDerivative T S (P k) s Z +
          pairKernelAverage (β k s) Z| ∂(productLaw f s N)) +
          ∫ Z : Config N, |pairKernelAverage (q s) Z| ∂(productLaw f s N) := by
        rw [integral_add hint hB, integral_finsetSum _ hA]
    _ ≤ (∑ k ∈ Finset.range n, e k) + Y :=
        add_le_add (Finset.sum_le_sum fun k hk => he k (Finset.mem_range.mp hk)) hY

/-- The sup norm of a finite sum is at most the sum of the bounds. -/
theorem indg_supNorm_sum {N : ℕ} (n : ℕ) (P : ℕ → Config N → ℝ) (B : ℕ → ℝ)
    (hB : ∀ k < n, ∀ Z : Config N, |P k Z| ≤ B k) :
    configSupNorm (fun Z : Config N => ∑ k ∈ Finset.range n, P k Z) ≤
      ∑ k ∈ Finset.range n, B k := by
  unfold configSupNorm
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Z, rfl⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k hk => hB k (Finset.mem_range.mp hk) Z)

/-- Micro-integrability is invariant under pointwise change of the kernel at time `s`. -/
theorem indg_microIntegrable_congr {N : ℕ} {T s : ℝ} {f : ℝ → Phase → ℝ}
    {S : ℝ → Config N → Config N} {P : ConfigObservable N}
    {Q Q' : ℝ → Phase → Phase → ℝ} (h : ∀ z z', Q s z z' = Q' s z z')
    (hM : MicroIntegrable T f S P Q s) : MicroIntegrable T f S P Q' s := by
  have hQ : Q s = Q' s := funext fun z => funext fun z' => h z z'
  unfold MicroIntegrable at hM ⊢
  rw [hQ] at hM
  exact hM

end RieszChaos.ProofsB
