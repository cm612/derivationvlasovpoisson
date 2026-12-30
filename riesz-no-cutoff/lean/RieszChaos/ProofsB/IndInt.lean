module

public import RieszChaos.ProofsB.IndIntDeriv

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-!
# Second conjunct of `MicroIntegrable` for the clamped shell average (`IndInt`)

For the clamped pair average `P = mshPClamp T h β Φ` with the shell kernel `β`, the transport
derivative equals (by `eq:lag`, `msh_shell_lag`) the free drift average plus the force sum
`N⁻¹ Σ_{i<j} micForcePair`, on collision-free configurations.  The three pieces are integrable
under the product law, with constants depending on `N, r, h, s`.  The integrability of
`|K(x_i - x_j)|` under the product law is a hypothesis `hKi`, and the backward Jacobian bound
of the two-time flow is a hypothesis `hM'`.
-/

/-- Uniform bound of the triangular drift `micTriDrift` for a bounded kernel. -/
lemma ind_drift_bound {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hr : 0 < r) (hh : 0 < h) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase,
      |micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s z z'| ≤ 2 * C := by
  have hT : 0 < T := hbase.hT
  obtain ⟨C, hC0, hC⟩ := msh_shell_bounded hα hbase hχ hr
  refine ⟨C, hC0, fun z z' => ?_⟩
  have hX : |∫ u in (0 : ℝ)..h, shellSymmetrisedKernel α χ r f (micClamp T (s + u))
      (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| ≤ C * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
      (C := C) (f := fun u => shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      (fun u _ => by
        rw [Real.norm_eq_abs]
        exact hC _ (micClamp_mem hT _) _ _)
    rw [sub_zero, abs_of_pos hh, Real.norm_eq_abs] at this
    exact this
  have hβs : |shellSymmetrisedKernel α χ r f s z z'| ≤ C := hC s hs z z'
  unfold micTriDrift
  have hh' : 0 < h⁻¹ := inv_pos.mpr hh
  calc |h⁻¹ * (∫ u in (0 : ℝ)..h, shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')) -
        shellSymmetrisedKernel α χ r f s z z'|
      ≤ |h⁻¹ * (∫ u in (0 : ℝ)..h, shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))| +
        |shellSymmetrisedKernel α χ r f s z z'| := abs_sub _ _
    _ = h⁻¹ * |∫ u in (0 : ℝ)..h, shellSymmetrisedKernel α χ r f (micClamp T (s + u))
        (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| +
        |shellSymmetrisedKernel α χ r f s z z'| := by
          rw [abs_mul, abs_of_pos hh']
    _ ≤ h⁻¹ * (C * h) + C :=
          add_le_add (mul_le_mul_of_nonneg_left hX hh'.le) hβs
    _ = 2 * C := by field_simp; ring


/-- The clamped observable and the unclamped one have the same transport derivative at `s ∈ I`. -/
lemma ind_transport_clamp_eq {N : ℕ} {T h s : ℝ} {S : ℝ → Config N → Config N}
    {β : ℝ → Phase → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hs : s ∈ profileTimeInterval T)
    (Z : Config N) :
    particleTransportDerivative T S (mshPClamp (N := N) T h β Φ) s Z =
      particleTransportDerivative T S (fun r W => pairKernelAverage (micTriKernel T h β Φ r) W) s Z := by
  unfold particleTransportDerivative
  apply derivWithin_congr
  · intro t ht
    simp only [mshPClamp, micClamp_of_mem ht]
  · simp only [mshPClamp, micClamp_of_mem hs]

/-- A pair average with a bounded continuous kernel is integrable under any finite measure. -/
lemma ind_pairAvg_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (P : Phase → Phase → ℝ) (hPm : Continuous (fun q : Phase × Phase => P q.1 q.2))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ z z' : Phase, |P z z'| ≤ c) :
    Integrable (fun Z : Config N => pairKernelAverage P Z) μ := by
  refine Integrable.of_bound (ind_pairAvg_measurable P hPm).aestronglyMeasurable
    ((N : ℝ) * c) (Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs]
  unfold pairKernelAverage
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hcell : ∀ i j : Fin N, |if i < j then P (Z i) (Z j) else 0| ≤ c := by
    intro i j
    split_ifs
    · exact hc _ _
    · simpa using hc0
  have hb : |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤
      (N : ℝ) * ((N : ℝ) * c) := by
    calc |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
        ≤ ∑ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, c :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => hcell i j)
      _ = (N : ℝ) * ((N : ℝ) * c) := by
          simp [Finset.sum_const, Finset.card_univ]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = (N : ℝ) * c := by
        by_cases hN : (N : ℝ) = 0
        · simp [hN]
        · field_simp

/-- Application of a measurable family of continuous linear forms to a measurable vector. -/
lemma ind_clm_apply_measurable {X : Type*} [MeasurableSpace X]
    {L : X → (Phase × Phase →L[ℝ] ℝ)} {v : X → Phase × Phase}
    (hL : Measurable L) (hv : Measurable v) : Measurable (fun x => L x (v x)) := by
  have hev : Continuous (fun p : (Phase × Phase →L[ℝ] ℝ) × (Phase × Phase) => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  exact hev.measurable.comp (hL.prodMk hv)

/-- **IndInt.** For the clamped shell pair average, the second conjunct of `MicroIntegrable`
holds at fixed `N, r, h, s`: the transport derivative plus `B_N(Q_s)` is integrable under the
product law. Hypotheses: the backward Jacobian bound `hM'` of the two-time flow, and the
integrability `hKi` of `|K(x_i - x_k)|` under `G_s` for `i ≠ k` (a separate estimate), and the
integrability `hQ` of the pair average of the kernel `Q_s` (the `b`-term). -/
theorem ind_int_mshPClamp {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} {χ : ℝ → ℝ} {s : ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h)
    (hs : s ∈ profileTimeInterval T)
    (hM' : ∃ M' : ℝ, ∀ t ∈ profileTimeInterval T, ∀ a : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) a‖ ≤ M')
    (hKi : ∀ i k : Fin N, i ≠ k →
      Integrable (fun Z : Config N => ‖rieszKernel α (position (Z i) - position (Z k))‖)
        (productLaw f s N))
    (Q : ℝ → Phase → Phase → ℝ)
    (hQ : Integrable (fun Z : Config N => pairKernelAverage (Q s) Z) (productLaw f s N)) :
    Integrable (fun Z : Config N =>
      particleTransportDerivative T S (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ) s Z
        + pairKernelAverage (Q s) Z) (productLaw f s N) := by
  have hT : 0 < T := hbase.hT
  obtain ⟨M', hM'⟩ := hM'
  obtain ⟨M, hM0, hM⟩ := rk_flow_fderiv_bound hbase hframe
  obtain ⟨CD, hCD0, hCD⟩ := ind_micTri_fderiv_le hα hbase hframe hχ hr hh hM hM'
  obtain ⟨CB, hCB0, hCB⟩ := ind_drift_bound hα hbase hχ hr hh hs
  obtain ⟨B, hB0, hB⟩ := hbase.field_boundedLipschitz.bounded
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) w :=
    fun t ht w => msh_shell_differentiableAt hα hbase hχ hr ht w
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hr
  have hGd : Differentiable ℝ (fun q : Phase × Phase =>
      micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s q.1 q.2) :=
    fun w => msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hs w
  haveI hpl : IsProbabilityMeasure (productLaw f s N) :=
    isProbabilityMeasure_productLaw (hbase.isProbabilityMeasure_vlasovMeasure hframe hs)
  have hdrC : Continuous (fun q : Phase × Phase =>
      micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s q.1 q.2) :=
    ind_slice_continuous (G := fun w : ℝ × Phase × Phase =>
      micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ w.1 w.2.1 w.2.2)
      (msh_micTriDrift_continuousOn hT hframe hβc) hs
  have hFc : ∀ i j : Fin N, Continuous (fun Z : Config N =>
      fderiv ℝ (fun q : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s
        q.1 q.2) (Z i, Z j)) := by
    intro i j
    have hsl : Continuous (fun q : Phase × Phase =>
        fderiv ℝ (fun q' : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s
          q'.1 q'.2) q) :=
      ind_slice_continuous (G := fun w : ℝ × Phase × Phase =>
        fderiv ℝ (fun q' : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ
          w.1 q'.1 q'.2) w.2) (msh_micTri_fderiv_continuousOn hT hframe hh hβc hβd hβpg) hs
    have hpair : Continuous (fun Z : Config N => ((Z i, Z j) : Phase × Phase)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact hsl.comp hpair
  have hΔm : ∀ i : Fin N, Measurable (fun Z : Config N =>
      rieszAcceleration α Z i - rieszField α f s (position (Z i))) :=
    fun i => ind_force_measurable hα hbase hs i
  have hmeasF : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ) s Z i j) := by
    intro i j
    have hfun : (fun Z : Config N => micForcePair α f (micTriKernel T h
        (shellSymmetrisedKernel α χ r f) Φ) s Z i j) = fun Z : Config N =>
        fderiv ℝ (fun q : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s
          q.1 q.2) (Z i, Z j) ((0, rieszAcceleration α Z i - rieszField α f s (position (Z i))), 0)
        + fderiv ℝ (fun q : Phase × Phase => micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s
          q.1 q.2) (Z i, Z j) ((0 : Phase), (0, rieszAcceleration α Z j - rieszField α f s
            (position (Z j)))) :=
      funext fun Z => ind_micForcePair_eq α f _ s Z i j hGd
    rw [hfun]
    have v1 : Measurable (fun Z : Config N =>
        (((0 : Pos), rieszAcceleration α Z i - rieszField α f s (position (Z i))), (0 : Phase))) :=
      ((measurable_const.prodMk (hΔm i))).prodMk measurable_const
    have v2 : Measurable (fun Z : Config N =>
        ((0 : Phase), ((0 : Pos), rieszAcceleration α Z j - rieszField α f s (position (Z j))))) :=
      measurable_const.prodMk ((measurable_const.prodMk (hΔm j)))
    exact (ind_clm_apply_measurable (hFc i j).measurable v1).add
      (ind_clm_apply_measurable (hFc i j).measurable v2)
  have hΔint : ∀ i : Fin N, Integrable (fun Z : Config N =>
      ‖rieszAcceleration α Z i - rieszField α f s (position (Z i))‖) (productLaw f s N) := by
    intro i
    have hsum : Integrable (fun Z : Config N => ∑ k ∈ Finset.univ.erase i,
        ‖rieszKernel α (position (Z i) - position (Z k))‖) (productLaw f s N) :=
      integrable_finsetSum _ (fun k hk => hKi i k (Finset.ne_of_mem_erase hk).symm)
    refine Integrable.mono' ((hsum.const_mul ((N : ℝ)⁻¹)).add (integrable_const B))
      (hΔm i).norm.aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have ha : ‖rieszAcceleration α Z i‖ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
        ‖rieszKernel α (position (Z i) - position (Z k))‖ := by
      unfold rieszAcceleration
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg _))
    calc ‖rieszAcceleration α Z i - rieszField α f s (position (Z i))‖
        ≤ ‖rieszAcceleration α Z i‖ + ‖rieszField α f s (position (Z i))‖ := norm_sub_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
            ‖rieszKernel α (position (Z i) - position (Z k))‖ + B :=
          add_le_add ha (hB s hs (Z i))
  have hFint : ∀ i j : Fin N, Integrable (fun Z : Config N =>
      if i < j then micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ) s Z i j
        else 0) (productLaw f s N) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true]
      refine Integrable.mono' (((hΔint i).add (hΔint j)).const_mul CD)
        (hmeasF i j).aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
      exact ind_micForcePair_bound α f (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ) s Z
        i j hGd (hCD s hs)
    · simp only [hij, if_false]
      exact integrable_zero _ _ _
  have hsumF : Integrable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      (if i < j then micForcePair α f (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ) s Z i j
        else 0)) (productLaw f s N) :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hFint i j))).const_mul _
  have hdr : Integrable (fun Z : Config N =>
      pairKernelAverage (micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s) Z)
      (productLaw f s N) :=
    ind_pairAvg_integrable _ hdrC (by linarith) (fun z z' => hCB z z')
  have hg := (hdr.add hsumF).add hQ
  have hfs : Measurable (f s) := (hbase.schwartz.contDiff s hs).continuous.measurable
  have hnull : productLaw f s N (collisionSet N) = 0 := productMeasure_collisionSet_eq_zero hfs N
  have hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ
    by_contra h
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr h)
  refine hg.congr ?_
  filter_upwards [hae] with Z hZ
  simp only [Pi.add_apply]
  rw [ind_transport_clamp_eq hs Z, (msh_shell_lag hα hbase hframe hh χ hχ r hr hS).2 hs hZ]

end RieszChaos.ProofsB
