module
public import RepulsiveChaos.Stress.Rest.Removable.RemovalMeas
public import RepulsiveChaos.Stress.Rest.Growing.Remainder

/-! # Removable work: nominal removed-value budget by exchange of sums (blueprint `R5`, nominal form).

For each bump `α` and label `i` present at the removal time, the removal identity
(`removal_pair_identity`) writes the value of bump `α` at `i` as its entry value plus the integral of the
velocity derivative of the bump along the free flow. Summing over `(α, i)` and exchanging the sums turns the
integrand into the velocity gradient of the nominal majorant paired with the acceleration of each label. The
internal part of the acceleration pairs into the signed growing work, and the exterior part is bounded by
`2 Cpk` times the growing exterior integrand. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- The velocity derivative of one bump along the free flow of one label. -/
noncomputable def bumpVelD {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n) (b : RemovableBumps)
    (α : Fin b.m) (i : Fin n) (t : ℝ) : ℝ :=
  fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - b.center α)) (a.v t i)
    (dimAccel p a t i)

/-- Pair integrand of the nominal signed growing work: the pair sum of the velocity-gradient differences. -/
noncomputable def nomPairTerm {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n))
    (b : RemovableBumps) (t : ℝ) : ℝ :=
  ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
    inner ℝ (relN a t i j) (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i) -
      velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j))

/-- Full integrand of the nominal removed value after the exchange of sums. -/
noncomputable def nomIntegrand {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n))
    (b : RemovableBumps) (t : ℝ) : ℝ :=
  ∑ i ∈ m t, inner ℝ (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i)) (dimAccel p a t i)

/-- Exterior part of the nominal integrand: velocity gradients paired with the exterior accelerations. -/
noncomputable def nomGap {n : ℕ} (Tn : ℝ) (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n))
    (b : RemovableBumps) (t : ℝ) : ℝ :=
  ∑ i ∈ m t, inner ℝ (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
    (dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j)

/-- Integrand of the growing exterior, as in `growingExterior`. -/
noncomputable def nomExtNorm {n : ℕ} (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (t : ℝ) : ℝ :=
  ∑ i ∈ m t, ‖dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j‖

theorem relR_comm' {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : relR a t i j = relR a t j i := by
  unfold relR relX
  exact norm_sub_rev _ _

theorem relN_neg' {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : relN a t i j = -relN a t j i := by
  have hX : relX a t i j = -relX a t j i := by
    unfold relX
    exact (neg_sub _ _).symm
  unfold relN
  rw [relR_comm' a t i j, hX, smul_neg]

/-- Continuity of the pair force times the unit direction on `[0,T]`, for distinct labels. -/
theorem pair_force_cont {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a) {i j : Fin n}
    (hij : i ≠ j) :
    ContinuousOn (fun t => dimForce p (relR a t i j) • relN a t i j) (Icc 0 p.T) := by
  have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) :=
    (ha.continuous_x i).sub (ha.continuous_x j)
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
  have hN : ContinuousOn (fun t => relN a t i j) (Icc 0 p.T) := by
    unfold relN
    exact (hR.inv₀ (fun t ht => (ha.distinct t ht i j hij).ne')).smul hX
  have hF0 := (dimForce_continuousOn p).comp hR (fun t ht => Set.mem_Ioi.2 (ha.distinct t ht i j hij))
  have hF : ContinuousOn (fun t => dimForce p (relR a t i j)) (Icc 0 p.T) := hF0
  exact hF.smul hN

/-- Integrability of one removal integrand `(α, i)` on `[0,T]`. -/
theorem removed_ind_integrableOn {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (Tn : ℝ) (hTn : Tn ≠ 0) (b : RemovableBumps)
    (α : Fin b.m) (i : Fin n) :
    IntegrableOn (fun t => if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0) (Icc 0 p.T) := by
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hD := (bump_pair_ftc ha Tn hTn (b.center α) i (c := 0) (r := p.T) ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0).2
  have hD' : IntegrableOn (fun t => fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (a.x t i, u) - b.center α))
      (a.v t i) (dimAccel p a t i)) (Icc 0 p.T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).1 hD
  have hS : MeasurableSet (Iio (b.removal α) ∩ {t | t ∈ Icc 0 p.T ∧ i ∈ m t}) :=
    measurableSet_Iio.inter (hm.2 i)
  refine (hD'.indicator hS).congr_fun ?_ measurableSet_Icc
  intro t ht
  simp only [bumpVelD, Set.indicator_apply, Set.mem_inter_iff, Set.mem_Iio, Set.mem_setOf_eq, ht, true_and]

/-- Integrability of the full removal sum on `[0,T]`. -/
theorem removed_sum_integrableOn {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (Tn : ℝ) (hTn : Tn ≠ 0) (b : RemovableBumps) :
    IntegrableOn (fun t => ∑ α : Fin b.m, ∑ i ∈ m (b.removal α),
      if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0) (Icc 0 p.T) :=
  integrable_finsetSum _ (fun α _ => integrable_finsetSum _ (fun i _ => removed_ind_integrableOn ha hm Tn hTn b α i))

/-- Splitting of the nominal removed value into entry values and removal integrals. -/
theorem removed_split {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (Tn : ℝ) (hTn : Tn ≠ 0) (b : RemovableBumps)
    (hr : ∀ α : Fin b.m, b.removal α ∈ Icc 0 p.T) :
    ∑ α : Fin b.m, nominalRemovedValue Tn p a m b α =
      (∑ α : Fin b.m, ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate Tn (entryTime p m i)
        (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - b.center α)) +
      ∑ α : Fin b.m, ∑ i ∈ m (b.removal α), ∫ t in Icc 0 p.T,
        (if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [← Finset.sum_add_distrib]
  unfold nominalRemovedValue
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact removal_pair_identity ha hm Tn hTn (b.center α) i (hr α) hi

/-- Exchange of the removal sums and the time integral. -/
theorem removed_integral_exchange {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (Tn : ℝ) (hTn : Tn ≠ 0) (b : RemovableBumps) :
    ∑ α : Fin b.m, ∑ i ∈ m (b.removal α), ∫ t in Icc 0 p.T,
        (if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0) =
      ∫ t in Icc 0 p.T, ∑ α : Fin b.m, ∑ i ∈ m (b.removal α),
        (if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0) := by
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ (fun i _ => removed_ind_integrableOn ha hm Tn hTn b α i))]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [integral_finsetSum _ (fun i _ => removed_ind_integrableOn ha hm Tn hTn b α i)]

/-- Pointwise exchange identity: the removal sum at time `t` is the pairing of the velocity gradient of the
nominal majorant with the accelerations of the present labels. -/
theorem removed_pointwise {n : ℕ} {p : StressParams} {a : StressPaths n} {m : ℝ → Finset (Fin n)}
    (hm : GrowingList p m) (Tn : ℝ) (b : RemovableBumps) (hr : ∀ α : Fin b.m, b.removal α ∈ Icc 0 p.T)
    {t : ℝ} (ht : t ∈ Icc 0 p.T) :
    ∑ α : Fin b.m, ∑ i ∈ m (b.removal α),
        (if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0) =
      nomIntegrand Tn p a m b t := by
  have hstep : ∀ α : Fin b.m, (∑ i ∈ m (b.removal α),
      (if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0)) =
      if t < b.removal α then ∑ i ∈ m t, bumpVelD Tn p a b α i t else 0 := by
    intro α
    by_cases h : t < b.removal α
    · have hmono : m t ⊆ m (b.removal α) := hm.1 t (b.removal α) ht (hr α) h.le
      simp only [h, true_and, ite_true]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h' => h'.2, fun hi => ⟨hmono hi, hi⟩⟩
    · simp [h]
  rw [Finset.sum_congr rfl (fun α _ => hstep α)]
  calc ∑ α : Fin b.m, (if t < b.removal α then ∑ i ∈ m t, bumpVelD Tn p a b α i t else 0)
      = ∑ α : Fin b.m, ∑ i ∈ m t, (if t < b.removal α then bumpVelD Tn p a b α i t else 0) :=
        Finset.sum_congr rfl (fun α _ => by
          by_cases h : t < b.removal α
          · simp [h]
          · simp [h])
    _ = ∑ i ∈ m t, ∑ α : Fin b.m, (if t < b.removal α then bumpVelD Tn p a b α i t else 0) :=
        Finset.sum_comm
    _ = nomIntegrand Tn p a m b t :=
        Finset.sum_congr rfl (fun i _ => (nominal_inner_eq Tn t b (a.x t i, a.v t i) (dimAccel p a t i)).symm)

/-- Algebraic split of the nominal integrand into the exterior part and the signed pair term. -/
theorem nom_split {n : ℕ} {p : StressParams} {a : StressPaths n} (Tn : ℝ) (b : RemovableBumps)
    (m : ℝ → Finset (Fin n)) (t : ℝ) :
    nomIntegrand Tn p a m b t = nomGap Tn p a m b t + nomPairTerm Tn p a m b t := by
  unfold nomIntegrand nomGap nomPairTerm
  have hsplit : ∀ i ∈ m t, inner ℝ (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
      (dimAccel p a t i) = inner ℝ (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
        (dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j) +
      inner ℝ (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
        (∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j) := by
    intro i _
    rw [← inner_add_right, sub_add_cancel]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  exact pair_antisym_sum (m t) (fun i j => dimForce p (relR a t i j)) (fun i j => relN a t i j)
    (fun i => velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
    (fun i j => congrArg (dimForce p) (relR_comm' a t i j)) (fun i j => relN_neg' a t i j)

/-- Pointwise bound of the exterior part by the velocity gradient bound. -/
theorem nomGap_le {n : ℕ} {p : StressParams} {a : StressPaths n} (Tn : ℝ) (hTn : 0 < Tn) (b : RemovableBumps)
    (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (b.center i - b.center j))
    (Cpk : ℝ) (hCpk : 0 ≤ Cpk) (hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk)
    (m : ℝ → Finset (Fin n)) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ Tn) :
    nomGap Tn p a m b t ≤ 2 * Cpk * nomExtNorm p a m t := by
  unfold nomGap nomExtNorm
  rw [Finset.mul_sum]
  refine (le_abs_self _).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hG := nominal_velGrad_norm_le Tn t hTn ht0 htT b hsep Cpk hpk hCpk (a.x t i, a.v t i)
  calc |inner ℝ (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
        (dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j)|
      ≤ ‖velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i)‖ *
          ‖dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ 2 * Cpk * ‖dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j‖ :=
        mul_le_mul_of_nonneg_right hG (norm_nonneg _)

/-- Integrability of the signed pair term on `[0,T]`, using the bound of the velocity gradients. -/
theorem pair_term_integrable {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a) (Tn : ℝ)
    (hTn : 0 < Tn) (hpT : p.T ≤ Tn) (b : RemovableBumps)
    (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (b.center i - b.center j))
    (Cpk : ℝ) (hCpk : 0 ≤ Cpk) (hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk)
    {i j : Fin n} (hij : i < j) :
    IntegrableOn (fun t => dimForce p (relR a t i j) * inner ℝ (relN a t i j)
      (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i) -
        velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j))) (Icc 0 p.T) := by
  have hne : i ≠ j := ne_of_lt hij
  have hFN := pair_force_cont ha hne
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hFN
  have hzi : ContinuousOn (fun t => (a.x t i, a.v t i)) (Icc 0 p.T) := (ha.continuous_x i).prodMk (ha.continuous_v i)
  have hzj : ContinuousOn (fun t => (a.x t j, a.v t j)) (Icc 0 p.T) := (ha.continuous_x j).prodMk (ha.continuous_v j)
  have hGi : AEStronglyMeasurable (fun t => velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i))
      (volume.restrict (Icc 0 p.T)) := velGrad_nominal_aesm Tn b measurableSet_Icc hzi
  have hGj : AEStronglyMeasurable (fun t => velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j))
      (volume.restrict (Icc 0 p.T)) := velGrad_nominal_aesm Tn b measurableSet_Icc hzj
  have hFNm : AEStronglyMeasurable (fun t => dimForce p (relR a t i j) • relN a t i j)
      (volume.restrict (Icc 0 p.T)) := hFN.aestronglyMeasurable measurableSet_Icc
  have hmeas : AEStronglyMeasurable (fun t => inner ℝ (dimForce p (relR a t i j) • relN a t i j)
      (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i) -
        velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j))) (volume.restrict (Icc 0 p.T)) :=
    continuous_inner.comp_aestronglyMeasurable (hFNm.prodMk (hGi.sub hGj))
  have hconst : IntegrableOn (fun _ : ℝ => |K| * (2 * Cpk + 2 * Cpk)) (Icc 0 p.T) := integrableOn_const
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc 0 p.T)), ‖inner ℝ (dimForce p (relR a t i j) • relN a t i j)
      (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i) -
        velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j))‖ ≤ |K| * (2 * Cpk + 2 * Cpk) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hK' : ‖dimForce p (relR a t i j) • relN a t i j‖ ≤ |K| := (hK t ht).trans (le_abs_self K)
    have hGi' := nominal_velGrad_norm_le Tn t hTn ht.1 (ht.2.trans hpT) b hsep Cpk hpk hCpk (a.x t i, a.v t i)
    have hGj' := nominal_velGrad_norm_le Tn t hTn ht.1 (ht.2.trans hpT) b hsep Cpk hpk hCpk (a.x t j, a.v t j)
    have hdiff : ‖velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i) -
        velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j)‖ ≤ 2 * Cpk + 2 * Cpk :=
      (norm_sub_le _ _).trans (add_le_add hGi' hGj')
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hK' hdiff (norm_nonneg _) (abs_nonneg K))
  have key := Integrable.mono' hconst hmeas hbound
  exact IntegrableOn.congr_fun key (fun t _ => real_inner_smul_left _ _ _) measurableSet_Icc

/-- Integrability of the exterior sum `nomExtNorm` on `[0,T]`. -/
theorem nomExtNorm_integrableOn {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) :
    IntegrableOn (nomExtNorm p a m) (Icc 0 p.T) := by
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT0, le_rfl⟩
  have hdA : ∀ i : Fin n, AEStronglyMeasurable (fun t => dimAccel p a t i) (volume.restrict (Icc 0 p.T)) := by
    intro i
    exact Integrable.aestronglyMeasurable
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT0).1 (StressChord.dimAccel_intervalIntegrable ha hTmem i))
  have hinner : ∀ i : Fin n, AEStronglyMeasurable (fun t => ∑ j ∈ (m t).filter (fun j => i ≠ j),
      dimForce p (relR a t i j) • relN a t i j) (volume.restrict (Icc 0 p.T)) := by
    intro i
    have heq : (fun t => ∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j) =
        fun t => ∑ j ∈ m t, (if i ≠ j then dimForce p (relR a t i j) • relN a t i j else 0) := by
      funext t
      rw [Finset.sum_filter]
    rw [heq]
    refine presence_sum_aesm hm (fun j t => if i ≠ j then dimForce p (relR a t i j) • relN a t i j else 0) (fun j => ?_)
    by_cases hij : i ≠ j
    · simpa [hij] using (pair_force_cont ha hij).aestronglyMeasurable measurableSet_Icc
    · simpa [hij] using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : Pos))
        (volume.restrict (Icc 0 p.T)))
  have haesm : AEStronglyMeasurable (nomExtNorm p a m) (volume.restrict (Icc 0 p.T)) := by
    unfold nomExtNorm
    refine presence_sum_aesm hm (fun i t => ‖dimAccel p a t i - ∑ j ∈ (m t).filter (fun j => i ≠ j),
      dimForce p (relR a t i j) • relN a t i j‖) (fun i => ?_)
    exact ((hdA i).sub (hinner i)).norm
  have hg : ∀ i : Fin n, IntegrableOn (fun t => ‖dimAccel p a t i‖ + ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      ‖dimForce p (relR a t i j) • relN a t i j‖) (Icc 0 p.T) := by
    intro i
    refine (dimAccel_norm_integrableOn a ha i).add (integrable_finsetSum _ (fun j hj => ?_))
    have hij : i ≠ j := (Finset.mem_filter.1 hj).2
    exact ((pair_force_cont ha hij).norm).integrableOn_compact isCompact_Icc
  have hmaj : IntegrableOn (fun t => ∑ i ∈ m t, (‖dimAccel p a t i‖ + ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      ‖dimForce p (relR a t i j) • relN a t i j‖)) (Icc 0 p.T) :=
    presence_sum_integrableOn hm (fun i t => ‖dimAccel p a t i‖ + ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
      ‖dimForce p (relR a t i j) • relN a t i j‖) hg
  refine Integrable.mono' hmaj haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  unfold nomExtNorm
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hS : ‖∑ j ∈ (m t).filter (fun j => i ≠ j), dimForce p (relR a t i j) • relN a t i j‖ ≤
      ∑ j ∈ (m t).filter (fun j => i ≠ j), ‖dimForce p (relR a t i j) • relN a t i j‖ := norm_sum_le _ _
  have hsub : ∑ j ∈ (m t).filter (fun j => i ≠ j), ‖dimForce p (relR a t i j) • relN a t i j‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), ‖dimForce p (relR a t i j) • relN a t i j‖ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- The entry values of all bumps at all labels are bounded by the bump packing constant per label. -/
theorem entry_sum_le {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a) (Tn : ℝ)
    (b : RemovableBumps) (Cpk : ℝ) (hCpk : 0 < Cpk)
    (hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk) {m : ℝ → Finset (Fin n)} :
    ∑ α : Fin b.m, ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate Tn (entryTime p m i)
      (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - b.center α) ≤ (p.k : ℝ) * Cpk := by
  calc ∑ α : Fin b.m, ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate Tn (entryTime p m i)
        (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - b.center α)
      ≤ ∑ α : Fin b.m, ∑ i : Fin n, positiveBump (freeCoordinate Tn (entryTime p m i)
        (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - b.center α) :=
        Finset.sum_le_sum (fun α _ => Finset.sum_le_univ_sum_of_nonneg (fun i => positiveBump_nonneg' _))
    _ = ∑ i : Fin n, ∑ α : Fin b.m, positiveBump (freeCoordinate Tn (entryTime p m i)
        (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - b.center α) := Finset.sum_comm
    _ ≤ ∑ i : Fin n, Cpk := Finset.sum_le_sum (fun i _ => hpk _)
    _ = (n : ℝ) * Cpk := by simp
    _ ≤ (p.k : ℝ) * Cpk := mul_le_mul_of_nonneg_right (by exact_mod_cast ha.count) hCpk.le

/-- Core nominal bound before the final constant: the exchange of sums with the entry values. -/
theorem removed_value_core {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (Tn : ℝ) (hTn : 0 < Tn) (hpT : p.T ≤ Tn)
    (b : RemovableBumps) (hb : ∃ Cb : ℝ, b.Valid p Cb) (Cpk : ℝ) (hCpk : 0 < Cpk)
    (hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk) :
    ∑ α : Fin b.m, nominalRemovedValue Tn p a m b α ≤
      (p.k : ℝ) * Cpk + signedGrowingWork p a m (nominalRemovableMajorant Tn b) +
        2 * Cpk * growingExterior p a m := by
  obtain ⟨Cb, hb⟩ := hb
  have hr : ∀ α : Fin b.m, b.removal α ∈ Icc 0 p.T := hb.2.1
  have hsep := hb.2.2.1
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hsplit := removed_split ha hm Tn hTn.ne' b hr
  have hEntry := entry_sum_le (m := m) ha Tn b Cpk hCpk hpk
  have hIntegrand : IntegrableOn (fun t => nomIntegrand Tn p a m b t) (Icc 0 p.T) := by
    refine (removed_sum_integrableOn ha hm Tn hTn.ne' b).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact removed_pointwise hm Tn b hr ht
  have hPair : IntegrableOn (fun t => nomPairTerm Tn p a m b t) (Icc 0 p.T) := by
    unfold nomPairTerm
    exact presence_pair_integrableOn hm (fun i j t => dimForce p (relR a t i j) * inner ℝ (relN a t i j)
      (velGrad (nominalRemovableMajorant Tn b) t (a.x t i, a.v t i) -
        velGrad (nominalRemovableMajorant Tn b) t (a.x t j, a.v t j)))
      (fun i j hij => pair_term_integrable ha Tn hTn hpT b hsep Cpk hCpk.le hpk hij)
  have hGapInt : IntegrableOn (fun t => nomGap Tn p a m b t) (Icc 0 p.T) := by
    refine IntegrableOn.congr_fun (Integrable.sub hIntegrand hPair) ?_ measurableSet_Icc
    intro t _
    show nomIntegrand Tn p a m b t - nomPairTerm Tn p a m b t = nomGap Tn p a m b t
    rw [nom_split Tn b m t]
    ring
  have hIeq : ∫ t in Icc 0 p.T, (∑ α : Fin b.m, ∑ i ∈ m (b.removal α),
      (if t < b.removal α ∧ i ∈ m t then bumpVelD Tn p a b α i t else 0)) =
      ∫ t in Icc 0 p.T, nomIntegrand Tn p a m b t :=
    setIntegral_congr_fun measurableSet_Icc (fun t ht => removed_pointwise hm Tn b hr ht)
  have hGapBound : ∫ t in Icc 0 p.T, nomGap Tn p a m b t ≤ ∫ t in Icc 0 p.T, 2 * Cpk * nomExtNorm p a m t := by
    refine setIntegral_mono_on hGapInt (Integrable.const_mul (nomExtNorm_integrableOn ha hm) (2 * Cpk)) measurableSet_Icc
      (fun t ht => nomGap_le Tn hTn b hsep Cpk hCpk.le hpk m ht.1 (ht.2.trans hpT))
  have hGapEq : ∫ t in Icc 0 p.T, nomGap Tn p a m b t =
      ∫ t in Icc 0 p.T, (nomIntegrand Tn p a m b t - nomPairTerm Tn p a m b t) :=
    setIntegral_congr_fun measurableSet_Icc (fun t _ => by
      show nomGap Tn p a m b t = nomIntegrand Tn p a m b t - nomPairTerm Tn p a m b t
      rw [nom_split Tn b m t]
      ring)
  have hSubInt := integral_sub hIntegrand hPair
  have hExtInt : ∫ t in Icc 0 p.T, 2 * Cpk * nomExtNorm p a m t = 2 * Cpk * growingExterior p a m := by
    rw [integral_const_mul]
    rfl
  have hPairEq : signedGrowingWork p a m (nominalRemovableMajorant Tn b) =
      ∫ t in Icc 0 p.T, nomPairTerm Tn p a m b t := rfl
  have hRemovedEq : ∑ α : Fin b.m, nominalRemovedValue Tn p a m b α =
      (∑ α : Fin b.m, ∑ i ∈ m (b.removal α), positiveBump (freeCoordinate Tn (entryTime p m i)
        (a.x (entryTime p m i) i, a.v (entryTime p m i) i) - b.center α)) +
      ∫ t in Icc 0 p.T, nomIntegrand Tn p a m b t := by
    rw [hsplit, removed_integral_exchange ha hm Tn hTn.ne' b, hIeq]
  rw [hRemovedEq, hPairEq]
  have hGapB : ∫ t in Icc 0 p.T, nomGap Tn p a m b t ≤ 2 * Cpk * growingExterior p a m := by
    rw [← hExtInt]
    exact hGapBound
  linarith

/-- Nominal removed-value budget: the exchange-of-sums bound with the final constant `2 Cpk + 1`. -/
theorem removed_value_budget_nominal :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ Tn : ℝ, 0 < Tn → p.T ≤ Tn → ∀ m : ℝ → Finset (Fin n), GrowingList p m →
      ∀ (b : RemovableBumps) (Cb : ℝ), b.Valid p Cb →
        ∑ α : Fin b.m, nominalRemovedValue Tn p a m b α ≤
          C * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (nominalRemovableMajorant Tn b)|) := by
  obtain ⟨Cpk, hCpk, hpk_all⟩ := bump_packing
  refine ⟨2 * Cpk + 1, by linarith, ?_⟩
  intro n p a ha Tn hTn hpT m hm b Cb hb
  have hsep := hb.2.2.1
  have hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk :=
    fun z => hpk_all b.m b.center hsep z
  have hcore := removed_value_core ha hm Tn hTn hpT b ⟨Cb, hb⟩ Cpk hCpk hpk
  have hext : 0 ≤ growingExterior p a m := by
    unfold growingExterior
    exact setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg (fun i _ => norm_nonneg _))
  have hk : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hW : signedGrowingWork p a m (nominalRemovableMajorant Tn b) ≤
      |signedGrowingWork p a m (nominalRemovableMajorant Tn b)| := le_abs_self _
  have habs : (0 : ℝ) ≤ |signedGrowingWork p a m (nominalRemovableMajorant Tn b)| := abs_nonneg _
  have h1 : (p.k : ℝ) * Cpk ≤ (2 * Cpk + 1) * p.k := by nlinarith
  have h2 : 2 * Cpk * growingExterior p a m ≤ (2 * Cpk + 1) * growingExterior p a m := by nlinarith
  have h3 : signedGrowingWork p a m (nominalRemovableMajorant Tn b) ≤
      (2 * Cpk + 1) * |signedGrowingWork p a m (nominalRemovableMajorant Tn b)| := by nlinarith
  have hexp : (2 * Cpk + 1) * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (nominalRemovableMajorant Tn b)|) =
      (2 * Cpk + 1) * (p.k : ℝ) + (2 * Cpk + 1) * growingExterior p a m +
        (2 * Cpk + 1) * |signedGrowingWork p a m (nominalRemovableMajorant Tn b)| := by ring
  linarith
end RepulsiveChaos
end
