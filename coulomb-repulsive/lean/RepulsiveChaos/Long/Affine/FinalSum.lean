module
public import RepulsiveChaos.Long.Affine.CostSum
public import RepulsiveChaos.Long.Affine.Angle
public import RepulsiveChaos.Long.Affine.GapGroup
public import RepulsiveChaos.Long.Group.Centres
public import RepulsiveChaos.Long.Affine.FinalUnit
public import RepulsiveChaos.Stress.Correction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.LongFinal
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Incidence summation for one group: a nonnegative label cost, each label incident to at most `K` centres. -/
theorem incidence_cost_sum {n : ℕ} {ι : Type*} (G : Finset ι) (ea ec : ι → Fin n)
    (L : Finset (Fin n)) (c : Fin n → ℝ) (K : ℕ)
    (hc : ∀ i, 0 ≤ c i) (hne : ∀ q ∈ G, ea q ≠ ec q)
    (hA : ∀ q ∈ G, ea q ∈ L) (hC : ∀ q ∈ G, ec q ∈ L)
    (hinc : ∀ i ∈ L, (G.filter (fun q => ea q = i ∨ ec q = i)).card ≤ K) :
    ∑ q ∈ G, (c (ea q) + c (ec q)) ≤ (K:ℝ) * ∑ i ∈ L, c i := by
  have hpt : ∀ q ∈ G, c (ea q) + c (ec q) = ∑ i ∈ L, (if ea q = i ∨ ec q = i then c i else 0) := by
    intro q hq
    have h1 : c (ea q) = ∑ i ∈ L, (if ea q = i then c i else 0) := by
      rw [Finset.sum_ite_eq]; simp [hA q hq]
    have h2 : c (ec q) = ∑ i ∈ L, (if ec q = i then c i else 0) := by
      rw [Finset.sum_ite_eq]; simp [hC q hq]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1' : ea q = i
    · have h2' : ec q ≠ i := fun h => hne q hq (h1'.trans h.symm)
      simp [h1', h2']
    · by_cases h2' : ec q = i
      · simp [h1', h2']
      · simp [h1', h2']
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hinc i hi) (hc i)

/-- (LF2) Sum of the affine costs of all the centres (regroup by centre keys, incidence, scale sums). -/
theorem affine_cost_total (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    ∀ (tests : FrameTests d), tests.Valid → (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      ell p H * ∑ q, ∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
        (heightUnit (centreKey p a H s (fam.centre q)).scale *
          (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion)) ≤
        C * (logScale p.N)^(2:ℝ) * (Real.sqrt (ell p H) * (stressJReal p a s)^(3/2:ℝ)) := by
  obtain ⟨C1, hC1, N1, hU1⟩ := group_unit_card_bound D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C2, hC2, N2, hG2⟩ := group_cost_sum D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C3, hC3, N3, hS3⟩ := scale_count D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cs, hCs, Ns, hsa⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  refine ⟨4 * C1 * C2 * C3, by positivity, max (max (max N1 N2) N3) Ns, ?_⟩
  intro n d p a hfix hN full P H s rho hd hLD fam hfam tests htests hnorm
  have hNle : ∀ m, m ≤ max (max (max N1 N2) N3) Ns → m ≤ p.N := fun m hm => le_trans hm hN
  have hN1 : N1 ≤ p.N := hNle _ (by simp)
  have hN2 : N2 ≤ p.N := hNle _ (by simp)
  have hN3 : N3 ≤ p.N := hNle _ (by simp)
  have hNs : Ns ≤ p.N := hNle _ (by simp)
  unfold LongData at hLD
  obtain ⟨hsd, hfv, hH, hs, hrho, hNTB⟩ := hLD
  have hLD' : LongData p a full H s rho := by
    unfold LongData; exact ⟨hsd, hfv, hH, hs, hrho, hNTB⟩
  obtain ⟨-, hJ, hkJ⟩ := hsa p a hfix hNs hsd s hs
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast hsd.valid.2.1
  have hJpos : 0 < stressJReal p a s := by linarith
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hsd.valid.1
  have hH0 : 0 < H := speed_pos hH
  have hℓ : 0 < ell p H := by
    have hv := hsd.valid
    unfold StressParams.Valid at hv
    obtain ⟨-, -, -, -, -, -, -, hlam, -⟩ := hv
    unfold ell
    exact div_pos hlam (pow_pos hH0 2)
  have hκ : 0 ≤ metricKappa p := (frameKappa_le_radius p hsd.valid).1.le
  have hIm : ∀ K : GroupKey, MeasurableSet (groupInterior p a H s fam K) :=
    fun K => by unfold groupInterior; exact measurableSet_Icc
  have hUK : ∀ K : GroupKey, 0 < heightUnit K.scale := fun K => by unfold heightUnit; positivity
  have hcostnn : ∀ K : GroupKey, ∀ b ∈ tests.frames, ∀ i,
      0 ≤ groupLabelCost p a P H s fam K b (tests.test b) i := fun K b hb i =>
    groupLabelCost_nonneg p a P H s fam K b (tests.test b) (htests b hb).1 i hsd hH0 (hIm K) hκ (hUK K)
  have hgc : ∀ K : GroupKey, ∀ b ∈ tests.frames, 0 ≤ groupCost p a P H s fam K b (tests.test b) :=
    fun K b hb => Finset.sum_nonneg fun i _ => hcostnn K b hb i
  have hcpos : ∀ K : GroupKey, ∀ b ∈ tests.frames, 0 ≤ groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) :=
    fun K b hb => mul_nonneg (groupChi_nonneg_w p a H s fam K b) (hgc K b hb)
  -- per-group bound
  have hGroup : ∀ K ∈ groupKeys p a H s fam,
      ell p H * ∑ q ∈ groupCentres p a H s fam K, ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * (heightUnit K.scale *
          (groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion)) ≤
      4 * C1 * Real.sqrt (ell p H * p.k) *
        ∑ b ∈ tests.frames, groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) := by
    intro K hK
    have hLU := hU1 p a hfix hN1 full H s rho hLD' fam hfam K hK
    have hinc : ∀ b ∈ tests.frames, ∑ q ∈ groupCentres p a H s fam K,
        ((groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
          groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion)) ≤
        4 * (groupLabels p a H s fam K).card * groupCost p a P H s fam K b (tests.test b) := by
      intro b hb
      have hA : ∀ q ∈ groupCentres p a H s fam K, (fam.centre q).anchor ∈ groupLabels p a H s fam K :=
        fun q hq => Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_insert_self _ _⟩
      have hC : ∀ q ∈ groupCentres p a H s fam K, (fam.centre q).companion ∈ groupLabels p a H s fam K :=
        fun q hq => Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hne : ∀ q ∈ groupCentres p a H s fam K, (fam.centre q).anchor ≠ (fam.centre q).companion :=
        fun q _ => ne_of_lt (hfam.2.1 q).1
      have hcard : ∀ i ∈ groupLabels p a H s fam K,
          ((groupCentres p a H s fam K).filter (fun q =>
            (fam.centre q).anchor = i ∨ (fam.centre q).companion = i)).card ≤
          4 * (groupLabels p a H s fam K).card :=
        fun i hi => group_incidence_assembly p a full H s rho ⟨hsd, hfv, hH, hs, hrho, hNTB⟩ fam hfam K i hi
      have := incidence_cost_sum (groupCentres p a H s fam K) (fun q => (fam.centre q).anchor)
        (fun q => (fam.centre q).companion) (groupLabels p a H s fam K)
        (groupLabelCost p a P H s fam K b (tests.test b)) (4 * (groupLabels p a H s fam K).card)
        (fun i => hcostnn K b hb i) hne hA hC hcard
      push_cast at this
      unfold groupCost
      exact this
    have hswap : ∑ q ∈ groupCentres p a H s fam K, ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * (heightUnit K.scale *
          (groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion)) =
        ∑ b ∈ tests.frames, groupChi p a H s fam K b * heightUnit K.scale *
          ∑ q ∈ groupCentres p a H s fam K,
            (groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
             groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hyK : 0 ≤ ∑ b ∈ tests.frames, groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) :=
      Finset.sum_nonneg fun b hb => hcpos K b hb
    have hUn : 0 ≤ heightUnit K.scale := (hUK K).le
    rw [hswap]
    calc ell p H * ∑ b ∈ tests.frames, groupChi p a H s fam K b * heightUnit K.scale *
          ∑ q ∈ groupCentres p a H s fam K,
            (groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
             groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion)
        ≤ ell p H * ∑ b ∈ tests.frames, groupChi p a H s fam K b * heightUnit K.scale *
          (4 * (groupLabels p a H s fam K).card * groupCost p a P H s fam K b (tests.test b)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => ?_) (hℓ.le)
          exact mul_le_mul_of_nonneg_left (hinc b hb)
            (mul_nonneg (groupChi_nonneg_w p a H s fam K b) hUn)
      _ = (4 * (ell p H * heightUnit K.scale * (groupLabels p a H s fam K).card)) *
          ∑ b ∈ tests.frames, groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ ≤ (4 * (C1 * Real.sqrt (ell p H * p.k))) *
          ∑ b ∈ tests.frames, groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hyK
      _ = 4 * C1 * Real.sqrt (ell p H * p.k) *
          ∑ b ∈ tests.frames, groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) := by
          ring
  have hfib : ∑ q, (∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
        (heightUnit (centreKey p a H s (fam.centre q)).scale *
          (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion))) =
      ∑ K ∈ groupKeys p a H s fam, ∑ q ∈ groupCentres p a H s fam K, ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * (heightUnit K.scale *
          (groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q => centreKey p a H s (fam.centre q))
      (t := groupKeys p a H s fam) (fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q))]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]
  have hYsum : ∑ K ∈ groupKeys p a H s fam, ∑ b ∈ tests.frames, groupChi p a H s fam K b *
      groupCost p a P H s fam K b (tests.test b) ≤
      C3 * logScale p.N * (C2 * logScale p.N * stressJReal p a s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun K : GroupKey => K.scale)
      (t := (groupKeys p a H s fam).image (fun K => K.scale))
      (fun K hK => Finset.mem_image_of_mem _ hK)]
    calc _ ≤ ∑ j ∈ (groupKeys p a H s fam).image (fun K => K.scale), C2 * logScale p.N * stressJReal p a s :=
          Finset.sum_le_sum fun j _ => hG2 p a hfix hN2 hsd full hfv P H s rho hd hH hs hrho hNTB fam hfam
            tests (fun b hb => (htests b hb).1) hnorm j
      _ = ((((groupKeys p a H s fam).image (fun K => K.scale)).card : ℝ)) * (C2 * logScale p.N * stressJReal p a s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C3 * logScale p.N * (C2 * logScale p.N * stressJReal p a s) :=
          mul_le_mul_of_nonneg_right (hS3 p a hfix hN3 full H s rho hLD' fam hfam) (by positivity)
  have hsq : Real.sqrt (ell p H * p.k) ≤ Real.sqrt (ell p H) * Real.sqrt (stressJReal p a s) := by
    rw [Real.sqrt_mul hℓ.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkJ) (Real.sqrt_nonneg _)
  have hJ' : (stressJReal p a s)^(3/2:ℝ) = stressJReal p a s * Real.sqrt (stressJReal p a s) := by
    rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hJpos, Real.rpow_one]
  rw [Real.rpow_two, hJ']
  have hC4 : 0 ≤ 4 * C1 := by linarith
  calc ell p H * ∑ q, (∑ b ∈ tests.frames, groupChi p a H s fam (centreKey p a H s (fam.centre q)) b *
        (heightUnit (centreKey p a H s (fam.centre q)).scale *
          (groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam (centreKey p a H s (fam.centre q)) b (tests.test b) (fam.centre q).companion)))
      = ∑ K ∈ groupKeys p a H s fam, ell p H * ∑ q ∈ groupCentres p a H s fam K, ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * (heightUnit K.scale *
          (groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).anchor +
           groupLabelCost p a P H s fam K b (tests.test b) (fam.centre q).companion)) := by
        rw [hfib, Finset.mul_sum]
    _ ≤ ∑ K ∈ groupKeys p a H s fam, 4 * C1 * Real.sqrt (ell p H * p.k) *
        ∑ b ∈ tests.frames, groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) :=
        Finset.sum_le_sum fun K hK => hGroup K hK
    _ = 4 * C1 * Real.sqrt (ell p H * p.k) * ∑ K ∈ groupKeys p a H s fam, ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * C1 * Real.sqrt (ell p H * p.k) * (C3 * logScale p.N * (C2 * logScale p.N * stressJReal p a s)) :=
        mul_le_mul_of_nonneg_left hYsum (mul_nonneg hC4 (Real.sqrt_nonneg _))
    _ ≤ 4 * C1 * (Real.sqrt (ell p H) * Real.sqrt (stressJReal p a s)) *
        (C3 * logScale p.N * (C2 * logScale p.N * stressJReal p a s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC4)
          (by positivity)
    _ = 4 * C1 * C2 * C3 * logScale p.N ^ 2 *
        (Real.sqrt (ell p H) * (stressJReal p a s * Real.sqrt (stressJReal p a s))) := by ring


end RepulsiveChaos.LongFinal
