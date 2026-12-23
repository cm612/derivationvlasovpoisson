module

public import VPFPChaos.Stops.FirstHit
public import VPFPChaos.Hierarchy.JointDensity

/-! # The union over the pairs: the `R`-exit by attraction (section B of the first-approach plan,
`exit_R_attractive`). The per-pair bound is taken as the hypothesis `first_approach_pair`. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The weighted exit mass of the single ordered pair `(i, j)` at distance `≤ r` (zero when `i = j`). -/
noncomputable def pairTerm (D : ExitData I) (r : ℝ) (i j : Fin D.N) (p : Samp (UH D.N) D.N) : ℝ≥0∞ :=
  if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
      (i ≠ j ∧ rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 ≤ r)
    then ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) else 0

/-- The pair term is measurable (the stop `ζ_1` is measurable and `Zr` is jointly measurable). -/
theorem pairTerm_measurable (D : ExitData I) (r : ℝ) (i j : Fin D.N) : Measurable (pairTerm D r i j) := by
  unfold pairTerm
  have hτ : Measurable fun p : Samp (UH D.N) D.N => (D.z1 p).toNNReal :=
    ENNReal.measurable_toNNReal.comp D.measurable_z1
  have hZr : Measurable fun p : Samp (UH D.N) D.N => D.Zr (D.z1 p).toNNReal p :=
    (measurable_zr_joint D.N D.Zr D.hZ.cont D.hZ.adapted).comp (hτ.prodMk measurable_id)
  have hZ0 : Measurable fun p : Samp (UH D.N) D.N => D.Zr 0 p :=
    (measurable_zr_joint D.N D.Zr D.hZ.cont D.hZ.adapted).comp (measurable_const.prodMk measurable_id)
  have hZc : Measurable fun p : Samp (UH D.N) D.N => (fun k : Fin D.N => D.Zr (D.z1 p).toNNReal p k) :=
    measurable_pi_iff.2 fun k => (measurable_pi_apply k).comp hZr
  have hrd : Measurable fun p : Samp (UH D.N) D.N =>
      rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 :=
    (measurable_rd_coord I.geom i j).comp hZc
  have hset : MeasurableSet {p : Samp (UH D.N) D.N | D.z1 p ≤ (D.T : ℝ≥0∞) ∧
      ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
      (i ≠ j ∧ rd I.geom (D.Zr (D.z1 p).toNNReal p i).1 (D.Zr (D.z1 p).toNNReal p j).1 ≤ r)} :=
    (measurableSet_le D.measurable_z1 measurable_const).inter
      (((measurableSet_Disc I.geom D.N D.A0).preimage hZ0).compl.inter
        ((MeasurableSet.const _).inter (measurableSet_le hrd measurable_const)))
  exact Measurable.ite hset (ENNReal.measurable_ofReal.comp (exit_surv_comp D _ hτ (fun p : Samp (UH D.N) D.N => p) measurable_id))
    measurable_const

/-- Union bound over the ordered pairs (`BadR` is the existence of a close pair). -/
theorem exitMass_BadR_le_pairs (D : ExitData I) (r : ℝ) :
    D.exitMass (fun _ z => BadR I.geom D.N r z) ≤ ∑ i : Fin D.N, ∑ j : Fin D.N, ∫⁻ p, pairTerm D r i j p ∂D.P := by
  calc _ ≤ ∫⁻ p, ∑ i : Fin D.N, ∑ j : Fin D.N, pairTerm D r i j p ∂D.P := by
        unfold ExitData.exitMass
        refine lintegral_mono fun p => ?_
        by_cases hc : D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
            BadR I.geom D.N r (D.Zr (D.z1 p).toNNReal p)
        · obtain ⟨i, j, hij, hr⟩ := hc.2.2
          have hterm : ENNReal.ofReal (D.surv (D.z1 p).toNNReal p) = pairTerm D r i j p := by
            unfold pairTerm
            rw [if_pos ⟨hc.1, hc.2.1, hij, hr⟩]
          rw [if_pos hc, hterm]
          refine le_trans (Finset.single_le_sum (f := fun j => pairTerm D r i j p) (fun j _ => zero_le)
            (Finset.mem_univ j)) ?_
          exact Finset.single_le_sum (f := fun i => ∑ j : Fin D.N, pairTerm D r i j p) (fun i _ => zero_le)
            (Finset.mem_univ i)
        · rw [if_neg hc]
          exact zero_le
    _ = ∑ i : Fin D.N, ∑ j : Fin D.N, ∫⁻ p, pairTerm D r i j p ∂D.P := by
        rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => pairTerm_measurable D r i j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ (fun j _ => pairTerm_measurable D r i j)]

/-- The pair term is the exit mass of the pair (for `i ≠ j`). -/
theorem pairTerm_lintegral_eq (D : ExitData I) (r : ℝ) {i j : Fin D.N} (hij : i ≠ j) :
    ∫⁻ p, pairTerm D r i j p ∂D.P = D.exitMass (fun _ z => rd I.geom (z i).1 (z j).1 ≤ r) := by
  unfold pairTerm ExitData.exitMass
  refine lintegral_congr fun p => ?_
  simp only [hij, ne_eq, not_false_eq_true, true_and]

/-- `dStar N ^ 2 = 1 / (N² log N)`. -/
theorem dStar_sq (N : ℕ) (hN : 2 ≤ N) : dStar N ^ 2 = 1 / ((N : ℝ) ^ 2 * Real.log N) := by
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold dStar VPFPChaos.rStar logN
  rw [mul_pow, Real.sq_sqrt hL.le, inv_pow]
  field_simp

/-- **`R`-exit, attraction** (eq:survive): union over the pairs. The per-pair bound
`first_approach_pair` is an explicit hypothesis (its statement is the plan's). -/
theorem exit_R_attractive (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0)
    (first_approach_pair : ∀ (hang : AngularStatement) (hε : I.ε = -1) (l0 C0 CA : ℝ) (T0 : ℝ≥0),
      ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
        N0 ≤ D.N → ∀ ι : Fin 2 → Fin D.N, Function.Injective ι →
          D.exitMass (fun _ z => rd I.geom (z (ι 0)).1 (z (ι 1)).1 ≤ rStarE D.N I.ε) ≤
            ENNReal.ofReal (C * Real.exp (4 * M ^ 2) * dStar D.N ^ 2)) :
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤
        ENNReal.ofReal (C * Real.exp (4 * M ^ 2) / Lg D.N) := by
  obtain ⟨C, hC⟩ := first_approach_pair hang hε l0 C0 CA T0
  refine ⟨max C 0, fun M hM => ?_⟩
  obtain ⟨N0, hN0⟩ := hC M hM
  refine ⟨max N0 3, fun D hl hC0 hCA hMD hT hN => ?_⟩
  have h3 : 3 ≤ D.N := (le_max_right _ _).trans hN
  have hNN : N0 ≤ D.N := (le_max_left _ _).trans hN
  set X : ℝ := max C 0 * Real.exp (4 * M ^ 2) * dStar D.N ^ 2 with hX
  have hpair : ∀ i j : Fin D.N, ∫⁻ p, pairTerm D (rStarE D.N I.ε) i j p ∂D.P ≤ ENNReal.ofReal X := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h0 : ∀ p, pairTerm D (rStarE D.N I.ε) i i p = 0 := fun p => by
        unfold pairTerm
        simp
      simp [h0]
    · rw [pairTerm_lintegral_eq D _ hij]
      have hι : Function.Injective (![i, j] : Fin 2 → Fin D.N) := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp_all
      have hb := hN0 D hl hC0 hCA hMD hT hNN ![i, j] hι
      refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hdS : 0 ≤ dStar D.N ^ 2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hdS
  have hunion := exitMass_BadR_le_pairs D (rStarE D.N I.ε)
  have hL : 0 < Lg D.N := Real.log_pos (by exact_mod_cast (by omega : 1 < D.N))
  have hNpos : (0 : ℝ) < D.N := by exact_mod_cast (by omega : 0 < D.N)
  have key : (D.N : ℝ) * ((D.N : ℝ) * X) = max C 0 * Real.exp (4 * M ^ 2) / Lg D.N := by
    rw [hX, dStar_sq D.N (by omega)]
    unfold Lg
    field_simp
  calc _ ≤ ∑ i : Fin D.N, ∑ j : Fin D.N, ∫⁻ p, pairTerm D (rStarE D.N I.ε) i j p ∂D.P := hunion
    _ ≤ ∑ i : Fin D.N, ∑ j : Fin D.N, ENNReal.ofReal X :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = ENNReal.ofReal ((D.N : ℝ) * ((D.N : ℝ) * X)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (max C 0 * Real.exp (4 * M ^ 2) / Lg D.N) := by rw [key]

end VPFPChaos.Stops
