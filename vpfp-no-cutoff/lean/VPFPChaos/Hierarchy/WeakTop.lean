module

public import VPFPChaos.Hierarchy.Stop

/-!
# WeakTop: the internal force and the top-level weak inequality (blueprint D2, `hier_weak_ineq_top`)

Blueprint `harness/blueprint/HIERARCHY.md`, section D2, the top level `k = N` (no external particles).

* `intForce`: the internal force among the first `k` particles with coefficient `1/N` (the blueprint's
  `intForce`), its measurability (`measurable_intForce`; `I.K` is measurable since it is `-∇g` off the
  countable set of periods), its equality with the regularised force before `ζ_1` (`forceKt_eq_intForce_of_lt`),
  and its bound on separated configurations (`intForce_norm_le`).
* `isC3b_of_contDiff_compact`: a smooth compactly supported test function is of class `IsC3b`.
* `stoppedSys_mono_C`: a stopped system stays a stopped system when the drift bound is enlarged.
* `hier_weak_ineq_top`: the weak inequality for `k = N`, from `dynkin_marginal` with no external force.

Deviations from the blueprint statement (see the report): the hypotheses `2 ≤ N` and `0 ≤ M` are added
(needed by `stoppedSys_Zk`); the number of particles `N` of `muK` is the explicit first argument (the
convention of `Stop.lean`).
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin
open scoped NNReal ENNReal
open Classical

/-- The internal force among the first `k` particles with coefficient `1/N` (blueprint `intForce`):
`intForce I N z i = N⁻¹ ∑_{j ≠ i, j < k} K(x_i - x_j)`. -/
noncomputable def intForce (I : Interaction) (N : ℕ) {k : ℕ} (z : Fin k → Phase) (i : Fin k) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)

/-- The countable set of periods (`{0}` on `ℝ³`, the lattice `ℤ³` on the torus). -/
theorem countable_periods (I : Interaction) : (Geometry.periods I.geom).Countable := by
  cases I.geom with
  | whole => simp [Geometry.periods]
  | torus =>
    unfold Geometry.periods
    refine Set.MapsTo.countable_of_injOn (f := fun y : Pos => fun i : Fin 3 => ⌊y i⌋) (t := Set.univ)
      (Set.mapsTo_univ _ _) ?_ (Set.to_countable _)
    intro y hy y' hy' h
    have hy1 : y ∈ Geometry.lattice := hy
    have hy2 : y' ∈ Geometry.lattice := hy'
    ext i
    obtain ⟨n, hn⟩ := hy1 i
    obtain ⟨n', hn'⟩ := hy2 i
    have e := congrFun h i
    simp only [hn, hn', Int.floor_intCast] at e
    rw [hn, hn', e]

/-- The interaction kernel `K` is measurable (it is `-∇g` off the countable set of periods). -/
theorem measurable_interaction_K (I : Interaction) : Measurable I.K := by
  have hg : Measurable (fun x : Pos => -gradient I.g x) := by
    have e : (fun x : Pos => -gradient I.g x) =
        (fun v => -(InnerProductSpace.toDual ℝ Pos).symm v) ∘ (fderiv ℝ I.g) := rfl
    rw [e]
    exact (continuous_neg.comp (InnerProductSpace.toDual ℝ Pos).symm.continuous).measurable.comp
      (measurable_fderiv ℝ I.g)
  intro B hB
  have hsplit : I.K ⁻¹' B = ((fun x => -gradient I.g x) ⁻¹' B \ Geometry.periods I.geom) ∪
      (I.K ⁻¹' B ∩ Geometry.periods I.geom) := by
    ext x
    by_cases hx : x ∈ Geometry.periods I.geom
    · simp [hx]
    · simp [hx, I.K_eq x hx]
  rw [hsplit]
  exact (hg hB |>.diff (countable_periods I).measurableSet).union
    ((Set.Countable.mono inter_subset_right (countable_periods I)).measurableSet)

/-- `intForce` is measurable in the configuration of the first `k` particles. -/
theorem measurable_intForce (I : Interaction) (N k : ℕ) :
    Measurable fun z : Fin k → Phase => intForce I N z := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold intForce
  have hsum : Measurable fun z : Fin k → Phase =>
      ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine (measurable_interaction_K I).comp ?_
    exact ((measurable_fst.comp (measurable_pi_apply i)).sub
      (measurable_fst.comp (measurable_pi_apply j)))
  exact hsum.const_smul ((N : ℝ)⁻¹)

/-- On a configuration whose pairwise distances are at least `ρ`, `I.K` agrees with the regularised kernel. -/
theorem K_eq_of_rd_le {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {x : Pos}
    (hx : ρ ≤ infDist x I.geom.periods) : I.K x = Kt x := by
  refine (hK.eq_off x fun y hy => ?_).symm
  rw [← dist_eq_norm]
  exact hx.trans (infDist_le_dist_of_mem hy)

/-- The internal force is bounded by the bound `B` of the regularised kernel, on configurations whose
pairwise distances are at least `ρ`. -/
theorem intForce_norm_le {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (N : ℕ)
    {k : ℕ} (hk : k ≤ N) {B : ℝ} (hB : ∀ x, ‖Kt x‖ ≤ B) (hB0 : 0 ≤ B)
    {z : Fin k → Phase} (hz : ∀ i j, i ≠ j → ρ ≤ rd I.geom (z i).1 (z j).1) (i : Fin k) :
    ‖intForce I N z i‖ ≤ B := by
  unfold intForce
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hterm : ∀ j ∈ Finset.univ.erase i, ‖I.K ((z i).1 - (z j).1)‖ ≤ B := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hr : ρ ≤ infDist ((z i).1 - (z j).1) I.geom.periods := hz i j hji.symm
    rw [K_eq_of_rd_le hK hr]
    exact hB _
  have hsum : ‖∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)‖ ≤
      ((Finset.univ.erase i).card : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin k))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this.trans hk
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · exact absurd i.2 (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)‖
      ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hB0) (inv_nonneg.2 hNpos.le)
    _ = B := by field_simp

/-- On the top level (`k = N`) the internal force is the particle force `force` of `Interaction`. -/
theorem intForce_top_eq_force (I : Interaction) (N : ℕ) (z : Config N) (i : Fin N) :
    intForce I N z i = force I N z i := rfl

/-- Before `ζ_1` the regularised force of the `N`-particle system is the internal force `intForce`
(`forceKt_eq_force_of_lt` of `Stop.lean`). -/
theorem forceKt_eq_intForce_of_lt (I : Interaction) (N : ℕ) (hN : 2 ≤ N) (ε : ℝ) {Kt : Pos → Pos}
    (hK : RegKernel I (rStarE N ε / 2) Kt) {z : Config N}
    (hz : ∀ i j, i ≠ j → rStarE N ε < rd I.geom (z i).1 (z j).1) (i : Fin N) :
    forceKt Kt N z i = intForce I N z i :=
  forceKt_eq_force_of_lt N I hN ε hK hz i

/-- A smooth compactly supported function is of class `IsC3b` (with a common bound on the values and on
the derivatives of order `1, 2, 3`). -/
theorem isC3b_of_contDiff_compact {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) : ∃ K : ℝ, IsC3b ψ K := by
  obtain ⟨C, hC0, hC⟩ := hc.exists_bound_iteratedFDeriv hψ 3
  refine ⟨C, ⟨hψ.of_le (by norm_num), ?_, ?_, ?_, ?_⟩⟩
  · intro z
    have h := hC 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  · intro z
    have h := hC 1 (by norm_num) z
    rw [norm_iteratedFDeriv_one] at h
    exact h
  · intro z
    exact hC 2 (by norm_num) z
  · intro z
    exact hC 3 (by norm_num) z

/-- Enlarging the drift bound keeps a stopped system (`C ≤ C'`). -/
theorem stoppedSys_mono_C {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C C' M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (h : C ≤ C') : StoppedSys hk σ ν W ζ Z b C' M :=
  { hS with
    C_nonneg := hS.C_nonneg.trans h
    b_bdd := fun p s i hs => (hS.b_bdd p s i hs).trans h }

/-- Before `ζ_1` the frozen process is the process itself (`k = N`, `stopT = id`). -/
theorem Zk_top_of_lt (N : ℕ) (ε A0 A M : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    (p : Samp (UH N) N) (u : ℝ≥0) (hu : (u : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p) :
    Zk N ε A0 A M G Zr (le_refl N) u p = Zr u p := by
  funext i
  simp only [Zk, stopT_of_lt' hu, Fin.castLE_rfl, id]

/-- The margin term of the marginal inequality vanishes when the drift coincides with the internal force
on the live set. -/
theorem margin_eq_zero_of_eq {U : Type*} [MeasurableSpace U] {N k : ℕ} {ν : Measure U}
    {W : Measure C(ℝ≥0, Pos)} {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {A : ℝ≥0 → Samp U N → ℝ} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {b0 : (Fin k → Phase) → Fin k → Pos} (ψ : (Fin k → Phase) → ℝ)
    (hb : ∀ (t : ℝ≥0) (p : Samp U N), (t : ℝ≥0∞) < ζ p → b t p = b0 (Z t p)) (u : ℝ) :
    ∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
        ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
          (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
            ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W) = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
  simp only [Pi.zero_apply]
  split_ifs with h
  · rw [hb _ _ h]
    simp
  · rfl

/-- **The top level `k = N`** (blueprint `hier_weak_ineq_top`; no external particles, no flux term): for
`ψ ∈ C_c^∞(Config N)`, `ψ ≥ 0`, and `s ≤ t ≤ T`, the weak form of `eq:marginal` with `k = N`.
Added hypotheses: `2 ≤ N` and `0 ≤ M` (needed by `stoppedSys_Zk`). -/
theorem hier_weak_ineq_top {ρ : ℝ} {I : Interaction} {N : ℕ} {Kt : Pos → Pos} {A0 A M Cs : ℝ}
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hN : 2 ≤ N) (hM0 : 0 ≤ M)
    (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2) (hCs : 0 ≤ Cs)
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr) (hW : IsWienerMeasure W)
    (T : ℝ≥0) {ψ : Config N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ z, ψ z ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (le_refl N) t)
      ≤ ∫ z, ψ z ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (le_refl N) s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ∫ z, (genK I.σ ψ z (intForce I N z) - Wk I.geom N N Cs z * ψ z)
          ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (le_refl N) u.toNNReal) := by
  subst hρ
  have hN1 : 1 ≤ N := by omega
  have hrS : 0 < rStarE N I.ε := rStarE_pos N hN I.ε
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  obtain ⟨B, hB⟩ := hK.bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C0, hS0⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ (le_refl N) hM0
  have hS := stoppedSys_mono_C hS0 (le_max_left C0 B)
  have hkill := killRate_cW N I.ε A0 A M Cs I.geom hCs hN1 Zr hZ.cont hZ.adapted
    (isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZ.cont hZ.adapted)
  obtain ⟨K, hψ3⟩ := isC3b_of_contDiff_compact hψ hψc
  -- the drift bound before `ζ_1`
  have hb0b : ∀ (u : ℝ≥0) (p : Samp (UH N) N), (u : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p →
      ∀ i, ‖intForce I N (Zk N I.ε A0 A M I.geom Zr (le_refl N) u p) i‖ ≤ max C0 B := by
    intro u p hu i
    rw [Zk_top_of_lt N I.ε A0 A M I.geom Zr p u hu]
    have hg := good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p u hu
    have hz : ∀ i j, i ≠ j → rStarE N I.ε / 2 ≤ rd I.geom (Zr u p i).1 (Zr u p j).1 := by
      intro i j hij
      have := hg.1 i j hij
      linarith
    exact (intForce_norm_le hK N (le_refl N) hB hB0 hz i).trans (le_max_right _ _)
  -- the killing rate dominates the `k = N` rate on the live set
  have hc' : ∀ (u : ℝ≥0) (p : Samp (UH N) N), (u : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p →
      Wk I.geom N N Cs (Zk N I.ε A0 A M I.geom Zr (le_refl N) u p) ≤ cW N Cs I.geom Zr u p := by
    intro u p hu
    rw [Zk_top_of_lt N I.ε A0 A M I.geom Zr p u hu]
    unfold cW
    refine le_min le_rfl ?_
    have hw := Wk_le_of_good N I.ε M A I.geom p.1.2 hN1 Cs hCs (good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p u hu)
    calc Wk I.geom N N Cs (Zr u p) ≤ Cs * ((N : ℝ) ^ 2 * Lg N) := hw
      _ = Cs * (N : ℝ) ^ 2 * Lg N := by ring
  have key := dynkin_marginal hW hS hσ hkill hψ3 hψ0 hst (fun z => intForce I N z)
    (measurable_intForce I N N) hb0b (fun z => Wk I.geom N N Cs z) (measurable_Wk N I.geom Cs)
    (fun z => Wk_nonneg N I.geom Cs hCs z) hc'
  -- the drift of the stopped system is the internal force before `ζ_1`
  have hbfun : ∀ (t : ℝ≥0) (p : Samp (UH N) N), (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p →
      (fun (t : ℝ≥0) (p : Samp (UH N) N) (i : Fin N) => if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
        forceKt Kt N (Zr t p) (Fin.castLE (le_refl N) i) else 0) t p
        = (fun z : Fin N → Phase => intForce I N z) (Zk N I.ε A0 A M I.geom Zr (le_refl N) t p) := by
    intro t p hlt
    rw [Zk_top_of_lt N I.ε A0 A M I.geom Zr p t hlt]
    funext i
    simp only [hlt, ↓reduceIte]
    exact forceKt_eq_intForce_of_lt I N hN I.ε hK
      (fun i j hij => (good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p t hlt).1 i j hij) i
  refine le_trans key (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  rw [margin_eq_zero_of_eq (b := fun (t : ℝ≥0) (p : Samp (UH N) N) (i : Fin N) =>
      if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
        forceKt Kt N (Zr t p) (Fin.castLE (le_refl N) i) else 0)
      (b0 := fun z : Fin N → Phase => intForce I N z) ψ hbfun u, add_zero]
  rfl

end VPFPChaos.Hierarchy
