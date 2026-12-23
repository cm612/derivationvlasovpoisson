module

public import VPFPChaos.Hierarchy.Exchange
public import VPFPChaos.Hierarchy.WeakTop

/-!
# The weak form of the marginal equation for `k < N`

`hier_weak_ineq`: for `k < N` and `ψ ∈ C_c^∞` with `ψ ≥ 0`, the `k`-particle survival law satisfies the Dynkin
inequality with the internal force `intForce`, the killing rate `W_k ≤ W_N`, and the external drift, whose
margin is identified by exchangeability (`margin_eq_exch`, from `Exchange.lean`) with `(N-k)/N` times the
`(k+1)`-particle integral of the true kernel `I.K`.
-/

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Hierarchy

@[expose] public section

/-- Auxiliary lemma `gradVel_norm_le` for the `k < N` marginal inequality. -/
theorem gradVel_norm_le {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z : Fin k → Phase) (i : Fin k) (x : Pos) (v : Pos) :
    ‖gradient (fun v' : Pos => ψ (Function.update z i (x, v'))) v‖ ≤ K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hψ.bound1 0)
  have hdiff : Differentiable ℝ ψ := hψ.contDiff.differentiable (by norm_num)
  have hL : LipschitzWith K.toNNReal ψ := by
    refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun w => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK0]
    exact hψ.bound1 w
  have hu : LipschitzWith 1 (fun v' : Pos => Function.update z i (x, v')) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [NNReal.coe_one, one_mul]
    refine dist_pi_le_iff dist_nonneg |>.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp [Prod.dist_eq]
    · simp [Function.update_of_ne hj, dist_nonneg]
  have hlip := hL.comp hu
  have hfd := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := v) hlip
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  refine hfd.trans (le_of_eq ?_)
  rw [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.coe_toNNReal _ hK0]


/-- Auxiliary lemma `measurable_Wk_fin` for the `k < N` marginal inequality. -/
theorem measurable_Wk_fin (G : Geometry) (N k : ℕ) (Cs : ℝ) :
    Measurable fun z : Fin k → Phase => Wk G N k Cs z := by
  have hterm : ∀ i j : Fin k, Measurable fun z : Fin k → Phase =>
      (if i < j ∧ rd G (z i).1 (z j).1 ≤ Rr N then Uij G N (z i).1 (z j).1 else 0) := by
    intro i j
    have hc : Continuous fun z : Fin k → Phase => rd G (z i).1 (z j).1 := by
      unfold rd
      exact (Metric.continuous_infDist_pt _).comp
        ((continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j)))
    have hrd : Measurable fun z : Fin k → Phase => rd G (z i).1 (z j).1 := hc.measurable
    refine Measurable.ite ((MeasurableSet.const (i < j)).inter (measurableSet_le hrd measurable_const)) ?_
      measurable_const
    exact (measurable_const.mul hrd).inv
  unfold Wk
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact hterm i j

/-- Auxiliary lemma `Wk_castLE_le` for the `k < N` marginal inequality. -/
theorem Wk_castLE_le (G : Geometry) (N k : ℕ) (hk : k ≤ N) {Cs : ℝ} (hCs : 0 ≤ Cs) (z : Fin N → Phase) :
    Wk G N k Cs (fun i => z (Fin.castLE hk i)) ≤ Wk G N N Cs z := by
  unfold Wk
  refine mul_le_mul_of_nonneg_left ?_ hCs
  have hFnn : ∀ a b : Fin N, 0 ≤ (if a < b ∧ rd G (z a).1 (z b).1 ≤ Rr N
      then Uij G N (z a).1 (z b).1 else 0) := by
    intro a b
    split_ifs
    · exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (Metric.infDist_nonneg))
    · exact le_rfl
  have hk' : ∀ i j : Fin k,
      (if i < j ∧ rd G (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1 ≤ Rr N
        then Uij G N (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1 else 0)
      = (if Fin.castLE hk i < Fin.castLE hk j ∧ rd G (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1 ≤ Rr N
        then Uij G N (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1 else 0) := by
    intro i j
    simp only [Fin.lt_def, Fin.val_castLE]
  calc ∑ i : Fin k, ∑ j : Fin k,
        (if i < j ∧ rd G (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1 ≤ Rr N
          then Uij G N (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1 else 0)
      = ∑ a ∈ Finset.univ.map (Fin.castLEEmb hk), ∑ b ∈ Finset.univ.map (Fin.castLEEmb hk),
          (if a < b ∧ rd G (z a).1 (z b).1 ≤ Rr N then Uij G N (z a).1 (z b).1 else 0) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact hk' i j
    _ ≤ ∑ a ∈ Finset.univ.map (Fin.castLEEmb hk), ∑ b : Fin N,
          (if a < b ∧ rd G (z a).1 (z b).1 ≤ Rr N then Uij G N (z a).1 (z b).1 else 0) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun b _ _ => hFnn a b)
    _ ≤ ∑ a : Fin N, ∑ b : Fin N,
          (if a < b ∧ rd G (z a).1 (z b).1 ≤ Rr N then Uij G N (z a).1 (z b).1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => Finset.sum_nonneg fun b _ => hFnn a b)

/-- Auxiliary lemma `Zk_of_lt` for the `k < N` marginal inequality. -/
theorem Zk_of_lt (N : ℕ) (ε A0 A M : ℝ) (G : Geometry) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    {k : ℕ} (hk : k ≤ N) (u : ℝ≥0) (p : Samp (UH N) N)
    (hu : (u : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p) :
    Zk N ε A0 A M G Zr hk u p = fun i => Zr u p (Fin.castLE hk i) := by
  unfold Zk
  rw [stopT_of_lt' hu]

/-- Auxiliary lemma `Wk_fin_le_cW` for the `k < N` marginal inequality. -/
theorem Wk_fin_le_cW (N : ℕ) (hN : 2 ≤ N) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hCs : 0 ≤ Cs) {k : ℕ} (hk : k ≤ N) (u : ℝ≥0)
    (p : Samp (UH N) N) (hu : (u : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p) :
    Wk G N k Cs (Zk N ε A0 A M G Zr hk u p) ≤ cW N Cs G Zr u p := by
  rw [Zk_of_lt N ε A0 A M G Zr hk u p hu]
  unfold cW
  have hw := Wk_le_of_good N ε M A G p.1.2 (by omega : 1 ≤ N) Cs hCs
    (good_of_lt_zeta1 N ε A0 A M G Zr p u hu)
  have hmono := Wk_castLE_le G N k hk hCs (Zr u p)
  exact le_min hmono (hmono.trans (hw.trans (le_of_eq (by ring))))


/-- The external part of the force splits off the internal force of the first `k` particles. -/
theorem forceKt_sub_intForce (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    (N : ℕ) {k : ℕ} (hk : k ≤ N) (z : Config N)
    (hz : ∀ a b : Fin N, a ≠ b → ρ ≤ rd I.geom (z a).1 (z b).1) (i : Fin k) :
    forceKt Kt N z (Fin.castLE hk i) - intForce I N (fun j : Fin k => z (Fin.castLE hk j)) i
      = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
          Kt ((z (Fin.castLE hk i)).1 - (z j).1) := by
  unfold forceKt intForce
  rw [← smul_sub]
  congr 1
  have hci : (Fin.castLE hk i).val < k := by
    rw [Fin.val_castLE]
    exact i.isLt
  have hA := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (Fin.castLE hk i))
    (fun j : Fin N => j.val < k) (fun j => Kt ((z (Fin.castLE hk i)).1 - (z j).1))
  have hB : (Finset.univ.erase (Fin.castLE hk i)).filter (fun j : Fin N => ¬ j.val < k)
      = Finset.univ.filter (fun j : Fin N => k ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      intro hj
      rw [hj, Fin.val_castLE] at h
      exact absurd hci (not_lt.2 h)
  have hC : (Finset.univ.erase (Fin.castLE hk i)).filter (fun j : Fin N => j.val < k)
      = (Finset.univ.erase i).map (Fin.castLEEmb hk) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨hjc, hjk⟩
      refine ⟨⟨j.val, hjk⟩, ?_, ?_⟩
      · intro h
        apply hjc
        rw [← h]
        exact Fin.ext (by simp)
      · exact Fin.ext (by simp)
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h
        apply ha
        have := congrArg Fin.val h
        rw [Fin.val_castLE, Fin.val_castLE] at this
        exact Fin.ext this
      · rw [Fin.val_castLE]
        exact a.isLt
  rw [← hA, hB, hC, Finset.sum_map]
  have hsum : ∑ a ∈ Finset.univ.erase i, Kt ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk a)).1)
      = ∑ a ∈ Finset.univ.erase i, I.K ((z (Fin.castLE hk i)).1 - (z (Fin.castLE hk a)).1) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : Fin.castLE hk i ≠ Fin.castLE hk a := by
      intro h
      apply (Finset.mem_erase.1 ha).1
      exact (Fin.castLE_injective hk h).symm
    exact (K_eq_of_rd_le hK (hz _ _ hne)).symm
  simp only [Fin.castLEEmb_apply]
  rw [hsum]
  abel


/-- The velocity-gradient part of `genK` is linear in the drift. -/
theorem genK_sub_zero {k : ℕ} (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (β : Fin k → Pos) :
    genK σ ψ z β - genK σ ψ z (fun _ => 0)
      = ∑ i : Fin k, inner ℝ (β i) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  unfold genK
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_zero_left]
  ring

/-- The external-drift integrand is measurable in the configuration and the particle `y`. -/
theorem measurable_extG {k : ℕ} (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ) {F : Pos → Pos}
    (hF : Measurable F) :
    Measurable fun q : (Fin k → Phase) × Phase =>
      ∑ i : Fin k, inner ℝ (F ((q.1 i).1 - q.2.1))
        (gradient (fun v => ψ (Function.update q.1 i ((q.1 i).1, v))) (q.1 i).2) := by
  have hdiff : ∀ i : Fin k, Measurable fun q : (Fin k → Phase) × Phase => (q.1 i).1 - q.2.1 := by
    intro i
    exact (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).sub
      (measurable_fst.comp measurable_snd)
  have hβ : Measurable fun q : (Fin k → Phase) × Phase => fun i : Fin k => F ((q.1 i).1 - q.2.1) :=
    measurable_pi_iff.2 fun i => hF.comp (hdiff i)
  have hc : Measurable fun p : (Fin k → Phase) × (Fin k → Pos) => genK σ ψ p.1 p.2 :=
    (continuous_genK hψ σ).measurable
  have hz : Measurable fun q : (Fin k → Phase) × Phase => ((q.1, fun _ : Fin k => (0 : Pos)) :
      (Fin k → Phase) × (Fin k → Pos)) :=
    Measurable.prodMk measurable_fst measurable_const
  have hp : Measurable fun q : (Fin k → Phase) × Phase => ((q.1, fun i : Fin k => F ((q.1 i).1 - q.2.1)) :
      (Fin k → Phase) × (Fin k → Pos)) :=
    Measurable.prodMk measurable_fst hβ
  have hmeas := (hc.comp hp).sub (hc.comp hz)
  have hfun : (fun q : (Fin k → Phase) × Phase =>
      ∑ i : Fin k, inner ℝ (F ((q.1 i).1 - q.2.1))
        (gradient (fun v => ψ (Function.update q.1 i ((q.1 i).1, v))) (q.1 i).2))
      = fun q => genK σ ψ q.1 (fun i : Fin k => F ((q.1 i).1 - q.2.1))
          - genK σ ψ q.1 (fun _ : Fin k => (0 : Pos)) :=
    funext fun q => (genK_sub_zero σ ψ q.1 (fun i : Fin k => F ((q.1 i).1 - q.2.1))).symm
  rw [hfun]
  exact hmeas

/-- The external-drift integrand is bounded by the bound of `F` times the gradient bound. -/
theorem abs_extG_le {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {Kψ : ℝ} (hψ : IsC3b ψ Kψ) {F : Pos → Pos} {B : ℝ}
    (hF : ∀ x, ‖F x‖ ≤ B) (z : Fin k → Phase) (y : Phase) :
    |∑ i : Fin k, inner ℝ (F ((z i).1 - y.1))
        (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)| ≤ k * (B * Kψ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hF 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin k, |inner ℝ (F ((z i).1 - y.1))
      (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)| ≤ B * Kψ := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hF _) (gradVel_norm_le hψ z i (z i).1 (z i).2) (norm_nonneg _) hB0
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp

/-- Auxiliary lemma `cW_nonneg` for the `k < N` marginal inequality. -/
theorem cW_nonneg (N : ℕ) (hN : 2 ≤ N) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hCs : 0 ≤ Cs) (u : ℝ≥0) (p : Samp (UH N) N) :
    0 ≤ cW N Cs G Zr u p := by
  unfold cW
  refine le_min (Wk_nonneg N G Cs hCs (Zr u p)) ?_
  have hlog : 0 ≤ Lg N := by
    unfold Lg
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  exact mul_nonneg (mul_nonneg hCs (sq_nonneg _)) hlog

/-- Auxiliary lemma `Aint_nonneg_of_cont` for the `k < N` marginal inequality. -/
theorem Aint_nonneg_of_cont (N : ℕ) (hN : 2 ≤ N) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hCs : 0 ≤ Cs) (t : ℝ≥0) (p : Samp (UH N) N) :
    0 ≤ Aint N ε A0 A M Cs G Zr t p := by
  unfold Aint
  refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun u _ => ?_
  split_ifs
  · exact cW_nonneg N hN ε A0 A M Cs G Zr hCs _ p
  · exact le_rfl

/-- The `(k+1)`-particle identity for bounded-free integrands (measurability only). -/
theorem integral_muK_succ_meas (I : Interaction) {Kt : Pos → Pos} {N : ℕ} (hN : 2 ≤ N)
    (hK : RegKernel I (rStarE N I.ε / 2) Kt) {ν : Measure (UH N)} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (A0 A M Cs : ℝ) (hM0 : 0 ≤ M) {k : ℕ} (hkN : k < N)
    (G : (Fin k → Phase) → Phase → ℝ) (hG : Measurable fun q : (Fin k → Phase) × Phase => G q.1 q.2)
    (t : ℝ≥0) :
    ∫ zyu, G (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k))
        ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t)
      = ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le G t ⟨k, hkN⟩ p ∂(Pr ν W) := by
  obtain ⟨C1, hS1⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ (Nat.succ_le_of_lt hkN) hM0
  have hZt : Measurable (Zk N I.ε A0 A M I.geom Zr (Nat.succ_le_of_lt hkN) t) :=
    ((hS1.adapted t).mono (filt_le t) le_rfl)
  have hζm : Measurable (zeta1 N I.ε A0 A M I.geom Zr) := measurable_zeta hS1
  have hstop := isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZ.cont hZ.adapted
  have hAt : Measurable (Aint N I.ε A0 A M Cs I.geom Zr t) :=
    ((Aint_adapted N I.ε A0 A M Cs I.geom Zr hZ.cont hZ.adapted hstop t).mono (filt_le t) le_rfl)
  have hpair : Measurable fun zyu : Fin (k + 1) → Phase =>
      ((fun i => zyu (Fin.castSucc i)), zyu (Fin.last k)) :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)).prodMk
      (measurable_pi_apply (Fin.last k))
  have hf : Measurable fun zyu : Fin (k + 1) → Phase => G (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k)) :=
    hG.comp hpair
  unfold muK
  rw [integral_survMeasure_meas t hZt hζm hAt hf]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [exchIntegrand]
  rfl


/-- The external-drift integrand with the regularised kernel `Kt`. -/
@[irreducible] noncomputable def extKt {k : ℕ} (Kt : Pos → Pos) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (y : Phase) :
    ℝ :=
  ∑ i : Fin k, inner ℝ (Kt ((z i).1 - y.1))
    (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

/-- The external-drift integrand with the true kernel `I.K`. -/
@[irreducible] noncomputable def extI {k : ℕ} (I : Interaction) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (y : Phase) :
    ℝ :=
  ∑ i : Fin k, inner ℝ (I.K ((z i).1 - y.1))
    (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

/-- Auxiliary lemma `measurable_extKt` for the `k < N` marginal inequality. -/
theorem measurable_extKt {k : ℕ} (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {Kt : Pos → Pos} (hKm : Measurable Kt) :
    Measurable fun q : (Fin k → Phase) × Phase => extKt Kt ψ q.1 q.2 := by
  unfold extKt
  exact measurable_extG σ hψ hKm

/-- Auxiliary lemma `measurable_extI` for the `k < N` marginal inequality. -/
theorem measurable_extI {k : ℕ} (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (I : Interaction) :
    Measurable fun q : (Fin k → Phase) × Phase => extI I ψ q.1 q.2 := by
  unfold extI
  exact measurable_extG σ hψ (measurable_interaction_K I)

/-- Auxiliary lemma `Wk_fin_nonneg` for the `k < N` marginal inequality. -/
theorem Wk_fin_nonneg (G : Geometry) (N k : ℕ) {Cs : ℝ} (hCs : 0 ≤ Cs) (z : Fin k → Phase) :
    0 ≤ Wk G N k Cs z := by
  unfold Wk
  refine mul_nonneg hCs (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
  · exact le_rfl

/-- The exchange integrand with the regularised external drift is bounded. -/
theorem abs_exch_le (I : Interaction) (N : ℕ) (hN : 2 ≤ N) (ε A0 A M Cs : ℝ) (Zr : ℝ≥0 → Samp (UH N) N → Config N)
    {k : ℕ} (hk : k ≤ N) (hCs : 0 ≤ Cs) {Kt : Pos → Pos} {B : ℝ} (hB : ∀ x, ‖Kt x‖ ≤ B)
    {ψ : (Fin k → Phase) → ℝ} {K3 : ℝ} (hψ3 : IsC3b ψ K3) (t : ℝ≥0) (j : Fin N) (p : Samp (UH N) N) :
    |exchIntegrand I N ε A0 A M Cs Zr hk (extKt Kt ψ) t j p| ≤ k * (B * K3) := by
  have hC : 0 ≤ (k : ℝ) * (B * K3) := by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hK0 : 0 ≤ K3 := (norm_nonneg _).trans (hψ3.bound1 0)
    positivity
  unfold exchIntegrand
  split_ifs
  · have hA := Aint_nonneg_of_cont N hN ε A0 A M Cs I.geom Zr hCs t p
    have he : Real.exp (-Aint N ε A0 A M Cs I.geom Zr t p) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    have hbd : |extKt Kt ψ (Zk N ε A0 A M I.geom Zr hk t p)
        (Zr (stopT (zeta1 N ε A0 A M I.geom Zr p) t) p j)| ≤ k * (B * K3) :=
      by unfold extKt; exact abs_extG_le hψ3 hB _ _
    calc |Real.exp (-Aint N ε A0 A M Cs I.geom Zr t p) * extKt Kt ψ (Zk N ε A0 A M I.geom Zr hk t p)
          (Zr (stopT (zeta1 N ε A0 A M I.geom Zr p) t) p j)|
        = Real.exp (-Aint N ε A0 A M Cs I.geom Zr t p) * |extKt Kt ψ (Zk N ε A0 A M I.geom Zr hk t p)
          (Zr (stopT (zeta1 N ε A0 A M I.geom Zr p) t) p j)| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * (k * (B * K3)) := mul_le_mul he hbd (abs_nonneg _) zero_le_one
      _ = k * (B * K3) := one_mul _
  · rw [abs_zero]
    exact hC

/-- Auxiliary lemma `card_filter_fin` for the `k < N` marginal inequality. -/
theorem card_filter_fin (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter (fun j : Fin N => k ≤ j.val)).card = N - k := by
  have h : (Finset.univ.filter (fun j : Fin N => k ≤ j.val)).map Fin.valEmbedding = Finset.Ico k N := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ico]

/-- The exchange integrand is integrable (bounded and measurable on a probability space). -/
theorem integrable_exch (I : Interaction) {N : ℕ} (hN : 2 ≤ N) {Kt : Pos → Pos}
    (hK : RegKernel I (rStarE N I.ε / 2) Kt) {ν : Measure (UH N)} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (A0 A M Cs : ℝ) (hM0 : 0 ≤ M) (hCs : 0 ≤ Cs) {k : ℕ} (hk : k ≤ N) {B : ℝ}
    (hB : ∀ x, ‖Kt x‖ ≤ B) {ψ : (Fin k → Phase) → ℝ} {K3 : ℝ} (hψ3 : IsC3b ψ K3) (t : ℝ≥0) (j : Fin N) :
    Integrable (fun p => exchIntegrand I N I.ε A0 A M Cs Zr hk (extKt Kt ψ) t j p) (Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  obtain ⟨C0, hS0⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ hk hM0
  obtain ⟨C1, hSN⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ (le_refl N) hM0
  have hζm : Measurable (zeta1 N I.ε A0 A M I.geom Zr) := measurable_zeta hS0
  have hZt : Measurable (Zk N I.ε A0 A M I.geom Zr hk t) := (hS0.adapted t).mono (filt_le t) le_rfl
  have hZN : Measurable (Zk N I.ε A0 A M I.geom Zr (le_refl N) t) :=
    (hSN.adapted t).mono (filt_le t) le_rfl
  have hstop := isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZ.cont hZ.adapted
  have hAt : Measurable (Aint N I.ε A0 A M Cs I.geom Zr t) :=
    ((Aint_adapted N I.ε A0 A M Cs I.geom Zr hZ.cont hZ.adapted hstop t).mono (filt_le t) le_rfl)
  obtain ⟨L, hL⟩ := hK.lip
  have hGm := measurable_extKt I.σ (ψ := ψ) (hψ3.contDiff.of_le (by norm_num)) hL.continuous.measurable
  have hZj : Measurable fun p => Zr (stopT (zeta1 N I.ε A0 A M I.geom Zr p) t) p j :=
    (measurable_pi_apply j).comp hZN
  have hmeas : Measurable fun p => exchIntegrand I N I.ε A0 A M Cs Zr hk (extKt Kt ψ) t j p := by
    unfold exchIntegrand
    refine Measurable.ite (measurableSet_lt measurable_const hζm) ?_ measurable_const
    exact (Real.continuous_exp.measurable.comp hAt.neg).mul (hGm.comp (hZt.prodMk hZj))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (k * (B * K3)) (ae_of_all _ fun p => ?_)
  simpa [Real.norm_eq_abs] using abs_exch_le I N hN I.ε A0 A M Cs Zr hk hCs hB hψ3 t j p

/-- On the muK(k+1) measure the true kernel `I.K` may be replaced by the regularised `Kt`. -/
theorem integral_muK_succ_extI_eq (I : Interaction) {N : ℕ} (hN : 2 ≤ N) {Kt : Pos → Pos}
    (hK : RegKernel I (rStarE N I.ε / 2) Kt) {ν : Measure (UH N)} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (A0 A M Cs : ℝ) (hM0 : 0 ≤ M) {k : ℕ} (hkN : k < N) {ψ : (Fin k → Phase) → ℝ}
    (hψ2 : ContDiff ℝ 2 ψ) (t : ℝ≥0) :
    ∫ zyu, extI I ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k))
        ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t)
      = ∫ zyu, extKt Kt ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k))
        ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t) := by
  obtain ⟨C1, hS1⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ (Nat.succ_le_of_lt hkN) hM0
  have hZt : Measurable (Zk N I.ε A0 A M I.geom Zr (Nat.succ_le_of_lt hkN) t) :=
    ((hS1.adapted t).mono (filt_le t) le_rfl)
  have hζm : Measurable (zeta1 N I.ε A0 A M I.geom Zr) := measurable_zeta hS1
  have hstop := isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZ.cont hZ.adapted
  have hAt : Measurable (Aint N I.ε A0 A M Cs I.geom Zr t) :=
    ((Aint_adapted N I.ε A0 A M Cs I.geom Zr hZ.cont hZ.adapted hstop t).mono (filt_le t) le_rfl)
  have hpair : Measurable fun zyu : Fin (k + 1) → Phase =>
      ((fun i => zyu (Fin.castSucc i)), zyu (Fin.last k)) :=
    (measurable_pi_iff.2 fun i => measurable_pi_apply (Fin.castSucc i)).prodMk
      (measurable_pi_apply (Fin.last k))
  have hfI : Measurable fun zyu : Fin (k + 1) → Phase =>
      extI I ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k)) :=
    (measurable_extI I.σ hψ2 I).comp hpair
  obtain ⟨L, hL⟩ := hK.lip
  have hfK : Measurable fun zyu : Fin (k + 1) → Phase =>
      extKt Kt ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k)) :=
    (measurable_extKt I.σ hψ2 hL.continuous.measurable).comp hpair
  unfold muK
  rw [integral_survMeasure_meas t hZt hζm hAt hfI, integral_survMeasure_meas t hZt hζm hAt hfK]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hl : (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
  · simp only [hl, ↓reduceIte]
    congr 1
    rw [Zk_of_lt N I.ε A0 A M I.geom Zr _ t p hl]
    have hrS := rStarE_pos N hN I.ε
    have hgood := good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p t hl
    unfold extI extKt
    dsimp only
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : Fin.castLE (Nat.succ_le_of_lt hkN) (Fin.castSucc i)
        ≠ Fin.castLE (Nat.succ_le_of_lt hkN) (Fin.last k) := by
      intro h
      have h' := congrArg Fin.val h
      simp only [Fin.val_castLE, Fin.val_castSucc, Fin.val_last] at h'
      have := i.isLt
      omega
    have hx : rStarE N I.ε / 2 ≤ Metric.infDist
        ((Zr t p (Fin.castLE (Nat.succ_le_of_lt hkN) (Fin.castSucc i))).1
          - (Zr t p (Fin.castLE (Nat.succ_le_of_lt hkN) (Fin.last k))).1) I.geom.periods := by
      have h1 := hgood.1 _ _ hne
      unfold rd at h1
      linarith
    rw [K_eq_of_rd_le hK hx]
  · simp [hl]


/-- The margin term of the Dynkin inequality (the external drift paired with the velocity gradient, on the
live set) equals `N^{-1}` times the sum over the external particles `j ≥ k` of the exchange integrands,
and by exchangeability this is `(N-k)/N` times the `(k+1)`-particle integral of the external drift. -/
theorem margin_eq_exch (I : Interaction) {N : ℕ} (hN : 2 ≤ N) {Kt : Pos → Pos}
    (hK : RegKernel I (rStarE N I.ε / 2) Kt) {ν : Measure (UH N)} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    (A0 A M Cs : ℝ) (hM0 : 0 ≤ M) (hCs : 0 ≤ Cs) {k : ℕ} (hkN : k < N)
    {B : ℝ} (hB : ∀ x, ‖Kt x‖ ≤ B) {ψ : (Fin k → Phase) → ℝ} {K3 : ℝ} (hψ3 : IsC3b ψ K3) (t : ℝ≥0) :
    ∫ p, (if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
        Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr t p) *
          ∑ i : Fin k, inner ℝ
            ((if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
                forceKt Kt N (Zr t p) (Fin.castLE hkN.le i) else 0)
              - intForce I N (Zk N I.ε A0 A M I.geom Zr hkN.le t p) i)
            (gradient (fun v => ψ (Function.update (Zk N I.ε A0 A M I.geom Zr hkN.le t p) i
              ((Zk N I.ε A0 A M I.geom Zr hkN.le t p i).1, v))) (Zk N I.ε A0 A M I.geom Zr hkN.le t p i).2)
        else 0) ∂(Pr ν W)
      = ((N - k : ℝ) / N) * ∫ zyu, extI I ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k))
        ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hkN) t) := by
  haveI := hW.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hz0 : ∀ p : Samp (UH N) N, (if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
        Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr t p) *
          ∑ i : Fin 0, inner ℝ
            ((if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
                forceKt Kt N (Zr t p) (Fin.castLE hkN.le i) else 0)
              - intForce I N (Zk N I.ε A0 A M I.geom Zr hkN.le t p) i)
              (gradient (fun v => ψ (Function.update (Zk N I.ε A0 A M I.geom Zr hkN.le t p) i
                ((Zk N I.ε A0 A M I.geom Zr hkN.le t p i).1, v))) (Zk N I.ε A0 A M I.geom Zr hkN.le t p i).2)
        else 0) = 0 := fun p => by simp
    have hext0 : ∀ zyu : Fin (0 + 1) → Phase, extI I ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last 0)) = 0 :=
      fun zyu => by simp [extI]
    rw [integral_congr_ae (ae_of_all _ hz0), integral_zero]
    simp only [hext0, integral_zero, mul_zero, Nat.cast_zero, sub_zero]
  · have hrS := rStarE_pos N hN I.ε
    have hkey : ∀ p : Samp (UH N) N,
        (if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
          Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr t p) *
            ∑ i : Fin k, inner ℝ
              ((if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p then
                  forceKt Kt N (Zr t p) (Fin.castLE hkN.le i) else 0)
                - intForce I N (Zk N I.ε A0 A M I.geom Zr hkN.le t p) i)
              (gradient (fun v => ψ (Function.update (Zk N I.ε A0 A M I.geom Zr hkN.le t p) i
                ((Zk N I.ε A0 A M I.geom Zr hkN.le t p i).1, v))) (Zk N I.ε A0 A M I.geom Zr hkN.le t p i).2)
          else 0)
        = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
            exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t j p := by
      intro p
      by_cases hl : (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
      · have hgood := good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p t hl
        have hz : ∀ a b : Fin N, a ≠ b → rStarE N I.ε / 2 ≤ rd I.geom (Zr t p a).1 (Zr t p b).1 := by
          intro a b hab
          have h1 := hgood.1 a b hab
          linarith
        rw [Zk_of_lt N I.ε A0 A M I.geom Zr hkN.le t p hl]
        unfold exchIntegrand
        simp only [hl, ↓reduceIte, stopT_of_lt' hl]
        rw [Zk_of_lt N I.ε A0 A M I.geom Zr hkN.le t p hl]
        unfold extKt
        have hsplit : ∀ i : Fin k, forceKt Kt N (Zr t p) (Fin.castLE hkN.le i)
            - intForce I N (fun j : Fin k => Zr t p (Fin.castLE hkN.le j)) i
            = (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
                Kt ((Zr t p (Fin.castLE hkN.le i)).1 - (Zr t p j).1) :=
          fun i => forceKt_sub_intForce I hK N hkN.le (Zr t p) hz i
        simp only [hsplit]
        have hsm : ∀ (i : Fin k),
            inner ℝ ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
                Kt ((Zr t p (Fin.castLE hkN.le i)).1 - (Zr t p j).1))
              (gradient (fun v => ψ (Function.update (fun j : Fin k => Zr t p (Fin.castLE hkN.le j)) i
                ((Zr t p (Fin.castLE hkN.le i)).1, v))) (Zr t p (Fin.castLE hkN.le i)).2)
            = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
                inner ℝ (Kt ((Zr t p (Fin.castLE hkN.le i)).1 - (Zr t p j).1))
                  (gradient (fun v => ψ (Function.update (fun j : Fin k => Zr t p (Fin.castLE hkN.le j)) i
                    ((Zr t p (Fin.castLE hkN.le i)).1, v))) (Zr t p (Fin.castLE hkN.le i)).2) := by
          intro i
          rw [real_inner_smul_left, sum_inner]
        simp only [hsm, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        ring
      · simp [hl, exchIntegrand]
    have hψ2 : ContDiff ℝ 2 ψ := hψ3.contDiff.of_le (by norm_num)
    obtain ⟨L, hL⟩ := hK.lip
    have hGm : Measurable fun q : (Fin k → Phase) × Phase => extKt Kt ψ q.1 q.2 :=
      measurable_extKt I.σ hψ2 hL.continuous.measurable
    have hint : ∀ j : Fin N, Integrable
        (fun p => exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t j p) (Pr ν W) :=
      fun j => integrable_exch I hN hK hW hZ A0 A M Cs hM0 hCs hkN.le hB hψ3 t j
    have hstep1 : ∫ p, (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
        exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t j p ∂(Pr ν W)
        = (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
          ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t j p ∂(Pr ν W) := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => hint j)]
    have hstep2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
          ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t j p ∂(Pr ν W)
        = ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
          ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t ⟨k, hkN⟩ p ∂(Pr ν W) :=
      Finset.sum_congr rfl fun j hj => integral_exch_swap I hK hZ hsym I.ε A0 A M Cs hkN hk1 j
        (Finset.mem_filter.1 hj).2 (extKt Kt ψ) t
    have hstep3 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j.val),
          ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t ⟨k, hkN⟩ p ∂(Pr ν W)
        = ((N : ℝ) - k) * ∫ p, exchIntegrand I N I.ε A0 A M Cs Zr hkN.le (extKt Kt ψ) t ⟨k, hkN⟩ p
            ∂(Pr ν W) := by
      rw [Finset.sum_const, card_filter_fin N k hkN.le, nsmul_eq_mul, Nat.cast_sub hkN.le]
    have hconv := integral_muK_succ_extI_eq I hN hK hW hZ A0 A M Cs hM0 hkN hψ2 t
    have hmeas := integral_muK_succ_meas I hN hK hW hZ A0 A M Cs hM0 hkN (extKt Kt ψ) hGm t
    rw [integral_congr_ae (ae_of_all _ hkey), hstep1, hstep2, hstep3, hconv, ← hmeas]
    ring

/-- **The weak form of `eq:marginal` (`k < N`).** For `ψ ∈ C_c^∞`, `ψ ≥ 0`, and `0 ≤ s ≤ t ≤ T`: the
`k`-particle law satisfies the Dynkin inequality with the internal force `intForce` and the killing `W_k`,
and the external drift contributes `((N-k)/N) ∫ ∑_i ⟨K(x_i - y), ∇_{v_i}ψ⟩ dμ^{(k+1)}_u`.
Hypotheses added relative to the blueprint: `2 ≤ N` and `0 ≤ M` (needed by `stoppedSys_Zk`). -/
theorem hier_weak_ineq {ρ : ℝ} {I : Interaction} {N : ℕ} {Kt : Pos → Pos} {A0 A M Cs : ℝ}
    {ν : Measure (UH N)} [IsFiniteMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hN : 2 ≤ N) (hM0 : 0 ≤ M)
    (hK : RegKernel I ρ Kt) (hρ : ρ = rStarE N I.ε / 2) (hCs : 0 ≤ Cs)
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr) (hW : IsWienerMeasure W)
    (hsym : ∀ π : Equiv.Perm (Fin N), (∀ i : Fin N, i.val = 0 → π i = i) →
      ν.map (fun u : UH N => ((fun i => u.1 (π i)), u.2)) = ν)
    {k : ℕ} (hk : k < N) (T : ℝ≥0) {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T) :
    ∫ z, ψ z ∂(muK N I.ε A0 A M Cs I.geom ν W Zr hk.le t)
      ≤ ∫ z, ψ z ∂(muK N I.ε A0 A M Cs I.geom ν W Zr hk.le s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ((∫ z, (genK I.σ ψ z (intForce I N z) - Wk I.geom N k Cs z * ψ z)
            ∂(muK N I.ε A0 A M Cs I.geom ν W Zr hk.le u.toNNReal))
          + ((N - k : ℝ) / N) * ∫ zyu : Fin (k + 1) → Phase, ∑ i : Fin k,
              inner ℝ (I.K ((zyu (Fin.castSucc i)).1 - (zyu (Fin.last k)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin k => zyu (Fin.castSucc j)) i
                  ((zyu (Fin.castSucc i)).1, v))) (zyu (Fin.castSucc i)).2)
              ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hk) u.toNNReal)) := by
  subst hρ
  obtain ⟨B, hB⟩ := hK.bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hrS := rStarE_pos N hN I.ε
  have hσ : 0 ≤ I.σ := I.σ_pos.le
  obtain ⟨C0, hS0⟩ := stoppedSys_Zk N I hN I.ε A0 A M hK hW hZ hk.le hM0
  have hS := stoppedSys_mono_C hS0 (le_max_left C0 B)
  have hkill := killRate_cW N I.ε A0 A M Cs I.geom hCs (by omega : 1 ≤ N) Zr hZ.cont hZ.adapted
    (isStopTime_zeta1 N I.ε A0 A M I.geom Zr hZ.cont hZ.adapted)
  obtain ⟨K3, hψ3⟩ := isC3b_of_contDiff_compact hψ hψc
  have hb0b : ∀ (u : ℝ≥0) (p : Samp (UH N) N), (u : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p →
      ∀ i : Fin k, ‖intForce I N (Zk N I.ε A0 A M I.geom Zr hk.le u p) i‖ ≤ max C0 B := by
    intro u p hu i
    rw [Zk_of_lt N I.ε A0 A M I.geom Zr hk.le u p hu]
    have hg := good_of_lt_zeta1 N I.ε A0 A M I.geom Zr p u hu
    have hz : ∀ a b : Fin k, a ≠ b →
        rStarE N I.ε / 2 ≤ rd I.geom (Zr u p (Fin.castLE hk.le a)).1 (Zr u p (Fin.castLE hk.le b)).1 := by
      intro a b hab
      have h1 := hg.1 (Fin.castLE hk.le a) (Fin.castLE hk.le b)
        (fun h => hab (Fin.castLE_injective _ h))
      linarith
    exact (intForce_norm_le hK N hk.le hB hB0 hz i).trans (le_max_right _ _)
  have key := dynkin_marginal hW hS hσ hkill hψ3 hψ0 hst (fun z => intForce I N z)
    (measurable_intForce I N k) hb0b (fun z => Wk I.geom N k Cs z) (measurable_Wk_fin I.geom N k Cs)
    (fun z => Wk_fin_nonneg I.geom N k hCs z)
    (fun u p hu => Wk_fin_le_cW N hN I.ε A0 A M Cs I.geom Zr hCs hk.le u p hu)
  refine le_trans key (le_of_eq ?_)
  congr 1
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  have hmarg := margin_eq_exch I hN hK hW hZ hsym A0 A M Cs hM0 hCs hk hB hψ3 u.toNNReal
  have hextU : (∫ zyu : Fin (k + 1) → Phase, ∑ i : Fin k,
              inner ℝ (I.K ((zyu (Fin.castSucc i)).1 - (zyu (Fin.last k)).1))
                (gradient (fun v => ψ (Function.update (fun j : Fin k => zyu (Fin.castSucc j)) i
                  ((zyu (Fin.castSucc i)).1, v))) (zyu (Fin.castSucc i)).2)
              ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hk) u.toNNReal))
      = ∫ zyu, extI I ψ (fun i => zyu (Fin.castSucc i)) (zyu (Fin.last k))
        ∂(muK N I.ε A0 A M Cs I.geom ν W Zr (Nat.succ_le_of_lt hk) u.toNNReal) := by
    unfold extI
    rfl
  rw [hextU]
  congr 1
  convert hmarg using 2
  funext p
  by_cases h : (u.toNNReal : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
  · simp [live, h]
  · simp [live, h]

end

end VPFPChaos.Hierarchy
