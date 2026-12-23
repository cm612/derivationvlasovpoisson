module

public import VPFPChaos.Stops.Original
public import VPFPChaos.Endgame.Statements
public import VPFPChaos.Forward.PkWeak
public import VPFPChaos.Hierarchy.JointDensity

/-! T5: the signed external flux and the pair Dynkin formula for the original stop. -/

@[expose] public section

namespace VPFPChaos.Stops

open CoulombCutoff VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Endgame
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal
open Classical

theorem Jreg_pairing_C3b (I : Interaction) (A : ℝ) {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {Cg : ℝ} {𝒦 : Set (Fin (k + 1) → Phase)} (h𝒦 : IsCompact 𝒦)
    {g : (Fin (k + 1) → Phase) → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgb : ∀ z, g z ≤ Cg ∧ (z ∉ 𝒦 → g z = 0))
    (hgood : ∀ z, ¬ GoodConf I A N z → g z = 0) {ψ : (Fin k → Phase) → ℝ} {Kψ : ℝ} (hKψ : IsC3b ψ Kψ) :
    ((N - k : ℝ) / N) * ∫ zyu : Fin (k + 1) → Phase, ∑ i : Fin k,
        inner ℝ (I.K ((zyu (Fin.castSucc i)).1 - (zyu (Fin.last k)).1))
          (gradient (fun v => ψ (Function.update (fun j : Fin k => zyu (Fin.castSucc j)) i
            ((zyu (Fin.castSucc i)).1, v))) (zyu (Fin.castSucc i)).2)
        ∂(volume.withDensity fun z => ENNReal.ofReal (g z))
      = ∑ i : Fin k, ∫ z, inner ℝ (Jreg I N k i g z) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  have hψ := hKψ.contDiff
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hcontfd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨BK, hBK0, hBK⟩ := K_pair_bdd I A hN k
  have hCg : 0 ≤ max Cg 0 := le_max_right _ _
  have hpi : ∀ i : Fin k, Measurable (pairInt I ψ g i) := by
    intro i
    have hΦ : Continuous fun p : (Fin k → Phase) × Pos => fderiv ℝ ψ p.1 (linV i p.2) :=
      (hcontfd.comp continuous_fst).clm_apply ((linV i).continuous.comp continuous_snd)
    have hz0 : Measurable fun w : Fin (k + 1) → Phase => fun j : Fin k => w (Fin.castSucc j) := by
      fun_prop
    have hsub : Measurable fun w : Fin (k + 1) → Phase => (w (Fin.castSucc i)).1 - (w (Fin.last k)).1 := by
      fun_prop
    have hKw : Measurable fun w : Fin (k + 1) → Phase => I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1) :=
      (measurable_interaction_K I).comp hsub
    have hfd : Measurable fun w : Fin (k + 1) → Phase =>
        fderiv ℝ ψ (fun j : Fin k => w (Fin.castSucc j)) (linV i (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))) :=
      hΦ.measurable.comp (hz0.prodMk hKw)
    have heq : pairInt I ψ g i = fun w => g w * fderiv ℝ ψ (fun j : Fin k => w (Fin.castSucc j))
        (linV i (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))) := by
      funext w
      unfold pairInt
      congr 1
      exact inner_gradient_slice_v ψ (fun j : Fin k => w (Fin.castSucc j)) i _ (hdiff _)
    rw [heq]
    exact hg.mul hfd
  have hpb : ∀ (i : Fin k) (w : Fin (k + 1) → Phase), ‖pairInt I ψ g i w‖ ≤ max Cg 0 * (BK * Kψ) := by
    intro i w
    unfold pairInt
    by_cases hg' : g w = 0
    · rw [hg', zero_mul, norm_zero]
      exact mul_nonneg hCg (mul_nonneg hBK0 ((norm_nonneg _).trans (hKψ.bound1 0)))
    · have hgc : GoodConf I A N w := by
        by_contra h
        exact hg' (hgood w h)
      rw [norm_mul, Real.norm_of_nonneg (hg0 w)]
      refine mul_le_mul ((hgb w).1.trans (le_max_left _ _)) ?_ (norm_nonneg _) hCg
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hBK w hgc i) (gradVel_norm_le hKψ _ i _ _)
        (norm_nonneg _) hBK0)
  have hint : ∀ i : Fin k, Integrable (pairInt I ψ g i) := fun i =>
    integrable_of_bdd_supp h𝒦.isClosed.measurableSet h𝒦.measure_lt_top.ne (hpi i).aestronglyMeasurable
      (fun w => hpb i w) (fun w hw => by
        unfold pairInt
        rw [(hgb w).2 hw, zero_mul])
  have hstep : ∀ i : Fin k, (((N : ℝ) - k) / N) * ∫ w, pairInt I ψ g i w
      = ∫ z, inner ℝ (Jreg I N k i g z) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
    intro i
    rw [integral_snoc_eq k (hint i), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun zz => ?_)
    dsimp only
    rw [inner_gradient_slice_v ψ zz i _ (hdiff zz)]
    simp only [pairInt_snoc I hdiff g i zz]
    unfold Jreg
    rw [fderiv_smul_integral ψ zz i _ _ (integrable_yu_pair I A hN h𝒦 hg hg0 hgb hgood zz i)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun yu => ?_)
    simp only [map_smul, smul_eq_mul]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (g z))
    (ENNReal.measurable_ofReal.comp hg) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hfin : ∀ w, (ENNReal.ofReal (g w)).toReal • ∑ i : Fin k,
      inner ℝ (I.K ((w (Fin.castSucc i)).1 - (w (Fin.last k)).1))
        (gradient (fun v => ψ (Function.update (fun j : Fin k => w (Fin.castSucc j)) i
          ((w (Fin.castSucc i)).1, v))) (w (Fin.castSucc i)).2)
      = ∑ i : Fin k, pairInt I ψ g i w := by
    intro w
    rw [ENNReal.toReal_ofReal (hg0 w), smul_eq_mul, Finset.mul_sum]
    rfl
  simp only [hfin]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hstep i


/-- The velocity slice gradient is unchanged by a common spatial and velocity shift
of a translation invariant test. -/
theorem pairGradient_shift {k : ℕ} (ψ : (Fin k → Phase) → ℝ)
    (hinv : ∀ a b z, ψ (shift a b z) = ψ z) (a b : Pos) (z : Fin k → Phase) (i : Fin k) :
    gradient (fun v => ψ (Function.update (shift a b z) i (((shift a b z) i).1,v))) ((shift a b z) i).2 =
      gradient (fun v => ψ (Function.update z i ((z i).1,v))) (z i).2 := by
  let f := fun v : Pos => ψ (Function.update (shift a b z) i (((shift a b z) i).1,v))
  let g := fun v : Pos => ψ (Function.update z i ((z i).1,v))
  have he : (fun v => f (v+b)) = g := by
    funext v
    have hz : Function.update (shift a b z) i (((shift a b z) i).1,v+b) =
        shift a b (Function.update z i ((z i).1,v)) := by
      funext j; by_cases h : j = i
      · subst j; simp [shift]
      · simp [shift,Function.update_of_ne h]
    exact (congrArg ψ hz).trans (hinv a b _)
  change gradient f ((z i).2+b) = gradient g (z i).2
  unfold gradient
  rw [← fderiv_comp_add_right,he]

/-- The external pairing depends only on common phase-space differences. -/
theorem extI_shift {k : ℕ} (I : Interaction) (ψ : (Fin k → Phase) → ℝ)
    (hinv : ∀ a b z, ψ (shift a b z) = ψ z) (a b : Pos)
    (z : Fin k → Phase) (y : Phase) :
    extI I ψ (shift a b z) (y.1+a,y.2+b) = extI I ψ z y := by
  unfold extI
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairGradient_shift ψ hinv]
  simp [shift,add_sub_add_right_eq_sub]

/-- The triple external flux test for the tagged first two labels. -/
noncomputable def tripleFlux (I : Interaction) (ψ : (Fin 2 → Phase) → ℝ) (z : Fin 3 → Phase) : ℝ :=
  extI I ψ (fun i => z (Fin.castSucc i)) (z (Fin.last 2))

theorem tripleFlux_measurable (I : Interaction) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    Measurable (tripleFlux I ψ) := by
  unfold tripleFlux
  let f : (Fin 3 → Phase) → (Fin 2 → Phase) × Phase := fun z => ((fun i => z (Fin.castSucc i)), z (Fin.last 2))
  have hf : Measurable f := (measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castSucc i)).prodMk (measurable_pi_apply (Fin.last 2))
  exact (measurable_extI I.σ (hψ.contDiff.of_le (by norm_num)) I).comp hf

theorem tripleFlux_shift (I : Interaction) (ψ : (Fin 2 → Phase) → ℝ)
    (hinv : ∀ a b z, ψ (shift a b z) = ψ z) (a b : Pos) (z : Fin 3 → Phase) :
    tripleFlux I ψ (shift a b z) = tripleFlux I ψ z :=
  extI_shift I ψ hinv a b _ _

/-- Bound the external test on separated configurations, including shifted ones. -/
theorem abs_tripleFlux_le (I : Interaction) {ψ : (Fin 2 → Phase) → ℝ} {K B : ℝ}
    (hψ : IsC3b ψ K) (hB : 0 ≤ B) (z : Fin 3 → Phase)
    (hz : ∀ i : Fin 2, ‖I.K ((z (Fin.castSucc i)).1 - (z (Fin.last 2)).1)‖ ≤ B) :
    |tripleFlux I ψ z| ≤ 2 * (B * K) := by
  unfold tripleFlux extI
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ : Fin 2, B * K := Finset.sum_le_sum fun i _ =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hz i) (gradVel_norm_le hψ _ i _ _) (norm_nonneg _) hB)
    _ = _ := by simp

/-- The prefix of a good triple is good. -/
theorem goodConf_snoc_prefix (I : Interaction) (N : ℕ) (A : ℝ) (z : Fin 2 → Phase) (y : Phase)
    (h : GoodConf I A N (Fin.snoc (α := fun _ => Phase) z y)) : GoodConf I A N z := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    simpa using h.1 (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_injective _ |>.ne hij)
  · intro i j j' hij hij' hjj'
    simpa using h.2.1 (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc j')
      (Fin.castSucc_injective _ |>.ne hij) (Fin.castSucc_injective _ |>.ne hij') (Fin.castSucc_injective _ |>.ne hjj')
  · intro i
    have he := h.2.2 (Fin.castSucc i)
    rw [Fin.sum_univ_castSucc] at he
    simp only [Fin.snoc_castSucc,Fin.snoc_last] at he
    have hq : 0 ≤ Qf N (rd I.geom (z i).1 y.1) := by
      unfold Qf
      exact Real.rpow_nonneg (le_max_of_le_right (Real.rpow_nonneg (Nat.cast_nonneg N) _)) _
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_lt he

/-- Weighted Hölder with the root of the weighted Lp integral, on the good set. -/
theorem pair_weighted_holder (I : Interaction) (N : ℕ) (A l0 κ t : ℝ)
    (f g : (Fin 2 → Phase) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hs : ∀ z ∉ Aset I.ε I.geom N A 2, g z = 0) :
    (∫⁻ z, f z * g z) ≤
      (∫⁻ z, g z ^ (256 : ℝ) * ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z)) ^ (1/256 : ℝ) *
      (∫⁻ z in Aset I.ε I.geom N A 2, f z ^ (256/255 : ℝ) *
        ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z) ^ (-(1/255 : ℝ))) ^ (255/256 : ℝ) := by
  let S := Aset I.ε I.geom N A 2
  let w := fun z => ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z)
  have hwm : Measurable w := ENNReal.measurable_ofReal.comp (measurable_wk I N (by norm_num : 0 < 2) l0 κ t)
  have hw0 : ∀ z, w z ≠ 0 := fun z => (ENNReal.ofReal_pos.mpr (wk_pos I N _ _ _ _ z)).ne'
  have hwt : ∀ z, w z ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hSm : MeasurableSet S := measurableSet_Aset _ _ _ _ _
  have hF : Measurable (S.indicator f) := hf.indicator hSm
  have hH := holder_weighted volume (S.indicator f) g w 1 hF.aemeasurable hg.aemeasurable
    hwm.aemeasurable hw0 hwt one_ne_zero ENNReal.one_ne_top
  simp only [mul_one,one_div] at hH
  have hL := ENNReal.rpow_le_rpow hH (by norm_num : (0:ℝ) ≤ 1/256)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul] at hL
  norm_num at hL
  have hLHS : (∫⁻ z, S.indicator f z * g z) = ∫⁻ z, f z * g z := by
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ S
    · simp [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz,hs z hz,mul_zero,mul_zero]
  have hRHS : (∫⁻ z, S.indicator f z ^ (256/255 : ℝ) * (w z)⁻¹ ^ (1/255 : ℝ)) =
      ∫⁻ z in S, f z ^ (256/255 : ℝ) * w z ^ (-(1/255 : ℝ)) := by
    rw [← lintegral_indicator hSm]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz, ENNReal.inv_rpow,ENNReal.rpow_neg]
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,ENNReal.zero_rpow_of_pos (by norm_num),zero_mul]
  rw [hLHS,hRHS] at hL
  simpa only [show (256:ℝ) = ((256:ℕ):ℝ) by norm_num, ENNReal.rpow_natCast, w, S] using hL


variable {I : Interaction}

/-- The signed triple integral bound. The weighted estimate is on the conditional
external drift, not its absolute value before integrating out the third particle. -/
theorem marked_triple_flux_bound (D : ExitData I) (h3 : 3 ≤ D.N)
    (t : ℝ≥0) (ht : t ≤ D.T) {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    ENNReal.ofReal |(((D.N : ℝ)-2)/D.N) * ∫ z, tripleFlux I ψ z ∂(D.mu h3 t)| ≤
      2 * ENNReal.ofReal (D.CA * D.C0 ^ 3) ^ (1/256 : ℝ) *
        (∫⁻ z in Aset I.ε I.geom D.N D.A 2, ENNReal.ofReal (gradV ψ z) ^ (256/255 : ℝ) *
          ENNReal.ofReal (wk I D.N (by norm_num : 0 < 2) D.l0 D.κ t z) ^ (-(1/255 : ℝ))) ^ (255/256 : ℝ) := by
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  have hΛ : 0 ≤ D.Λ := le_trans (D.hf.2.1 0) (D.hf.2.2.1 0)
  have hμN := pi_initial_le D.N D.fIn D.hf.1 D.hf.2.2.1 hΛ
  obtain ⟨g, hgm, hg0, ⟨Cg,𝒦,h𝒦,hgb⟩, hgood, hden⟩ :=
    exists_joint_density I D.N D.A0 D.A D.M D.Cs D.hCs D.hK D.hW D.hZ hμN rfl h3 D.T
  let g' := g (t : ℝ)
  have hgm' : Measurable g' := hgm.comp (measurable_const.prodMk measurable_id)
  have hg' : Integrable g' := integrable_of_bdd_supp h𝒦.isClosed.measurableSet h𝒦.measure_lt_top.ne
    hgm'.aestronglyMeasurable (fun z => by rw [Real.norm_of_nonneg (hg0 _ _)]; exact (hgb _ _).1)
    (fun z hz => (hgb _ _).2 hz)
  have hfin := isFiniteMeasure_withDensity_ofReal hg'.2
  have hden' : D.mu h3 t = volume.withDensity (fun z => ENNReal.ofReal (g' z)) := hden t ht
  rw [hden']
  have hp := Jreg_pairing_C3b I D.A (by omega : 2 ≤ D.N) 2 h𝒦 hgm' (hg0 _) (hgb _) (hgood _) hψ
  unfold tripleFlux extI
  norm_num only [Nat.cast_ofNat] at hp
  rw [hp]
  let grad := fun (i : Fin 2) (z : Fin 2 → Phase) => gradient (fun v => ψ (Function.update z i ((z i).1,v))) (z i).2
  have hgradm : ∀ i, Measurable fun z => ‖grad i z‖ := by
    intro i
    have hF : Differentiable ℝ ψ := hψ.contDiff.differentiable (by norm_num)
    have hcont : Continuous fun z : Fin 2 → Phase => grad i z := by
      have hG : ∀ z : Fin 2 → Phase, grad i z =
          (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ ψ z).comp (linV i)) := by
        intro z
        apply ext_inner_left ℝ
        intro v
        rw [inner_gradient_slice_v ψ z i v (hF z)]
        rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
        rfl
      simp_rw [hG]
      exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
        ((hψ.contDiff.continuous_fderiv (by norm_num)).clm_comp_const (linV i))
    exact hcont.norm.measurable
  have hgrm : Measurable (fun z => ENNReal.ofReal (gradV ψ z)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ => hgradm i)
  let L := (∫⁻ z in Aset I.ε I.geom D.N D.A 2, ENNReal.ofReal (gradV ψ z) ^ (256/255 : ℝ) *
          ENNReal.ofReal (wk I D.N (by norm_num : 0 < 2) D.l0 D.κ t z) ^ (-(1/255 : ℝ))) ^ (255/256 : ℝ)
  let B := ENNReal.ofReal (D.CA * D.C0 ^ 3) ^ (1/256 : ℝ) * L
  have hpair : ∀ i : Fin 2, ENNReal.ofReal |∫ z, inner ℝ (Jreg I D.N 2 i g' z) (grad i z)| ≤ B := by
    intro i
    have hJm : Measurable (Jreg I D.N 2 i g') := (Jreg_measurable I D.N 2 i hgm).comp (measurable_const.prodMk measurable_id)
    have hJae := Jreg_ae_eq I D.N 2 i hgm' (hg0 _) hfin
    have hJs : ∀ z ∉ Aset I.ε I.geom D.N D.A 2, Jreg I D.N 2 i g' z = 0 := by
      intro z hz
      have hgs : ∀ y : Phase, g' (Fin.snoc (α := fun _ => Phase) z y) = 0 :=
        fun y => hgood _ _ (fun hh => hz (goodConf_snoc_prefix I D.N D.A z y hh))
      simp [Jreg,hgs]
    have hH := pair_weighted_holder I D.N D.A D.l0 D.κ t (fun z => ENNReal.ofReal (gradV ψ z))
      (fun z => ENNReal.ofReal ‖Jreg I D.N 2 i g' z‖) hgrm (ENNReal.measurable_ofReal.comp hJm.norm)
      (fun z hz => by rw [hJs z hz]; simp)
    have hJbound : (∫⁻ z, ENNReal.ofReal ‖Jreg I D.N 2 i g' z‖ ^ (256 : ℝ) *
      ENNReal.ofReal (wk I D.N (by norm_num : 0 < 2) D.l0 D.κ t z)) ≤ ENNReal.ofReal (D.CA * D.C0 ^ 3) := by
      have he : (∫⁻ z, ENNReal.ofReal ‖Jreg I D.N 2 i g' z‖ ^ (256 : ℝ) *
      ENNReal.ofReal (wk I D.N (by norm_num : 0 < 2) D.l0 D.κ t z)) =
        LpW I D.N (by norm_num : 0 < 2) D.l0 D.κ t (Jflux I D.N 2 i (D.mu h3 t)) := by
        unfold LpW
        rw [hden']
        apply lintegral_congr_ae
        filter_upwards [hJae] with z hz
        rw [hz,coe_nnnorm_eq_ofReal]
      rw [he]
      exact D.hJ t ht 2 (by norm_num) (by omega) i
    have hn : ENNReal.ofReal |∫ z, inner ℝ (Jreg I D.N 2 i g' z) (grad i z)| ≤
      ∫⁻ z, ENNReal.ofReal |inner ℝ (Jreg I D.N 2 i g' z) (grad i z)| := by
      simpa only [Real.eNorm_eq_ofReal_abs] using
        (eNorm_integral_le_lintegral_eNorm (μ := volume) (fun z => inner ℝ (Jreg I D.N 2 i g' z) (grad i z)))
    refine hn.trans ((lintegral_mono fun z => ?_).trans (hH.trans ?_))
    · rw [← ENNReal.ofReal_mul (by unfold gradV; positivity)]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans (by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun j => ‖grad j z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
    · exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hJbound (by norm_num)) (zero_le : 0 ≤ L)
  rw [Fin.sum_univ_two]
  have h0 := hpair 0
  have h1 := hpair 1
  refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  calc _ ≤ B+B := add_le_add h0 h1
    _ = _ := by dsimp [B,L]; ring


/-- Signed transfer of a test of any fixed set of distinct particles. -/
theorem original_signed_test (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) {k : ℕ} (hk : 0 < k) (hkN : k ≤ D.N) (ι : Fin k → Fin D.N)
    (hι : Function.Injective ι) (g : (Fin k → Phase) → ℝ) (hg : Measurable g)
    (hinv : ∀ a b z, g (shift a b z) = g z)
    (hleft : Integrable (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then
      g (fun j => solAt I p.2 p.1.1 t (ι j)) else 0) (originalRestricted D))
    (hright : Integrable g (D.mu hkN t)) :
    (∫ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then
      g (fun j => solAt I p.2 p.1.1 t (ι j)) else 0) ∂(originalRestricted D)) = ∫ z, g z ∂(D.mu hkN t) := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkN) ι (Fin.castLE_injective hkN) hι
  have hπ' : ∀ l, π (Fin.castLE hkN l) = ι l := fun l => hπ l
  have htransport (f : (Fin k → Phase) → ℝ≥0∞) (hf : Measurable f)
      (hfi : ∀ a b z, f (shift a b z) = f z) :
      (∫⁻ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then
        f (fun j => solAt I p.2 p.1.1 t (ι j)) else 0) ∂(originalRestricted D)) = ∫⁻ z, f z ∂(D.mu hkN t) := by
    have ht1 := original_lintegral_eq D hN hK hcan t (fun z => f (fun j => z (ι j)))
      (hf.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (ι j)))
      (fun a b z => hfi a b (fun j => z (ι j)))
    rw [ht1, E_relabel D hk hkN ι π hπ' hf (fun a z => by
      have he : shift a 0 z = translate a z := by funext j; simp [shift,translate]
      rw [← he]; exact hfi a 0 z), ← E_eq_mu D hkN t hf]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hleft,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hright]
  have hp := htransport (fun z => ENNReal.ofReal (g z)) (ENNReal.measurable_ofReal.comp hg)
    (fun a b z => by rw [hinv a b z])
  have hn := htransport (fun z => ENNReal.ofReal (-g z)) (ENNReal.measurable_ofReal.comp hg.neg)
    (fun a b z => by rw [hinv a b z])
  have ep : (fun p : Sp D.N => ENNReal.ofReal (if (t : ℝ≥0∞) < originalZeta D p then
      g (fun j => solAt I p.2 p.1.1 t (ι j)) else 0)) = fun p => if (t : ℝ≥0∞) < originalZeta D p then
      ENNReal.ofReal (g (fun j => solAt I p.2 p.1.1 t (ι j))) else 0 := by
    funext p; split_ifs <;> simp
  have en : (fun p : Sp D.N => ENNReal.ofReal (-(if (t : ℝ≥0∞) < originalZeta D p then
      g (fun j => solAt I p.2 p.1.1 t (ι j)) else 0))) = fun p => if (t : ℝ≥0∞) < originalZeta D p then
      ENNReal.ofReal (-g (fun j => solAt I p.2 p.1.1 t (ι j))) else 0 := by
    funext p; split_ifs <;> simp
  rw [ep,en,hp,hn]

/-- The nonnegative bounded hierarchy law has finite mass. -/
theorem finite_mu (D : ExitData I) {k : ℕ} (hkN : k ≤ D.N) (t : ℝ≥0) : IsFiniteMeasure (D.mu hkN t) := by
  constructor
  have h := E_eq_mu D hkN t (h := fun _ => 1) measurable_const
  simp only [lintegral_const,one_mul] at h
  rw [h]
  unfold ExitData.E
  refine (lintegral_mono (g := fun _ => 1) fun p => ?_).trans_lt ?_
  · split_ifs
    · rw [mul_one]
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Aint_nonneg' D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr t p)))
    · simp
  · simp

/-- A measurable test applied before the original stopping time is measurable, since it is
equal there to the test of the stopped path. -/
theorem original_gate_measurable (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) (g : Config D.N → ℝ) (hg : Measurable g) :
    Measurable (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0) := by
  have hZ := (originalZeta_adapted D hN hK hcan t).mono (filt_le t) le_rfl
  have hζ := measurable_stopTime' (originalZeta_stop D)
  have hm : Measurable (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then
    g (solAt I p.2 p.1.1 (stopT (originalZeta D p) t)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hζ) (hg.comp hZ) measurable_const
  have he : (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then
    g (solAt I p.2 p.1.1 (stopT (originalZeta D p) t)) else 0) =
    (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0) := by
    funext p
    by_cases hp : (t : ℝ≥0∞) < originalZeta D p
    · simp [hp,stopT_of_lt' hp]
    · simp [hp]
  rw [← he]; exact hm

/-- The triple obtained by appending an untagged label to the tagged pair is injective. -/
theorem snoc_injective_pair {N : ℕ} (ι : Fin 2 → Fin N) (hι : Function.Injective ι)
    (j : Fin N) (hj : ∀ m, j ≠ ι m) : Function.Injective (Fin.snoc (α := fun _ => Fin N) ι j) := by
  intro a
  refine Fin.lastCases ?_ (fun a' => ?_) a <;> intro b <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
  · rfl
  · simp only [Fin.snoc_last,Fin.snoc_castSucc] at hab
    exact (hj _ hab).elim
  · simp only [Fin.snoc_last,Fin.snoc_castSucc] at hab
    exact (hj _ hab.symm).elim
  · simp only [Fin.snoc_castSucc] at hab
    rw [hι hab]


/-- Separation supplies a bound for the original gated triple tests independent of
the initial truncation. -/
theorem original_triple_bound (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) {ψ : (Fin 2 → Phase) → ℝ} {K B : ℝ} (hψ : IsC3b ψ K)
    (hB0 : 0 ≤ B) (hB : ∀ x, rStarE D.N I.ε ≤ perDist I x → ‖I.K x‖ ≤ B)
    (ι : Fin 3 → Fin D.N) (hι : Function.Injective ι) (p : Sp D.N) :
    |(if (t : ℝ≥0∞) < originalZeta D p then
      tripleFlux I ψ (fun i => solAt I p.2 p.1.1 t (ι i)) else 0)| ≤ 2 * (B*K) := by
  by_cases hp : (t : ℝ≥0∞) < originalZeta D p
  · rw [if_pos hp]
    have hl := (original_path_lifetime D hN hK hcan p t (zero_le.trans_lt hp) hp.le).1
    have hg := originalZeta_good D hN hK hcan p t hl hp
    refine abs_tripleFlux_le I hψ hB0 _ fun i => hB _ ?_
    have he := hg.1 (ι (Fin.castSucc i)) (ι (Fin.last 2)) (hι.ne (Fin.castSucc_lt_last i).ne)
    simpa only [solAt,dif_pos hl,rd,perDist] using he.le
  · simp [hp,mul_nonneg hB0 ((norm_nonneg _).trans (hψ.bound1 0))]

/-- Gate the signed flux on the original sample. Each untagged label yields the same
signed integral against the three-particle law. -/
theorem original_flux_restricted_eq (D : ExitData I) (h3 : 3 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) (ht : t ≤ D.T) (ι : Fin 2 → Fin D.N) (hι : Function.Injective ι)
    {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (hinv : ∀ a b z, ψ (shift a b z) = ψ z) :
    (∫ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then fluxTerm I D.N ι ψ
      (solAt I p.2 p.1.1 t) else 0) ∂(originalRestricted D)) =
      (((D.N : ℝ)-2)/D.N) * ∫ z, tripleFlux I ψ z ∂(D.mu h3 t) := by
  have hN : 2 ≤ D.N := by omega
  obtain ⟨B,hB⟩ := K_region_bound I (rStarE_pos D.N hN I.ε)
  let B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hB' : ∀ x, rStarE D.N I.ε ≤ perDist I x → ‖I.K x‖ ≤ B' := fun x hx => (hB x hx).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hψ.bound1 0)
  let S := Finset.univ.filter (fun j : Fin D.N => ∀ m, j ≠ ι m)
  let F := fun j (p : Sp D.N) => if (t : ℝ≥0∞) < originalZeta D p then
      tripleFlux I ψ (fun i => solAt I p.2 p.1.1 t (Fin.snoc (α := fun _ => Fin D.N) ι j i)) else 0
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure (PP D.fIn D.N D.W) := by unfold PP margin Pr; infer_instance
  haveI : IsFiniteMeasure (originalRestricted D) := by rw [originalRestricted_eq]; infer_instance
  haveI : IsFiniteMeasure (D.mu h3 t) := finite_mu D h3 t
  have hF : ∀ j ∈ S, Integrable (F j) (originalRestricted D) := by
    intro j hj
    have hj' : ∀ m, j ≠ ι m := (Finset.mem_filter.mp hj).2
    have hm : Measurable (F j) := original_gate_measurable D hN hK hcan t _ ((tripleFlux_measurable I hψ).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _))
    exact Integrable.of_bound hm.aestronglyMeasurable (2*(B'*K)) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact original_triple_bound D hN hK hcan t hψ hB0 hB' _ (snoc_injective_pair ι hι j hj') p)
  have hmuint : Integrable (tripleFlux I ψ) (D.mu h3 t) := by
    refine Integrable.of_bound (tripleFlux_measurable I hψ).aestronglyMeasurable (2*(B'*K)) ?_
    have hae : ∀ᵐ z ∂(D.mu h3 t), z ∈ Aset I.ε I.geom D.N D.A 3 := by rw [ae_iff]; exact mu_supported D h3 ht
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs]
    refine abs_tripleFlux_le I hψ hB0 z fun i => hB' _ ?_
    exact (hz.1 (Fin.castSucc i) (Fin.last 2) (Fin.castSucc_lt_last i).ne).le
  have he : ∀ j ∈ S, (∫ p, F j p ∂(originalRestricted D)) = ∫ z, tripleFlux I ψ z ∂(D.mu h3 t) := by
    intro j hj
    exact original_signed_test D hN hK hcan t (by norm_num) h3 _ (snoc_injective_pair ι hι j (Finset.mem_filter.mp hj).2)
      _ (tripleFlux_measurable I hψ) (tripleFlux_shift I ψ hinv) (hF j hj) hmuint
  have hsum : (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then fluxTerm I D.N ι ψ
      (solAt I p.2 p.1.1 t) else 0) =
    fun p => ∑ j ∈ S, (D.N : ℝ)⁻¹ * F j p := by
    funext p
    by_cases hp : (t : ℝ≥0∞) < originalZeta D p
    · simp only [F,if_pos hp]
      unfold fluxTerm S tripleFlux extI
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Fin.snoc_castSucc,Fin.snoc_last,Finset.mul_sum]
    · simp [F,hp]
  rw [hsum,integral_finsetSum _ (fun j hj => (hF j hj).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl (fun j hj => by rw [he j hj]),Finset.sum_const, nsmul_eq_mul]
  have hS : S.card = D.N - 2 := by
    have he' : S = (Finset.univ.map ⟨ι,hι⟩)ᶜ := by
      ext j
      simp [S,Finset.mem_compl,Finset.mem_map,not_exists,eq_comm]
    rw [he',Finset.card_compl,Finset.card_map,Finset.card_univ,Fintype.card_fin,Fintype.card_fin]
  rw [hS,Nat.cast_sub hN]
  ring


/-- The external flux is a finite sum of triple tests. -/
theorem fluxTerm_eq_sum {N : ℕ} (I : Interaction) (ι : Fin 2 → Fin N) (ψ : (Fin 2 → Phase) → ℝ) (z : Config N) :
    fluxTerm I N ι ψ z =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => ∀ m, j ≠ ι m),
        (N : ℝ)⁻¹ * tripleFlux I ψ (fun i => z (Fin.snoc (α := fun _ => Fin N) ι j i)) := by
  unfold fluxTerm tripleFlux extI
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Finset.mul_sum]

theorem measurable_fluxTerm {N : ℕ} (I : Interaction) (ι : Fin 2 → Fin N)
    {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    Measurable (fluxTerm I N ι ψ) := by
  have he : fluxTerm I N ι ψ = fun z => ∑ j ∈ Finset.univ.filter (fun j : Fin N => ∀ m, j ≠ ι m),
    (N : ℝ)⁻¹ * tripleFlux I ψ (fun i => z (Fin.snoc (α := fun _ => Fin N) ι j i)) := funext (fluxTerm_eq_sum I ι ψ)
  rw [he]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul ((tripleFlux_measurable I hψ).comp
    (measurable_pi_iff.mpr fun i => measurable_pi_apply _))

/-- Boundedness of the gated signed flux on the full original probability. -/
theorem original_flux_integrable (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) (ι : Fin 2 → Fin D.N) (hι : Function.Injective ι)
    {ψ : (Fin 2 → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) :
    Integrable (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then fluxTerm I D.N ι ψ
      (solAt I p.2 p.1.1 t) else 0) (PP D.fIn D.N D.W) := by
  obtain ⟨B,hB⟩ := K_region_bound I (rStarE_pos D.N hN I.ε)
  let B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hB' : ∀ x, rStarE D.N I.ε ≤ perDist I x → ‖I.K x‖ ≤ B' := fun x hx => (hB x hx).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hψ.bound1 0)
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure (PP D.fIn D.N D.W) := by unfold PP margin Pr; infer_instance
  refine Integrable.of_bound (original_gate_measurable D hN hK hcan t _ (measurable_fluxTerm I ι hψ)).aestronglyMeasurable
    ((D.N : ℝ) * ((D.N : ℝ)⁻¹ * (2*(B'*K)))) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  by_cases hp : (t : ℝ≥0∞) < originalZeta D p
  · rw [if_pos hp,fluxTerm_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin D.N => ∀ m, j ≠ ι m), (D.N : ℝ)⁻¹ * (2*(B'*K)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.N : ℝ)⁻¹)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := original_triple_bound D hN hK hcan t hψ hB0 hB' _
            (snoc_injective_pair ι hι j (Finset.mem_filter.mp hj).2) p
          rwa [if_pos hp] at h
      _ ≤ ∑ _j : Fin D.N, (D.N : ℝ)⁻¹ * (2*(B'*K)) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ = _ := by simp [nsmul_eq_mul]
  · simp [hp]; positivity

namespace OriginalParams

variable {α Mα Λ : ℝ} (P : OriginalParams I α Mα Λ)

/-- The flux estimate is for the norm (the 256th root of the power bound hJ).
Increasing the CF component does not change any other stopping constant. -/
noncomputable def pairConsts : StopConsts :=
  { P.c with CF := max P.c.CF (2 * (P.CA * P.c.C0 ^ 3) ^ (1/256 : ℝ)) }

theorem pairConsts_ok : P.pairConsts.Ok I P.T := P.hc

theorem stop_flux (N : ℕ) (hN : 3 ≤ N) (fIn : Phase → ℝ) (hf : IsInitialDensity I.geom α Mα Λ fIn)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    FluxBound I N fIn W P.T P.pairConsts (P.stop N fIn hf W hW) := by
  intro ι hι t ht ψ K hψ hinv
  by_cases hbig : P.N0 ≤ N
  · let D := P.data N hbig fIn hf W hW 0
    let F := fun p : Sp N => if (t : ℝ≥0∞) < P.stop N fIn hf W hW p then fluxTerm I N ι ψ
      (solAt I p.2 p.1.1 t) else 0
    have hFi : Integrable F (PP fIn N W) := by
      dsimp [F]; rw [P.stop_big N hbig fIn hf W hW 0]
      exact original_flux_integrable D (P.hN0.trans hbig) rfl (fun _ _ => rfl) t ι hι hψ
    let R := (∫⁻ z in Aset I.ε I.geom N P.c.A 2, ENNReal.ofReal (gradV ψ z) ^ (256/255 : ℝ) *
      ENNReal.ofReal (wk I N (by norm_num : 0 < 2) P.c.l0 P.c.κ t z) ^ (-(1/255 : ℝ))) ^ (255/256 : ℝ)
    let C := ENNReal.ofReal P.pairConsts.CF * R
    have hbound : ∀ n : ℕ, ENNReal.ofReal |∫ p in originalBox N n, F p ∂(PP fIn N W)| ≤ C := by
      intro n
      let Dn := P.data N hbig fIn hf W hW n
      have he := originalRestricted_eq Dn
      change originalRestricted Dn = (PP fIn N W).restrict (originalBox N n) at he
      rw [← he]
      dsimp [F]
      rw [P.stop_big N hbig fIn hf W hW n]
      rw [original_flux_restricted_eq Dn hN rfl (fun _ _ => rfl) t ht ι hι hψ hinv]
      have h := marked_triple_flux_bound Dn hN t ht hψ
      refine h.trans ?_
      change 2 * ENNReal.ofReal (P.CA * P.c.C0 ^ 3) ^ (1/256 : ℝ) * R ≤ C
      have hp : 0 ≤ P.CA * P.c.C0 ^ 3 := mul_nonneg P.hCA (pow_nonneg (by linarith [P.hc.2.2.2.2.2.2]) _)
      have hp' : 0 ≤ (P.CA * P.c.C0 ^ 3) ^ (1/256 : ℝ) := Real.rpow_nonneg hp _
      rw [ENNReal.ofReal_rpow_of_nonneg hp (by norm_num : 0 ≤ (1/256:ℝ)),
        show (2 : ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (zero_le : 0 ≤ R)
    have htend := tendsto_setIntegral_of_monotone (μ := PP fIn N W) (f := F)
      (fun n : ℕ => originalBox_measurable N n)
      (fun (a b : ℕ) hab => originalBox_mono N (show (a:ℝ) ≤ (b:ℝ) by exact_mod_cast hab))
      (hFi.integrableOn)
    rw [originalBox_union,Measure.restrict_univ] at htend
    have htend' : Tendsto (fun n : ℕ => ENNReal.ofReal |∫ p in originalBox N n, F p ∂(PP fIn N W)|)
      atTop (𝓝 (ENNReal.ofReal |∫ p, F p ∂(PP fIn N W)|)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend.abs
    exact le_of_tendsto htend' (Eventually.of_forall hbound)
  · rw [P.stop_small N (not_le.mp hbig) fIn hf W hW]
    simp

end OriginalParams


/-- Convert the signed real Dynkin inequality into the nonnegative integral inequality.
The test `q` need not be integrable: truncate it monotonically only on the left,
and dominate each truncated positive part by the original one. -/
theorem dynkin_nonneg_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (τm : Measure ℝ) [IsFiniteMeasure τm]
    (G : Ω → ℝ) (X Y q : ℝ × Ω → ℝ)
    (hG : Integrable G μ) (hG0 : ∀ x, 0 ≤ G x) (hXm : Measurable X) (hYm : Measurable Y)
    (hqm : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (BX BY : ℝ) (hX : ∀ x, |X x| ≤ BX) (hY : ∀ x, |Y x| ≤ BY)
    (hD : 0 ≤ (∫ p, G p ∂μ) + ∫ u, ((∫ p, X (u,p) ∂μ) + ∫ p, Y (u,p) ∂μ) ∂τm) :
    (1/2 : ℝ≥0∞) * (∫⁻ p, ∫⁻ u, ENNReal.ofReal (q (u,p)) ∂τm ∂μ) ≤
      (∫⁻ p, ENNReal.ofReal (G p) ∂μ) +
        ∫⁻ u, ((∫⁻ p, ENNReal.ofReal (max (X (u,p) + q (u,p)/2) 0) ∂μ) +
          ENNReal.ofReal |∫ p, Y (u,p) ∂μ|) ∂τm := by
  let θ := τm.prod μ
  haveI : IsFiniteMeasure θ := by dsimp [θ]; infer_instance
  have hXi : Integrable X θ := Integrable.of_bound hXm.aestronglyMeasurable BX (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hX z)
  have hYi : Integrable Y θ := Integrable.of_bound hYm.aestronglyMeasurable BY (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hY z)
  have hYm' : Measurable (fun u => ∫ p, Y (u,p) ∂μ) := hYm.stronglyMeasurable.integral_prod_right'.measurable
  have hYabs : Integrable (fun u => |∫ p, Y (u,p) ∂μ|) τm := hYi.integral_prod_left.abs
  have hY0 : ∀ u, 0 ≤ |∫ p, Y (u,p) ∂μ| := fun u => abs_nonneg _
  let Q : ℕ → ℝ × Ω → ℝ := fun n z => min (q z) n
  have hQm : ∀ n, Measurable (Q n) := fun n => hqm.min measurable_const
  have hQ0 : ∀ n z, 0 ≤ Q n z := fun n z => le_min (hq0 z) (Nat.cast_nonneg n)
  have hQi : ∀ n, Integrable (Q n) θ := fun n =>
    Integrable.of_bound (hQm n).aestronglyMeasurable n (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hQ0 n z)]
      exact min_le_right _ _)
  let H : ℕ → ℝ × Ω → ℝ := fun n z => max (X z + Q n z / 2) 0
  have hHm : ∀ n, Measurable (H n) := fun n => (hXm.add ((hQm n).div_const 2)).max measurable_const
  have hH0 : ∀ n z, 0 ≤ H n z := fun n z => le_max_right _ _
  have hHi : ∀ n, Integrable (H n) θ := fun n =>
    ((hXi.add ((hQi n).div_const 2)).sup (integrable_const 0))
  have hYreal : (∫ u, (∫ p, Y (u,p) ∂μ) ∂τm) ≤ ∫ u, |∫ p, Y (u,p) ∂μ| ∂τm :=
    integral_mono hYi.integral_prod_left hYabs fun _ => le_abs_self _
  have hD' : 0 ≤ (∫ p, G p ∂μ) + (∫ z, X z ∂θ) + ∫ u, |∫ p, Y (u,p) ∂μ| ∂τm := by
    rw [integral_prod _ hXi]
    rw [integral_add hXi.integral_prod_left hYi.integral_prod_left] at hD
    linarith
  have hqreal (n : ℕ) : (∫ z, Q n z ∂θ) / 2 ≤
      (∫ p, G p ∂μ) + (∫ z, H n z ∂θ) + ∫ u, |∫ p, Y (u,p) ∂μ| ∂τm := by
    have h := integral_mono (hXi.add ((hQi n).div_const 2)) (hHi n) (fun z => le_max_left _ _)
    change (∫ z, X z + Q n z / 2 ∂θ) ≤ (∫ z, H n z ∂θ) at h
    rw [integral_add hXi ((hQi n).div_const 2), integral_div] at h
    linarith
  have hGenn := ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hG0)
  have hYenn := ofReal_integral_eq_lintegral_ofReal hYabs (ae_of_all _ hY0)
  have hstep (n : ℕ) : (1/2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (Q n z) ∂θ ≤
      (∫⁻ p, ENNReal.ofReal (G p) ∂μ) + ∫⁻ u, ((∫⁻ p,
      ENNReal.ofReal (max (X (u,p) + q (u,p)/2) 0) ∂μ) +
      ENNReal.ofReal |∫ p, Y (u,p) ∂μ|) ∂τm := by
    have hqenn := ofReal_integral_eq_lintegral_ofReal (hQi n) (ae_of_all _ (hQ0 n))
    have hHenn := ofReal_integral_eq_lintegral_ofReal (hHi n) (ae_of_all _ (hH0 n))
    have hqint : 0 ≤ ∫ z, Q n z ∂θ := integral_nonneg (hQ0 n)
    have hGint : 0 ≤ ∫ p, G p ∂μ := integral_nonneg hG0
    have hHint : 0 ≤ ∫ z, H n z ∂θ := integral_nonneg (hH0 n)
    have hYint : 0 ≤ ∫ u, |∫ p, Y (u,p) ∂μ| ∂τm := integral_nonneg hY0
    have h := ENNReal.ofReal_le_ofReal (hqreal n)
    have hqeq : ENNReal.ofReal ((∫ z, Q n z ∂θ) / 2) = (1/2 : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (Q n z) ∂θ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2:ℝ)),hqenn,show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
      rw [div_eq_mul_inv,one_div,mul_comm]
    rw [hqeq,ENNReal.ofReal_add (add_nonneg hGint hHint) hYint, ENNReal.ofReal_add hGint hHint,
      hGenn,hHenn,hYenn] at h
    refine h.trans ?_
    have hprod := lintegral_prod (μ := τm) (ν := μ) (fun z => ENNReal.ofReal (H n z)) (ENNReal.measurable_ofReal.comp (hHm n)).aemeasurable
    change (∫⁻ z, ENNReal.ofReal (H n z) ∂θ) = _ at hprod
    rw [add_assoc,hprod]
    rw [← lintegral_add_left (by
      exact (ENNReal.measurable_ofReal.comp (hHm n)).lintegral_prod_right') _]
    gcongr with u p
    dsimp [H,Q]
    gcongr
    exact min_le_left _ _
  have hQsup : (fun z => ENNReal.ofReal (q z)) = ⨆ n : ℕ, fun z => ENNReal.ofReal (Q n z) := by
    funext z
    rw [iSup_apply]
    apply le_antisymm
    · obtain ⟨n,hn⟩ := exists_nat_ge (q z)
      exact le_iSup_of_le n (by simp [Q,min_eq_left hn])
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have heq := lintegral_prod_symm (μ := τm) (ν := μ) (fun z => ENNReal.ofReal (q z)) (ENNReal.measurable_ofReal.comp hqm).aemeasurable
  rw [← heq, hQsup]
  have hpoint : (⨆ n : ℕ, fun z => ENNReal.ofReal (Q n z)) = fun z => ⨆ n : ℕ, ENNReal.ofReal (Q n z) := by funext z; rw [iSup_apply]
  rw [hpoint]
  rw [lintegral_iSup (f := fun n z => ENNReal.ofReal (Q n z))
    (fun n => ENNReal.measurable_ofReal.comp (hQm n)) (fun a b hab z =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hab))), ENNReal.mul_iSup]
  exact iSup_le hstep


/-- For the first two labels the external force pairing is exactly the stated flux. -/
theorem fluxTerm_prefix {I : Interaction} {N : ℕ} (hN : 2 ≤ N)
    {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) (z : Config N)
    (hz : ∀ a b : Fin N, a ≠ b → ρ ≤ rd I.geom (z a).1 (z b).1)
    (ψ : (Fin 2 → Phase) → ℝ) :
    genK I.σ ψ (fun i => z (Fin.castLE hN i)) (fun i => forceKt Kt N z (Fin.castLE hN i)) -
      genK I.σ ψ (fun i => z (Fin.castLE hN i)) (intForce I N (fun i => z (Fin.castLE hN i))) =
      fluxTerm I N (Fin.castLE hN) ψ z := by
  rw [genK_sub_drift]
  simp_rw [forceKt_sub_intForce I hK N hN z hz,real_inner_smul_left,sum_inner]
  unfold fluxTerm
  have hf : Finset.univ.filter (fun j : Fin N => ∀ m : Fin 2, j ≠ Fin.castLE hN m) =
      Finset.univ.filter (fun j : Fin N => 2 ≤ j.val) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      by_contra! hn
      exact h ⟨j.val,hn⟩ (Fin.ext rfl)
    · intro hj m he
      have h := congrArg Fin.val he
      simp only [Fin.val_castLE] at h
      omega
  rw [hf,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : Fin.castLE hN i ≠ j := by
    intro he
    have hh := congrArg Fin.val he
    have hj' := (Finset.mem_filter.mp hj).2
    simp at hh
    omega
  rw [K_eq_of_rd_le hK (hz _ _ hne)]

/-- T5 for the prefix pair: apply the regularised stopped system directly on the
original probability space (no frame restriction on the observable). -/
theorem original_dynkin_prefix (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (T : ℝ≥0) (ψ : (Fin 2 → Phase) → ℝ) (K : ℝ) (hψ : IsC3b ψ K)
    (hψ0 : ∀ z, 0 ≤ ψ z) (φ : (Fin 2 → Phase) → ℝ) (hφ : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) :
    (1/2 : ℝ≥0∞) * ∫⁻ p : Sp D.N, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < originalZeta D p then
      ENNReal.ofReal (φ (fun l => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN l))) else 0)) ∂(PP D.fIn D.N D.W)
      ≤ (∫⁻ p, (if 0 < originalZeta D p then ENNReal.ofReal (ψ (fun l => solAt I p.2 p.1.1 0 (Fin.castLE hN l))) else 0) ∂(PP D.fIn D.N D.W))
        + ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, (if (u.toNNReal : ℝ≥0∞) < originalZeta D p then
            ENNReal.ofReal (max (genK I.σ ψ (fun l => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN l))
              (intForce I D.N (fun l => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN l))) + φ (fun l => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN l)) / 2) 0)
            else 0) ∂(PP D.fIn D.N D.W)
          + ENNReal.ofReal |∫ p, (if (u.toNNReal : ℝ≥0∞) < originalZeta D p then fluxTerm I D.N (Fin.castLE hN) ψ (solAt I p.2 p.1.1 u.toNNReal) else 0) ∂(PP D.fIn D.N D.W)|) := by
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let ν := margin D.fIn D.N
  haveI : IsProbabilityMeasure ν := by dsimp [ν,margin]; infer_instance
  let μ := PP D.fIn D.N D.W
  haveI : IsProbabilityMeasure μ := by change IsProbabilityMeasure (Pr ν D.W); infer_instance
  let ζ := originalZeta D
  let Zr := fun (t : ℝ≥0) (p : Sp D.N) => origPath I D.Kt p.1.1 p.2 t
  have hZ : IsRegProcess D.Kt (fun u : Config D.N × ℝ => u.1) I.σ ν D.W Zr :=
    original_regProcess I D.hK _ measurable_fst
  let M := D.M * Real.sqrt (Lg D.N)
  have hM0 : 0 ≤ M := mul_nonneg (by linarith [D.hM]) (Real.sqrt_nonneg _)
  have hgood : ∀ p (u : ℝ≥0), (u : ℝ≥0∞) < ζ p → Good I.ε I.geom D.N D.M D.A 0 (Zr u p) := by
    intro p u hu
    have hl := original_path_lifetime D hN hK hcan p u (zero_le.trans_lt hu) hu.le
    have hg := originalZeta_good D hN hK hcan p u hl.1 hu
    have he : solAt I p.2 p.1.1 u = solOf I hl.1 u := by simp [solAt,hl.1]
    rw [← he,hl.2] at hg
    exact hg
  have hM : ∀ p (u : ℝ≥0), (u : ℝ≥0∞) < ζ p → ∀ i, ‖(Zr u p i).2‖ ≤ M := by
    intro p u hu i
    have h := (hgood p u hu).2.1 i
    simpa [B0eff,M] using h.le
  obtain ⟨C0,hS0⟩ := stoppedSys_of_regProcess_no_sep I D.hK D.hW hZ hN ζ (originalZeta_stop D) M hM0 hM
  obtain ⟨B,hB⟩ := D.hK.bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let C := max C0 B
  have hS := stoppedSys_mono_C hS0 (le_max_left C0 B)
  let Z := fun (u : ℝ≥0) (p : Sp D.N) (i : Fin 2) => Zr (stopT (ζ p) u) p (Fin.castLE hN i)
  let b := fun (u : ℝ≥0) (p : Sp D.N) (i : Fin 2) =>
    if (u : ℝ≥0∞) < ζ p then forceKt D.Kt D.N (Zr u p) (Fin.castLE hN i) else 0
  have hS' : StoppedSys hN I.σ ν D.W ζ Z b C M := hS
  have hsep : ∀ p (u : ℝ≥0), (u : ℝ≥0∞) < ζ p → ∀ i j, i ≠ j →
      rStarE D.N I.ε / 2 ≤ rd I.geom (Zr u p i).1 (Zr u p j).1 := by
    intro p u hu i j hij
    exact (original_sep D hN hcan p u (zero_le.trans_lt hu) hu.le i j hij).le
  have hb0b : ∀ (u : ℝ≥0) (p : Sp D.N), (u : ℝ≥0∞) < ζ p → ∀ i, ‖intForce I D.N (Z u p) i‖ ≤ C := by
    intro u p hu i
    have he : Z u p = fun i => Zr u p (Fin.castLE hN i) := by
      unfold Z; rw [stopT_of_lt' hu]
    rw [he]
    exact (intForce_norm_le D.hK D.N hN hB hB0
      (fun a b hab => hsep p u hu _ _ ((Fin.castLE_injective hN).ne hab)) i).trans (le_max_right _ _)
  have hkill : KillRate ζ (fun _ _ => 0) 0 (fun _ _ => 0) := by
    constructor <;> simp
  let X := fun q : ℝ × Sp D.N => margX I.σ ψ ζ Z (fun _ _ => 0) (intForce I D.N) (fun _ => 0) q.1 q.2
  let Y := fun q : ℝ × Sp D.N => margY I.σ ψ ζ Z (fun _ _ => 0) b (intForce I D.N) q.1 q.2
  let G := fun p : Sp D.N => if 0 < ζ p then ψ (Z 0 p) else 0
  let Q := fun q : ℝ × Sp D.N => if live (ζ q.2) q.1 then φ (Z q.1.toNNReal q.2) else 0
  have hXm : Measurable X := measurable_margX hS' hψ hkill _ (measurable_intForce I D.N 2) _ measurable_const
  have hYm : Measurable Y := measurable_margY hS' hψ hkill _ (measurable_intForce I D.N 2)
  let BX := (2 : ℝ)*K*(M+C+3*|I.σ|)+0*K
  let BY := 2*((2 : ℝ)*K*(M+C+3*|I.σ|))
  have hX : ∀ q, |X q| ≤ BX := fun q =>
    abs_margX_le hS' hψ hkill _ _ hb0b (fun _ => le_rfl) (fun _ _ _ => le_rfl) q.1 q.2
  have hY : ∀ q, |Y q| ≤ BY := fun q => abs_margY_le hS' hψ hkill _ q.1 q.2 hb0b
  have hG0 : ∀ p, 0 ≤ G p := fun p => by unfold G; split_ifs; exact hψ0 _; rfl
  have hGm : Measurable G := Measurable.ite
    (measurableSet_lt measurable_const (measurable_stopTime' hS'.stop))
    (hψ.contDiff.continuous.measurable.comp ((hS'.adapted 0).mono (filt_le _) le_rfl)) measurable_const
  have hGi : Integrable G μ := Integrable.of_bound hGm.aestronglyMeasurable K
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; unfold G; split_ifs; exact hψ.bound0 _; simpa using (abs_nonneg _).trans (hψ.bound0 (Z 0 p)))
  have hZjoint : Measurable (fun q : ℝ≥0 × Sp D.N => Z q.1 q.2) := measurable_uncurry_of_continuous_of_measurable
    hS'.cont (fun t => (hS'.adapted t).mono (filt_le _) le_rfl)
  have hQm : Measurable Q := Measurable.ite
    (measurableSet_lt (measurable_real_toNNReal.comp measurable_fst |>.coe_nnreal_ennreal)
      ((measurable_stopTime' hS'.stop).comp measurable_snd))
    (hφ.comp (hZjoint.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))) measurable_const
  have hQ0 : ∀ q, 0 ≤ Q q := fun q => by unfold Q; split_ifs; exact hφ0 _; rfl
  have hd := dynkin_surviving D.hW hS' I.σ_pos.le hkill hψ hψ0 (s := 0) (t := T) zero_le
  have hL : 0 ≤ ∫ p, (if (T : ℝ≥0∞) < ζ p then ψ (Z T p) else 0) ∂μ :=
    integral_nonneg fun p => by split_ifs; exact hψ0 _; rfl
  simp only [neg_zero,Real.exp_zero,one_mul,zero_mul,sub_zero,NNReal.coe_zero,ENNReal.coe_zero] at hd
  have hsplit : ∀ u p, (if live (ζ p) u then genK I.σ ψ (Z u.toNNReal p) (b u.toNNReal p) else 0) =
      X (u,p) + Y (u,p) := by
    intro u p
    unfold X Y margX margY
    by_cases hu : live (ζ p) u <;> simp [hu]
  simp_rw [hsplit] at hd
  let τm : Measure ℝ := volume.restrict (Icc (0:ℝ) (T:ℝ))
  haveI : IsFiniteMeasure τm := by dsimp [τm]; infer_instance
  have hXY : Integrable (X+Y) (τm.prod μ) := Integrable.of_bound (hXm.add hYm).aestronglyMeasurable (BX+BY)
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add (hX q) (hY q)))
  have hXi : Integrable X (τm.prod μ) := Integrable.of_bound hXm.aestronglyMeasurable BX (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hX q)
  have hYi : Integrable Y (τm.prod μ) := Integrable.of_bound hYm.aestronglyMeasurable BY (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hY q)
  have he : (∫ p, (∫ u in (0:ℝ)..(T:ℝ), X (u,p)+Y (u,p)) ∂μ) =
    ∫ u, ((∫ p, X (u,p) ∂μ) + ∫ p, Y (u,p) ∂μ) ∂τm := by
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T), ← integral_Icc_eq_integral_Ioc]
    change (∫ p, (∫ u, (X+Y) (u,p) ∂τm) ∂μ) = _
    rw [← integral_prod_symm _ hXY]
    change (∫ z, X z + Y z ∂(τm.prod μ)) = _
    rw [integral_add hXi hYi, integral_prod _ hXi,integral_prod _ hYi,
      ← integral_add hXi.integral_prod_left hYi.integral_prod_left]
  have hd' : 0 ≤ (∫ p, G p ∂μ) + ∫ u, ((∫ p, X (u,p) ∂μ) + ∫ p, Y (u,p) ∂μ) ∂τm := by
    change _ ≤ (∫ p, G p ∂μ) + (∫ p, (∫ u in (0:ℝ)..(T:ℝ), X (u,p)+Y (u,p)) ∂μ) at hd
    rw [he] at hd
    exact hL.trans hd
  have key := dynkin_nonneg_integral μ τm G X Y Q hGi hG0 hXm hYm hQm hQ0 BX BY hX hY hd'
  have hpath : ∀ (u : ℝ≥0) (p : Sp D.N), (u : ℝ≥0∞) < ζ p → Z u p = fun i => solAt I p.2 p.1.1 u (Fin.castLE hN i) := by
    intro u p hu
    have hl := original_path_lifetime D hN hK hcan p u (zero_le.trans_lt hu) hu.le
    unfold Z Zr
    rw [stopT_of_lt' hu,hl.2]
  have hG' : ∀ p, G p = if 0 < ζ p then ψ (fun i => solAt I p.2 p.1.1 0 (Fin.castLE hN i)) else 0 := by
    intro p; unfold G; by_cases hp : 0 < ζ p
    · simp [hp,hpath 0 p (by simpa using hp)]
    · simp [hp]
  have hQ' : ∀ u p, ENNReal.ofReal (Q (u,p)) = if (u.toNNReal : ℝ≥0∞) < ζ p then
      ENNReal.ofReal (φ (fun i => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN i))) else 0 := by
    intro u p; unfold Q; by_cases hp : (u.toNNReal : ℝ≥0∞) < ζ p
    · simp [live,hp,hpath _ _ hp]
    · simp [live,hp]
  have hXQ : ∀ u p, ENNReal.ofReal (max (X (u,p)+Q (u,p)/2) 0) =
    if (u.toNNReal : ℝ≥0∞) < ζ p then ENNReal.ofReal (max
      (genK I.σ ψ (fun i => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN i))
        (intForce I D.N (fun i => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN i))) +
        φ (fun i => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN i))/2) 0) else 0 := by
    intro u p; unfold X Q margX; by_cases hp : (u.toNNReal : ℝ≥0∞) < ζ p
    · simp [live,hp,hpath _ _ hp]
    · simp [live,hp]
  have hY' : ∀ u p, Y (u,p) = if (u.toNNReal : ℝ≥0∞) < ζ p then
      fluxTerm I D.N (Fin.castLE hN) ψ (solAt I p.2 p.1.1 u.toNNReal) else 0 := by
    intro u p
    unfold Y margY
    by_cases hp : (u.toNNReal : ℝ≥0∞) < ζ p
    · have hl := original_path_lifetime D hN hK hcan p u.toNNReal (zero_le.trans_lt hp) hp.le
      simp only [live,hp,if_pos,neg_zero,Real.exp_zero,one_mul,hpath _ _ hp,b,show (u.toNNReal : ℝ≥0∞) < ζ p from hp]
      rw [hl.2]
      exact fluxTerm_prefix hN D.hK _ (hsep p _ hp) ψ
    · simp [live,hp]
  simp_rw [hG',hQ',hXQ,hY'] at key
  have hGenn : ∀ p, ENNReal.ofReal (if 0 < ζ p then ψ (fun i => solAt I p.2 p.1.1 0 (Fin.castLE hN i)) else 0) =
    if 0 < ζ p then ENNReal.ofReal (ψ (fun i => solAt I p.2 p.1.1 0 (Fin.castLE hN i))) else 0 := by
    intro p; split_ifs <;> simp
  simp_rw [hGenn] at key
  simpa only [τm,μ,ζ,live] using key


/-- Relabelling the entire original sample preserves its probability. -/
theorem permSp_mp {N : ℕ} (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure W] (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (permSp π) (PP fIn N W) (PP fIn N W) := by
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have h0 := measurePreserving_piCongrLeft (fun _ : Fin N => initialMeasure fIn) π.symm
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) π.symm) =
        fun z : Config N => fun j => z (π j) := by
    funext z j; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [hfun] at h0
  have h1 : MeasurePreserving (permNoise π) (Measure.pi fun _ : Fin N => W) (Measure.pi fun _ : Fin N => W) :=
    ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (π j),pi_perm_map W π⟩
  exact (h0.prod (MeasurePreserving.id (expMeasure 1))).prod h1

/-- While the original stop is live, relabelling samples relabels the singular paths. -/
theorem original_solAt_perm (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (π : Equiv.Perm (Fin D.N)) (p : Sp D.N) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < originalZeta D p) :
    solAt I (permSp π p).2 (permSp π p).1.1 t =
      fun i => solAt I p.2 p.1.1 t (π i) := by
  have ht' : (t : ℝ≥0∞) < originalZeta D (permSp π p) := by rwa [originalZeta_perm D hcan π p]
  rw [(original_path_lifetime D hN hK hcan (permSp π p) t (zero_le.trans_lt ht') ht'.le).2,
    (original_path_lifetime D hN hK hcan p t (zero_le.trans_lt ht) ht.le).2]
  change origPath I D.Kt (fun i => p.1.1 (π i)) (permNoise π p.2) t = _
  rw [origPath_perm D.hK]
  funext i; simp [permShift]

/-- Relabelling also preserves the flux pairing and permutes its tagged labels. -/
theorem fluxTerm_perm {N : ℕ} (I : Interaction) (π : Equiv.Perm (Fin N)) (ι : Fin 2 → Fin N)
    (ψ : (Fin 2 → Phase) → ℝ) (z : Config N) :
    fluxTerm I N ι ψ (fun i => z (π i)) = fluxTerm I N (π ∘ ι) ψ z := by
  unfold fluxTerm
  let S := Finset.univ.filter (fun j : Fin N => ∀ m, j ≠ ι m)
  let S' := Finset.univ.filter (fun j : Fin N => ∀ m, j ≠ π (ι m))
  have he : S.map π.toEmbedding = S' := by
    ext j
    simp only [S,S',Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨k,hk,rfl⟩ m h
      exact hk m (π.injective h)
    · intro h
      refine ⟨π.symm j,fun m he => h m (by rw [← he,Equiv.apply_symm_apply]),π.apply_symm_apply j⟩
  change (∑ j ∈ S, ∑ m : Fin 2, _) = ∑ j ∈ S', ∑ m : Fin 2, _
  rw [← he,Finset.sum_map]
  rfl

/-- The gated law is exchangeable on the original probability space. -/
theorem original_lintegral_perm (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (π : Equiv.Perm (Fin D.N)) (t : ℝ≥0) (g : Config D.N → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0)
      ∂(PP D.fIn D.N D.W)) =
      ∫⁻ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then g (fun i => solAt I p.2 p.1.1 t (π i)) else 0)
        ∂(PP D.fIn D.N D.W) := by
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  let f := fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0
  have hZm := (originalZeta_adapted D hN hK hcan t).mono (filt_le t) le_rfl
  have hf : Measurable f := by
    have hm : Measurable (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then
      g (solAt I p.2 p.1.1 (stopT (originalZeta D p) t)) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_stopTime' (originalZeta_stop D))) (hg.comp hZm) measurable_const
    have he : f = (fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then
        g (solAt I p.2 p.1.1 (stopT (originalZeta D p) t)) else 0) := by
      funext p; by_cases hp : (t : ℝ≥0∞) < originalZeta D p
      · simp [f,hp,stopT_of_lt' hp]
      · simp [f,hp]
    rw [he]; exact hm
  have hMP := permSp_mp D.fIn D.W π
  have he := hMP.lintegral_comp hf
  change (∫⁻ p, f (permSp π p) ∂(PP D.fIn D.N D.W)) = ∫⁻ p, f p ∂(PP D.fIn D.N D.W) at he
  rw [← he]
  apply lintegral_congr
  intro p
  unfold f
  rw [originalZeta_perm D hcan π p]
  by_cases hp : (t : ℝ≥0∞) < originalZeta D p
  · simp [hp,original_solAt_perm D hN hK hcan π p t hp]
  · simp [hp]

theorem original_integral_perm (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (π : Equiv.Perm (Fin D.N)) (t : ℝ≥0) (g : Config D.N → ℝ) (hg : Measurable g) :
    (∫ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0)
      ∂(PP D.fIn D.N D.W)) =
      ∫ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then g (fun i => solAt I p.2 p.1.1 t (π i)) else 0)
        ∂(PP D.fIn D.N D.W) := by
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  let f := fun p : Sp D.N => if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0
  have hf : Measurable f := original_gate_measurable D hN hK hcan t g hg
  have hMP := permSp_mp D.fIn D.W π
  have he : (∫ p, f (permSp π p) ∂(PP D.fIn D.N D.W)) = ∫ p, f p ∂(PP D.fIn D.N D.W) := by
    rw [← integral_map hMP.measurable.aemeasurable hf.aestronglyMeasurable,hMP.map_eq]
  change (∫ p, f (permSp π p) ∂(PP D.fIn D.N D.W)) = ∫ p, f p ∂(PP D.fIn D.N D.W) at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with p
  unfold f
  rw [originalZeta_perm D hcan π p]
  by_cases hp : (t : ℝ≥0∞) < originalZeta D p
  · simp [hp,original_solAt_perm D hN hK hcan π p t hp]
  · simp [hp]


/-- Joint measurability of gated configuration tests, even when the singular process
is assigned a junk value after its lifetime. -/
theorem original_joint_gate_measurable (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (g : Config D.N → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun q : ℝ × Sp D.N => if (q.1.toNNReal : ℝ≥0∞) < originalZeta D q.2 then
      g (solAt I q.2.2 q.2.1.1 q.1.toNNReal) else 0) := by
  let Zr := fun (t : ℝ≥0) (p : Sp D.N) => origPath I D.Kt p.1.1 p.2 t
  let ν : Measure (Config D.N × ℝ) := 0
  have hZ : IsRegProcess D.Kt (fun u : Config D.N × ℝ => u.1) I.σ ν D.W Zr :=
    original_regProcess I D.hK _ measurable_fst
  have hZjoint : Measurable (fun q : ℝ≥0 × Sp D.N => Zr q.1 q.2) :=
    measurable_uncurry_of_continuous_of_measurable hZ.cont (fun t => (hZ.adapted t).mono (filt_le t) le_rfl)
  have hm : Measurable (fun q : ℝ × Sp D.N => if (q.1.toNNReal : ℝ≥0∞) < originalZeta D q.2 then
      g (Zr q.1.toNNReal q.2) else 0) := Measurable.ite
    (measurableSet_lt ((measurable_real_toNNReal.comp measurable_fst).coe_nnreal_ennreal)
      ((measurable_stopTime' (originalZeta_stop D)).comp measurable_snd))
    (hg.comp (hZjoint.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))) measurable_const
  have he : (fun q : ℝ × Sp D.N => if (q.1.toNNReal : ℝ≥0∞) < originalZeta D q.2 then
    g (solAt I q.2.2 q.2.1.1 q.1.toNNReal) else 0) =
    (fun q : ℝ × Sp D.N => if (q.1.toNNReal : ℝ≥0∞) < originalZeta D q.2 then g (Zr q.1.toNNReal q.2) else 0) := by
    funext q
    by_cases h : (q.1.toNNReal : ℝ≥0∞) < originalZeta D q.2
    · simp only [if_pos h]
      rw [(original_path_lifetime D hN hK hcan q.2 q.1.toNNReal (zero_le.trans_lt h) h.le).2]
    · simp [h]
  rw [he]; exact hm

theorem original_dynkin (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (T : ℝ≥0) : DynkinPair I D.N D.fIn D.W T (originalZeta D) := by
  intro ι hι ψ K hψ hψ0 φ hφ hφ0
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hN) ι (Fin.castLE_injective hN) hι
  have hπ' : ∀ i, π (Fin.castLE hN i) = ι i := fun i => hπ i
  have hπcomp : π ∘ Fin.castLE hN = ι := funext hπ'
  let μ := PP D.fIn D.N D.W
  let τm := (volume : Measure ℝ).restrict (Icc 0 (T:ℝ))
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure μ := by dsimp [μ,PP,margin,Pr]; infer_instance
  haveI : IsFiniteMeasure τm := by dsimp [τm]; infer_instance
  let F := fun (p : Sp D.N) (u : ℝ) => if (u.toNNReal : ℝ≥0∞) < originalZeta D p then
    ENNReal.ofReal (φ (fun i => solAt I p.2 p.1.1 u.toNNReal (Fin.castLE hN i))) else 0
  let F' := fun (p : Sp D.N) (u : ℝ) => if (u.toNNReal : ℝ≥0∞) < originalZeta D p then
    ENNReal.ofReal (φ (fun i => solAt I p.2 p.1.1 u.toNNReal (ι i))) else 0
  have hFm : Measurable (Function.uncurry F) := (original_joint_gate_measurable D hN hK hcan _
    (ENNReal.measurable_ofReal.comp (hφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE hN i))))).comp measurable_swap
  have hFm' : Measurable (Function.uncurry F') := (original_joint_gate_measurable D hN hK hcan _
    (ENNReal.measurable_ofReal.comp (hφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (ι i))))).comp measurable_swap
  have hf : (∫⁻ p, ∫⁻ u, F p u ∂τm ∂μ) = ∫⁻ p, ∫⁻ u, F' p u ∂τm ∂μ := by
    rw [lintegral_lintegral_swap hFm.aemeasurable,lintegral_lintegral_swap hFm'.aemeasurable]
    refine lintegral_congr fun u => ?_
    have he := original_lintegral_perm D hN hK hcan π u.toNNReal
      (fun z => ENNReal.ofReal (φ (fun i => z (Fin.castLE hN i))))
      (ENNReal.measurable_ofReal.comp (hφ.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)))
    simpa only [F,F',hπ'] using he
  have hg := original_lintegral_perm D hN hK hcan π 0
    (fun z => ENNReal.ofReal (ψ (fun i => z (Fin.castLE hN i))))
    (ENNReal.measurable_ofReal.comp (hψ.contDiff.continuous.measurable.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)))
  have hx (u : ℝ) := original_lintegral_perm D hN hK hcan π u.toNNReal
    (fun z => ENNReal.ofReal (max
      (genK I.σ ψ (fun i => z (Fin.castLE hN i)) (intForce I D.N (fun i => z (Fin.castLE hN i))) +
        φ (fun i => z (Fin.castLE hN i))/2) 0))
    (by
      have hproj : Measurable (fun z : Config D.N => fun i : Fin 2 => z (Fin.castLE hN i)) :=
        measurable_pi_iff.mpr fun i => measurable_pi_apply _
      have hm := ((continuous_genK (hψ.contDiff.of_le (by norm_num)) I.σ).measurable.comp
        (hproj.prodMk ((measurable_intForce I D.N 2).comp hproj)))
      exact ENNReal.measurable_ofReal.comp ((hm.add ((hφ.comp hproj).div_const 2)).max measurable_const))
  have hy (u : ℝ) := original_integral_perm D hN hK hcan π u.toNNReal (fluxTerm I D.N (Fin.castLE hN) ψ)
    (measurable_fluxTerm I _ hψ)
  simp only [hπ',ENNReal.coe_zero] at hg hx
  simp_rw [fluxTerm_perm I π (Fin.castLE hN) ψ,hπcomp] at hy
  have h := original_dynkin_prefix D hN hK hcan T ψ K hψ hψ0 φ hφ hφ0
  change (1/2 : ℝ≥0∞) * (∫⁻ p, ∫⁻ u, F p u ∂τm ∂μ) ≤ _ at h
  rw [hf,hg] at h
  simp_rw [hx,hy] at h
  exact h

namespace OriginalParams

variable {α Mα Λ : ℝ} (P : OriginalParams I α Mα Λ)

theorem stop_dynkin (N : ℕ) (fIn : Phase → ℝ) (hf : IsInitialDensity I.geom α Mα Λ fIn)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) (T' : ℝ≥0) :
    DynkinPair I N fIn W T' (P.stop N fIn hf W hW) := by
  by_cases hN : P.N0 ≤ N
  · rw [P.stop_big N hN fIn hf W hW 0]
    exact original_dynkin (P.data N hN fIn hf W hW 0) (P.hN0.trans hN) rfl (fun _ _ => rfl) T'
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW]
    intro ι hι ψ K hψ hψ0 φ hφ hφ0
    simp

theorem isGoodStop (N : ℕ) (hN : 3 ≤ N) (fIn : Phase → ℝ) (hf : IsInitialDensity I.geom α Mα Λ fIn)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    IsGoodStop I P.T N fIn W P.pairConsts (P.stop N fIn hf W hW) :=
  { meas := measurable_stopTime' (P.stop_isStopTime N fIn hf W hW)
    stop := P.stop_isStopTime N fIn hf W hW
    symm := P.stop_symm N fIn hf W hW
    adapted := P.stop_adapted N fIn hf W hW
    le_life := fun p => (P.stop_life N fIn hf W hW p).1
    lt_life := fun p => (P.stop_life N fIn hf W hW p).2
    prob := P.stop_prob N hN fIn hf W hW
    good := P.stop_good N fIn hf W hW
    dual := P.stop_dual N fIn hf W hW
    flux := P.stop_flux N hN fIn hf W hW
    dynkin := fun T' _ => P.stop_dynkin N fIn hf W hW T' }

end OriginalParams

/-- E1, from the total-exit estimate and the original-stop construction. -/
theorem stop_exists_of (htot : ExitTotalStatement I) (_hang : AngularStatement) (α Mα Λ : ℝ) (hα : 0 < α) :
    StopExistsStatement I α Mα Λ := by
  obtain ⟨P⟩ := original_params_exists htot α Mα Λ hα
  let T := min P.T 1
  have hT : 0 < T := lt_min P.hT zero_lt_one
  have hTP : T ≤ P.T := min_le_left _ _
  have hT1 : T ≤ 1 := min_le_right _ _
  have hc := P.pairConsts_ok
  refine ⟨T,P.pairConsts,hT,hT1,?_,?_⟩
  · exact ⟨hc.1,hc.2.1,hc.2.2.1,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hTP) hc.2.2.1).trans hc.2.2.2.1,
      hc.2.2.2.2⟩
  · intro fIn hf W hW N hN
    refine ⟨P.stop N fIn hf W hW,(P.isGoodStop N hN fIn hf W hW).mono hTP⟩


end VPFPChaos.Stops
