module

public import VPFPChaos.Hierarchy.FluxKernel

/-!
# Group F, the flux estimate (blueprint `HIERARCHY.md`, F1)

Main result: `flux_bound`, the flux estimate `eq:flux` for `J_{i,k}`, in `L^p(w_k)` with `p = 256`.

Proof outline, with `p' = 256/255`, `g = dμ1/dz`, `G(z, y) = g(z, y)`:
* `J_{i,k}(z)` is bounded pointwise (`J_pointwise`) by `∫ |K(x_i - y)| g(z, y) dy`;
* off the periods, `|K| ≤ C_K nearM + 4C_K 1_{d ≥ 1/2}` (`K_majorant`), and the admissibility of
  `(z, y)` holds `μ1`-a.e. (`ae_adm_pair`, from the countability of the periods and the transfer
  of the good-configuration condition through `Fin.snoc`), so `J_le_a_add` gives
  `|J| ≤ a(z) + C_4 F(z)` a.e., where `a(z) = ∫ M g` (near part) and `F` is the marginal of `g`;
* the weighted Hölder inequality `holder_weighted` in the added point, together with the uniform
  kernel bound `kernel_yu`, gives `a(z)^{256} w_k(z) ≤ C ∫ g^{256} w_{k+1}` (`holder_per_z`);
* the far part is `∫ F^{256} w_k = Y_k` (`marginal_withDensity`), and the Tonelli identity
  `Y_{k+1} = ∫∫ g^{256} w_{k+1}` is `lintegral_snoc`.

The constant `CA` depends only on `(I, A, l0, κ)` through `CK` and `CY`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos


/-! ## Marginals of a Fin.snoc measure -/

instance sigmaFinite_piPhase (k : ℕ) : SigmaFinite (volume : Measure (Fin k → Phase)) := by
  rw [MeasureTheory.volume_pi]
  exact @Measure.pi.sigmaFinite (Fin k) (fun _ => Phase) _ _ (fun _ => volume) (fun _ => by
    rw [Measure.volume_eq_prod]; infer_instance)

theorem piFinSuccAbove_last_symm (k : ℕ) (yu : Phase) (zz : Fin k → Phase) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm (yu, zz)
      = Fin.snoc (α := fun _ => Phase) zz yu := by
  exact Fin.insertNth_last' (β := Phase) yu zz

theorem castSucc_proj_snoc (k : ℕ) (zz : Fin k → Phase) (yu : Phase) :
    (fun i : Fin k => (Fin.snoc (α := fun _ => Phase) zz yu : Fin (k + 1) → Phase) (Fin.castSucc i))
      = zz := by
  funext i; simp

theorem marginal_withDensity (k : ℕ) (μ1 : Measure (Fin (k + 1) → Phase)) [SigmaFinite μ1]
    (hac : μ1 ≪ volume) :
    μ1.map (fun z : Fin (k + 1) → Phase => fun i : Fin k => z (Fin.castSucc i)) =
      volume.withDensity (fun zz : Fin k → Phase =>
        ∫⁻ yu : Phase, μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) := by
  set π : (Fin (k + 1) → Phase) → (Fin k → Phase) := fun z i => z (Fin.castSucc i) with hπdef
  set g : (Fin (k + 1) → Phase) → ℝ≥0∞ := μ1.rnDeriv volume with hgdef
  have hπ : Measurable π :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hg : Measurable g := Measure.measurable_rnDeriv μ1 volume
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)
  ext A hA
  rw [Measure.map_apply hπ hA, withDensity_apply _ hA]
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ1 volume hac]
  rw [withDensity_apply _ (hπ hA), ← lintegral_indicator (hπ hA)]
  have hH : Measurable ((π ⁻¹' A).indicator g) := hg.indicator (hπ hA)
  rw [← hE.symm.lintegral_comp hH]
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ (by fun_prop)]
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun zz => ?_
  have hπs : ∀ yu : Phase, π (Fin.snoc (α := fun _ => Phase) zz yu) = zz := fun yu => by
    rw [hπdef]; exact castSucc_proj_snoc k zz yu
  by_cases hz : zz ∈ A
  · rw [Set.indicator_of_mem hz]
    refine lintegral_congr fun yu => ?_
    rw [piFinSuccAbove_last_symm,
      Set.indicator_of_mem (show Fin.snoc (α := fun _ => Phase) zz yu ∈ π ⁻¹' A by
        rw [Set.mem_preimage, hπs]; exact hz)]
  · rw [Set.indicator_of_notMem hz]
    have h0 : ∀ yu : Phase, (π ⁻¹' A).indicator g
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm (yu, zz)) = 0 :=
      fun yu => by
        rw [piFinSuccAbove_last_symm,
          Set.indicator_of_notMem (show Fin.snoc (α := fun _ => Phase) zz yu ∉ π ⁻¹' A by
            rw [Set.mem_preimage, hπs]; exact hz)]
    exact (lintegral_congr h0).trans lintegral_zero



theorem interaction_g_measurable (I : Interaction) : Measurable I.g := by
  have hs : MeasurableSet I.geom.periods := (periods_countable I.geom).measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have : Countable I.geom.periods := (periods_countable I.geom).to_subtype
    exact measurable_of_countable _
  · have hc : ContinuousOn I.g I.geom.periodsᶜ := I.g_smooth.continuousOn
    exact (hc.domRestrict).measurable

theorem measurable_Hk (I : Interaction) (N : ℕ) {k : ℕ} :
    Measurable (fun z : Fin k → Phase => Hk I N z) := by
  have hg := interaction_g_measurable I
  unfold Hk
  fun_prop

theorem measurable_omegaFac (G : Geometry) {k : ℕ} (hk : 0 < k) :
    Measurable (fun z : Fin k → Phase => omegaFac G hk z) := by
  unfold omegaFac omegaW
  split_ifs <;> fun_prop

theorem measurable_wk (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) :
    Measurable (fun z : Fin k → Phase => wk I N hk l0 κ t z) := by
  unfold wk
  exact (measurable_omegaFac I.geom hk).mul (Real.measurable_exp.comp (measurable_const.mul (measurable_Hk I N)))

theorem measurable_nearM (G : Geometry) (x : Pos) : Measurable (fun y => nearM G x y) := by
  unfold nearM
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt ((measurable_dper G).comp (measurable_const.sub measurable_id)) measurable_const
  · exact (((measurable_dper G).comp (measurable_const.sub measurable_id))).pow_const _

theorem measurable_snoc_pair (k : ℕ) :
    Measurable (fun p : (Fin k → Phase) × Phase => (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase)) := by
  have e : (fun p : (Fin k → Phase) × Phase => (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase)) =
      fun p => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm (p.2, p.1) :=
    funext fun p => (piFinSuccAbove_last_symm k p.2 p.1).symm
  rw [e]
  exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm.measurable.comp
    (measurable_snd.prodMk measurable_fst)

theorem lintegral_snoc (k : ℕ) (f : (Fin (k + 1) → Phase) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w = ∫⁻ zz : Fin k → Phase, ∫⁻ yu : Phase, f (Fin.snoc (α := fun _ => Phase) zz yu) := by
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)
  have hm : Measurable (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm) :=
    hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm.measurable
  have h := lintegral_prod_symm' (μ := (volume : Measure Phase)) (ν := (volume : Measure (Fin k → Phase)))
    (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm) hm
  rw [← hE.symm.lintegral_comp hf, Measure.volume_eq_prod]
  rw [show (∫⁻ a, f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm a)
      ∂((volume : Measure Phase).prod (volume : Measure (Fin k → Phase)))) =
      ∫⁻ a, (f ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm) a
      ∂((volume : Measure Phase).prod (volume : Measure (Fin k → Phase))) from rfl, h]
  refine lintegral_congr fun zz => lintegral_congr fun yu => ?_
  simp only [Function.comp, piFinSuccAbove_last_symm]

/-- The configuration conditions of `flux_bound` for a finite family of labels. -/
def GoodConf (I : Interaction) (A : ℝ) (N : ℕ) {k : ℕ} (w : Fin k → Phase) : Prop :=
  (∀ i j : Fin k, i ≠ j → rStarE N I.ε < rd I.geom (w i).1 (w j).1) ∧
  (∀ i j j' : Fin k, j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd I.geom (w i).1 (w j).1 ≤ Rr N ∧ rd I.geom (w i).1 (w j').1 ≤ Rr N)) ∧
  (∀ i : Fin k, (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd I.geom (w i).1 (w j).1) < A)

theorem adm_of_goodConf (I : Interaction) (A : ℝ) (N : ℕ) (hN : 2 ≤ N) {k : ℕ} (z : Fin k → Phase)
    (y : Phase) (h : GoodConf I A N (Fin.snoc (α := fun _ => Phase) z y)) : y.1 ∈ admSet I A N z := by
  obtain ⟨h1, h2, h3⟩ := h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [admSet, Set.mem_setOf_eq]
  refine ⟨fun h => ?_, ?_, fun h h' hh hh' => ?_⟩
  · have := h1 (Fin.castSucc h) (Fin.last k) (Fin.castSucc_lt_last h).ne
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at this
    exact this
  · have h4 := h3 (Fin.last k)
    simp only [Fin.snoc_last] at h4
    rw [inv_mul_lt_iff₀ hNpos] at h4
    have hs : ∑ h : Fin k, Qf N (rd I.geom (z h).1 y.1) ≤
        ∑ j : Fin (k + 1), Qf N (rd I.geom y.1 (Fin.snoc (α := fun _ => Phase) z y j).1) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [rd_comm])) (le_add_of_nonneg_right (Qf_nonneg _ _))
    linarith [hs, h4, mul_comm (N : ℝ) A]
  · by_contra hne
    have hc := h2 (Fin.last k) (Fin.castSucc h) (Fin.castSucc h')
      (Fin.castSucc_lt_last h).ne (Fin.castSucc_lt_last h').ne
      (fun e => hne (Fin.castSucc_injective _ e))
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    apply hc
    rw [rd_comm] at hh hh'
    exact ⟨hh, hh'⟩

theorem ae_avoid_periods (I : Interaction) (x : Pos) :
    ∀ᵐ yu ∂(volume : Measure Phase), x - yu.1 ∉ I.geom.periods := by
  have hS : ((fun y : Pos => x - y) ⁻¹' I.geom.periods).Countable :=
    (periods_countable I.geom).preimage sub_right_injective
  rw [ae_iff]
  have e : {yu : Phase | ¬ (x - yu.1 ∉ I.geom.periods)} =
      ((fun y : Pos => x - y) ⁻¹' I.geom.periods) ×ˢ (univ : Set Pos) := by
    ext yu; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, hS.measure_zero, zero_mul]


theorem coe_nnnorm_eq_ofReal {E : Type*} [NormedAddCommGroup E] (x : E) :
    ((‖x‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := ((ofReal_norm x).trans rfl).symm

theorem J_pointwise (I : Interaction) (N k : ℕ) (hkN : k < N) (i : Fin k) (μ1 : Measure (Fin (k + 1) → Phase))
    (zz : Fin k → Phase) :
    ((‖Jflux I N k i μ1 zz‖₊ : ℝ≥0) : ℝ≥0∞) ≤
      ∫⁻ yu : Phase, ENNReal.ofReal ‖I.K ((zz i).1 - yu.1)‖ *
        μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) := by
  unfold Jflux
  set c : ℝ := ((N : ℝ) - k) / N with hcdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
  have h0 : 0 ≤ c := div_nonneg (by linarith) hNpos.le
  have h1 : c ≤ 1 := (div_le_one hNpos).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hc1 : ‖c‖₊ ≤ 1 := by
    have : (‖c‖₊ : ℝ) ≤ 1 := by rw [coe_nnnorm, Real.norm_of_nonneg h0]; exact h1
    exact_mod_cast this
  set V := ∫ yu : Phase, (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)).toReal • I.K ((zz i).1 - yu.1)
    with hVdef
  have hpt : ∀ yu : Phase, ((‖(μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)).toReal •
        I.K ((zz i).1 - yu.1)‖₊ : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal ‖I.K ((zz i).1 - yu.1)‖ * μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) := by
    intro yu
    set g := μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) with hgdef
    have ht : ((‖g.toReal‖₊ : ℝ≥0) : ℝ≥0∞) ≤ g := by
      calc ((‖g.toReal‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖g.toReal‖ := coe_nnnorm_eq_ofReal _
        _ = ENNReal.ofReal g.toReal := by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ g := ENNReal.ofReal_toReal_le
    calc ((‖g.toReal • I.K ((zz i).1 - yu.1)‖₊ : ℝ≥0) : ℝ≥0∞)
        = ((‖g.toReal‖₊ : ℝ≥0) : ℝ≥0∞) * ((‖I.K ((zz i).1 - yu.1)‖₊ : ℝ≥0) : ℝ≥0∞) := by
          rw [nnNorm_smul, ENNReal.coe_mul]
      _ ≤ g * ((‖I.K ((zz i).1 - yu.1)‖₊ : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = ENNReal.ofReal ‖I.K ((zz i).1 - yu.1)‖ * g := by rw [coe_nnnorm_eq_ofReal, mul_comm]

  calc ((‖c • V‖₊ : ℝ≥0) : ℝ≥0∞) = ((‖c‖₊ : ℝ≥0) : ℝ≥0∞) * ((‖V‖₊ : ℝ≥0) : ℝ≥0∞) := by
        rw [nnNorm_smul, ENNReal.coe_mul]
    _ ≤ 1 * ((‖V‖₊ : ℝ≥0) : ℝ≥0∞) := by
        gcongr
        exact_mod_cast hc1
    _ = ((‖V‖₊ : ℝ≥0) : ℝ≥0∞) := one_mul _
    _ ≤ ∫⁻ yu : Phase, ((‖(μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)).toReal •
          I.K ((zz i).1 - yu.1)‖₊ : ℝ≥0) : ℝ≥0∞) := eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := lintegral_mono hpt

theorem ae_good_density {k : ℕ} (I : Interaction) (A : ℝ) (N : ℕ) (μ1 : Measure (Fin k → Phase))
    [SigmaFinite μ1] (hac : μ1 ≪ volume) (h : ∀ᵐ z ∂μ1, GoodConf I A N z) :
    ∀ᵐ w ∂(volume : Measure (Fin k → Phase)), μ1.rnDeriv volume w ≠ 0 → GoodConf I A N w := by
  rw [← Measure.withDensity_rnDeriv_eq μ1 volume hac] at h
  exact (ae_withDensity_iff (Measure.measurable_rnDeriv μ1 volume)).1 h

theorem ae_adm_pair (I : Interaction) (A : ℝ) (N : ℕ) (hN : 2 ≤ N) {k : ℕ}
    (μ1 : Measure (Fin (k + 1) → Phase)) [SigmaFinite μ1] (hac : μ1 ≪ volume)
    (h : ∀ᵐ z ∂μ1, GoodConf I A N z) :
    ∀ᵐ zz ∂(volume : Measure (Fin k → Phase)), ∀ᵐ yu ∂(volume : Measure Phase),
      μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) ≠ 0 → yu.1 ∈ admSet I A N zz := by
  have h1 := ae_good_density I A N μ1 hac h
  have hE := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)
  have hQ : MeasurePreserving
      (fun p : (Fin k → Phase) × Phase => (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase))
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure Phase)) volume := by
    have e : (fun p : (Fin k → Phase) × Phase => (Fin.snoc (α := fun _ => Phase) p.1 p.2 : Fin (k + 1) → Phase)) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Phase) (Fin.last k)).symm ∘ Prod.swap :=
      funext fun p => (piFinSuccAbove_last_symm k p.2 p.1).symm
    rw [e]
    exact hE.symm.comp (Measure.measurePreserving_swap)
  have h2 : ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure Phase)),
      (μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) p.1 p.2) ≠ 0 →
        GoodConf I A N (Fin.snoc (α := fun _ => Phase) p.1 p.2)) :=
    hQ.quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with zz hzz
  filter_upwards [hzz] with yu hyu
  intro hne
  exact adm_of_goodConf I A N hN zz yu (hyu hne)

theorem J_le_a_add (I : Interaction) (A : ℝ) (N : ℕ) (hN : 2 ≤ N) {k : ℕ} (hkN : k < N) (i : Fin k)
    (μ1 : Measure (Fin (k + 1) → Phase)) [IsFiniteMeasure μ1] (CK : ℝ) (hCK : ∀ x y : Pos, x - y ∉ I.geom.periods →
      ENNReal.ofReal ‖I.K (x - y)‖ ≤
        ENNReal.ofReal (CK * nearM I.geom x y) + (if 1 / 2 ≤ dper I.geom (x - y) then ENNReal.ofReal (4 * CK) else 0))
    (zz : Fin k → Phase)
    (hadm : ∀ᵐ yu ∂(volume : Measure Phase), μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) ≠ 0 →
      yu.1 ∈ admSet I A N zz) :
    ((‖Jflux I N k i μ1 zz‖₊ : ℝ≥0) : ℝ≥0∞) ≤
      (∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
          (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
          μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) +
        ENNReal.ofReal (4 * CK) * ∫⁻ yu : Phase, μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) := by
  refine le_trans (J_pointwise I N k hkN i μ1 zz) ?_
  set G : Phase → ℝ≥0∞ := fun yu => μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) with hGdef
  set M : Phase → ℝ≥0∞ := fun yu => ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
      (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 with hMdef
  set F : Phase → ℝ≥0∞ := fun yu => if 1 / 2 ≤ dper I.geom ((zz i).1 - yu.1) then ENNReal.ofReal (4 * CK) else 0
    with hFdef
  have hGm : Measurable G := by
    have hs : Measurable (fun yu : Phase => (Fin.snoc (α := fun _ => Phase) zz yu : Fin (k + 1) → Phase)) :=
      (measurable_snoc_pair k).comp (measurable_const.prodMk measurable_id)
    exact (Measure.measurable_rnDeriv μ1 volume).comp hs
  have hMm : Measurable M := by
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp (((measurable_nearM I.geom (zz i).1).comp measurable_fst).const_mul CK)
    · exact (measurable_const.indicator (measurableSet_admSet I A N zz)).comp measurable_fst
  have hpt : ∀ᵐ yu ∂(volume : Measure Phase),
      ENNReal.ofReal ‖I.K ((zz i).1 - yu.1)‖ * G yu ≤ M yu * G yu + F yu * G yu := by
    filter_upwards [ae_avoid_periods I (zz i).1, hadm] with yu hper hyu
    by_cases hG : G yu = 0
    · simp [hG]
    · have hyu' : yu.1 ∈ admSet I A N zz := hyu hG
      have hb := hCK (zz i).1 yu.1 hper
      have hM1 : M yu = ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) := by
        simp only [hMdef, Set.indicator_of_mem hyu', Pi.one_apply, mul_one]
      rw [← add_mul]
      gcongr
      exact hb.trans (le_of_eq (by rw [hM1]))
  have hF : ∀ yu : Phase, F yu * G yu ≤ ENNReal.ofReal (4 * CK) * G yu := fun yu => by
    simp only [hFdef]
    split_ifs
    · exact le_rfl
    · simp
  calc ∫⁻ yu : Phase, ENNReal.ofReal ‖I.K ((zz i).1 - yu.1)‖ * G yu
      ≤ ∫⁻ yu : Phase, (M yu * G yu + F yu * G yu) := lintegral_mono_ae hpt
    _ = (∫⁻ yu : Phase, M yu * G yu) + ∫⁻ yu : Phase, F yu * G yu :=
        lintegral_add_left ((hMm.mul hGm)) _
    _ ≤ (∫⁻ yu : Phase, M yu * G yu) + ∫⁻ yu : Phase, ENNReal.ofReal (4 * CK) * G yu :=
        add_le_add le_rfl (lintegral_mono fun yu => hF yu)
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem measurable_Mfun (I : Interaction) (A : ℝ) (N : ℕ) {k : ℕ} (zz : Fin k → Phase) (i : Fin k) (CK : ℝ) :
    Measurable (fun yu : Phase => ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
      (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1) := by
  refine Measurable.mul ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (((measurable_nearM I.geom (zz i).1).comp measurable_fst).const_mul CK)
  · exact (measurable_const.indicator (measurableSet_admSet I A N zz)).comp measurable_fst

theorem measurable_Gfun {k : ℕ} (μ1 : Measure (Fin (k + 1) → Phase)) (zz : Fin k → Phase) :
    Measurable (fun yu : Phase => μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) := by
  have hs : Measurable (fun yu : Phase => (Fin.snoc (α := fun _ => Phase) zz yu : Fin (k + 1) → Phase)) :=
    (measurable_snoc_pair k).comp (measurable_const.prodMk measurable_id)
  exact (Measure.measurable_rnDeriv μ1 volume).comp hs

theorem measurable_wkSnoc (I : Interaction) (N : ℕ) {k : ℕ} (l0 κ t : ℝ) (zz : Fin k → Phase) :
    Measurable (fun yu : Phase => ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu))) := by
  have hs : Measurable (fun yu : Phase => (Fin.snoc (α := fun _ => Phase) zz yu : Fin (k + 1) → Phase)) :=
    (measurable_snoc_pair k).comp (measurable_const.prodMk measurable_id)
  exact ENNReal.measurable_ofReal.comp ((measurable_wk I N (Nat.succ_pos k) l0 κ t).comp hs)

theorem wk_pos (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) (z : Fin k → Phase) :
    0 < wk I N hk l0 κ t z := by
  unfold wk
  exact mul_pos (omegaFac_pos I.geom hk z) (Real.exp_pos _)

theorem split_rpow (a b : ℝ≥0∞) : (a + b) ^ (256 : ℝ) ≤ 2 ^ (255 : ℝ) * (a ^ (256 : ℝ) + b ^ (256 : ℝ)) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 256) (by norm_num)
  rw [show (256 : ℝ) - 1 = 255 by norm_num] at h
  exact h

theorem holder_per_z (I : Interaction) (A l0 κ : ℝ) (CK : ℝ) (CY : ℝ≥0∞)
    (hCY : ∀ (N : ℕ) (hN : 2 ≤ N) {k : ℕ} (hk : 0 < k) (hk' : 0 < k + 1) (hkN : k < N)
      (t : ℝ) (ht : 0 ≤ t) (hlam : l0 / 2 ≤ lam l0 κ t) (z : Fin k → Phase) (i : Fin k),
      ∫⁻ yu : Phase,
        (ENNReal.ofReal (CK * nearM I.geom (z i).1 yu.1) *
            (admSet I A N z).indicator (1 : Pos → ℝ≥0∞) yu.1) ^ (256 / 255 : ℝ) *
          (ENNReal.ofReal (wk I N hk l0 κ t z) /
            ENNReal.ofReal (wk I N hk' l0 κ t (Fin.snoc (α := fun _ => Phase) z yu))) ^ (1 / 255 : ℝ) ≤ CY)
    (N : ℕ) (hN : 2 ≤ N) {k : ℕ} (hk : 0 < k) (hkN : k < N) (t : ℝ) (ht : 0 ≤ t)
    (hlam : l0 / 2 ≤ lam l0 κ t) (μ1 : Measure (Fin (k + 1) → Phase)) (zz : Fin k → Phase) (i : Fin k) :
    (∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
        (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
        μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) *
      ENNReal.ofReal (wk I N hk l0 κ t zz) ≤
    CY ^ (255 : ℝ) * ∫⁻ yu : Phase, μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) ^ (256 : ℝ) *
      ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu)) := by
  have hc0 : ENNReal.ofReal (wk I N hk l0 κ t zz) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (wk_pos I N hk l0 κ t zz)).ne'
  have hw0 : ∀ yu : Phase, ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu)) ≠ 0 :=
    fun yu => (ENNReal.ofReal_pos.2 (wk_pos I N (Nat.succ_pos k) l0 κ t _)).ne'
  have key := holder_weighted (volume : Measure Phase)
    (fun yu : Phase => ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
      (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1)
    (fun yu : Phase => μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu))
    (fun yu : Phase => ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu)))
    (ENNReal.ofReal (wk I N hk l0 κ t zz))
    (measurable_Mfun I A N zz i CK).aemeasurable (measurable_Gfun μ1 zz).aemeasurable
    (measurable_wkSnoc I N l0 κ t zz).aemeasurable hw0 (fun _ => ENNReal.ofReal_ne_top) hc0 ENNReal.ofReal_ne_top
  have hinner := hCY N hN hk (Nat.succ_pos k) hkN t ht hlam zz i
  have hpow : (∫⁻ yu : Phase, (ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
      (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1) ^ (256 / 255 : ℝ) *
      (ENNReal.ofReal (wk I N hk l0 κ t zz) /
        ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu))) ^ (1 / 255 : ℝ)) ^ (255 : ℝ)
      ≤ CY ^ (255 : ℝ) := ENNReal.rpow_le_rpow hinner (by norm_num)
  calc _ ≤ _ := key
    _ ≤ (∫⁻ yu : Phase, μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) ^ (256 : ℝ) *
          ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu))) *
          CY ^ (255 : ℝ) := by gcongr
    _ = _ := mul_comm _ _

theorem flux_bound (I : Interaction) (A l0 κ : ℝ) (hl0 : 0 < l0) (hκ : 0 ≤ κ) (h2c : 2 * I.c * l0 ≤ 1) :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ {k : ℕ} (hk : 0 < k) (hkN : k < N) (t : ℝ), 0 ≤ t →
      l0 / 2 ≤ lam l0 κ t → ∀ (μ : Measure (Fin k → Phase)) (μ1 : Measure (Fin (k + 1) → Phase)) [IsFiniteMeasure μ1],
      μ = μ1.map (fun z => fun i : Fin k => z (Fin.castSucc i)) →
      (∀ᵐ z ∂μ1, (∀ i j, i ≠ j → rStarE N I.ε < rd I.geom (z i).1 (z j).1) ∧
        (∀ i j j', j ≠ i → j' ≠ i → j ≠ j' → ¬ (rd I.geom (z i).1 (z j).1 ≤ Rr N ∧ rd I.geom (z i).1 (z j').1 ≤ Rr N)) ∧
        (∀ i : Fin (k + 1), (N : ℝ)⁻¹ * ∑ j : Fin (k + 1), Qf N (rd I.geom (z i).1 (z j).1) < A)) →
      μ1 ≪ volume → ∀ i : Fin k,
      LpW I N hk l0 κ t (Jflux I N k i μ1) ≤
        ENNReal.ofReal CA * (Ynorm I N hk l0 κ t μ + Ynorm I N (Nat.succ_pos k) l0 κ t μ1) := by
  obtain ⟨CK, hCK0, hCKb⟩ := K_majorant I
  obtain ⟨CY, hCYt, hCY⟩ := kernel_yu I A l0 κ hl0 h2c hκ CK hCK0
  have hCY'top : CY ^ (255 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCYt.ne
  have hC4top : ENNReal.ofReal (4 * CK) ^ (256 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have h2top : (2 : ℝ≥0∞) ^ (255 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)
  have hCctop : (2 : ℝ≥0∞) ^ (255 : ℝ) * (CY ^ (255 : ℝ) + ENNReal.ofReal (4 * CK) ^ (256 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top h2top (ENNReal.add_ne_top.2 ⟨hCY'top, hC4top⟩)
  refine ⟨((2 : ℝ≥0∞) ^ (255 : ℝ) * (CY ^ (255 : ℝ) + ENNReal.ofReal (4 * CK) ^ (256 : ℝ))).toReal,
    ENNReal.toReal_nonneg, 2, fun N _ hN k hk hkN t ht hlam μ μ1 _ hμ hgood hac i => ?_⟩
  subst hμ
  rw [ENNReal.ofReal_toReal hCctop]
  have hgm : Measurable (μ1.rnDeriv volume) := Measure.measurable_rnDeriv μ1 volume
  have hGjoint : Measurable (fun p : (Fin k → Phase) × Phase =>
      μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) p.1 p.2)) := hgm.comp (measurable_snoc_pair k)
  have hFm : Measurable (fun zz : Fin k → Phase => ∫⁻ yu : Phase,
      μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) := hGjoint.lintegral_prod_right'
  have hWk : Measurable (fun zz : Fin k → Phase => ENNReal.ofReal (wk I N hk l0 κ t zz)) :=
    ENNReal.measurable_ofReal.comp (measurable_wk I N hk l0 κ t)
  rw [marginal_withDensity k μ1 hac]
  set F : (Fin k → Phase) → ℝ≥0∞ := fun zz => ∫⁻ yu : Phase,
      μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) with hFdef
  have hYmu : Ynorm I N hk l0 κ t (volume.withDensity F) =
      ∫⁻ zz, F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz) := by
    unfold Ynorm
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity volume hFm] with zz hzz
    rw [hzz]
  have hYmu1 : Ynorm I N (Nat.succ_pos k) l0 κ t μ1 =
      ∫⁻ zz : Fin k → Phase, ∫⁻ yu : Phase, μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu) ^ (256 : ℝ) *
        ENNReal.ofReal (wk I N (Nat.succ_pos k) l0 κ t (Fin.snoc (α := fun _ => Phase) zz yu)) := by
    unfold Ynorm
    refine lintegral_snoc k _ ?_
    exact (hgm.pow_const _).mul (ENNReal.measurable_ofReal.comp (measurable_wk I N (Nat.succ_pos k) l0 κ t))
  have hae := ae_adm_pair I A N hN μ1 hac hgood
  have hJ : ∀ᵐ zz ∂(volume : Measure (Fin k → Phase)),
      ((‖Jflux I N k i μ1 zz‖₊ : ℝ≥0) : ℝ≥0∞) ≤
        (∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) +
          ENNReal.ofReal (4 * CK) * F zz := by
    filter_upwards [hae] with zz hzz
    exact J_le_a_add I A N hN hkN i μ1 CK hCKb zz hzz
  have hpt : ∀ᵐ zz ∂(volume : Measure (Fin k → Phase)),
      ((‖Jflux I N k i μ1 zz‖₊ : ℝ≥0) : ℝ≥0∞) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz) ≤
        (2 : ℝ≥0∞) ^ (255 : ℝ) * ((∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) *
              ENNReal.ofReal (wk I N hk l0 κ t zz) +
          ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * (F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz))) := by
    filter_upwards [hJ] with zz hzz
    calc ((‖Jflux I N k i μ1 zz‖₊ : ℝ≥0) : ℝ≥0∞) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz)
        ≤ ((∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) + ENNReal.ofReal (4 * CK) * F zz) ^ (256 : ℝ) *
            ENNReal.ofReal (wk I N hk l0 κ t zz) := by gcongr
      _ ≤ ((2 : ℝ≥0∞) ^ (255 : ℝ) * ((∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) +
              (ENNReal.ofReal (4 * CK) * F zz) ^ (256 : ℝ))) * ENNReal.ofReal (wk I N hk l0 κ t zz) := by
          gcongr
          exact split_rpow _ _
      _ = (2 : ℝ≥0∞) ^ (255 : ℝ) * ((∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) *
              ENNReal.ofReal (wk I N hk l0 κ t zz) +
          ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * (F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          ring
  have hmeasFar : Measurable (fun zz : Fin k → Phase =>
      ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * (F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz))) :=
    measurable_const.mul ((hFm.pow_const _).mul hWk)
  have hHolder : ∫⁻ zz : Fin k → Phase, (∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) *
              ENNReal.ofReal (wk I N hk l0 κ t zz) ≤
      CY ^ (255 : ℝ) * Ynorm I N (Nat.succ_pos k) l0 κ t μ1 := by
    rw [hYmu1, ← lintegral_const_mul' _ _ hCY'top]
    exact lintegral_mono fun zz => holder_per_z I A l0 κ CK CY hCY N hN hk hkN t ht hlam μ1 zz i
  have hFar : ∫⁻ zz : Fin k → Phase, F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz) =
      Ynorm I N hk l0 κ t (volume.withDensity F) := hYmu.symm
  calc LpW I N hk l0 κ t (Jflux I N k i μ1)
      = ∫⁻ zz, ((‖Jflux I N k i μ1 zz‖₊ : ℝ≥0) : ℝ≥0∞) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz) := rfl
    _ ≤ ∫⁻ zz, (2 : ℝ≥0∞) ^ (255 : ℝ) * ((∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) *
              ENNReal.ofReal (wk I N hk l0 κ t zz) +
          ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * (F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz))) :=
        lintegral_mono_ae hpt
    _ = (2 : ℝ≥0∞) ^ (255 : ℝ) * ((∫⁻ zz : Fin k → Phase, (∫⁻ yu : Phase, ENNReal.ofReal (CK * nearM I.geom (zz i).1 yu.1) *
            (admSet I A N zz).indicator (1 : Pos → ℝ≥0∞) yu.1 *
            μ1.rnDeriv volume (Fin.snoc (α := fun _ => Phase) zz yu)) ^ (256 : ℝ) *
              ENNReal.ofReal (wk I N hk l0 κ t zz)) +
          ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * ∫⁻ zz : Fin k → Phase, F zz ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t zz)) := by
        rw [lintegral_const_mul' _ _ h2top, lintegral_add_right _ hmeasFar, lintegral_const_mul' _ _ hC4top]
    _ ≤ (2 : ℝ≥0∞) ^ (255 : ℝ) * (CY ^ (255 : ℝ) * Ynorm I N (Nat.succ_pos k) l0 κ t μ1 +
          ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * Ynorm I N hk l0 κ t (volume.withDensity F)) := by
        rw [← hFar]
        gcongr
    _ ≤ (2 : ℝ≥0∞) ^ (255 : ℝ) * (CY ^ (255 : ℝ) + ENNReal.ofReal (4 * CK) ^ (256 : ℝ)) *
          (Ynorm I N hk l0 κ t (volume.withDensity F) + Ynorm I N (Nat.succ_pos k) l0 κ t μ1) := by
        rw [mul_assoc]
        gcongr
        have hsum : CY ^ (255 : ℝ) * Ynorm I N (Nat.succ_pos k) l0 κ t μ1 +
            ENNReal.ofReal (4 * CK) ^ (256 : ℝ) * Ynorm I N hk l0 κ t (volume.withDensity F) ≤
            (CY ^ (255 : ℝ) + ENNReal.ofReal (4 * CK) ^ (256 : ℝ)) *
              (Ynorm I N hk l0 κ t (volume.withDensity F) + Ynorm I N (Nat.succ_pos k) l0 κ t μ1) := by
          rw [add_mul, mul_add, mul_add]
          exact add_le_add (le_add_self) (le_self_add)
        exact hsum

end VPFPChaos.Hierarchy
