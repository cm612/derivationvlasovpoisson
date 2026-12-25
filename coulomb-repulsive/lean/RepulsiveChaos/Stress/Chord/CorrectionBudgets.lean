module
public import RepulsiveChaos.Stress.Chord.CorrectionDefs
public import RepulsiveChaos.Stress.Rest.PairSpecialize
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Rest.CorrectionBound

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

theorem thetaW_integrable_chord {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) :
    IntegrableOn (fun u => chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)) (Icc (0:ℝ) 1) := by
  have hV : Continuous (fun u => Vu a H τ i j u) := by unfold Vu chord; fun_prop
  have h := hV.sub (continuous_const (y := frameVec b))
  exact ((velocityWeight_continuous.comp h).mul (continuous_const.add h.norm)).continuousOn.integrableOn_Icc

theorem thetaW_nonneg {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (τ : ℝ) :
    0 ≤ thetaW a H b i j τ := by
  unfold thetaW chiU
  exact integral_nonneg (fun u => mul_nonneg (velocityWeight_nonneg _) (by positivity))

theorem wtI_nonneg {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i : Fin n) (τ : ℝ) :
    0 ≤ wtI a H b i τ := by
  unfold wtI frameChi
  exact mul_nonneg (velocityWeight_nonneg _) (by positivity)

/-- F13: frame sum of the local and chord-averaged velocity weights. -/
theorem theta_frame_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (a : StressPaths n) (H : ℝ) (F : Finset Frame) (i j : Fin n) (τ : ℝ),
      ∑ b ∈ F, thetaW a H b i j τ ≤ C ∧ ∑ b ∈ F, wtI a H b i τ ≤ C := by
  obtain ⟨C,hC,h⟩ := frame_sum 1
  refine ⟨C,hC,?_⟩
  intro n a H F i j τ
  constructor
  · unfold thetaW
    rw [← integral_finsetSum _ (fun b _ => thetaW_integrable_chord a H b i j τ)]
    calc
      _ ≤ ∫ _u in Icc (0:ℝ) 1,C := by
        apply integral_mono_ae
        · exact integrable_finsetSum _ (fun b _ => thetaW_integrable_chord a H b i j τ)
        · exact integrableOn_const (by simp [Real.volume_Icc])
        · exact Eventually.of_forall (fun u => by simpa only [chiU,pow_one,mul_comm] using h F (Vu a H τ i j u))
      _ = C := by simp [integral_const,measureReal_def,Real.volume_Icc]
  · simpa only [wtI,frameChi,pow_one,mul_comm] using h F (scaledV a H τ i)

theorem transition_eq {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid) :
    IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      transitionIntegrand p a P H τ c b i j) (Icc 0 (H * s)) ∧
    transitionIntegral p a P H s c =
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
        transitionIntegrand p a P H τ c b i j := by
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  obtain ⟨_,_,hθ,_,_,_⟩ := StressRest.theta_facts
  have hdθ := (contDiff_infty_iff_deriv.mp hθ).2.continuous
  have hcont : ContinuousOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      transitionIntegrand p a P H τ c b i j) (Icc 0 (H*s)) := by
    apply continuousOn_finsetSum
    intro b hb
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    have hW : ContinuousOn (fun τ => scaledW a H τ i j) (Icc 0 (H*s)) := by
      unfold scaledW scaledV
      exact ((continuousOn_time (ha.continuous_v i) hH1 hs).const_smul H⁻¹).sub
        ((continuousOn_time (ha.continuous_v j) hH1 hs).const_smul H⁻¹)
    have hn := scaledN_cont ha hH1 hs hij
    have hr := RepulsiveChaos.scaledR_cont ha hH1 hs i j
    have hI := StressRest.correctionIntegrand_cont p a ha hH hs P c hb hc i j hij
    unfold transitionIntegrand
    exact continuousOn_const.mul (((hdθ.comp_continuousOn hr).mul (hW.inner hn)).mul hI)
  refine ⟨hcont.integrableOn_Icc,?_⟩
  unfold transitionIntegral transitionIntegrand
  simp_rw [← Finset.mul_sum]
  rw [integral_const_mul]

theorem action_eq_and_pressure_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    (actionFamily p a P H s c).toReal =
      ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) ∧
    ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
        pressureTerm p a P H τ b (c.test b) i j ≤ (actionFamily p a P H s c).toReal := by
  obtain ⟨hdens,hfin⟩ := action_facts p a ha P H s hH hs c hc
  have hlam : 0 ≤ p.lam := by
    obtain ⟨_,_,_,_,_,_,_,hl,_,_,_⟩ := ha.valid
    exact hl.le
  have hfr : ∀ b ∈ c.frames, (actionFrame p a P H s b (c.test b)).toReal =
      ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) := by
    intro b hb
    unfold actionFrame
    have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 (H*s))]
        (fun τ => actionDensity p a P H τ b (c.test b)) :=
      ae_restrict_of_forall_mem measurableSet_Icc (fun τ hτ => (hdens b hb).2 τ hτ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hdens b hb).1 hnn, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc (fun τ hτ => (hdens b hb).2 τ hτ)
  have hne : ∀ b ∈ c.frames, actionFrame p a P H s b (c.test b) ≠ ⊤ := by
    intro b hb
    have hle : actionFrame p a P H s b (c.test b) ≤ actionFamily p a P H s c :=
      Finset.single_le_sum (f := fun b => actionFrame p a P H s b (c.test b)) (by intros; exact zero_le) hb
    exact ne_top_of_le_ne_top hfin.ne hle
  have heq : (actionFamily p a P H s c).toReal =
      ∑ b ∈ c.frames, ∫ τ in Icc 0 (H*s), actionDensity p a P H τ b (c.test b) := by
    unfold actionFamily
    rw [ENNReal.toReal_sum hne]
    exact Finset.sum_congr rfl hfr
  refine ⟨heq,?_⟩
  rw [heq]
  apply Finset.sum_le_sum
  intro b hb
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall (fun τ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      pressure_nonneg hlam a P H τ b (hc b hb).1.1 (hc b hb).2.1 i j)))
  · exact (hdens b hb).1
  · exact Eventually.of_forall (fun τ => by
      unfold actionDensity
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ =>
        kinetic_nonneg p a P H τ b (hc b hb).1.1 (hc b hb).2.1 i)))

theorem thetaW_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n) :
    ContinuousOn (fun τ => thetaW a H b i j τ) (Icc 0 (H*s)) := by
  let K := StressRest.restClamp (H*s)
  have ht := mul_nonneg (speedScale_pos hH).le hs.1
  have hk : Continuous (fun q : ℝ × ℝ => K q.1) := (StressRest.restClamp_cont _).comp continuous_fst
  have hm : ∀ q : ℝ × ℝ, K q.1 ∈ Icc 0 (H*s) := fun q => StressRest.restClamp_mem ht q.1
  have hi := (scaledV_cont p a ha hH hs i).comp_continuous hk hm
  have hj := (scaledV_cont p a ha hH hs j).comp_continuous hk hm
  have hV : Continuous (fun q : ℝ × ℝ => Vu a H (K q.1) i j q.2 - frameVec b) := by
    unfold Vu chord
    exact (((continuous_const.sub continuous_snd).smul hj).add (continuous_snd.smul hi)).sub continuous_const
  let f := fun t u => chiU a H b i j u (K t) * (1+‖Vu a H (K t) i j u-frameVec b‖)
  have hf : Continuous (Function.uncurry f) :=
    (velocityWeight_continuous.comp hV).mul (continuous_const.add hV.norm)
  have hInt := continuous_parametric_integral_of_continuous (μ := volume) hf (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have hc : Continuous (fun t => thetaW a H b i j (K t)) := hInt
  refine hc.continuousOn.congr (fun t ht' => ?_)
  change thetaW a H b i j t = thetaW a H b i j (K t)
  rw [show K t = t from StressRest.restClamp_eq ht']

theorem wtI_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame) (i : Fin n) :
    ContinuousOn (fun τ => wtI a H b i τ) (Icc 0 (H*s)) := by
  have hV := (scaledV_cont p a ha hH hs i).sub (continuousOn_const (c := frameVec b))
  exact (velocityWeight_continuous.comp_continuousOn hV).mul (continuousOn_const.add hV.norm)

theorem sum_frame_pair_swap {n : ℕ} (F : Finset Frame) (f : Frame → Fin n → Fin n → ℝ) :
    (∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i, f b i j) = ∑ i, ∑ j ∈ Finset.Ioi i, ∑ b ∈ F, f b i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- F15: bounded frame sum times the D4 acceleration budget. -/
theorem remB_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d,
      IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j)
        (Icc 0 (H * s)) ∧
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j ≤
        C * p.lam * (budgetB p a s + p.k * budgetE a s) := by
  obtain ⟨C,hC,hframe⟩ := theta_frame_sum
  refine ⟨C,hC,?_⟩
  intro n d p a ha H s hH hs c
  have hH0 := speedScale_pos hH
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have ht := mul_nonneg hH0.le hs.1
  have hlam : 0 ≤ p.lam := by obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := ha.valid; exact hl.le
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  have hellle : ell p H ≤ p.lam := by
    unfold ell
    exact div_le_self hlam (by nlinarith)
  let M := fun τ i j => stressMu (scaledR a H τ i j) * accelSum p a H τ i j
  have hM (i j : Fin n) : IntegrableOn (fun τ => M τ i j) (Icc 0 (H*s)) := mu_accel_integrable p a ha hH hs i j
  have hMnn (τ : ℝ) (i j : Fin n) : 0 ≤ M τ i j := mul_nonneg (stressMu_pos_le_one _).1.le (by unfold accelSum; positivity)
  have hri (b : Frame) (i j : Fin n) : IntegrableOn (fun τ => remB p a H τ b i j) (Icc 0 (H*s)) := by
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (hM i j)
    have hw := ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm
    have hθ := thetaW_cont p a ha hH hs b i j
    have hJ := hI.continuousOn_mul (by rw [uIcc_of_le ht]; exact hθ)
    have hh := ind_le_intervalIntegrable (c := (11:ℝ)) ht hw hJ
    have hK := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hh).const_mul (ell p H)
    refine Integrable.congr hK (Eventually.of_forall (fun t => ?_))
    symm
    change remB p a H t b i j = ell p H * ((if ‖scaledW a H t i j‖ ≤ 11 then 1 else 0) * (thetaW a H b i j t * M t i j))
    unfold remB ind11 M
    ring
  refine ⟨integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hri b i j))),?_⟩
  have hpt (τ : ℝ) : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, remB p a H τ b i j) ≤
      C * p.lam * ∑ i, ∑ j ∈ Finset.Ioi i, M τ i j := by
    rw [sum_frame_pair_swap,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hind : 0 ≤ ind11 a H τ i j ∧ ind11 a H τ i j ≤ 1 := by unfold ind11; split <;> norm_num
    have hsum : 0 ≤ ∑ b ∈ c.frames, thetaW a H b i j τ :=
      Finset.sum_nonneg (fun b _ => thetaW_nonneg a H b i j τ)
    have hh := (hframe a H c.frames i j τ).1
    have he : (∑ b ∈ c.frames, remB p a H τ b i j) =
        ell p H * ind11 a H τ i j * M τ i j * ∑ b ∈ c.frames, thetaW a H b i j τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      unfold remB M
      ring
    rw [he]
    have hprod : ell p H * ind11 a H τ i j ≤ p.lam :=
      (mul_le_of_le_one_right hell hind.2).trans hellle
    calc
      _ ≤ p.lam * M τ i j * ∑ b ∈ c.frames, thetaW a H b i j τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (hMnn τ i j)) hsum
      _ ≤ p.lam * M τ i j * C := mul_le_mul_of_nonneg_left hh (mul_nonneg hlam (hMnn τ i j))
      _ = _ := by ring
  have hI : IntegrableOn (fun τ => ∑ i, ∑ j ∈ Finset.Ioi i, M τ i j) (Icc 0 (H*s)) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hM i j))
  have hfirst := stress_chord_first p a ha H s hH hs
  have hnn : 0 ≤ ∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i, M τ i j :=
    integral_nonneg (fun τ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hMnn τ i j)))
  have hX : 0 ≤ budgetB p a s + p.k * budgetE a s :=
    (mul_nonneg_iff_of_pos_left (one_div_pos.mpr hH0)).mp (hnn.trans hfirst)
  calc
    _ ≤ ∫ τ in Icc 0 (H*s), C*p.lam * ∑ i, ∑ j ∈ Finset.Ioi i, M τ i j := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun τ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun i _ =>
          Finset.sum_nonneg (fun j _ => by
            have h := hMnn τ i j
            have hθ := thetaW_nonneg a H b i j τ
            have hind : 0 ≤ ind11 a H τ i j := by unfold ind11; split <;> norm_num
            unfold remB
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hell (stressMu_pos_le_one _).1.le) hind) (by unfold accelSum; positivity)) hθ))))
      · exact hI.const_mul _
      · exact Eventually.of_forall hpt
    _ = C*p.lam * ∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i, M τ i j := by rw [integral_const_mul]
    _ ≤ C*p.lam * (1/H * (budgetB p a s + p.k * budgetE a s)) :=
      mul_le_mul_of_nonneg_left hfirst (mul_nonneg hC hlam)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hX (div_le_one_of_le₀ hH1 hH0.le)) (mul_nonneg hC hlam)

/-- F17: frame-summed external force after changing scaled time. -/
theorem remE_budget (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.extBound = B →
      StressData p a → ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d,
      IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, remE a H b i τ) (Icc 0 (H * s)) ∧
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, remE a H b i τ ≤ C * p.k := by
  obtain ⟨C,hC,hframe⟩ := theta_frame_sum
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro n d p a hB' ha H s hH hs c
  have hH0 := speedScale_pos hH
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have ht := mul_nonneg hH0.le hs.1
  have hf (i : Fin n) : IntervalIntegrable (fun t => ‖a.f (t/H) i‖) volume 0 (H*s) := by
    have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (((ha.ext_int i).mono_set (Icc_subset_Icc_right hs.2)).norm)
    have h' : IntervalIntegrable (fun t => ‖a.f (H⁻¹*t) i‖) volume (0/H⁻¹) (s/H⁻¹) := h.comp_mul_left
    rw [zero_div,div_inv_eq_mul,mul_comm s H] at h'
    simpa [div_eq_inv_mul,mul_comm] using h'
  have hr (b : Frame) (i : Fin n) : IntegrableOn (fun τ => remE a H b i τ) (Icc 0 (H*s)) := by
    have hw := wtI_cont p a ha hH hs b i
    have h := (hf i).continuousOn_mul (by rw [uIcc_of_le ht]; exact hw)
    have h' := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp h).div_const (H^2)
    exact h'
  refine ⟨integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun i _ => hr b i)),?_⟩
  have hpt (τ : ℝ) : (∑ b ∈ c.frames, ∑ i, remE a H b i τ) ≤
      (C/H^2)*(∑ i, ‖a.f (τ/H) i‖) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have he : (∑ b ∈ c.frames, remE a H b i τ) = (‖a.f (τ/H) i‖/H^2) * ∑ b ∈ c.frames, wtI a H b i τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      unfold remE
      ring
    rw [he]
    have hh := (hframe a H c.frames i i τ).2
    calc
      _ ≤ (‖a.f (τ/H) i‖/H^2)*C := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  have hI : IntegrableOn (fun τ => (∑ i, ‖a.f (τ/H) i‖)) (Icc 0 (H*s)) :=
    integrable_finsetSum _ (fun i _ => (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hf i))
  have hE := StressRest.budgetE_le p a ha hs
  rw [hB'] at hE
  have hE0 : 0 ≤ budgetE a s := by unfold budgetE; exact integral_nonneg (fun t => Finset.sum_nonneg (fun i _ => norm_nonneg _))
  calc
    _ ≤ ∫ τ in Icc 0 (H*s), (C/H^2)*(∑ i, ‖a.f (τ/H) i‖) := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun τ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun i _ => by
          unfold remE; exact div_nonneg (mul_nonneg (wtI_nonneg a H b i τ) (norm_nonneg _)) (sq_nonneg _))))
      · exact hI.const_mul _
      · exact Eventually.of_forall hpt
    _ = (C/H) * budgetE a s := by
      rw [integral_const_mul,integral_scale_div (fun t => ∑ i, ‖a.f t i‖) hH0 hs.1]
      unfold budgetE
      field_simp
    _ ≤ C * budgetE a s := mul_le_mul_of_nonneg_right (div_le_self hC hH1) hE0
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE hC]

theorem perpW_scale {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    perpW a H τ i j = H⁻¹ • perpV a (τ/H) i j := by
  have he : scaledW a H τ i j = H⁻¹ • relV a (τ/H) i j := by
    unfold scaledW scaledV relV
    rw [smul_sub]
  unfold perpW perpV scaledN
  rw [he,real_inner_smul_right,smul_sub,smul_smul]
  rw [real_inner_comm (relN a (τ/H) i j) (relV a (τ/H) i j)]

theorem perpV_norm_le_two {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    ‖perpV a t i j‖ ≤ 2*‖relV a t i j‖ := by
  have hn : ‖relN a t i j‖ ≤ 1 := by
    unfold relN
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ relR a t i j by exact norm_nonneg _))]
    change (relR a t i j)⁻¹ * relR a t i j ≤ 1
    by_cases h : relR a t i j = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hi := (abs_real_inner_le_norm (relV a t i j) (relN a t i j)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)
  have hh := mul_le_mul hi hn (norm_nonneg _) (norm_nonneg (relV a t i j))
  unfold perpV
  calc
    _ ≤ ‖relV a t i j‖ + ‖inner ℝ (relV a t i j) (relN a t i j) • relN a t i j‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs]; linarith

theorem remCD_budget :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T → ∀ c : FrameTests d,
      IntegrableOn (fun τ => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (remC p a H τ b i j + remD p a H τ b i j)) (Icc 0 (H * s)) ∧
      ∫ τ in Icc 0 (H * s), ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (remC p a H τ b i j + remD p a H τ b i j) ≤ C * (budgetT p a s + budgetW p a s) := by
  obtain ⟨C,hC,hframe⟩ := theta_frame_sum
  refine ⟨4*C,by positivity,?_⟩
  intro n d p a ha H s hH hs c
  have hH0 := speedScale_pos hH
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have ht := mul_nonneg hH0.le hs.1
  have hlam : 0 ≤ p.lam := by obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := ha.valid; exact hl.le
  let w := fun t i j => dimForce p (relR a t i j)*‖relV a t i j‖*min 1 ‖relV a t i j‖
  let q := fun t i j => if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j)*‖perpV a t i j‖ else 0
  let W := fun t => ∑ i, ∑ j ∈ Finset.Ioi i, w t i j
  let Q := fun t => ∑ i, ∑ j ∈ Finset.Ioi i, q t i j
  have hW0 (t : ℝ) (i j : Fin n) : 0 ≤ w t i j := by
    unfold w
    exact mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))
  have hQ0 (t : ℝ) (i j : Fin n) : 0 ≤ q t i j := by
    unfold q
    split
    · exact mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _)
    · exact le_rfl
  have hWc (i j : Fin n) : ContinuousOn (fun τ => scaledW a H τ i j) (Icc 0 (H*s)) :=
    (scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)
  have hrem (b : Frame) (i j : Fin n) (hij : i ≠ j) :
      IntegrableOn (fun τ => remC p a H τ b i j + remD p a H τ b i j) (Icc 0 (H*s)) := by
    have hmap : ∀ τ ∈ Icc 0 (H*s), τ/H ∈ Icc 0 p.T := map_time_mem hH1 hs
    have hF : ContinuousOn (fun τ => scaledForce p a H τ i j) (Icc 0 (H*s)) := by
      have h := (StressRest.budget_pair_cont p a ha i j hij).1
      exact (h.comp (continuous_id.div_const H).continuousOn hmap).div_const (H^2)
    have hN := scaledN_cont ha hH1 hs hij
    have hP : ContinuousOn (fun τ => perpW a H τ i j) (Icc 0 (H*s)) := by
      unfold perpW
      have hi : ContinuousOn (fun τ => inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)) (Icc 0 (H*s)) := hN.inner (hWc i j)
      exact (hWc i j).sub (hi.smul hN)
    have hθ := thetaW_cont p a ha hH hs b i j
    have hwt := (wtI_cont p a ha hH hs b i).add (wtI_cont p a ha hH hs b j)
    have hC1 : IntegrableOn (fun τ => scaledForce p a H τ i j * ‖perpW a H τ i j‖ * thetaW a H b i j τ) (Icc 0 (H*s)) volume := ((hF.mul hP.norm).mul hθ).integrableOn_Icc
    have hD1 : IntegrableOn (fun τ => scaledForce p a H τ i j * ‖scaledW a H τ i j‖ * (wtI a H b i τ + wtI a H b j τ)) (Icc 0 (H*s)) volume := ((hF.mul (hWc i j).norm).mul hwt).integrableOn_Icc
    have hC2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
      (ind_le_intervalIntegrable (c := (11:ℝ)) ht (hWc i j).norm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hC1))
    have hD2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
      (ind_ge_intervalIntegrable (c := (10:ℝ)) ht (hWc i j).norm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hD1))
    refine Integrable.congr (hC2.add hD2) (Eventually.of_forall (fun τ => ?_))
    unfold remC remD ind11
    simp only [Pi.add_apply]
    ring
  refine ⟨integrable_finsetSum _ (fun b _ => integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j hj => hrem b i j (ne_of_lt (Finset.mem_Ioi.mp hj))))),?_⟩
  have hptPair (τ : ℝ) (i j : Fin n) :
      (∑ b ∈ c.frames, (remC p a H τ b i j + remD p a H τ b i j)) ≤
        (4*C/H^3)*(q (τ/H) i j + w (τ/H) i j) := by
    let t := τ/H
    let v := ‖relV a t i j‖
    let F := dimForce p (relR a t i j)
    let P := ‖perpV a t i j‖
    have hv0 : 0 ≤ v := norm_nonneg _
    have hF0 : 0 ≤ F := dimForce_nonneg hlam (norm_nonneg _)
    have hP0 : 0 ≤ P := norm_nonneg _
    have hP2 : P ≤ 2*v := perpV_norm_le_two a t i j
    have hV : ‖scaledW a H τ i j‖ = v/H := scaledW_norm_eq a hH0 τ i j
    have hP : ‖perpW a H τ i j‖ = P/H := by
      rw [perpW_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hH0.le)]
      change H⁻¹*P = P/H
      ring
    have hF : scaledForce p a H τ i j = F/H^2 := rfl
    have hθ := (hframe a H c.frames i j τ).1
    have hwi := (hframe a H c.frames i j τ).2
    have hwj := (hframe a H c.frames j i τ).2
    have hwi0 : 0 ≤ ∑ b ∈ c.frames, wtI a H b i τ := Finset.sum_nonneg (fun b _ => wtI_nonneg a H b i τ)
    have hwj0 : 0 ≤ ∑ b ∈ c.frames, wtI a H b j τ := Finset.sum_nonneg (fun b _ => wtI_nonneg a H b j τ)
    have hθ0 : 0 ≤ ∑ b ∈ c.frames, thetaW a H b i j τ := Finset.sum_nonneg (fun b _ => thetaW_nonneg a H b i j τ)
    have h1 : (∑ b ∈ c.frames, remC p a H τ b i j) ≤ F/H^2*(P/H)*C := by
      unfold remC
      rw [← Finset.mul_sum,hF,hP]
      have hind : ind11 a H τ i j ≤ 1 := by unfold ind11; split <;> norm_num
      calc
        _ ≤ F/H^2*(P/H)*1*∑ b ∈ c.frames, thetaW a H b i j τ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hind (by positivity)) hθ0
        _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hθ (by positivity)
    have h2 : (∑ b ∈ c.frames, remD p a H τ b i j) ≤ F/H^2*(v/H)*(if 10 ≤ v/H then 1 else 0)*(2*C) := by
      unfold remD
      rw [← Finset.mul_sum,Finset.sum_add_distrib,hF,hV]
      apply mul_le_mul_of_nonneg_left (by linarith [hwi,hwj])
      have hif : 0 ≤ (if 10 ≤ v/H then (1:ℝ) else 0) := by split <;> norm_num
      positivity
    rw [Finset.sum_add_distrib]
    have h3 := add_le_add h1 h2
    refine h3.trans ?_
    change F/H^2*(P/H)*C + F/H^2*(v/H)*(if 10 ≤ v/H then 1 else 0)*(2*C) ≤
      4*C/H^3*((if v ≤ 1 then F*P else 0) + F*v*min 1 v)
    by_cases hv : v ≤ 1
    · have hfast : ¬ 10 ≤ v/H := by
        have hh := div_le_self hv0 hH1
        linarith
      rw [if_neg hfast,if_pos hv,min_eq_right hv]
      rw [show F/H^2*(P/H)*C+F/H^2*(v/H)*0*(2*C) = (C/H^3)*(F*P) by ring]
      have hFP : 0 ≤ F*P := mul_nonneg hF0 hP0
      have hFv : 0 ≤ F*v*v := mul_nonneg (mul_nonneg hF0 hv0) hv0
      calc
        _ ≤ (4*C/H^3)*(F*P) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) hFP
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hFv) (by positivity)
    · have hv1 : 1 ≤ v := le_of_lt (lt_of_not_ge hv)
      rw [if_neg hv,min_eq_left hv1]
      have hif : (if 10 ≤ v/H then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hif (by positivity : 0 ≤ F/H^2*(v/H))) (by positivity : 0 ≤ 2*C)
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hP2 hH0.le) (by positivity : 0 ≤ F/H^2)) hC
      calc
        _ ≤ F/H^2*((2*v)/H)*C + F/H^2*(v/H)*1*(2*C) := add_le_add hp hh
        _ = _ := by ring
  have hpt (τ : ℝ) : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
        (remC p a H τ b i j + remD p a H τ b i j)) ≤ (4*C/H^3)*(Q (τ/H)+W (τ/H)) := by
    rw [sum_frame_pair_swap]
    unfold Q W
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hptPair τ i j)
  have hI := StressRest.budget_integrable p a ha
  have hPhys : IntegrableOn (fun t => Q t+W t) (Icc 0 s) :=
    (hI.2.1.add hI.1).mono_set (Icc_subset_Icc_right hs.2)
  have hII := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hPhys
  have hScaled : IntegrableOn (fun τ => Q (τ/H)+W (τ/H)) (Icc 0 (H*s)) := by
    have hh : IntervalIntegrable (fun t => Q (H⁻¹*t)+W (H⁻¹*t)) volume (0/H⁻¹) (s/H⁻¹) := hII.comp_mul_left
    rw [zero_div,div_inv_eq_mul,mul_comm s H] at hh
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (by simpa [div_eq_inv_mul,mul_comm] using hh)
  have hnn : 0 ≤ budgetT p a s + budgetW p a s := add_nonneg
    (integral_nonneg (fun t => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hQ0 t i j))))
    (integral_nonneg (fun t => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hW0 t i j))))
  calc
    _ ≤ ∫ τ in Icc 0 (H*s), (4*C/H^3)*(Q (τ/H)+W (τ/H)) := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun τ => Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun i _ =>
          Finset.sum_nonneg (fun j _ => by
            have hf : 0 ≤ scaledForce p a H τ i j := div_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (sq_nonneg _)
            have hc : 0 ≤ ind11 a H τ i j := by unfold ind11; split <;> norm_num
            have hd : 0 ≤ (if 10 ≤ ‖scaledW a H τ i j‖ then (1:ℝ) else 0) := by split <;> norm_num
            unfold remC remD
            exact add_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg hf (norm_nonneg _)) hc) (thetaW_nonneg a H b i j τ))
              (mul_nonneg (mul_nonneg (mul_nonneg hf (norm_nonneg _)) hd) (add_nonneg (wtI_nonneg a H b i τ) (wtI_nonneg a H b j τ)))))))
      · exact hScaled.const_mul _
      · exact Eventually.of_forall hpt
    _ = (4*C/H^2)*(budgetT p a s + budgetW p a s) := by
      rw [integral_const_mul,integral_scale_div (fun t => Q t+W t) hH0 hs.1,integral_add]
      · change (4*C/H^3)*(H*(budgetT p a s + budgetW p a s)) = _
        field_simp
      · exact hI.2.1.mono_set (Icc_subset_Icc_right hs.2)
      · exact hI.1.mono_set (Icc_subset_Icc_right hs.2)
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by nlinarith)) hnn

theorem corrG_le_Cg {p : StressParams} (hs0 : 0 < p.sigma) (hs1 : p.sigma < 1) {r : ℝ}
    (hr : 0 ≤ r) (h : r ≤ 1) : corrG p r ≤ ProfileFamily.Cg := by
  have hspec := ProfileFamily.spec p.N p.sigma hs0 hs1
  have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCg0 : 0 < ProfileFamily.Cg := by linarith
  have h1 : corrG p r ≤ corrG p 1 := hspec.prim_mono hCg0.le hs1 hr h
  have h2 : corrG p 1 ≤ ProfileFamily.Cg * (((1:ℝ)) ^ (2 - p.sigma) / (2 - p.sigma)) :=
    hspec.prim_le hCg0.le hs1 (zero_le_one : (0:ℝ) ≤ 1)
  rw [Real.one_rpow] at h2
  have h3 : 1 / (2 - p.sigma) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hCg0.le]

theorem correctionC_uniform {p : StressParams} {H r : ℝ} (hp : p.Valid) (hH : 1 ≤ H) (hr : 0 ≤ r) :
    |correctionC p H r| ≤ 3*ProfileFamily.Cg*p.lam := by
  obtain ⟨_,_,_,_,_,hs0,hs1,hl,_⟩ := hp
  have hCg1 : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hspec := ProfileFamily.spec p.N p.sigma hs0 hs1
  have he0 : 0 ≤ ell p H := by unfold ell; positivity
  have he : ell p H ≤ p.lam := by unfold ell; exact div_le_self hl.le (by nlinarith)
  have hθ := smoothSwitch_mem_Icc (2*r-1)
  change 0 ≤ stressTheta r ∧ stressTheta r ≤ 1 at hθ
  have hK : 0 ≤ 3 * ProfileFamily.Cg := by linarith
  unfold correctionC
  rw [abs_mul,abs_of_nonneg he0]
  split_ifs with h
  · have hG1 : corrG p 1 ≤ ProfileFamily.Cg := corrG_le_Cg hs0 hs1 zero_le_one le_rfl
    have hG0 : 0 ≤ corrG p r := hspec.prim_nonneg hr
    have hGr : corrG p r ≤ ProfileFamily.Cg := corrG_le_Cg hs0 hs1 hr h
    have hc0 : corrC0 p = 1 + corrG p 1 := rfl
    have hG10 : 0 ≤ corrG p 1 := hspec.prim_nonneg zero_le_one
    have ha : 0 ≤ (corrC0 p)*stressTheta r := mul_nonneg (by linarith) hθ.1
    have hab : (corrC0 p)*stressTheta r ≤ 2 * ProfileFamily.Cg :=
      (mul_le_of_le_one_right (by linarith) hθ.2).trans (by linarith)
    have hmain : |(corrC0 p)*stressTheta r-corrG p r| ≤ 3 * ProfileFamily.Cg := by
      rw [abs_le]; constructor <;> linarith
    calc ell p H * |(corrC0 p)*stressTheta r-corrG p r| ≤ p.lam * (3 * ProfileFamily.Cg) :=
          mul_le_mul he hmain (abs_nonneg _) hl.le
      _ = _ := by ring
  · have hr1 : 1 < r := lt_of_not_ge h
    have hi : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1.le
    rw [abs_of_nonneg (inv_nonneg.mpr hr)]
    have := mul_le_of_le_one_right he0 hi
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ 3 * ProfileFamily.Cg) hl.le]

/-- F14: frame-summed endpoint values (uniform in the number of frames). -/
theorem phi_boundary :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) {H s : ℝ}, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid → ∀ τ ∈ Icc 0 (H * s),
      ∑ b ∈ c.frames, |corrPhi p a P H τ c b| ≤ C * (p.k + p.lam * (p.k : ℝ) ^ 2) := by
  obtain ⟨C,hC,hframe⟩ := theta_frame_sum
  obtain ⟨CI,hCI,hbound⟩ := StressRest.correctionIntegrand_sum_le
  obtain ⟨_,_,_,D,hD,hLoc⟩ := locA_facts
  have hCg0 : 0 < ProfileFamily.Cg := lt_of_lt_of_le one_pos ProfileFamily.one_le
  refine ⟨C+3*ProfileFamily.Cg*CI,by positivity,?_⟩
  intro n d p a ha P H s hH hs c hc τ hτ
  have hH1 : 1 ≤ H := by obtain ⟨_,_,hh,_⟩ := hH; exact hh
  have hlam : 0 ≤ p.lam := by obtain ⟨_,_,_,_,_,_,_,hl,_⟩ := ha.valid; exact hl.le
  have hnk : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hk : 0 ≤ (p.k:ℝ) := Nat.cast_nonneg _
  have hDir (i j : Fin n) (hij : i ≠ j) : ‖scaledN a H τ i j‖ = 1 :=
    norm_relN_eq_one a (τ/H) i j (ha.distinct _ (map_time_mem hH1 hs hτ) i j hij).ne'
  have h₁ (b : Frame) (hb : b ∈ c.frames) : |corrPhi1 a P H τ b (c.test b)| ≤ ∑ i, wtI a H b i τ := by
    unfold corrPhi1
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    have hgrad := norm_gradient_le (hc b hb) (frameZ a P H τ b i)
    have hn := (hLoc P b (scaledV a H τ i) (0:Pos) 0 0).1
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hgrad).trans hn)
  have h₂ (b : Frame) : |corrPhi2 p a P H τ c b| ≤
      ∑ i, ∑ j ∈ Finset.Ioi i, 3*ProfileFamily.Cg*p.lam*|correctionIntegrand a P H τ c b i j| := by
    unfold corrPhi2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (correctionC_uniform ha.valid hH1 (norm_nonneg _)) (abs_nonneg _)
  have hsum1 : ∑ b ∈ c.frames, |corrPhi1 a P H τ b (c.test b)| ≤ C*p.k := by
    calc
      _ ≤ ∑ b ∈ c.frames,∑ i, wtI a H b i τ := Finset.sum_le_sum h₁
      _ = ∑ i, ∑ b ∈ c.frames, wtI a H b i τ := Finset.sum_comm
      _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum (fun i _ => (hframe a H c.frames i i τ).2)
      _ ≤ _ := by simp; nlinarith
  have hsum2 : ∑ b ∈ c.frames, |corrPhi2 p a P H τ c b| ≤ 3*ProfileFamily.Cg*CI*p.lam*(p.k:ℝ)^2 := by
    calc
      _ ≤ ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, 3*ProfileFamily.Cg*p.lam*|correctionIntegrand a P H τ c b i j| :=
        Finset.sum_le_sum (fun b _ => h₂ b)
      _ = ∑ i, ∑ j ∈ Finset.Ioi i, 3*ProfileFamily.Cg*p.lam*∑ b ∈ c.frames, |correctionIntegrand a P H τ c b i j| := by
        rw [sum_frame_pair_swap]
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, 3*ProfileFamily.Cg*p.lam*CI := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
          (hbound a P H τ c hc i j (hDir i j (ne_of_lt (Finset.mem_Ioi.mp hj)))) (by positivity))
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, 3*ProfileFamily.Cg*p.lam*CI := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        simp
        have hh : (n:ℝ)^2 ≤ (p.k:ℝ)^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*ProfileFamily.Cg*CI*p.lam by positivity)]
  calc
    _ ≤ ∑ b ∈ c.frames, (|corrPhi1 a P H τ b (c.test b)| + |corrPhi2 p a P H τ c b|) :=
      Finset.sum_le_sum (fun b _ => abs_add_le _ _)
    _ ≤ C*p.k+3*ProfileFamily.Cg*CI*p.lam*(p.k:ℝ)^2 := by rw [Finset.sum_add_distrib]; exact add_le_add hsum1 hsum2
    _ ≤ _ := by nlinarith [mul_nonneg hC (mul_nonneg hlam (sq_nonneg (p.k:ℝ))),mul_nonneg hCI.le hk, mul_nonneg (mul_nonneg hCg0.le hCI.le) (mul_nonneg hlam (sq_nonneg (p.k:ℝ))), mul_nonneg (mul_nonneg hCg0.le hCI.le) hk]

end RepulsiveChaos.StressChord
