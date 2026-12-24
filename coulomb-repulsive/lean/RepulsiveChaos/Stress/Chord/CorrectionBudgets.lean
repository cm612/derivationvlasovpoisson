module
public import RepulsiveChaos.Stress.Chord.CorrectionDefs
public import RepulsiveChaos.Stress.Rest.PairSpecialize

@[expose] public section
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

end RepulsiveChaos.StressChord
