module
public import ThermalChaos.Partition.Repulsion.Entropy
public import ThermalChaos.Infra.OneSided
@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

theorem re_Q_eq (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ) :
    Q g β ρ N = (initialLaw g β ρ N).map (reInl g N) := by
  haveI := FlowProofs.fe_phase_probability g hg .repel β Cρ hβ hCρ ρ heq
  unfold Q initialLaw reInl
  exact (Measure.pi_map_pi (μ := fun _ => phaseLaw g β ρ)
    (f := fun _ => (Sum.inl : Phase g → KilledPhase g))
    (fun _ => measurable_inl.aemeasurable)).symm

theorem re_exp_dom (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ)
    (hβ : 0 < β) :
    ∃ C0 : ℝ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 1 ≤ N →
      ∀ X : Fin N → Position g,
      Real.exp (-2 * β * B g ρ X) ≤ Real.exp (2 * β * C0) * Real.exp (-(2 * β) * BG g ρ X) := by
  obtain ⟨C0, -, hC0⟩ := B_correction g hg Cρ hCρ
  refine ⟨C0, fun ρ hρ N hN X => ?_⟩
  have h1 : -C0 ≤ B g ρ X - BG g ρ X := (abs_le.1 (hC0 ρ hρ N hN X).2).1
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * β)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [h3]

theorem re_exp_pi (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    Integrable (fun X : Fin N → Position g => Real.exp (-2 * β * B g ρ X))
      (Measure.pi fun _ : Fin N => mu g ρ) := by
  have hρ := heq.density
  haveI := mu_probability g Cρ ρ hρ
  obtain ⟨C0, hdom⟩ := re_exp_dom g hg Cρ hCρ β hβ
  obtain ⟨C1, -, hC1⟩ := partition_estimate g hg Cρ hCρ
  have hI := ((hC1 ρ hρ N hN (2 * β) (by linarith)).1).const_mul (Real.exp (2 * β * C0))
  have hBM : Measurable (fun X : Fin N → Position g => Real.exp (-2 * β * B g ρ X)) :=
    ((re_B_meas g hg Cρ hCρ ρ hρ N).const_mul (-2 * β)).exp
  refine Integrable.mono' hI hBM.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun X => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hdom ρ hρ N (by omega) X

theorem re_exp_integrable (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    Integrable (fun Z : Config g N => Real.exp (-2 * β * B g ρ (configPos Z)))
      (initialLaw g β ρ N) := by
  have hρ := heq.density
  have hmap := pm_positions g hg Cρ hCρ β hβ ρ hρ N
  have hmeasE : Measurable (fun Z : Config g N => fun i => (Z i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hBM : Measurable (fun X : Fin N → Position g => Real.exp (-2 * β * B g ρ X)) :=
    ((re_B_meas g hg Cρ hCρ ρ hρ N).const_mul (-2 * β)).exp
  have hint : Integrable (fun X : Fin N → Position g => Real.exp (-2 * β * B g ρ X))
      ((initialLaw g β ρ N).map (fun Z i => (Z i).1)) := by
    rw [hmap]
    exact re_exp_pi g hg β Cρ hβ hCρ ρ heq N hN
  exact (integrable_map_measure hBM.aestronglyMeasurable hmeasE.aemeasurable).1 hint

theorem re_centered_zero (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Integrable (fun X : Fin N → Position g =>
        centered (mu g ρ) (fun x y => green g (x.val - y.val)) (X i) (X j))
      (Measure.pi fun _ : Fin N => mu g ρ) ∧
    ∫ X : Fin N → Position g, centered (mu g ρ) (fun x y => green g (x.val - y.val)) (X i) (X j)
      ∂(Measure.pi fun _ : Fin N => mu g ρ) = 0 := by
  haveI := mu_probability g Cρ ρ hρ
  have hpair : Integrable (fun p : Position g × Position g => green g (p.1.val - p.2.val))
      ((mu g ρ).prod (mu g ρ)) := re_pair_mu g hg Cρ hCρ ρ hρ
  have hmapP := ThermalChaos.OneSidedProofs.oj_pair_map (mu g ρ) hij
  have hmeasφ : Measurable (fun W : Fin N → Position g => (W i, W j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hr : Integrable (fun x => ∫ y, green g (x.val - y.val) ∂(mu g ρ)) (mu g ρ) :=
    hpair.integral_prod_left
  have hr1 : Integrable (fun p : Position g × Position g =>
      ∫ y, green g (p.1.val - y.val) ∂(mu g ρ)) ((mu g ρ).prod (mu g ρ)) :=
    (Integrable.comp_fst_iff (ν := mu g ρ) (IsProbabilityMeasure.ne_zero (mu g ρ))).2 hr
  have hr2 : Integrable (fun p : Position g × Position g =>
      ∫ y, green g (p.2.val - y.val) ∂(mu g ρ)) ((mu g ρ).prod (mu g ρ)) :=
    (Integrable.comp_snd_iff (μ := mu g ρ) (IsProbabilityMeasure.ne_zero (mu g ρ))).2 hr
  have hc : Integrable (fun p : Position g × Position g =>
      centered (mu g ρ) (fun x y => green g (x.val - y.val)) p.1 p.2) ((mu g ρ).prod (mu g ρ)) := by
    have := ((hpair.sub hr1).sub hr2).add (integrable_const
      (∫ z, (∫ y, green g (z.val - y.val) ∂(mu g ρ)) ∂(mu g ρ)))
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [centered, rowMean, Pi.sub_apply, Pi.add_apply]
  have hasm : AEStronglyMeasurable (fun p : Position g × Position g =>
      centered (mu g ρ) (fun x y => green g (x.val - y.val)) p.1 p.2)
      ((Measure.pi fun _ : Fin N => mu g ρ).map (fun W : Fin N → Position g => (W i, W j))) := by
    rw [hmapP]
    exact hc.aestronglyMeasurable
  have key : Integrable (fun p : Position g × Position g =>
      centered (mu g ρ) (fun x y => green g (x.val - y.val)) p.1 p.2)
      ((Measure.pi fun _ : Fin N => mu g ρ).map (fun W : Fin N → Position g => (W i, W j))) := by
    rw [hmapP]
    exact hc
  refine ⟨(integrable_map_measure hasm hmeasφ.aemeasurable).1 key, ?_⟩
  have hI := integral_map hmeasφ.aemeasurable hasm
  rw [hmapP] at hI
  refine hI.symm.trans ?_
  simp only [centered, rowMean]
  have hB : Integrable (fun p : Position g × Position g =>
      green g (p.1.val - p.2.val) - ∫ y, green g (p.1.val - y.val) ∂(mu g ρ)) ((mu g ρ).prod (mu g ρ)) :=
    hpair.sub hr1
  have hA : Integrable (fun p : Position g × Position g =>
      green g (p.1.val - p.2.val) - (∫ y, green g (p.1.val - y.val) ∂(mu g ρ)) -
        ∫ y, green g (p.2.val - y.val) ∂(mu g ρ)) ((mu g ρ).prod (mu g ρ)) :=
    hB.sub hr2
  rw [integral_add hA (integrable_const _), integral_sub hB hr2, integral_sub hpair hr1]
  rw [integral_prod _ hpair]
  rw [integral_fun_fst (μ := mu g ρ) (ν := mu g ρ)
      (fun x : Position g => ∫ y, green g (x.val - y.val) ∂(mu g ρ)),
    integral_fun_snd (μ := mu g ρ) (ν := mu g ρ)
      (fun x : Position g => ∫ y, green g (x.val - y.val) ∂(mu g ρ))]
  simp only [integral_const, probReal_univ, one_smul]
  ring


theorem rk_exp_moment (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      Integrable (fun Z : Config g N => Real.exp (-2 * β * B g ρ (configPos Z))) (initialLaw g β ρ N) ∧
      Real.log (∫ Z, Real.exp (-2 * β * B g ρ (configPos Z)) ∂initialLaw g β ρ N) ≤ C := by
  obtain ⟨C0, hdom⟩ := re_exp_dom g hg Cρ hCρ β hβ
  obtain ⟨C1, -, hC1⟩ := partition_estimate g hg Cρ hCρ
  refine ⟨2 * β * C0 + C1 * min ((2 * β) ^ 2) ((2 * β) ^ (3 / 2 : ℝ)), fun ρ heq N hN => ⟨?_, ?_⟩⟩
  · exact re_exp_integrable g hg β Cρ hβ hCρ ρ heq N hN
  have hρ := heq.density
  haveI := mu_probability g Cρ ρ hρ
  have hmap := pm_positions g hg Cρ hCρ β hβ ρ hρ N
  have hmeasE : Measurable (fun Z : Config g N => fun i => (Z i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hBM : Measurable (fun X : Fin N → Position g => Real.exp (-2 * β * B g ρ X)) :=
    ((re_B_meas g hg Cρ hCρ ρ hρ N).const_mul (-2 * β)).exp
  have hIeq : ∫ Z, Real.exp (-2 * β * B g ρ (configPos Z)) ∂(initialLaw g β ρ N) =
      ∫ X, Real.exp (-2 * β * B g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    rw [← hmap, integral_map hmeasE.aemeasurable hBM.aestronglyMeasurable]
    rfl
  have hI1 := re_exp_pi g hg β Cρ hβ hCρ ρ heq N hN
  have hJ := hC1 ρ hρ N hN (2 * β) (by linarith)
  have hI2 := hJ.1.const_mul (Real.exp (2 * β * C0))
  have hmono : ∫ X, Real.exp (-2 * β * B g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤
      Real.exp (2 * β * C0) * ∫ X, Real.exp (-(2 * β) * BG g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    rw [← integral_const_mul]
    exact integral_mono hI1 hI2 (fun X => hdom ρ hρ N (by omega) X)
  have hIpos : 0 < ∫ X, Real.exp (-2 * β * B g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    rw [integral_pos_iff_support_of_nonneg (fun X => (Real.exp_pos _).le) hI1]
    have hsupp : Function.support (fun X : Fin N → Position g => Real.exp (-2 * β * B g ρ X)) = univ :=
      Set.eq_univ_of_forall fun X => (Real.exp_pos _).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hJpos : 0 < ∫ X, Real.exp (-(2 * β) * BG g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    linarith [hJ.2.1]
  rw [hIeq]
  calc Real.log (∫ X, Real.exp (-2 * β * B g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ))
      ≤ Real.log (Real.exp (2 * β * C0) *
          ∫ X, Real.exp (-(2 * β) * BG g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ)) :=
        Real.log_le_log hIpos hmono
    _ = 2 * β * C0 + Real.log (∫ X, Real.exp (-(2 * β) * BG g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hJpos.ne', Real.log_exp]
    _ ≤ 2 * β * C0 + C1 * min ((2 * β) ^ 2) ((2 * β) ^ (3 / 2 : ℝ)) := by
        linarith [hJ.2.2]

theorem rk_EB (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      |∫ Z, B g ρ (configPos Z) ∂initialLaw g β ρ N| ≤ C := by
  obtain ⟨C0, hC0pos, hC0⟩ := B_correction g hg Cρ hCρ
  refine ⟨C0, hC0pos, fun ρ heq N hN => ?_⟩
  have hρ := heq.density
  haveI := mu_probability g Cρ ρ hρ
  have hmap := pm_positions g hg Cρ hCρ β hβ ρ hρ N
  have hmeasE : Measurable (fun Z : Config g N => fun i => (Z i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  have hBM := re_B_meas g hg Cρ hCρ ρ hρ N
  have hBG_int : Integrable (fun X : Fin N → Position g => BG g ρ X)
      (Measure.pi fun _ : Fin N => mu g ρ) := by
    have e : (fun X : Fin N → Position g => BG g ρ X) = fun X =>
        (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
          centered (mu g ρ) (fun x y => green g (x.val - y.val)) (X i) (X j) := rfl
    rw [e]
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (re_centered_zero g hg Cρ hCρ ρ hρ i j (ne_of_lt (Finset.mem_Ioi.1 hj))).1
  have hBG_zero : ∫ X, BG g ρ X ∂(Measure.pi fun _ : Fin N => mu g ρ) = 0 := by
    have e : ∫ X, BG g ρ X ∂(Measure.pi fun _ : Fin N => mu g ρ) =
        ∫ X, (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
          centered (mu g ρ) (fun x y => green g (x.val - y.val)) (X i) (X j)
          ∂(Measure.pi fun _ : Fin N => mu g ρ) := rfl
    rw [e, integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (re_centered_zero g hg Cρ hCρ ρ hρ i j (ne_of_lt (Finset.mem_Ioi.1 hj))).1]
    rw [Finset.sum_eq_zero fun i _ => ?_, mul_zero]
    rw [integral_finsetSum _ fun j hj =>
      (re_centered_zero g hg Cρ hCρ ρ hρ i j (ne_of_lt (Finset.mem_Ioi.1 hj))).1]
    exact Finset.sum_eq_zero fun j hj =>
      (re_centered_zero g hg Cρ hCρ ρ hρ i j (ne_of_lt (Finset.mem_Ioi.1 hj))).2
  have hdiffInt : Integrable (fun X : Fin N → Position g => B g ρ X - BG g ρ X)
      (Measure.pi fun _ : Fin N => mu g ρ) := by
    refine Integrable.mono' (integrable_const C0) (hBM.aestronglyMeasurable.sub hBG_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs]
    exact (hC0 ρ hρ N (by omega) X).2
  have hBint : Integrable (fun X : Fin N → Position g => B g ρ X) (Measure.pi fun _ : Fin N => mu g ρ) :=
    (hdiffInt.add hBG_int).congr (Filter.Eventually.of_forall fun X => by simp)
  have hsub := integral_sub hBint hBG_int
  have hval : ∫ X, B g ρ X ∂(Measure.pi fun _ : Fin N => mu g ρ) =
      ∫ X, (B g ρ X - BG g ρ X) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    rw [hsub, hBG_zero, sub_zero]
  have hd := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin N => mu g ρ) (C := C0)
    (f := fun X => B g ρ X - BG g ρ X)
    (Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]; exact (hC0 ρ hρ N (by omega) X).2)
  have hIeqB : ∫ Z, B g ρ (configPos Z) ∂(initialLaw g β ρ N) =
      ∫ X, B g ρ X ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
    rw [← hmap, integral_map hmeasE.aemeasurable hBM.aestronglyMeasurable]
    rfl
  rw [hIeqB, hval]
  rw [Real.norm_eq_abs] at hd
  simpa [probReal_univ] using hd

theorem rk_gibbs_on_F (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    -2 * β * (∫ Z, B g ρ (fun i => (liveFlow g .repel t Z i).1) ∂initialLaw g β ρ N) ≤
      (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal +
        Real.log (∫ Z, Real.exp (-2 * β * B g ρ (configPos Z)) ∂initialLaw g β ρ N) := by
  haveI hpp := FlowProofs.fe_phase_probability g hg .repel β Cρ hβ hCρ ρ heq
  have hlaw := laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN
  haveI hP : IsProbabilityMeasure (initialLaw g β ρ N) := hlaw.1
  haveI hPF : IsProbabilityMeasure (F g .repel β ρ N t) := hlaw.2.2.1 t ht
  haveI hPQ : IsProbabilityMeasure (Q g β ρ N) := hlaw.2.1
  have hkl := (repel_entropy_identity_proof g hg β Cρ hβ hCρ ρ heq N hN t ht).1
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure (phaseLaw g β ρ)
  obtain ⟨f, hfdef⟩ : ∃ f : KilledConfig g N → ℝ,
      f = fun Y => -2 * β * B g ρ (fun i => ((Y i).elim id (fun _ => z0)).1) := ⟨_, rfl⟩
  have hposM : Measurable (fun Y : KilledConfig g N => fun i => ((Y i).elim id (fun _ => z0)).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp
      ((Measurable.sumElim measurable_id measurable_const).comp (measurable_pi_apply i))
  have hfM : Measurable f := by
    rw [hfdef]
    exact ((re_B_meas g hg Cρ hCρ ρ heq.density N).comp hposM).const_mul _
  have hf_inl : ∀ W : Config g N, f (reInl g N W) = -2 * β * B g ρ (configPos W) := fun W => by
    rw [hfdef]
    rfl
  have hkm : Measurable (killedFlow g .repel t (N := N)) :=
    (flow_measurable g hg .repel N hN).2.2.1.comp (measurable_const.prodMk measurable_id)
  have hlifeM := (flow_measurable g hg .repel N hN).1
  have hae : ∀ᵐ Z ∂initialLaw g β ρ N, survives g .repel t Z := by
    have hd : ∀ᵐ Z ∂initialLaw g β ρ N, distinct g (fun i => lift g (Z i)) :=
      ae_iff.2 hlaw.2.2.2.1
    refine hd.mono fun Z hZ => ?_
    rw [(lifetime_facts g hg .repel N hN).2.1 Z t ht, repel_global_proof g hg N hN Z hZ]
    exact ENNReal.ofReal_lt_top
  have hfk : (fun Z => f (killedFlow g .repel t Z)) =ᵐ[initialLaw g β ρ N]
      (fun Z => -2 * β * B g ρ (fun i => (liveFlow g .repel t Z i).1)) := by
    filter_upwards [hae] with Z hZ
    have hk : killedFlow g .repel t Z = reInl g N (liveFlow g .repel t Z) := by
      unfold killedFlow
      rw [if_pos hZ]
      rfl
    rw [hk, hf_inl]
    rfl
  have hFeq : F g .repel β ρ N t = (initialLaw g β ρ N).map (killedFlow g .repel t) := rfl
  have hQeq := re_Q_eq g hg β Cρ hβ hCρ ρ heq N
  have hfP : Integrable f (F g .repel β ρ N t) := by
    rw [hFeq, integrable_map_measure hfM.aestronglyMeasurable hkm.aemeasurable]
    exact ((rei_B_flow_integrable g hg β Cρ hβ hCρ ρ heq N hN t ht).const_mul (-2 * β)).congr hfk.symm
  have hfQ : Integrable (fun Y => Real.exp (f Y)) (Q g β ρ N) := by
    rw [hQeq, integrable_map_measure hfM.exp.aestronglyMeasurable (re_inl_meas g N).aemeasurable]
    refine (re_exp_integrable g hg β Cρ hβ hCρ ρ heq N hN).congr
      (Filter.Eventually.of_forall fun Z => ?_)
    simp only [Function.comp, hf_inl]
  have hgib := gibbs_variational_proof (F g .repel β ρ N t) (Q g β ρ N) hkl f hfM hfP hfQ
  have e1 : ∫ Y, f Y ∂(F g .repel β ρ N t) =
      -2 * β * ∫ Z, B g ρ (fun i => (liveFlow g .repel t Z i).1) ∂(initialLaw g β ρ N) := by
    rw [hFeq, integral_map hkm.aemeasurable hfM.aestronglyMeasurable, integral_congr_ae hfk,
      integral_const_mul]
  have e2 : ∫ Y, Real.exp (f Y) ∂(Q g β ρ N) =
      ∫ Z, Real.exp (-2 * β * B g ρ (configPos Z)) ∂(initialLaw g β ρ N) := by
    rw [hQeq, integral_map (re_inl_meas g N).aemeasurable hfM.exp.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    simp only [Function.comp, hf_inl]
  rw [e1, e2] at hgib
  exact hgib

theorem repel_kl_bound_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 ≤ t →
        klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hEB⟩ := rk_EB g hg β Cρ hβ hCρ
  obtain ⟨C₂, hexp⟩ := rk_exp_moment g hg β Cρ hβ hCρ
  refine ⟨max (2 * β * C₁ + C₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro ρ heq N hN t ht
  obtain ⟨hfin, -, -, hid⟩ := repel_entropy_identity_proof g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hgib := rk_gibbs_on_F g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hE := hEB ρ heq N hN
  have hL := (hexp ρ heq N hN).2
  have hH : (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal ≤ 2 * β * C₁ + C₂ := by
    have := (abs_le.1 hE).2
    nlinarith
  calc klDiv (F g .repel β ρ N t) (Q g β ρ N)
      = ENNReal.ofReal (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
    _ ≤ ENNReal.ofReal (max (2 * β * C₁ + C₂) 1) :=
        ENNReal.ofReal_le_ofReal (hH.trans (le_max_left _ _))

theorem repel_marginal_tv_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t : ℝ, 0 ≤ t →
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤ C * Real.sqrt ((k:ℝ) / N) := by
  obtain ⟨C, hC, hKL⟩ := repel_kl_bound_proof g hg β Cρ hβ hCρ
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun ρ heq N hN k hk1 hk t ht => ?_⟩
  have hlaw := laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN
  haveI hP : IsProbabilityMeasure (F g .repel β ρ N t) := hlaw.2.2.1 t ht
  have hsym := (laws_symmetric_proof g hg .repel β Cρ hβ hCρ ρ heq N hN t ht).1
  have := block_marginal_tv_proof g hg .repel β Cρ hβ hCρ ρ heq N hN (F g .repel β ρ N t) hsym C
    hC.le (hKL ρ heq N hN t ht) k hk1 hk
  refine this.trans (le_of_eq ?_)
  rw [mul_div_assoc, Real.sqrt_mul hC.le]

end ThermalChaos.PartitionProofs
