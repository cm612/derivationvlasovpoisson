module
public import ThermalChaos.Partition.Repulsion.Energy
public import ThermalChaos.Infra.OneSided.Partition.Lower

/-! Integrability statements of the repulsion block: `B` on the initial law, the Hamiltonian,
and `B` along the live flow. -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

theorem re_green_meas (g : Geometry) (hg : ValidGeometry g) :
    Measurable (fun p : Position g × Position g => green g (p.1.val - p.2.val)) := by
  obtain ⟨-, -, hm, -⟩ := green_bounds g hg
  exact hm.comp ((measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd))

theorem re_pair_mu (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Integrable (fun p : Position g × Position g => green g (p.1.val - p.2.val))
      ((mu g ρ).prod (mu g ρ)) := by
  haveI := mu_probability g Cρ ρ hρ
  obtain ⟨-, -, -, -, -, -, hint⟩ := green_bounds g hg
  obtain ⟨Bd, -, hdens⟩ := hint Cρ hCρ
  have hm := re_green_meas g hg
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun x => (hdens ρ hρ x).1, ?_⟩
  have hmeasN : Measurable (fun x : Position g => ∫ y, ‖green g (x.val - y.val)‖ ∂(mu g ρ)) :=
    (hm.norm.stronglyMeasurable.integral_prod_right' (ν := mu g ρ)).measurable
  refine Integrable.mono' (integrable_const Bd) hmeasN.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hnn : 0 ≤ ∫ y, ‖green g (x.val - y.val)‖ ∂(mu g ρ) := integral_nonneg fun y => norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have := (hdens ρ hρ x).2.2.1
  simpa [Real.norm_eq_abs] using this

theorem re_pair_pi (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Integrable (fun X : Fin N → Position g => green g ((X i).val - (X j).val))
      (Measure.pi fun _ : Fin N => mu g ρ) := by
  haveI := mu_probability g Cρ ρ hρ
  have hmeas : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hI := re_pair_mu g hg Cρ hCρ ρ hρ
  rw [← ThermalChaos.OneSidedProofs.oj_pair_map (mu g ρ) hij] at hI
  exact (integrable_map_measure (re_green_meas g hg).aestronglyMeasurable hmeas.aemeasurable).1 hI

theorem re_T_pi (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Integrable (fun X : Fin N → Position g =>
      ∑ i, ∑ j ∈ Finset.Ioi i, green g ((X i).val - (X j).val))
      (Measure.pi fun _ : Fin N => mu g ρ) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
    re_pair_pi g hg Cρ hCρ ρ hρ i j (ne_of_lt (Finset.mem_Ioi.1 hj))

theorem re_U_pi (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Integrable (fun X : Fin N → Position g => ∑ i, potential g ρ (X i).val)
      (Measure.pi fun _ : Fin N => mu g ρ) := by
  haveI := mu_probability g Cρ ρ hρ
  obtain ⟨Bp, -, hpot⟩ := potential_bounds g hg Cρ hCρ
  obtain ⟨hcd, -, hbd⟩ := hpot ρ hρ
  have hpm : Measurable (fun x : Position g => potential g ρ x.val) :=
    hcd.continuous.measurable.comp measurable_subtypeVal
  have h1 : Integrable (fun x : Position g => potential g ρ x.val) (mu g ρ) := by
    refine Integrable.of_bound hpm.aestronglyMeasurable Bp (ae_of_all _ fun x => ?_)
    have := hbd x.val
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg (potential g ρ x.val), norm_nonneg (gradient (potential g ρ) x.val)]
  refine integrable_finsetSum _ fun i _ => ?_
  exact ((measurePreserving_eval (fun _ : Fin N => mu g ρ) i).integrable_comp
    hpm.aestronglyMeasurable).2 h1

theorem re_B_meas (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Measurable (fun X : Fin N → Position g => B g ρ X) := by
  obtain ⟨Bp, -, hpot⟩ := potential_bounds g hg Cρ hCρ
  obtain ⟨hcd, -, -⟩ := hpot ρ hρ
  have hpm : Measurable (fun x : Position g => potential g ρ x.val) :=
    hcd.continuous.measurable.comp measurable_subtypeVal
  have hT : Measurable (fun X : Fin N → Position g =>
      ∑ i, ∑ j ∈ Finset.Ioi i, green g ((X i).val - (X j).val)) := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have hp : Measurable (fun X : Fin N → Position g => (X i, X j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (re_green_meas g hg).comp hp
  have hU : Measurable (fun X : Fin N → Position g => ∑ i, potential g ρ (X i).val) :=
    Finset.measurable_sum _ fun i _ => hpm.comp (measurable_pi_apply i)
  unfold B
  exact ((measurable_const.mul hT).sub hU).add measurable_const

theorem re_B_integrable_pi (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Integrable (fun X : Fin N → Position g => B g ρ X) (Measure.pi fun _ : Fin N => mu g ρ) := by
  haveI := mu_probability g Cρ ρ hρ
  have hT := re_T_pi g hg Cρ hCρ ρ hρ N
  have hU := re_U_pi g hg Cρ hCρ ρ hρ N
  unfold B
  exact (((hT.const_mul (q N)).sub hU).add (integrable_const _))

theorem rei_B_integrable (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) :
    Integrable (fun Z : Config g N => B g ρ (configPos Z)) (initialLaw g β ρ N) := by
  have hX := re_B_integrable_pi g hg Cρ hCρ ρ heq.density N
  have hmap := pm_positions g hg Cρ hCρ β hβ ρ heq.density N
  rw [← hmap] at hX
  have hcm : Measurable (configPos (g := g) (N := N)) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  exact (integrable_map_measure hX.aestronglyMeasurable hcm.aemeasurable).1 hX

theorem re_gauss_moment (c : ℝ) (hc : 0 < c) :
    Integrable (fun x : Pos => ‖x‖^2 * Real.exp (-c * ‖x‖^2)) volume := by
  have hG := (EquilibriumProofs.ea_gaussian (c/2) (by positivity)).1
  refine Integrable.mono' (hG.const_mul (2/c)) ?_ (ae_of_all _ fun x => ?_)
  · exact (by fun_prop : Measurable fun x : Pos => ‖x‖^2 * Real.exp (-c * ‖x‖^2)).aestronglyMeasurable
  · set u := ‖x‖^2 with hu
    have hu0 : 0 ≤ u := by positivity
    set a := (c/2) * u with ha
    have h1 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have h3 : a * Real.exp (-a) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-a)).le
      linarith
    have hkey : u * Real.exp (-a) ≤ 2 / c := by
      rw [le_div_iff₀ hc]
      have : u * Real.exp (-a) * c = 2 * (a * Real.exp (-a)) := by rw [ha]; ring
      linarith
    have e : Real.exp (-c * u) = Real.exp (-a) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; rw [ha]; ring
    have hE : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (by positivity), e]
    have := mul_le_mul_of_nonneg_right hkey hE
    calc u * (Real.exp (-a) * Real.exp (-a)) = (u * Real.exp (-a)) * Real.exp (-a) := by ring
      _ ≤ 2 / c * Real.exp (-a) := this
      _ = (2 / c) * Real.exp (-(c/2) * u) := by rw [ha, neg_mul]

theorem re_maxwell_moment (β : ℝ) (hβ : 0 < β) :
    Integrable (fun v : Pos => maxwell β v * ‖v‖^2) volume := by
  have h := (re_gauss_moment (β/2) (by positivity)).const_mul ((β/(2*Real.pi))^(3/2 : ℝ))
  refine h.congr (ae_of_all _ fun v => ?_)
  unfold maxwell
  dsimp only
  rw [show -β*‖v‖^2/2 = -(β/2)*‖v‖^2 by ring]
  ring

theorem re_phase_int (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (F : Phase g → ℝ) (hF : Measurable F)
    (hI : Integrable (fun z : Phase g => ρ z.1 * maxwell β z.2 * F z) (phaseMeasure g)) :
    Integrable F (phaseLaw g β ρ) := by
  obtain ⟨hmeas, hnn, -, -⟩ := hρ
  have hmax : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hmaxnn : ∀ v, 0 ≤ maxwell β v := fun v => by unfold maxwell; positivity
  have hd : Measurable (fun z : Phase g => ρ z.1 * maxwell β z.2) :=
    (hmeas.comp measurable_fst).mul (hmax.comp measurable_snd)
  have hden : Measurable (fun z : Phase g => ENNReal.ofReal (ρ z.1 * maxwell β z.2)) :=
    ENNReal.measurable_ofReal.comp hd
  have hfin : ∀ᵐ z ∂(phaseMeasure g), ENNReal.ofReal (ρ z.1 * maxwell β z.2) < ⊤ :=
    ae_of_all _ fun z => ENNReal.ofReal_lt_top
  unfold phaseLaw thermalDensity
  rw [integrable_withDensity_iff hden hfin]
  have hnn' : ∀ᵐ z ∂(phaseMeasure g), 0 ≤ ρ z.1 := by
    have hqmp : QuasiMeasurePreserving Prod.fst (phaseMeasure g) (positionMeasure g) := by
      unfold phaseMeasure; exact Measure.quasiMeasurePreserving_fst
    exact hqmp.ae (hnn.mono fun x hx => hx.1)
  refine hI.congr (hnn'.mono fun z hz => ?_)
  show ρ z.1 * maxwell β z.2 * F z = F z * (ENNReal.ofReal (ρ z.1 * maxwell β z.2)).toReal
  rw [ENNReal.toReal_ofReal (mul_nonneg hz (hmaxnn _))]
  ring

theorem re_rhoW_int (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) :
    Integrable (fun x : Position g => ρ x * W g x.val) (positionMeasure g) := by
  cases g with
  | torus =>
    have e : (fun x : Position .torus => ρ x * W .torus x.val) = fun _ => 0 := by
      funext x; simp [W]
    rw [e]; exact integrable_zero _ _ _
  | trap ω =>
    have hω : 0 < ω := hg
    obtain ⟨Bp, -, hpot⟩ := potential_bounds (.trap ω) hg Cρ hCρ
    obtain ⟨-, -, hbd⟩ := hpot ρ heq.density
    obtain ⟨-, hn0⟩ := EquilibriumProofs.thermalNorm_facts_proof (.trap ω) hg s β Cρ hβ hCρ ρ heq.density
    set c := β * ω^2 / 2 with hc
    have hcpos : 0 < c := by positivity
    have hemb : MeasurableEmbedding (Subtype.val : Position (.trap ω) → Pos) :=
      MeasurableEmbedding.subtypeVal MeasurableSet.univ
    have hmap : Measure.map (Subtype.val : Position (.trap ω) → Pos) (positionMeasure (.trap ω))
        = volume := by
      unfold positionMeasure
      have h := (MeasurableEmbedding.subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos))).map_comap
        (volume : Measure Pos)
      rw [Subtype.range_coe, Measure.restrict_univ] at h
      exact h
    have hint' : Integrable (fun x : Position (.trap ω) => ‖x.val‖^2 * Real.exp (-c * ‖x.val‖^2))
        (positionMeasure (.trap ω)) :=
      (hemb.integrable_map_iff).1 (show Integrable (fun v : Pos => ‖v‖^2 * Real.exp (-c * ‖v‖^2))
        (Measure.map (Subtype.val : Position (.trap ω) → Pos) (positionMeasure (.trap ω))) by
          rw [hmap]; exact re_gauss_moment c hcpos)
    have hWm : Measurable (fun x : Position (.trap ω) => ρ x * W (.trap ω) x.val) := by
      have h1 : Measurable (fun x : Position (.trap ω) => W (.trap ω) x.val) := by
        simp only [W]; fun_prop
      exact heq.density.1.mul h1
    refine Integrable.mono' (hint'.const_mul
      (Real.exp (β * Bp) / thermalNorm (.trap ω) s β ρ * (ω^2/2))) hWm.aestronglyMeasurable ?_
    filter_upwards [heq.gibbs] with x hx
    have hbx : |potential (.trap ω) ρ x.val| ≤ Bp := by
      linarith [hbd x.val, norm_nonneg (gradient (potential (.trap ω) ρ) x.val)]
    have hsU : s.val * potential (.trap ω) ρ x.val ≤ Bp := by
      have h := abs_le.1 hbx
      rcases s with _ | _ <;> simp only [Sign.val] <;> linarith [h.1, h.2]
    have hρx : ρ x = Real.exp (-β * (W (.trap ω) x.val - s.val * potential (.trap ω) ρ x.val))
        / thermalNorm (.trap ω) s β ρ := by
      rw [hx]; rfl
    have hexp : Real.exp (-β * (W (.trap ω) x.val - s.val * potential (.trap ω) ρ x.val))
        ≤ Real.exp (β * Bp) * Real.exp (-β * W (.trap ω) x.val) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    have hw : W (.trap ω) x.val = ω^2 * ‖x.val‖^2 / 2 := rfl
    have hwexp : Real.exp (-β * W (.trap ω) x.val) * W (.trap ω) x.val
        = (ω^2/2) * (‖x.val‖^2 * Real.exp (-c * ‖x.val‖^2)) := by
      have : -β * W (.trap ω) x.val = -c * ‖x.val‖^2 := by rw [hw, hc]; ring
      rw [this, hw]; ring
    have hρ0 : 0 ≤ ρ x := by
      rw [hρx]; exact div_nonneg (Real.exp_pos _).le hn0.le
    have hW0 : 0 ≤ W (.trap ω) x.val := by rw [hw]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hρ0 hW0), hρx]
    have hK : 0 ≤ Real.exp (β * Bp) / thermalNorm (.trap ω) s β ρ * (ω^2/2) := by positivity
    calc Real.exp (-β * (W (.trap ω) x.val - s.val * potential (.trap ω) ρ x.val))
          / thermalNorm (.trap ω) s β ρ * W (.trap ω) x.val
        ≤ (Real.exp (β * Bp) * Real.exp (-β * W (.trap ω) x.val)) / thermalNorm (.trap ω) s β ρ
            * W (.trap ω) x.val := by
          gcongr
      _ = Real.exp (β * Bp) / thermalNorm (.trap ω) s β ρ *
            (Real.exp (-β * W (.trap ω) x.val) * W (.trap ω) x.val) := by ring
      _ = Real.exp (β * Bp) / thermalNorm (.trap ω) s β ρ * (ω^2/2) *
            (‖x.val‖^2 * Real.exp (-c * ‖x.val‖^2)) := by rw [hwexp]; ring

theorem re_phase_fst_int (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) :
    Integrable (fun z : Phase g => ‖z.2‖^2 / 2 + W g z.1.val) (phaseLaw g β ρ) := by
  have hmaxI : Integrable (maxwell β) volume := (EquilibriumProofs.ea_maxwell β hβ).1
  have hWm : Measurable (fun x : Position g => W g x.val) := by
    cases g <;> simp only [W] <;> fun_prop
  have hvm : Measurable (fun v : Pos => ‖v‖^2 / 2) := by fun_prop
  have h1 : Integrable (fun z : Phase g => ‖z.2‖^2 / 2) (phaseLaw g β ρ) := by
    refine re_phase_int g hg β Cρ hβ hCρ ρ heq.density _ ?_ ?_
    · exact (hvm.comp measurable_snd)
    · have hA := heq.density.2.2.1
      have hB := (re_maxwell_moment β hβ).div_const 2
      have := hA.mul_prod hB
      unfold phaseMeasure
      refine this.congr (ae_of_all _ fun z => ?_)
      ring
  have h2 : Integrable (fun z : Phase g => W g z.1.val) (phaseLaw g β ρ) := by
    refine re_phase_int g hg β Cρ hβ hCρ ρ heq.density _ (hWm.comp measurable_fst) ?_
    have hA := re_rhoW_int g hg s β Cρ hβ hCρ ρ heq
    have hB := (EquilibriumProofs.ea_maxwell β hβ).1
    have := hA.mul_prod hB
    unfold phaseMeasure
    refine this.congr (ae_of_all _ fun z => ?_)
    ring
  exact h1.add h2

theorem re_eval_int (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ) (f : Phase g → ℝ)
    (hfP : IsProbabilityMeasure (phaseLaw g β ρ)) (i : Fin N)
    (hf : Integrable f (phaseLaw g β ρ)) :
    Integrable (fun Z : Config g N => f (Z i)) (initialLaw g β ρ N) := by
  unfold initialLaw
  exact ((measurePreserving_eval (fun _ : Fin N => phaseLaw g β ρ) i).integrable_comp
    hf.aestronglyMeasurable).2 hf

theorem re_T_init (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (β : ℝ)
    (hβ : 0 < β) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Integrable (fun Z : Config g N =>
      ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val - (Z j).1.val)) (initialLaw g β ρ N) := by
  have hT := re_T_pi g hg Cρ hCρ ρ hρ N
  have hmap := pm_positions g hg Cρ hCρ β hβ ρ hρ N
  rw [← hmap] at hT
  have hcm : Measurable (fun Z : Config g N => fun i => (Z i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)
  exact (integrable_map_measure hT.aestronglyMeasurable hcm.aemeasurable).1 hT

theorem rei_hamiltonian_integrable (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) : Integrable (fun Z : Config g N => hamiltonian g s Z) (initialLaw g β ρ N) := by
  haveI := mu_probability g Cρ ρ heq.density
  haveI := FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  have hF := re_phase_fst_int g hg s β Cρ hβ hCρ ρ heq
  have hsum : Integrable (fun Z : Config g N =>
      ∑ i, (‖(Z i).2‖^2 / 2 + W g (Z i).1.val)) (initialLaw g β ρ N) :=
    integrable_finsetSum _ fun i _ => re_eval_int g β ρ N _ inferInstance i hF
  have hT := re_T_init g hg Cρ hCρ β hβ ρ heq.density N
  have := hsum.add (hT.const_mul (-(s.val * q N)))
  refine this.congr (ae_of_all _ fun Z => ?_)
  simp only [Pi.add_apply]
  unfold hamiltonian
  ring

theorem re_ham_split (g : Geometry) {N : ℕ} (Y : Config g N) :
    hamiltonian g .repel Y = (∑ i, (‖(Y i).2‖^2/2 + W g (Y i).1.val)) +
      (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Y i).1.val - (Y j).1.val) := by
  unfold hamiltonian q
  simp only [Sign.val]
  rw [Finset.sum_add_distrib]
  ring

theorem re_T_lower (g : Geometry) {N : ℕ} (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hlow : ∀ x : Pos, x ∉ singularSet g → -C0 ≤ green g x) (Y : Config g N)
    (hdist : ∀ i j : Fin N, i ≠ j → (Y i).1.val - (Y j).1.val ∉ singularSet g) :
    -(C0 * N * N) ≤ ∑ i, ∑ j ∈ Finset.Ioi i, green g ((Y i).1.val - (Y j).1.val) := by
  have hrow : ∀ i : Fin N, -(C0 * N) ≤ ∑ j ∈ Finset.Ioi i, green g ((Y i).1.val - (Y j).1.val) :=
    fun i => re_sum_ge N _ (fun j => green g ((Y i).1.val - (Y j).1.val)) C0 hC0
      (fun j hj => hlow _ (hdist i j (ne_of_lt (Finset.mem_Ioi.1 hj))))
  have := re_sum_ge N Finset.univ
    (fun i => ∑ j ∈ Finset.Ioi i, green g ((Y i).1.val - (Y j).1.val)) (C0 * N)
    (mul_nonneg hC0 (Nat.cast_nonneg N)) (fun i _ => hrow i)
  linarith

theorem re_B_abs_bound (g : Geometry) (ρ : Position g → ℝ) {N : ℕ} (X : Fin N → Position g)
    (C0 Bp h : ℝ) (hC0 : 0 ≤ C0) (hBp0 : 0 ≤ Bp) (hBp : ∀ i, |potential g ρ (X i).val| ≤ Bp)
    (hu1 : (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, green g ((X i).val - (X j).val) ≤ h)
    (hu2 : -(C0 * N) ≤ (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, green g ((X i).val - (X j).val)) :
    |B g ρ X| ≤ |h| + (C0 * N + N * Bp + |(N:ℝ)/2 * ∫ x, potential g ρ x.val ∂mu g ρ|) := by
  have hq : q N = (N:ℝ)⁻¹ := rfl
  unfold B
  rw [hq]
  have hU1 : ∑ i, potential g ρ (X i).val ≤ N * Bp := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (abs_le.1 (hBp i)).2)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hU2 : -(N * Bp) ≤ ∑ i, potential g ρ (X i).val := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (abs_le.1 (hBp i)).1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hc1 := le_abs_self ((N:ℝ)/2 * ∫ x, potential g ρ x.val ∂mu g ρ)
  have hc2 := neg_abs_le ((N:ℝ)/2 * ∫ x, potential g ρ x.val ∂mu g ρ)
  have hh1 := le_abs_self h
  have hh2 := neg_abs_le h
  have hA := abs_nonneg h
  have hC := mul_nonneg hC0 (Nat.cast_nonneg N)
  have hD := mul_nonneg (Nat.cast_nonneg N) hBp0
  rw [abs_le]
  constructor <;> linarith

theorem rei_B_flow_integrable (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun Z : Config g N => B g ρ (fun i => (liveFlow g .repel t Z i).1))
      (initialLaw g β ρ N) := by
  haveI := mu_probability g Cρ ρ heq.density
  haveI := FlowProofs.fe_phase_probability g hg .repel β Cρ hβ hCρ ρ heq
  obtain ⟨C0, hC0, hlow⟩ : ∃ C0 : ℝ, 0 < C0 ∧
      ∀ x : Pos, x ∉ singularSet g → -C0 ≤ green g x := by
    obtain ⟨C0, hC0, -, -, -, hl, -⟩ := green_bounds g hg
    exact ⟨C0, hC0, fun x hx => (hl x hx).1⟩
  obtain ⟨Bp, hBp, hpot⟩ := potential_bounds g hg Cρ hCρ
  have hbd := (hpot ρ heq.density).2.2
  have hpotb : ∀ x : Pos, |potential g ρ x| ≤ Bp := fun x => by
    linarith [hbd x, abs_nonneg (potential g ρ x), norm_nonneg (gradient (potential g ρ) x)]
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hWn : ∀ x : Pos, 0 ≤ W g x := fun x => by
    cases g <;> simp only [W] <;> positivity
  have hliveM : Measurable (fun Z : Config g N => liveFlow g .repel t Z) :=
    (flow_measurable g hg .repel N hN).2.1.comp (measurable_const.prodMk measurable_id)
  have hYM : Measurable (fun Z : Config g N => fun i => (liveFlow g .repel t Z i).1) :=
    measurable_pi_iff.2 fun i => measurable_fst.comp ((measurable_pi_apply i).comp hliveM)
  have hBM : Measurable (fun Z : Config g N => B g ρ (fun i => (liveFlow g .repel t Z i).1)) :=
    (re_B_meas g hg Cρ hCρ ρ heq.density N).comp hYM
  have hH := rei_hamiltonian_integrable g hg .repel β Cρ hβ hCρ ρ heq N hN
  haveI : IsProbabilityMeasure (initialLaw g β ρ N) :=
    (laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN).1
  have hae : ∀ᵐ Z ∂initialLaw g β ρ N, distinct g (fun i => lift g (Z i)) ∧
      survives g .repel t Z := by
    have h4 := (laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN).2.2.2.1
    have hd : ∀ᵐ Z ∂initialLaw g β ρ N, distinct g (fun i => lift g (Z i)) := ae_iff.2 h4
    refine hd.mono fun Z hZ => ⟨hZ, ?_⟩
    rw [(lifetime_facts g hg .repel N hN).2.1 Z t ht, repel_global_proof g hg N hN Z hZ]
    exact ENNReal.ofReal_lt_top
  refine Integrable.mono' (hH.norm.add (integrable_const
    (C0 * N + N * Bp + |(N:ℝ)/2 * ∫ x, potential g ρ x.val ∂mu g ρ|)))
    hBM.aestronglyMeasurable ?_
  filter_upwards [hae] with Z hZ
  obtain ⟨-, hs⟩ := hZ
  have hdY := live_distinct g hg .repel Z t hs
  have hEn := flow_energy_const g hg .repel hN Z t hs
  have hsplit := re_ham_split g (liveFlow g .repel t Z)
  have hKn : 0 ≤ ∑ i, (‖(liveFlow g .repel t Z i).2‖^2/2 + W g (liveFlow g .repel t Z i).1.val) :=
    Finset.sum_nonneg fun i _ => add_nonneg (by positivity) (hWn _)
  have hTlow := re_T_lower g C0 hC0.le hlow (liveFlow g .repel t Z) hdY
  have hu1 : (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      green g ((liveFlow g .repel t Z i).1.val - (liveFlow g .repel t Z j).1.val)
      ≤ hamiltonian g .repel Z := by
    rw [← hEn, hsplit]; linarith
  have hu2 : -(C0 * N) ≤ (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      green g ((liveFlow g .repel t Z i).1.val - (liveFlow g .repel t Z j).1.val) := by
    have := mul_le_mul_of_nonneg_left hTlow (inv_nonneg.2 hN0.le)
    have e : (N:ℝ)⁻¹ * -(C0 * N * N) = -(C0 * N) := by field_simp
    linarith
  have key := re_B_abs_bound g ρ (fun i => (liveFlow g .repel t Z i).1) C0 Bp
    (hamiltonian g .repel Z) hC0.le (le_of_lt hBp) (fun i => hpotb _) hu1 hu2
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  exact key

end ThermalChaos.PartitionProofs
