module

public import RepulsiveChaos.Final.Example.Joint
public import RepulsiveChaos.Final.Example.Velocity
public import RepulsiveChaos.Final.Example.Parametric
public import RepulsiveChaos.Final.Example.Kernel

/-!
# Joint regularity of the self field (J1, J2a, J2b, J2)
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- (J1) Start of the joint ladder: `f` is jointly `C^1` (Part A `contDiff`) and `D(t,z)(τ,ζ) = τ ∂_t f + D_z f ζ` with
`|∂_t f| ≤ (‖z.2‖ + ‖E_t‖_∞) |D_z f|` (J0), so the joint derivative is bounded by `C (1 + ‖z‖) e^{-c‖z‖} ≤ C' e^{-c'‖z‖}`,
from V1 (`m = 1`) and the bound on `E`.  [~50 lines] -/
theorem ex_joint_one {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1) :
    ∃ c : ℝ, 0 < c ∧ JointW c 1 f := by
  obtain ⟨C, c, hc, hdec⟩ := ex_density_decay hS (le_refl 1) (by norm_num) hM
  obtain ⟨Ce, hCe⟩ := hM
  have hE : ∃ C : ℝ, ∀ t ∈ I2, ∀ x : Pos, ‖E f t x‖ ≤ C := by
    refine ⟨Ce, fun t ht x => ?_⟩
    have h := (hCe t ht).1.2 0 (by norm_num) x
    rwa [norm_iteratedFDeriv_zero] at h
  exact ex_joint_one_of hS.sol hE ⟨C, c, hc, fun t ht => (hdec t ht).2⟩


/-- Translation and linear precomposition of a function that is `C^n` on an open set. -/
theorem aff_iter_eq {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : F → W} {s : Set F} (hs : IsOpen s) {n : ℕ} (hH : ContDiffOn ℝ n H s)
    (L : E →L[ℝ] F) (a : F) {p : E} (hp : a + L p ∈ s) {j : ℕ} (hj : j ≤ n) :
    iteratedFDeriv ℝ j (fun q => H (a + L q)) p =
      (iteratedFDeriv ℝ j H (a + L p)).compContinuousLinearMap (fun _ : Fin j => L) := by
  have hf : ContDiffOn ℝ n (fun z => H (a + z)) ((fun z => a + z) ⁻¹' s) :=
    hH.comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
  have hS : IsOpen ((fun z => a + z) ⁻¹' s) := hs.preimage (continuous_const.add continuous_id)
  have hU : IsOpen (L ⁻¹' ((fun z => a + z) ⁻¹' s)) := hS.preimage L.continuous
  have hpU : p ∈ L ⁻¹' ((fun z => a + z) ⁻¹' s) := hp
  rw [← iteratedFDerivWithin_of_isOpen j hU hpU]
  have key : (fun q => H (a + L q)) = (fun z => H (a + z)) ∘ L := rfl
  rw [key, ContinuousLinearMap.iteratedFDerivWithin_comp_right L hf hS.uniqueDiffOn
    hU.uniqueDiffOn hp (by exact_mod_cast hj)]
  rw [iteratedFDerivWithin_of_isOpen j hS hp, iteratedFDeriv_comp_add_left]

/-- Norm bound for `aff_iter_eq` when `‖L‖ ≤ 1`. -/
theorem aff_norm_le {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H : F → W} {s : Set F} (hs : IsOpen s) {n : ℕ} (hH : ContDiffOn ℝ n H s)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (a : F) {p : E} (hp : a + L p ∈ s) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun q => H (a + L q)) p‖ ≤ ‖iteratedFDeriv ℝ j H (a + L p)‖ := by
  rw [aff_iter_eq hs hH L a hp hj]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∏ _i : Fin j, ‖L‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc _ ≤ ‖iteratedFDeriv ℝ j H (a + L p)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := mul_one _

/-- The linear map `(t,x) ↦ (t,(x,0))` has norm at most one. -/
theorem jl_norm_le : ‖(ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.inl ℝ Pos Pos) : ℝ × Pos →L[ℝ] ℝ × Phase)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun q => ?_)
  have hq : (ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.inl ℝ Pos Pos) : ℝ × Pos →L[ℝ] ℝ × Phase) q =
      (q.1, (q.2, (0 : Pos))) := rfl
  rw [hq, one_mul]
  simp [Prod.norm_def, norm_nonneg]

/-- Box lemma for `ex_joint_density`: on `Ioo a b ×ˢ univ`, `ρ` is `C^k` and its derivatives are
the integrals of the partial derivatives, with the pointwise bound. -/
theorem jd_box {c : ℝ} (hc : 0 < c) {k : ℕ} {u : ℝ → Phase → ℝ} (hu : JointW c k u)
    {a b : ℝ} (ha : -1 < a) (hb : b < 2) (_hab : a < b) :
    ∃ C : ℝ, ContDiffOn ℝ k (fun p : ℝ × Pos => ∫ v : Pos, u p.1 (p.2, v)) (Ioo a b ×ˢ univ) ∧
      (∀ j ≤ k, ∀ p ∈ Ioo a b ×ˢ (univ : Set Pos), iteratedFDeriv ℝ j
        (fun p : ℝ × Pos => ∫ v : Pos, u p.1 (p.2, v)) p =
          ∫ v : Pos, iteratedFDeriv ℝ j (fun q : ℝ × Pos => u q.1 (q.2, v)) p) ∧
      (∀ j ≤ k, ∀ p ∈ Ioo a b ×ˢ (univ : Set Pos), ∀ v : Pos,
        ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => u q.1 (q.2, v)) p‖ ≤
          |C| * Real.exp (-c * ‖((p.2, v) : Phase)‖)) := by
  obtain ⟨hHc, hbnd⟩ := hu
  obtain ⟨C, hC⟩ := hbnd a b ha hb
  have hsopen : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hbox : IsOpen (Ioo a b ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have hsub : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
  set L : ℝ × Pos →L[ℝ] ℝ × Phase := ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.inl ℝ Pos Pos) with hLdef
  have hLq : ∀ q : ℝ × Pos, L q = (q.1, (q.2, (0 : Pos))) := fun q => rfl
  have hav : ∀ (v : Pos) (q : ℝ × Pos), ((0 : ℝ), ((0 : Pos), v)) + L q = (q.1, (q.2, v)) := by
    intro v q
    rw [hLq]
    simp
  have hfun : ∀ v : Pos, (fun q : ℝ × Pos => u q.1 (q.2, v)) =
      (fun q : ℝ × Pos => (fun p : ℝ × Phase => u p.1 p.2) (((0 : ℝ), ((0 : Pos), v)) + L q)) := by
    intro v
    funext q
    rw [hav]
  have hmem : ∀ p ∈ Ioo a b ×ˢ (univ : Set Pos), ∀ v : Pos,
      ((0 : ℝ), ((0 : Pos), v)) + L p ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase) := by
    intro p hp v
    rw [hav]
    exact ⟨⟨by linarith [hp.1.1, ha], by linarith [hp.1.2, hb]⟩, trivial⟩
  have hjk : ∀ j ≤ k, (j : ℕ∞ω) ≤ (k : ℕ∞ω) := fun j hj => by exact_mod_cast hj
  have expc_le : ∀ (x v : Pos), Real.exp (-c * ‖((x, v) : Phase)‖) ≤ Real.exp (-(c / 2) * ‖v‖) := by
    intro x v
    apply Real.exp_le_exp.2
    have h : ‖v‖ ≤ ‖((x, v) : Phase)‖ := norm_snd_le ((x, v) : Pos × Pos)
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_left h hc.le]
  have hpt : ∀ j ≤ k, ∀ p ∈ Ioo a b ×ˢ (univ : Set Pos), ∀ v : Pos,
      ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => u q.1 (q.2, v)) p‖ ≤
        |C| * Real.exp (-c * ‖((p.2, v) : Phase)‖) := by
    intro j hj p hp v
    rw [hfun v]
    have h1 := aff_norm_le hsopen hHc L jl_norm_le _ (hmem p hp v) hj
    rw [hav] at h1
    refine h1.trans ?_
    refine (hC j hj p.1 (hsub hp.1) ((p.2, v) : Phase)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  have hint : Integrable (fun v : Pos => |C| * Real.exp (-(c / 2) * ‖v‖)) :=
    (exp_norm_integrable (half_pos hc)).const_mul |C|
  have hmapv : ∀ v : Pos, ContDiffOn ℝ k (fun p : ℝ × Pos => ((p.1, (p.2, v)) : ℝ × Phase))
      (Ioo a b ×ˢ (univ : Set Pos)) := fun v =>
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
  have hF : ∀ᵐ v : Pos ∂(volume : Measure Pos), ContDiffOn ℝ k
      (fun p : ℝ × Pos => (fun (p : ℝ × Pos) (v : Pos) => u p.1 (p.2, v)) p v)
      (Ioo a b ×ˢ (univ : Set Pos)) :=
    ae_of_all _ fun v => hHc.comp (hmapv v) (fun p hp => ⟨⟨by linarith [hp.1.1, ha], by linarith [hp.1.2, hb]⟩, trivial⟩)
  have hmeas : ∀ j ≤ k, ∀ p ∈ Ioo a b ×ˢ (univ : Set Pos), AEStronglyMeasurable
      (fun v : Pos => iteratedFDeriv ℝ j (fun q : ℝ × Pos => (fun (p : ℝ × Pos) (v : Pos) => u p.1 (p.2, v)) q v) p)
      (volume : Measure Pos) := by
    intro j hj p hp
    have hcontS : ContinuousOn (fun z : ℝ × Phase => iteratedFDeriv ℝ j (fun p : ℝ × Phase => u p.1 p.2) z)
        (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Phase)) :=
      ContinuousOn.congr (hHc.continuousOn_iteratedFDerivWithin (hjk j hj) hsopen.uniqueDiffOn)
        (fun z hz => (iteratedFDerivWithin_of_isOpen j hsopen hz).symm)
    have hcontv : Continuous (fun v : Pos => iteratedFDeriv ℝ j (fun p : ℝ × Phase => u p.1 p.2)
        ((p.1, (p.2, v)) : ℝ × Phase)) :=
      hcontS.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun v => ⟨⟨by linarith [hp.1.1, ha], by linarith [hp.1.2, hb]⟩, trivial⟩)
    have hcomp := (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin j => L)).continuous.comp hcontv
    refine Continuous.aestronglyMeasurable (hcomp.congr fun v => ?_)
    have hpv : ((0 : ℝ), ((0 : Pos), v)) + L p = (p.1, (p.2, v)) := hav v p
    have key := aff_iter_eq hsopen hHc L ((0 : ℝ), ((0 : Pos), v)) (hmem p hp v) hj
    rw [hpv] at key
    rw [hfun v, key]
    rfl
  have hbd : ∀ j ≤ k, ∃ g : Pos → ℝ, Integrable g (volume : Measure Pos) ∧
      ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ p ∈ Ioo a b ×ˢ (univ : Set Pos),
        ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => (fun (p : ℝ × Pos) (v : Pos) => u p.1 (p.2, v)) q v) p‖ ≤ g v := by
    intro j hj
    refine ⟨fun v => |C| * Real.exp (-(c / 2) * ‖v‖), hint, ae_of_all _ fun v p hp => ?_⟩
    exact (hpt j hj p hp v).trans (mul_le_mul_of_nonneg_left (expc_le p.2 v) (abs_nonneg C))
  obtain ⟨hρC, hρD⟩ := contDiffOn_integral_of_dom hbox hF hmeas hbd
  exact ⟨C, hρC, fun j hj p hp => hρD j hj p hp, hpt⟩

/-- Splitting the weight: `e^{-c‖(x,v)‖} ≤ e^{-(c/2)‖x‖} e^{-(c/2)‖v‖}`. -/
theorem expc_split {c : ℝ} (hc : 0 < c) (x v : Pos) :
    Real.exp (-c * ‖((x, v) : Phase)‖) ≤ Real.exp (-(c / 2) * ‖x‖) * Real.exp (-(c / 2) * ‖v‖) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : ‖x‖ ≤ ‖((x, v) : Phase)‖ := norm_fst_le ((x, v) : Pos × Pos)
  have h2 : ‖v‖ ≤ ‖((x, v) : Phase)‖ := norm_snd_le ((x, v) : Pos × Pos)
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le]

/-- (J2a) Density, joint regularity: `JointW c k u` gives `ρ(t,x) = ∫ u t (x,v) dv` jointly `C^k` with exponentially decaying joint
derivatives (V0 with `P = ℝ × Pos`, `U = (a,b) × univ`; the dominating function is
`‖D^j u(t,(x,v))‖ ≤ C e^{-c max(‖x‖,‖v‖)} ≤ C e^{-c‖v‖/2} e^{-c‖x‖/2}`; for the decay in `x` use the splitted bound).  [~80 lines] -/
theorem ex_joint_density {c : ℝ} (hc : 0 < c) {k : ℕ} {u : ℝ → Phase → ℝ} (hu : JointW c k u) :
    ContDiffOn ℝ k (fun p : ℝ × Pos => ∫ v : Pos, u p.1 (p.2, v)) (Ioo (-1 : ℝ) 2 ×ˢ univ) ∧
      ∀ a b : ℝ, -1 < a → b < 2 → ∃ (C c' : ℝ), 0 < c' ∧ ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x : Pos,
        ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => ∫ v : Pos, u p.1 (p.2, v)) (t, x)‖ ≤ C * Real.exp (-c' * ‖x‖) := by
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro p hp
    have hp1 : p.1 ∈ Ioo (-1 : ℝ) 2 := hp.1
    refine ⟨Ioo ((-1 + p.1) / 2) ((p.1 + 2) / 2) ×ˢ (univ : Set Pos),
      isOpen_Ioo.prod isOpen_univ, ⟨⟨by linarith [hp1.1], by linarith [hp1.2]⟩, trivial⟩, ?_⟩
    obtain ⟨C, hC, -, -⟩ := jd_box hc hu (a := (-1 + p.1) / 2) (b := (p.1 + 2) / 2)
      (by linarith [hp1.1]) (by linarith [hp1.2]) (by linarith [hp1.1, hp1.2])
    exact hC.mono inter_subset_right
  · intro a b ha hb
    by_cases hab : a ≤ b
    swap
    · refine ⟨0, c / 2, half_pos hc, fun j hj t ht x => ?_⟩
      exact absurd (ht.1.trans ht.2) hab
    obtain ⟨C, hC, hform, hbound⟩ := jd_box hc hu (a := (-1 + a) / 2) (b := (b + 2) / 2)
      (by linarith) (by linarith) (by linarith)
    refine ⟨|C| * ∫ v : Pos, Real.exp (-(c / 2) * ‖v‖), c / 2, half_pos hc, fun j hj t ht x => ?_⟩
    have hmem : (t, x) ∈ Ioo ((-1 + a) / 2) ((b + 2) / 2) ×ˢ (univ : Set Pos) :=
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩
    rw [hform j hj (t, x) hmem]
    have hint : Integrable (fun v : Pos => (|C| * Real.exp (-(c / 2) * ‖x‖)) * Real.exp (-(c / 2) * ‖v‖)) :=
      (exp_norm_integrable (half_pos hc)).const_mul _
    calc ‖∫ v : Pos, iteratedFDeriv ℝ j (fun q : ℝ × Pos => u q.1 (q.2, v)) (t, x)‖
        ≤ ∫ v : Pos, ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => u q.1 (q.2, v)) (t, x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : Pos, (|C| * Real.exp (-(c / 2) * ‖x‖)) * Real.exp (-(c / 2) * ‖v‖) :=
          integral_mono_of_nonneg (ae_of_all _ fun v => norm_nonneg _) hint
            (ae_of_all _ fun v => by
              refine (hbound j hj (t, x) hmem v).trans ?_
              show |C| * Real.exp (-c * ‖((x, v) : Phase)‖) ≤
                (|C| * Real.exp (-(c / 2) * ‖x‖)) * Real.exp (-(c / 2) * ‖v‖)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (expc_split hc x v) (abs_nonneg C))
      _ = (|C| * ∫ v : Pos, Real.exp (-(c / 2) * ‖v‖)) * Real.exp (-(c / 2) * ‖x‖) := by
          rw [integral_const_mul]
          ring

/-- The Coulomb kernel `K = coulombKernel 1` is bounded by `1` outside the unit ball. -/
theorem kern_norm_le_one {y : Pos} (hy : 1 ≤ ‖y‖) : ‖CoulombCutoff.coulombKernel 1 y‖ ≤ 1 := by
  rw [CoulombCutoff.norm_coulombKernel_eq]
  simp only [abs_one, one_mul]
  exact Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)

theorem kern_meas : AEStronglyMeasurable (fun y : Pos => CoulombCutoff.coulombKernel 1 y) volume := by
  unfold CoulombCutoff.coulombKernel
  exact (((measurable_norm.pow_const 3).inv.const_mul 1).smul measurable_id).aestronglyMeasurable

/-- Pointwise domination of `‖K y‖ e^{-c'‖x-y‖}` by `1_{B(0,1)} ‖K‖ + e^{-c'‖x-y‖}`. -/
theorem kern_pt {c' : ℝ} (hc' : 0 < c') (x y : Pos) :
    ‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c' * ‖x - y‖) ≤
      Set.indicator (Metric.ball (0 : Pos) 1) (fun y => ‖CoulombCutoff.coulombKernel 1 y‖) y +
        Real.exp (-c' * ‖x - y‖) := by
  have he : 0 < Real.exp (-c' * ‖x - y‖) := Real.exp_pos _
  have hK : 0 ≤ ‖CoulombCutoff.coulombKernel 1 y‖ := norm_nonneg _
  by_cases hy : ‖y‖ < 1
  · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hy)]
    have h1 : Real.exp (-c' * ‖x - y‖) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (x - y)])
    nlinarith
  · rw [Set.indicator_of_notMem (fun h => hy (mem_ball_zero_iff.1 h))]
    have h1 := kern_norm_le_one (not_lt.1 hy)
    nlinarith

/-- Integrability of `y ↦ ‖K y‖ e^{-c'‖x-y‖}` on `Pos`. -/
theorem kern_exp_int {c' : ℝ} (hc' : 0 < c') (x : Pos) :
    Integrable (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c' * ‖x - y‖)) := by
  have hball : Integrable (Set.indicator (Metric.ball (0 : Pos) 1)
      (fun y => ‖CoulombCutoff.coulombKernel 1 y‖)) :=
    (show IntegrableOn (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 y‖) (Metric.ball (0 : Pos) 1) volume from
      (CoulombCutoff.integrableOn_coulombKernel_ball 1 one_pos).norm).integrable_indicator
      measurableSet_ball
  have hexp : Integrable (fun y : Pos => Real.exp (-c' * ‖x - y‖)) :=
    (exp_norm_integrable hc').comp_sub_left x
  refine (hball.add hexp).mono' ?_ (ae_of_all _ fun y => ?_)
  · exact (kern_meas.norm.mul
      (by fun_prop : Continuous fun y : Pos => Real.exp (-c' * ‖x - y‖)).aestronglyMeasurable)
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    exact kern_pt hc' x y

/-- Uniform bound: `∫ ‖K y‖ e^{-c'‖x-y‖} dy ≤ ∫_{B(0,1)} ‖K‖ + ∫ e^{-c'‖y‖}` for every `x`. -/
theorem kern_exp_unif {c' : ℝ} (hc' : 0 < c') (x : Pos) :
    ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c' * ‖x - y‖) ≤
      (∫ y in Metric.ball (0 : Pos) 1, ‖CoulombCutoff.coulombKernel 1 y‖) +
        ∫ y : Pos, Real.exp (-c' * ‖y‖) := by
  have hind : Integrable (Set.indicator (Metric.ball (0 : Pos) 1)
      (fun y => ‖CoulombCutoff.coulombKernel 1 y‖)) :=
    (show IntegrableOn (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 y‖) (Metric.ball (0 : Pos) 1) volume from
      (CoulombCutoff.integrableOn_coulombKernel_ball 1 one_pos).norm).integrable_indicator
      measurableSet_ball
  have hexp : Integrable (fun y : Pos => Real.exp (-c' * ‖x - y‖)) :=
    (exp_norm_integrable hc').comp_sub_left x
  calc ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c' * ‖x - y‖)
      ≤ ∫ y : Pos, (Set.indicator (Metric.ball (0 : Pos) 1)
          (fun y => ‖CoulombCutoff.coulombKernel 1 y‖) y + Real.exp (-c' * ‖x - y‖)) :=
        integral_mono (kern_exp_int hc' x) (hind.add hexp) (fun y => kern_pt hc' x y)
    _ = (∫ y : Pos, Set.indicator (Metric.ball (0 : Pos) 1)
          (fun y => ‖CoulombCutoff.coulombKernel 1 y‖) y) + ∫ y : Pos, Real.exp (-c' * ‖x - y‖) :=
        integral_add hind hexp
    _ = (∫ y in Metric.ball (0 : Pos) 1, ‖CoulombCutoff.coulombKernel 1 y‖) +
          ∫ y : Pos, Real.exp (-c' * ‖x - y‖) := by
        rw [integral_indicator measurableSet_ball]
    _ = (∫ y in Metric.ball (0 : Pos) 1, ‖CoulombCutoff.coulombKernel 1 y‖) +
          ∫ y : Pos, Real.exp (-c' * ‖y‖) := by
        rw [integral_sub_left_eq_self (fun y : Pos => Real.exp (-c' * ‖y‖)) volume x]

/-- Substitution: the convolution integral in the form used for differentiation. -/
theorem conv_subst (r : ℝ → Pos → ℝ) (p : ℝ × Pos) :
    ∫ y : Pos, r p.1 (-y + p.2) • CoulombCutoff.coulombKernel 1 y =
      CoulombCutoff.kernelConv 1 (r p.1) p.2 := by
  unfold CoulombCutoff.kernelConv
  rw [← integral_sub_left_eq_self (fun z : Pos => r p.1 z • CoulombCutoff.coulombKernel 1 (p.2 - z))
    volume p.2]
  congr 1
  funext y
  simp [neg_add_eq_sub, sub_sub_cancel]

/-- The vector-valued derivative of `s • v` with `s` scalar, as a continuous linear map of the
scalar derivative (`iteratedFDeriv_smul_const_apply`). -/
theorem smul_norm_le (v : Pos) :
    ‖((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] Pos)‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun s => ?_)
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
  simp [mul_comm]

/-- Pointwise derivative bound for the integrand `q ↦ r q.1 (-y+q.2) • K y`. -/
theorem conv_deriv_bound {k : ℕ} {r : ℝ → Pos → ℝ}
    (hr : ContDiffOn ℝ k (fun p : ℝ × Pos => r p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {a b : ℝ} (ha : -1 < a) (hb : b < 2) {C c' : ℝ}
    (hC : ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => r p.1 p.2) (t, x)‖ ≤ C * Real.exp (-c' * ‖x‖))
    {j : ℕ} (hj : j ≤ k) {p : ℝ × Pos} (hp : p ∈ Ioo a b ×ˢ (univ : Set Pos)) (y : Pos) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => r q.1 (-y + q.2) • CoulombCutoff.coulombKernel 1 y) p‖ ≤
      ‖CoulombCutoff.coulombKernel 1 y‖ * (|C| * Real.exp (-c' * ‖p.2 - y‖)) := by
  have hsopen : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have hpmem : p.1 ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hpIcc : p.1 ∈ Icc a b := Ioo_subset_Icc_self hp.1
  have hgc : Continuous fun q : ℝ × Pos => ((q.1, -y + q.2) : ℝ × Pos) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hfO : ContDiffOn ℝ k (fun q : ℝ × Pos => r q.1 (-y + q.2))
      ((fun q : ℝ × Pos => ((q.1, -y + q.2) : ℝ × Pos)) ⁻¹' (Ioo (-1 : ℝ) 2 ×ˢ univ)) :=
    hr.comp ((contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn) (fun q hq => hq)
  have hWopen : IsOpen ((fun q : ℝ × Pos => ((q.1, -y + q.2) : ℝ × Pos)) ⁻¹'
      (Ioo (-1 : ℝ) 2 ×ˢ univ)) := hsopen.preimage hgc
  have hfA : ContDiffAt ℝ k (fun q : ℝ × Pos => r q.1 (-y + q.2)) p :=
    hfO.contDiffAt (hWopen.mem_nhds (show p ∈ _ from ⟨hpmem, trivial⟩))
  have hscal : ‖iteratedFDeriv ℝ j (fun q : ℝ × Pos => r q.1 (-y + q.2)) p‖ ≤
      |C| * Real.exp (-c' * ‖p.2 - y‖) := by
    have e2 : ((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) p = (p.1, -y + p.2) := by
      ext <;> simp
    have hmem0 : ((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) p ∈
        Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) := by
      rw [e2]
      exact ⟨hpmem, trivial⟩
    have h1 := aff_norm_le hsopen hr (ContinuousLinearMap.id ℝ (ℝ × Pos))
      (ContinuousLinearMap.norm_id_le) ((0 : ℝ), -y) hmem0 hj
    have e1 : (fun q : ℝ × Pos => (fun z : ℝ × Pos => r z.1 z.2)
        (((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) q)) =
        (fun q : ℝ × Pos => r q.1 (-y + q.2)) := by
      funext q
      simp
    rw [e1, e2] at h1
    refine h1.trans ?_
    refine (hC j hj p.1 hpIcc (-y + p.2)).trans ?_
    rw [neg_add_eq_sub]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  have hLle := smul_norm_le (CoulombCutoff.coulombKernel 1 y)
  have hcomp := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (CoulombCutoff.coulombKernel 1 y)) hfA
    (show (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) by exact_mod_cast hj)
  have hfun : (fun q : ℝ × Pos => r q.1 (-y + q.2) • CoulombCutoff.coulombKernel 1 y) =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (CoulombCutoff.coulombKernel 1 y)) ∘
        (fun q : ℝ × Pos => r q.1 (-y + q.2)) := rfl
  rw [hfun]
  refine hcomp.trans ?_
  exact mul_le_mul hLle hscal (norm_nonneg _) (norm_nonneg _)

theorem phi_eq {j : ℕ} (v : Pos) (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ × Pos) ℝ) :
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compContinuousMultilinearMap T =
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => ℝ × Pos) Pos T) v := by
  exact ContinuousMultilinearMap.ext fun m => rfl

/-- Continuity in the parameter `y` of the derivatives of `q ↦ r q.1 (-y + q.2)` at a point. -/
theorem slice_cont {k : ℕ} {r : ℝ → Pos → ℝ}
    (hr : ContDiffOn ℝ k (fun p : ℝ × Pos => r p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {j : ℕ} (hj : j ≤ k) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (x : Pos) :
    Continuous (fun y : Pos => iteratedFDeriv ℝ j (fun z : ℝ × Pos => r z.1 z.2) (t, -y + x)) := by
  have hsopen : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have hcontS : ContinuousOn (fun z : ℝ × Pos => iteratedFDeriv ℝ j (fun z : ℝ × Pos => r z.1 z.2) z)
      (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) :=
    ContinuousOn.congr (hr.continuousOn_iteratedFDerivWithin
      (show (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) by exact_mod_cast hj) hsopen.uniqueDiffOn)
      (fun z hz => (iteratedFDerivWithin_of_isOpen j hsopen hz).symm)
  exact hcontS.comp_continuous (f := fun y : Pos => ((t, -y + x) : ℝ × Pos))
    (continuous_const.prodMk (continuous_neg.add continuous_const))
    (fun y => ⟨ht, trivial⟩)

theorem conv_contDiffAt {k : ℕ} {r : ℝ → Pos → ℝ}
    (hr : ContDiffOn ℝ k (fun p : ℝ × Pos => r p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {p : ℝ × Pos} (hp : p.1 ∈ Ioo (-1 : ℝ) 2) (y : Pos) :
    ContDiffAt ℝ k (fun q : ℝ × Pos => r q.1 (-y + q.2)) p := by
  have hsopen : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have hgc : Continuous fun q : ℝ × Pos => ((q.1, -y + q.2) : ℝ × Pos) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hfO : ContDiffOn ℝ k (fun q : ℝ × Pos => r q.1 (-y + q.2))
      ((fun q : ℝ × Pos => ((q.1, -y + q.2) : ℝ × Pos)) ⁻¹' (Ioo (-1 : ℝ) 2 ×ˢ univ)) :=
    hr.comp ((contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn) (fun q hq => hq)
  exact hfO.contDiffAt ((hsopen.preimage hgc).mem_nhds (show p ∈ _ from ⟨hp, trivial⟩))

/-- (J2b-box) The convolution `∫ r(t, x-y) K(y) dy` on a box `Ioo a b ×ˢ ball x0 1`: `C^k` with the
differentiation-under-integral formula. -/
theorem conv_box {k : ℕ} {r : ℝ → Pos → ℝ}
    (hr : ContDiffOn ℝ k (fun p : ℝ × Pos => r p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    {a b : ℝ} (ha : -1 < a) (hb : b < 2) {C c' : ℝ} (hc' : 0 < c')
    (hC : ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => r p.1 p.2) (t, x)‖ ≤ C * Real.exp (-c' * ‖x‖))
    (x0 : Pos) :
    ContDiffOn ℝ k (fun p : ℝ × Pos => CoulombCutoff.kernelConv 1 (r p.1) p.2)
        (Ioo a b ×ˢ Metric.ball x0 1) ∧
      ∀ j ≤ k, ∀ p ∈ Ioo a b ×ˢ Metric.ball x0 1,
        iteratedFDeriv ℝ j (fun p : ℝ × Pos => CoulombCutoff.kernelConv 1 (r p.1) p.2) p =
          ∫ y : Pos, iteratedFDeriv ℝ j
            (fun q : ℝ × Pos => r q.1 (-y + q.2) • CoulombCutoff.coulombKernel 1 y) p := by
  have hsopen : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos)) := isOpen_Ioo.prod isOpen_univ
  have hUopen : IsOpen (Ioo a b ×ˢ Metric.ball x0 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hfunEq : (fun p : ℝ × Pos => CoulombCutoff.kernelConv 1 (r p.1) p.2) =
      fun p : ℝ × Pos => ∫ y : Pos, r p.1 (-y + p.2) • CoulombCutoff.coulombKernel 1 y :=
    funext fun p => (conv_subst r p).symm
  rw [hfunEq]
  have hF : ∀ᵐ y : Pos ∂(volume : Measure Pos), ContDiffOn ℝ k
      (fun p : ℝ × Pos => (fun (p : ℝ × Pos) (y : Pos) => r p.1 (-y + p.2) • CoulombCutoff.coulombKernel 1 y) p y)
      (Ioo a b ×ˢ Metric.ball x0 1) := by
    refine ae_of_all _ fun y => ?_
    have hg : ContDiff ℝ k (fun p : ℝ × Pos => ((p.1, -y + p.2) : ℝ × Pos)) :=
      contDiff_fst.prodMk (contDiff_const.add contDiff_snd)
    have hmaps : MapsTo (fun p : ℝ × Pos => ((p.1, -y + p.2) : ℝ × Pos))
        (Ioo a b ×ˢ Metric.ball x0 1) (Ioo (-1 : ℝ) 2 ×ˢ univ) :=
      fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
    exact (hr.comp hg.contDiffOn hmaps).smul_const _
  have hmeas : ∀ j ≤ k, ∀ p ∈ Ioo a b ×ˢ Metric.ball x0 1, AEStronglyMeasurable
      (fun y : Pos => iteratedFDeriv ℝ j
        (fun q : ℝ × Pos => (fun (p : ℝ × Pos) (y : Pos) => r p.1 (-y + p.2) • CoulombCutoff.coulombKernel 1 y) q y) p)
      (volume : Measure Pos) := by
    intro j hj p hp
    have hpI : p.1 ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hTc : Continuous (fun y : Pos => iteratedFDeriv ℝ j (fun q : ℝ × Pos => r q.1 (-y + q.2)) p) := by
      have hQ := slice_cont hr hj hpI p.2
      have hTeq : (fun y : Pos => iteratedFDeriv ℝ j (fun q : ℝ × Pos => r q.1 (-y + q.2)) p) =
          fun y : Pos => (ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin j => (ContinuousLinearMap.id ℝ (ℝ × Pos)))) (iteratedFDeriv ℝ j
              (fun z : ℝ × Pos => r z.1 z.2) (p.1, -y + p.2)) := by
        funext y
        have hmem0 : ((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) p ∈
            Ioo (-1 : ℝ) 2 ×ˢ (univ : Set Pos) := by
          have e2 : ((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) p = (p.1, -y + p.2) := by
            ext <;> simp
          rw [e2]
          exact ⟨hpI, trivial⟩
        have key := aff_iter_eq hsopen hr (ContinuousLinearMap.id ℝ (ℝ × Pos)) ((0 : ℝ), -y) hmem0 hj
        have e1 : (fun q : ℝ × Pos => (fun z : ℝ × Pos => r z.1 z.2)
            (((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) q)) =
            (fun q : ℝ × Pos => r q.1 (-y + q.2)) := by
          funext q
          simp
        have e2 : ((0 : ℝ), -y) + ContinuousLinearMap.id ℝ (ℝ × Pos) p = (p.1, -y + p.2) := by
          ext <;> simp
        rw [e1, e2] at key
        exact key
      rw [hTeq]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => (ContinuousLinearMap.id ℝ (ℝ × Pos)))).continuous.comp hQ
    have hfun_eq : ∀ y : Pos, iteratedFDeriv ℝ j
        (fun q : ℝ × Pos => r q.1 (-y + q.2) • CoulombCutoff.coulombKernel 1 y) p =
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => ℝ × Pos) Pos
          (iteratedFDeriv ℝ j (fun q : ℝ × Pos => r q.1 (-y + q.2)) p))
          (CoulombCutoff.coulombKernel 1 y) := by
      intro y
      rw [iteratedFDeriv_smul_const_apply ((conv_contDiffAt hr hpI y).of_le
        (show (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) by exact_mod_cast hj))]
      exact phi_eq _ _
    have hcomp := ContinuousLinearMap.aestronglyMeasurable_comp₂
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin j => ℝ × Pos) Pos)
      hTc.aestronglyMeasurable kern_meas
    exact hcomp.congr (ae_of_all _ fun y => (hfun_eq y).symm)
  have hbd : ∀ j ≤ k, ∃ g : Pos → ℝ, Integrable g (volume : Measure Pos) ∧
      ∀ᵐ y : Pos ∂(volume : Measure Pos), ∀ p ∈ Ioo a b ×ˢ Metric.ball x0 1,
        ‖iteratedFDeriv ℝ j
          (fun q : ℝ × Pos => (fun (p : ℝ × Pos) (y : Pos) => r p.1 (-y + p.2) • CoulombCutoff.coulombKernel 1 y) q y) p‖
          ≤ g y := by
    intro j hj
    refine ⟨fun y => (|C| * Real.exp c') * (‖CoulombCutoff.coulombKernel 1 y‖ *
      Real.exp (-c' * ‖x0 - y‖)), (kern_exp_int hc' x0).const_mul _, ae_of_all _ fun y p hp => ?_⟩
    have hb1 := conv_deriv_bound hr ha hb hC hj (p := p) ⟨hp.1, trivial⟩ y
    refine hb1.trans ?_
    have hdist : ‖x0 - y‖ ≤ ‖x0 - p.2‖ + ‖p.2 - y‖ := by
      calc ‖x0 - y‖ = ‖(x0 - p.2) + (p.2 - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hball : ‖x0 - p.2‖ < 1 := by
      have h := hp.2
      rw [Metric.mem_ball, dist_eq_norm] at h
      rwa [norm_sub_rev] at h
    have hexp : Real.exp (-c' * ‖p.2 - y‖) ≤ Real.exp c' * Real.exp (-c' * ‖x0 - y‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left hdist hc'.le]
    calc ‖CoulombCutoff.coulombKernel 1 y‖ * (|C| * Real.exp (-c' * ‖p.2 - y‖))
        ≤ ‖CoulombCutoff.coulombKernel 1 y‖ * (|C| * (Real.exp c' * Real.exp (-c' * ‖x0 - y‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (abs_nonneg C)) (norm_nonneg _)
      _ = (|C| * Real.exp c') * (‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c' * ‖x0 - y‖)) := by ring
  obtain ⟨hρC, hρD⟩ := contDiffOn_integral_of_dom hUopen hF hmeas hbd
  exact ⟨hρC, fun j hj p hp => hρD j hj p hp⟩

/-- (J2b) Convolution with the Coulomb kernel, joint regularity: if `r` is jointly `C^k` on `(-1,2) × Pos` with joint derivatives
`≤ C e^{-c'‖x‖}` then `(t,x) ↦ kernelConv 1 (r t) x` is jointly `C^k` with bounded joint derivatives.  Route: `kernelConv 1 ρ x = ∫ ρ(x - y) K(y) dy`
(`integral_sub_left_eq_self`), V0 on the open sets `U = (a,b) × B(x₀, 1)` with codomain `Pos` and
`g(y) = C |K(y)| e^{-c'(‖x₀ - y‖ - 1)}` (integrable: `|K| = |y|^{-2}` is locally integrable and the exponential decays);
`ContDiffOn` is local (`contDiffOn_of_locally_contDiffOn`); bounds: `∫ |K(y)| e^{-c'‖x-y‖} dy ≤ ∫_{|y|≤1}|K| + e^{...}`.  [~100 lines] -/
theorem ex_joint_convolution {k : ℕ} {r : ℝ → Pos → ℝ}
    (hr : ContDiffOn ℝ k (fun p : ℝ × Pos => r p.1 p.2) (Ioo (-1 : ℝ) 2 ×ˢ univ))
    (hb : ∀ a b : ℝ, -1 < a → b < 2 → ∃ (C c' : ℝ), 0 < c' ∧ ∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => r p.1 p.2) (t, x)‖ ≤ C * Real.exp (-c' * ‖x‖)) :
    JointB k (fun t x => CoulombCutoff.kernelConv 1 (r t) x) := by
  refine ⟨?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro p hp
    obtain ⟨C, c', hc', hC⟩ := hb ((-1 + p.1) / 2) ((p.1 + 2) / 2)
      (by linarith [hp.1.1]) (by linarith [hp.1.2])
    refine ⟨Ioo ((-1 + p.1) / 2) ((p.1 + 2) / 2) ×ˢ Metric.ball p.2 1,
      isOpen_Ioo.prod Metric.isOpen_ball, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        Metric.mem_ball_self one_pos⟩, ?_⟩
    exact (conv_box hr (by linarith [hp.1.1]) (by linarith [hp.1.2]) hc' hC p.2).1.mono inter_subset_right
  · intro a' b' ha' hb'
    obtain ⟨C0, c0, hc0, hC0⟩ := hb ((-1 + a') / 2) ((b' + 2) / 2) (by linarith) (by linarith)
    refine ⟨|C0| * ((∫ y in Metric.ball (0 : Pos) 1, ‖CoulombCutoff.coulombKernel 1 y‖) +
      ∫ y : Pos, Real.exp (-c0 * ‖y‖)), fun j hj t ht x => ?_⟩
    have hIoo : t ∈ Ioo ((-1 + a') / 2) ((b' + 2) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hbox : (t, x) ∈ Ioo ((-1 + a') / 2) ((b' + 2) / 2) ×ˢ Metric.ball x 1 :=
      ⟨hIoo, Metric.mem_ball_self one_pos⟩
    obtain ⟨-, hform⟩ := conv_box hr (a := (-1 + a') / 2) (b := (b' + 2) / 2) (by linarith)
      (by linarith) hc0 hC0 x
    show ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => CoulombCutoff.kernelConv 1 (r p.1) p.2) (t, x)‖ ≤ _
    rw [hform j hj (t, x) hbox]
    calc ‖∫ y : Pos, iteratedFDeriv ℝ j
          (fun q : ℝ × Pos => r q.1 (-y + q.2) • CoulombCutoff.coulombKernel 1 y) (t, x)‖
        ≤ ∫ y : Pos, ‖iteratedFDeriv ℝ j
          (fun q : ℝ × Pos => r q.1 (-y + q.2) • CoulombCutoff.coulombKernel 1 y) (t, x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, |C0| * (‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c0 * ‖x - y‖)) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
            ((kern_exp_int hc0 x).const_mul |C0|)
            (ae_of_all _ fun y => by
              refine (conv_deriv_bound hr (a := (-1 + a') / 2) (b := (b' + 2) / 2) (by linarith)
                (by linarith) hC0 hj (p := (t, x)) ⟨hIoo, trivial⟩ y).trans ?_
              show ‖CoulombCutoff.coulombKernel 1 y‖ * (|C0| * Real.exp (-c0 * ‖x - y‖)) ≤ _
              rw [mul_left_comm])
      _ = |C0| * ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 y‖ * Real.exp (-c0 * ‖x - y‖) :=
          integral_const_mul _ _
      _ ≤ |C0| * ((∫ y in Metric.ball (0 : Pos) 1, ‖CoulombCutoff.coulombKernel 1 y‖) +
          ∫ y : Pos, Real.exp (-c0 * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (kern_exp_unif hc0 x) (abs_nonneg _)

/-- (J2) JE: joint regularity of `f` of order `k` gives that of the self field `E f` of the same order.
(J2a, J2b and `selfField_eq_kernelConv`, `spatialDensity f t x = ∫ v, f t (x,v)`.)  [~15 lines of glue] -/
theorem ex_joint_field {f : ℝ → Phase → ℝ} {c : ℝ} (hc : 0 < c) {k : ℕ} (hu : JointW c k f) :
    JointB k (fun t x => E f t x) := by
  obtain ⟨hr, hb⟩ := ex_joint_density hc hu
  have := ex_joint_convolution (r := fun t x => ∫ v : Pos, f t (x, v)) hr hb
  exact this

end RepulsiveChaos.ExampleSplit
