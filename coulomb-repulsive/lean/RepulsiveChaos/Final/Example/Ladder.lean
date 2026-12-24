module
public import RepulsiveChaos.Final.Example.Velocity
public import RepulsiveChaos.Final.Example.HolderJet
public import RepulsiveChaos.Final.Example.VlasovFlow
public import RepulsiveChaos.Final.Example.Kernel
public import RepulsiveChaos.Final.Example.RegDefs
public import CoulombCutoff.Short.S2Log.FieldError
/-! Ladder `C^2 → C^3 → C^4` in `x` (plan V6–V12).  Inputs come from the library files
(V0–V2 Parametric/Velocity, V5 HolderJet, F6 VlasovFlow, G Jet, B DatumJets, V3–V4 Kernel). -/

@[expose] public section
namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff

/-- A family with a local `1/2`-Hölder bound and a uniform bound is globally Hölder. -/
theorem kl_holder_global {F : Type} [NormedAddCommGroup F] {A : Pos → F} {H R : ℝ}
    (hbd : ∀ x, ‖A x‖ ≤ R) (hloc : ∀ x y : Pos, ‖x - y‖ ≤ 1 → ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ)) :
    ∀ x y : Pos, ‖A x - A y‖ ≤ (|H| + 2 * R) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  intro x y
  have hR : 0 ≤ R := (norm_nonneg _).trans (hbd 0)
  have hr : 0 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  by_cases h1 : ‖x - y‖ ≤ 1
  · calc ‖A x - A y‖ ≤ H * ‖x - y‖ ^ (1 / 2 : ℝ) := hloc x y h1
      _ ≤ |H| * ‖x - y‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self H) hr
      _ ≤ (|H| + 2 * R) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hr
  · push Not at h1
    have h1' : 1 ≤ ‖x - y‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    have htri : ‖A x - A y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [hbd x, hbd y])
    calc ‖A x - A y‖ ≤ 2 * R := htri
      _ ≤ 2 * R * ‖x - y‖ ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (by linarith) h1'
      _ ≤ (|H| + 2 * R) * ‖x - y‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg H]) hr

theorem ex_field_jet_top {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4) (hM : MS f φ m) :
    JetH unitW (1 / 2 : ℝ) m Pos (fun t : TI => E f t) := by
  obtain ⟨C, c, hc, hf⟩ := ex_density_decay hS (by omega) hm4 hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc
  obtain ⟨C₀, hC₀, hK⟩ := kernelConv_holder_top m
  have hEk : ∀ t : ℝ, E f t = CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) :=
    fun t => CoulombCutoff.selfField_eq_kernelConv 1 f t
  have hall : ∀ t ∈ Icc (-1 : ℝ) 2, ContDiff ℝ m (E f t) ∧
      (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C₀ * (|C| * R₀)) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ m (E f t) x - iteratedFDeriv ℝ m (E f t) y‖ ≤
          C₀ * (|C| * R₀) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hV C (f t) (hf t ht).1 (hf t ht).2
    obtain ⟨k1, k2, k3⟩ := hK _ _ h1 h3 h2 h4
    rw [hEk t]
    exact ⟨k1, fun j hj x => k2 j hj x, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => E f t) (a := -1) (b := 2) (by norm_num)
    (by norm_num) (by omega) hS.sol.field_continuous (C₀ * (|C| * R₀))
    (fun t ht => (hall t ht).1)
    (fun t ht j hj1 hj2 x => (hall t ht).2.1 j hj2 x)
    (fun t ht x y hxy => (hall t ht).2.2 x y hxy)

/-- Composition with the slice inclusion `q ↦ (q, 0)` on the first factor (norm `≤ 1`). -/
noncomputable def vi_comp (i : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i => Pos) ℝ :=
  ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)

theorem vi_comp_norm_le (i : ℕ) (A : ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ) :
    ‖vi_comp i A‖ ≤ ‖A‖ := by
  have h1 : ‖vi_comp i‖ ≤ 1 := by
    have := ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℝ
      (fun _ : Fin i => ContinuousLinearMap.inl ℝ Pos Pos)
    simpa [vi_comp, ContinuousLinearMap.norm_inl] using this
  calc ‖vi_comp i A‖ ≤ ‖vi_comp i‖ * ‖A‖ := (vi_comp i).le_opNorm A
    _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖A‖ := one_mul _

/-- Derivatives of the slice `q ↦ F (q, v)` in terms of the derivatives of `F`. -/
theorem vi_slice {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) (i : ℕ) (hi : i ≤ n) (x v : Pos) :
    iteratedFDeriv ℝ i (fun q : Pos => F (q, v)) x = vi_comp i (iteratedFDeriv ℝ i F (x, v)) := by
  have h1 : (fun q : Pos => F (q, v)) =
      (fun z : Phase => F (z + ((0 : Pos), v))) ∘ ContinuousLinearMap.inl ℝ Pos Pos := by
    funext q; simp
  have hG : ContDiff ℝ n (fun z : Phase => F (z + ((0 : Pos), v))) :=
    hF.comp (contDiff_id.add contDiff_const)
  have h3 : ContinuousLinearMap.inl ℝ Pos Pos x + ((0 : Pos), v) = (x, v) := by simp
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hG x (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_right, h3]
  rfl

theorem vi_cont {F : Phase → ℝ} {n : ℕ} (hF : ContDiff ℝ n F) (i : ℕ) (hi : i ≤ n) (x : Pos) :
    Continuous (fun v : Pos => iteratedFDeriv ℝ i (fun q : Pos => F (q, v)) x) := by
  have e : (fun v : Pos => iteratedFDeriv ℝ i (fun q : Pos => F (q, v)) x) =
      fun v => vi_comp i (iteratedFDeriv ℝ i F (x, v)) := by
    funext v; exact vi_slice hF i hi x v
  rw [e]
  exact (vi_comp i).continuous.comp
    ((hF.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp (continuous_const.prodMk continuous_id))

theorem vi_expW_nonneg (c : ℝ) (z : Phase) : 0 ≤ expW c z := (Real.exp_pos _).le

theorem vi_expW_le {c : ℝ} (hc : 0 < c) (p v : Pos) :
    expW c ((p, v) : Phase) ≤ Real.exp (-(c * ‖v‖)) := by
  unfold expW
  apply Real.exp_le_exp.mpr
  have h2 : ‖v‖ ≤ ‖((p, v) : Phase)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have := mul_le_mul_of_nonneg_left h2 hc.le
  linarith

theorem ex_velocity_integral_holder (m : ℕ) {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ0 : 0 ≤ β)
    (F : TI → Phase → ℝ) (hF : JetH (expW c) β m ℝ F) (hK : ∃ K : ℝ, ∀ t z, ‖F t z‖ ≤ K * expW c z) :
    ∃ H : ℝ, ∀ (t : TI) (x y : Pos), ‖x - y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) x -
          iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) y‖ ≤ H * ‖x - y‖ ^ β := by
  obtain ⟨hcd, ⟨Kb, hKb⟩, -, ⟨H, hH⟩⟩ := jet_to_contDiff m hF
  obtain ⟨K0, hK0⟩ := hK
  have hKc0 : (0 : ℝ) ≤ max (max K0 Kb) 0 := le_max_right _ _
  have hKall : ∀ t : TI, ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (F t) z‖ ≤ max (max K0 Kb) 0 * expW c z := by
    intro t j hj z
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      exact (hK0 t z).trans (mul_le_mul_of_nonneg_right
        ((le_max_left K0 Kb).trans (le_max_left _ _)) (vi_expW_nonneg c z))
    · exact (hKb t z j hpos hj).trans (mul_le_mul_of_nonneg_right
        ((le_max_right K0 Kb).trans (le_max_left _ _)) (vi_expW_nonneg c z))
  refine ⟨|H| * ∫ v : Pos, Real.exp (-(c * ‖v‖)), ?_⟩
  intro t x y hxy
  have hFt : ContDiff ℝ m (F t) := hcd t
  have hsl : ∀ j ≤ m, ∀ p v : Pos,
      ‖iteratedFDeriv ℝ j (fun q : Pos => F t (q, v)) p‖ ≤
        max (max K0 Kb) 0 * Real.exp (-(c * ‖v‖)) := by
    intro j hj p v
    rw [vi_slice hFt j hj p v]
    calc _ ≤ ‖iteratedFDeriv ℝ j (F t) (p, v)‖ := vi_comp_norm_le _ _
      _ ≤ max (max K0 Kb) 0 * expW c ((p, v) : Phase) := hKall t j hj _
      _ ≤ max (max K0 Kb) 0 * Real.exp (-(c * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (vi_expW_le hc p v) hKc0
  have hint : ∀ j ≤ m, ∀ p : Pos,
      Integrable (fun v : Pos => iteratedFDeriv ℝ j (fun q : Pos => F t (q, v)) p) := by
    intro j hj p
    exact Integrable.mono' ((CoulombCutoff.integrable_exp_neg_norm hc).const_mul _)
      (vi_cont hFt j hj p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => hsl j hj p v)
  obtain ⟨-, hV0⟩ := contDiffOn_integral_of_dom (P := Pos) (G := ℝ) (U := univ) isOpen_univ
    (n := m) (F := fun q v => F t (q, v))
    (Filter.Eventually.of_forall fun v =>
      (hFt.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    (fun j hj p _ => (vi_cont hFt j hj p).aestronglyMeasurable)
    (fun j hj => ⟨fun v => max (max K0 Kb) 0 * Real.exp (-(c * ‖v‖)),
      (CoulombCutoff.integrable_exp_neg_norm hc).const_mul _,
      Filter.Eventually.of_forall fun v p _ => hsl j hj p v⟩)
  have hrho : ∀ p : Pos, iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, F t (x, v)) p =
      ∫ v : Pos, iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) p :=
    fun p => hV0 m le_rfl p (Set.mem_univ p)
  rw [hrho x, hrho y, ← integral_sub (hint m le_rfl x) (hint m le_rfl y)]
  have hI : ∀ v : Pos,
      ‖iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) x -
          iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) y‖ ≤
        |H| * ‖x - y‖ ^ β * Real.exp (-(c * ‖v‖)) := by
    intro v
    rw [vi_slice hFt m le_rfl x v, vi_slice hFt m le_rfl y v, ← map_sub (vi_comp m)]
    refine (vi_comp_norm_le _ _).trans ?_
    have hdist : ‖((x, v) : Phase) - (y, v)‖ = ‖x - y‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
      exact max_eq_left (norm_nonneg _)
    have hH' := hH t (x, v) (y, v) (by rw [hdist]; exact hxy)
    rw [hdist] at hH'
    calc _ ≤ H * ‖x - y‖ ^ β * expW c ((x, v) : Phase) := hH'
      _ ≤ |H| * ‖x - y‖ ^ β * expW c ((x, v) : Phase) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self H)
            (Real.rpow_nonneg (norm_nonneg _) _)) (vi_expW_nonneg c _)
      _ ≤ |H| * ‖x - y‖ ^ β * Real.exp (-(c * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (vi_expW_le hc x v)
            (mul_nonneg (abs_nonneg H) (Real.rpow_nonneg (norm_nonneg _) _))
  calc _ ≤ ∫ v : Pos, ‖iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) x -
          iteratedFDeriv ℝ m (fun q : Pos => F t (q, v)) y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, |H| * ‖x - y‖ ^ β * Real.exp (-(c * ‖v‖)) :=
          integral_mono ((hint m le_rfl x).sub (hint m le_rfl y)).norm
            ((CoulombCutoff.integrable_exp_neg_norm hc).const_mul _) hI
    _ = |H| * ‖x - y‖ ^ β * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_const_mul _ _
    _ = (|H| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ β := by ring

theorem ex_expW_slow {V : Type} [NormedAddCommGroup V] {c : ℝ} (hc : 0 ≤ c) :
    SlowW (expW (V := V) c) := by
  refine ⟨fun y => ?_, Real.exp c, fun y y' hyy => ?_⟩
  · unfold expW; positivity
  · unfold expW
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ‖y‖ ≤ ‖y'‖ + 1 := by
      have := norm_sub_norm_le y y'
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]

theorem ex_density_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) (hM : MS f φ 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hβ : 0 < β → m ≤ 3)
    (hφ : JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2)) :
    ∃ c : ℝ, 0 < c ∧ JetH (expW c) β m ℝ (fun t : TI => f t) ∧
      ∃ K : ℝ, ∀ (t : TI) (z : Phase), ‖f t z‖ ≤ K * expW c z := by
  obtain ⟨hsmooth, C0, c0, hc0, hd0⟩ := exampleDensity_derivs
  have hdb : ∀ w : Phase, ‖exampleDensity w‖ ≤ C0 * expW c0 w := fun w => by
    have := hd0 0 (by norm_num) w
    rwa [norm_iteratedFDeriv_zero] at this
  obtain ⟨A, hA1, hAt⟩ := ex_tail hS hM
  obtain ⟨C, hC⟩ := hM
  have hApos : 0 < A := by linarith
  have hc' : 0 < c0 / A := div_pos hc0 hApos
  have htailw : ∀ (t : ℝ), t ∈ I2 → ∀ z : Phase,
      expW c0 (φ 0 t z) ≤ Real.exp c0 * expW (c0 / A) z := by
    intro t ht z
    have h := hAt t ht z
    have key : c0 / A * ‖z‖ ≤ c0 * (‖φ 0 t z‖ + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hApos]
      nlinarith [mul_le_mul_of_nonneg_left h hc0.le]
    unfold expW
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine ⟨c0 / A, hc', ?_, ?_⟩
  · have hφ' : JetH unitW β m Phase (fun (i : TI) (y : Phase) => φ 0 i.1 y) :=
      jet_reindex m hφ (h := fun t : TI => ((⟨0, by norm_num, by norm_num⟩ : TI), t)) (continuous_const.prodMk continuous_id)
    have hbase : JetH (expW c0) β m ℝ (fun _ : Unit => exampleDensity) := by
      rcases hβ0.eq_or_lt with h0 | hpos
      · subst h0
        exact jet_of_contDiff_zero (ex_expW_slow hc0.le) m (hsmooth.of_le (mod_cast le_top))
          ⟨C0, fun j hj y => hd0 j (hj.trans hm4) y⟩
      · have hm3 := hβ hpos
        exact jet_of_contDiff_succ (ex_expW_slow hc0.le) hβ0 hβ1 m
          (hsmooth.of_le (mod_cast le_top)) ⟨C0, fun j hj y => hd0 j (by omega) y⟩
    have hg0 : ∃ K : ℝ, ∀ y, ‖exampleDensity y‖ ≤ K * expW c0 y := ⟨C0, fun y => hdb y⟩
    have hφc : Continuous (fun p : TI × Phase => φ 0 p.1.1 p.2) :=
      (CoulombCutoff.IsVlasovCharacteristic.continuous_aux hS.sol hS.char).comp
        (continuous_const.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hL : ∃ L : ℝ, ∀ (i : TI) (y y' : Phase),
        ‖φ 0 i.1 y - φ 0 i.1 y'‖ ≤ L * ‖y - y'‖ := by
      refine ⟨C, fun i y y' => ?_⟩
      have hi := (hC i.1 i.2).2 0 ⟨by norm_num, by norm_num⟩
      have hdiff : ∀ x : Phase, DifferentiableAt ℝ (φ 0 i.1) x := fun x =>
        (hi.1.differentiable one_ne_zero x)
      have hbd : ∀ x ∈ (Set.univ : Set Phase), ‖fderiv ℝ (φ 0 i.1) x‖ ≤ C := fun x _ => by
        have := hi.2 1 le_rfl le_rfl x
        rwa [norm_iteratedFDeriv_one] at this
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x) hbd convex_univ
        (Set.mem_univ y') (Set.mem_univ y)
    have htail : ∃ A' : ℝ, ∀ (i : TI) (y : Phase),
        expW c0 (φ 0 i.1 y) ≤ A' * expW (c0 / A) y :=
      ⟨Real.exp c0, fun i y => htailw i.1 i.2 y⟩
    have key := jet_comp (ex_expW_slow hc0.le) (ex_expW_slow hc'.le) hβ0 hβ1 m hbase hg0
      (φ := fun (i : TI) (y : Phase) => φ 0 i.1 y) (fun _ => hφ') hφc hL htail
    have hfun : (fun t : TI => f t) = (fun (i : TI) (y : Phase) => exampleDensity (φ 0 i.1 y)) := by
      funext t z; exact ex_f_eq hS t.1 z
    rw [hfun]
    exact key
  · refine ⟨|C0| * Real.exp c0, fun t z => ?_⟩
    rw [ex_f_eq hS t.1 z]
    have h2 : C0 * expW c0 (φ 0 t.1 z) ≤ |C0| * (Real.exp c0 * expW (c0 / A) z) :=
      mul_le_mul (le_abs_self C0) (htailw t.1 t.2 z) (by unfold expW; positivity) (abs_nonneg _)
    calc ‖exampleDensity (φ 0 t.1 z)‖ ≤ C0 * expW c0 (φ 0 t.1 z) := hdb _
      _ ≤ |C0| * (Real.exp c0 * expW (c0 / A) z) := h2
      _ = (|C0| * Real.exp c0) * expW (c0 / A) z := by ring

theorem ex_field_next {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (hM : MS f φ m)
    (hφ : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2)) :
    JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => E f t) := by
  have hM1 : MS f φ 1 := ms_le (by omega) hM
  obtain ⟨c, hc, hfJ, Kd, hKd⟩ := ex_density_jet hS hM1 (m := m) (β := 1 / 2) (by omega) (by omega) (by norm_num)
    (by norm_num) (fun _ => hm3) hφ
  obtain ⟨Hv, hHv⟩ := ex_velocity_integral_holder m hc (β := 1 / 2) (by norm_num) (fun t : TI => f t) hfJ
    ⟨Kd, hKd⟩
  obtain ⟨C1, c1, hc1, hf⟩ := ex_density_decay hS (by omega) (by omega) hM
  obtain ⟨R₀, hR₀, hV⟩ := ex_velocity_integral m hc1
  obtain ⟨C₀, hC₀, hKN⟩ := kernelConv_next m
  have hfull : ∀ t : TI, ContDiff ℝ (m + 1) (E f t.1) ∧
      (∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j (E f t.1) x‖ ≤
        C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀)))) ∧
      ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (m + 1) (E f t.1) x - iteratedFDeriv ℝ (m + 1) (E f t.1) y‖ ≤
          C₀ * (|C1| * R₀ + (|Hv| + 2 * (|C1| * R₀))) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro t
    obtain ⟨h1, h2, h3, h4⟩ := hV C1 (f t.1) (hf t.1 t.2).1 (hf t.1 t.2).2
    have hglob := kl_holder_global (A := iteratedFDeriv ℝ m (fun x : Pos => ∫ v : Pos, f t.1 (x, v)))
      (H := Hv) (R := |C1| * R₀) (fun x => h2 m le_rfl x) (fun x y hxy => hHv t x y hxy)
    obtain ⟨k1, k2, k3⟩ := hKN (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) (|C1| * R₀)
      (|Hv| + 2 * (|C1| * R₀)) h1 h3 h2 h4 hglob
    have hEk : E f t.1 = CoulombCutoff.kernelConv 1 (fun x : Pos => ∫ v : Pos, f t.1 (x, v)) :=
      CoulombCutoff.selfField_eq_kernelConv 1 f t.1
    rw [hEk]
    exact ⟨k1, k2, k3⟩
  exact jet_of_holder_uniform (g := fun t : ℝ => E f t) (a := -1) (b := 2) (by norm_num)
    (by norm_num) (by omega) hS.sol.field_continuous _
    (fun t ht => (hfull ⟨t, ht⟩).1)
    (fun t ht j hj1 hj2 x => (hfull ⟨t, ht⟩).2.1 j hj2 x)
    (fun t ht x y hxy => (hfull ⟨t, ht⟩).2.2 x y hxy)

theorem ex_ladder_base {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) : LS f φ 2 :=
  ⟨ex_ms_two hS, ex_field_jet_top hS le_rfl (by norm_num) (ex_ms_two hS)⟩

theorem ex_ladder_step {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) {m : ℕ}
    (hm2 : 2 ≤ m) (hm3 : m ≤ 3) (h : LS f φ m) : LS f φ (m + 1) := by
  obtain ⟨hM, hE⟩ := h
  have hφ1 : JetH unitW (1 / 2 : ℝ) m Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE
  have hE1 : JetH unitW (1 / 2 : ℝ) (m + 1) Pos (fun t : TI => E f t) :=
    ex_field_next hS hm2 hm3 hM hφ1
  have hφ2 : JetH unitW (1 / 2 : ℝ) (m + 1) Phase (fun p : TI × TI => φ p.1 p.2) :=
    vlasov_flow_jet hS (by norm_num) (by norm_num) (by omega) hE1
  obtain ⟨hcdE, ⟨KE, hKE⟩, -, -⟩ := jet_to_contDiff (m + 1) hE1
  obtain ⟨hcdφ, ⟨Kφ, hKφ⟩, -, -⟩ := jet_to_contDiff (m + 1) hφ2
  obtain ⟨C, hC⟩ := hM
  refine ⟨⟨max (max C KE) Kφ, fun t ht => ⟨⟨hcdE ⟨t, ht⟩, fun j hj x => ?_⟩,
    fun s hs => ⟨hcdφ (⟨s, hs⟩, ⟨t, ht⟩), fun j hj1 hj2 z => ?_⟩⟩⟩, hE1⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact ((hC t ht).1.2 0 (Nat.zero_le _) x).trans ((le_max_left C KE).trans (le_max_left _ _))
    · have h := hKE ⟨t, ht⟩ x j hpos hj
      rw [show unitW x = 1 from rfl, mul_one] at h
      exact h.trans ((le_max_right C KE).trans (le_max_left _ _))
  · have h := hKφ (⟨s, hs⟩, ⟨t, ht⟩) z j hj1 hj2
    rw [show unitW z = 1 from rfl, mul_one] at h
    exact h.trans (le_max_right _ _)

theorem ex_ladder_four {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ) :
    LS f φ 4 := by
  have h2 : LS f φ 2 := ex_ladder_base hS
  have h3 : LS f φ 3 := ex_ladder_step hS le_rfl (by norm_num) h2
  exact ex_ladder_step hS (by norm_num) le_rfl h3

end RepulsiveChaos.ExampleSplit
