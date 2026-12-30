module

public import RieszChaos.ProofsB.S5.S5DerivAux
public import RieszChaos.Proofs.RegKernelFlow

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## Linear maps for the scaling `(x, v) ↦ (x / b, h v / b)` -/

/-- `scalePhase` as a continuous linear map. -/
noncomputable def scalePhaseCLM (b h : ℝ) : Phase →L[ℝ] Phase :=
  ((b⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ Pos Pos).prod
    (((h / b : ℝ)) • ContinuousLinearMap.snd ℝ Pos Pos)

lemma scalePhaseCLM_apply (b h : ℝ) (z : Phase) :
    scalePhaseCLM b h z = scalePhase b h z := by
  rcases z with ⟨x, v⟩
  apply Prod.ext <;> ext i <;> simp [scalePhaseCLM, scalePhase]

/-- `unscalePhase` as a continuous linear map. -/
noncomputable def unscalePhaseCLM (b h : ℝ) : Phase →L[ℝ] Phase :=
  ((b : ℝ) • ContinuousLinearMap.fst ℝ Pos Pos).prod
    (((b / h : ℝ)) • ContinuousLinearMap.snd ℝ Pos Pos)

lemma unscalePhaseCLM_apply (b h : ℝ) (z : Phase) :
    unscalePhaseCLM b h z = unscalePhase b h z := by
  rcases z with ⟨x, v⟩
  apply Prod.ext <;> ext i <;> simp [unscalePhaseCLM, unscalePhase]

lemma contDiff_scalePhase_CLM (b h : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scalePhase b h) := by
  have hfun : scalePhase b h = ⇑(scalePhaseCLM b h) := by
    funext z; exact (scalePhaseCLM_apply b h z).symm
  rw [hfun]
  exact (scalePhaseCLM b h).contDiff

lemma contDiff_unscalePhase_CLM (b h : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (unscalePhase b h) := by
  have hfun : unscalePhase b h = ⇑(unscalePhaseCLM b h) := by
    funext z; exact (unscalePhaseCLM_apply b h z).symm
  rw [hfun]
  exact (unscalePhaseCLM b h).contDiff

lemma scaledPath_eq_clm (b h : ℝ) (γ : ℝ → Phase → Phase) (r : ℝ) (z : Phase) :
    scaledPath b h γ r z = scalePhaseCLM b h (γ r (unscalePhaseCLM b h z)) := by
  unfold scaledPath
  rw [scalePhaseCLM_apply, unscalePhaseCLM_apply]

/-! ## The shifted flow is `C¹` from the characteristic-family data -/

lemma characteristic_forward_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun z : Phase => Φ r 0 z) := by
  have hw : ContDiffOn ℝ 1 (fun z : Phase => ((r, z) : ℝ × Phase)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := hΦ.contDiffOn.comp hw (fun z _ => ⟨hr, mem_univ _⟩)
  exact contDiffOn_univ.mp h

lemma characteristic_backward_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun z : Phase => Φ 0 s z) := by
  have hw : ContDiffOn ℝ 1 (fun z : Phase => ((s, z) : ℝ × Phase)) (univ : Set Phase) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h := hΦ.contDiffOn_backward.comp hw (fun z _ => ⟨hs, mem_univ _⟩)
  exact contDiffOn_univ.mp h

/-- `z ↦ Φ r s z` is `C¹` in the phase variable on the profile time strip. -/
lemma characteristic_shifted_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s r : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun z : Phase => Φ r s z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hfun : (fun z : Phase => Φ r s z) = fun z => Φ r 0 (Φ 0 s z) := by
    funext z
    exact (hΦ.composition r hr 0 h0 s hs z).symm
  rw [hfun]
  exact (characteristic_forward_contDiff hΦ hr).comp
    (characteristic_backward_contDiff hΦ hs)

/-! ## Uniform Lipschitz and derivative bounds for the characteristic flow -/

lemma characteristic_flow_dist_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' =>
      Proofs.rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) :=
    Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (vlasovField α f t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    exact hCo t ht x y
  have hcont : ∀ w : Phase, ContinuousOn (fun r : ℝ => Φ r 0 w) (profileTimeInterval T) := by
    intro w
    have hc := hΦ.contDiffOn.continuousOn
    exact hc.comp (f := fun r : ℝ => (r, w))
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, mem_univ _⟩)
  have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r : ℝ => Φ r 0 w) (vlasovField α f r (Φ r 0 w)) (Ici r) r := by
    intro w r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have h := hΦ.deriv r hrS 0 h0 w
    have hnhds : profileTimeInterval T ∈ 𝓝[Ici r] r := by
      apply Filter.mem_of_superset (Icc_mem_nhdsGE (show r < T + 1 from hr.2))
      exact Icc_subset_Icc_left hr.1
    exact h.mono_of_mem_nhdsWithin hnhds
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have ha : dist (Φ 0 0 z) (Φ 0 0 z') ≤ dist z z' := by
    rw [hΦ.identity 0 h0 z, hΦ.identity 0 h0 z']
  have hg := dist_le_of_trajectories_ODE_of_mem
    (s := fun _ => (univ : Set Phase))
    (v := fun r => vlasovField α f r) (K := (max 1 (2 * L)).toNNReal)
    (a := 0) (b := T + 1)
    (f := fun r => Φ r 0 z) (g := fun r => Φ r 0 z') (δ := dist z z')
    (fun r hr => hvLip r ⟨hr.1, hr.2.le⟩) (hcont z) (hder z) (fun _ _ => mem_univ _)
    (hcont z') (hder z') (fun _ _ => mem_univ _) ha
  have hgt := hg t ⟨ht.1, ht.2⟩
  have hexp : Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) ≤
      Real.exp (max 1 (2 * L) * (T + 1)) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [ht.2, hC0]
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  calc dist (Φ t 0 z) (Φ t 0 z')
        ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * (t - 0)) := hgt
    _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) :=
        mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

lemma characteristic_flow_back_dist_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) :=
    Real.coe_toNNReal _ hC0
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    rw [hΦ.identity 0 h0 z, hΦ.identity 0 h0 z']
    have h1 : (1 : ℝ) ≤ Real.exp (max 1 (2 * L) * (T + 1)) :=
      Real.one_le_exp (mul_nonneg hC0 (by linarith [hbase.hT]))
    calc dist z z' = 1 * dist z z' := (one_mul _).symm
      _ ≤ Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' :=
          mul_le_mul_of_nonneg_right h1 dist_nonneg
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have hmem : ∀ r ∈ Icc (0 : ℝ) t, t - r ∈ profileTimeInterval T :=
      fun r hr => ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
    have hcont : ∀ w : Phase, ContinuousOn (fun r : ℝ => Φ (t - r) t w) (Icc 0 t) := by
      intro w
      have hc := hΦ.contDiffOn.continuousOn
      have hmap : ContinuousOn (fun r : ℝ => (t - r, Φ 0 t w)) (Icc 0 t) :=
        ((continuous_const.sub continuous_id).continuousOn).prodMk continuous_const.continuousOn
      have hcomp := hc.comp hmap (fun r hr => ⟨hmem r hr, mem_univ _⟩)
      refine hcomp.congr (fun r hr => ?_)
      exact (hΦ.composition (t - r) (hmem r hr) 0 h0 t ht w).symm
    have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun r => Φ (t - r) t w)
          (-(vlasovField α f (t - r) (Φ (t - r) t w))) (Ici r) r := by
      intro w r hr
      have hs : t - r ∈ profileTimeInterval T := ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
      have hd : HasDerivWithinAt (fun τ : ℝ => Φ τ t w)
          (vlasovField α f (t - r) (Φ (t - r) t w)) (profileTimeInterval T) (t - r) :=
        hΦ.deriv (t - r) hs t ht w
      have hmemLE : profileTimeInterval T ∈ 𝓝[Iic (t - r)] (t - r) :=
        Icc_mem_nhdsLE_of_mem ⟨by linarith [hr.2], hs.2⟩
      have hd' : HasDerivWithinAt (fun τ : ℝ => Φ τ t w)
          (vlasovField α f (t - r) (Φ (t - r) t w)) (Iic (t - r)) (t - r) :=
        hd.mono_of_mem_nhdsWithin hmemLE
      have hsub : HasDerivWithinAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) (Ici r) r := by
        have h0' : HasDerivAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) r := by
          simpa using (hasDerivAt_id r).const_sub t
        exact h0'.hasDerivWithinAt
      have hmaps : MapsTo (fun ρ : ℝ => t - ρ) (Ici r) (Iic (t - r)) := by
        intro ρ hρ
        simp only [Set.mem_Ici] at hρ
        simp only [Set.mem_Iic]
        linarith
      have hcomp := HasDerivWithinAt.scomp r hd' hsub hmaps
      simpa [Function.comp_def, neg_one_smul] using hcomp
    have hvLip : ∀ r ∈ Ico (0 : ℝ) t,
        LipschitzOnWith (max 1 (2 * L)).toNNReal
          (fun x : Phase => -(vlasovField α f (t - r) x)) univ := by
      intro r hr
      have hs : t - r ∈ profileTimeInterval T := ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
      refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
      rw [hK, dist_eq_norm, dist_eq_norm]
      have h := Proofs.rk_vlasovField_lipschitz (α := α) hL0
        (fun a b => hL (t - r) hs a b) x y
      rw [show -(vlasovField α f (t - r) x) - -(vlasovField α f (t - r) y)
        = -(vlasovField α f (t - r) x - vlasovField α f (t - r) y) by abel, norm_neg]
      exact h
    have ha : dist (Φ (t - 0) t z) (Φ (t - 0) t z') ≤ dist z z' := by
      rw [sub_zero, hΦ.identity t ht z, hΦ.identity t ht z']
    have hg := dist_le_of_trajectories_ODE_of_mem
      (s := fun _ => (univ : Set Phase))
      (v := fun r x => -(vlasovField α f (t - r) x))
      (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := t)
      (f := fun r => Φ (t - r) t z) (g := fun r => Φ (t - r) t z') (δ := dist z z')
      hvLip (hcont z) (hder z) (fun _ _ => mem_univ _)
      (hcont z') (hder z') (fun _ _ => mem_univ _) ha
    have hres := hg t ⟨le_of_lt htpos, le_rfl⟩
    rw [sub_self, sub_zero] at hres
    have hexp : Real.exp ((max 1 (2 * L)).toNNReal * t) ≤
        Real.exp (max 1 (2 * L) * (T + 1)) := by
      apply Real.exp_le_exp.mpr
      rw [hK]
      nlinarith [ht.2, hC0, htpos]
    have hd0 : 0 ≤ dist z z' := dist_nonneg
    calc dist (Φ 0 t z) (Φ 0 t z')
          ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * t) := hres
      _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) :=
          mul_le_mul_of_nonneg_left hexp hd0
      _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

/-- Uniform Lipschitz bound for the shifted flow `z ↦ Φ r s z` when `r` is in
the profile time strip and `s ∈ [0,T]`. -/
lemma characteristic_shifted_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ M * dist z z' := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := characteristic_flow_dist_le hbase hΦ
  obtain ⟨M₂, hM₂0, hM₂⟩ := characteristic_flow_back_dist_le hbase hΦ
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  refine ⟨M₁ * M₂, mul_nonneg hM₁0 hM₂0, fun r hr z z' => ?_⟩
  have hcomp : Φ r s z = Φ r 0 (Φ 0 s z) :=
    (hΦ.composition r hr 0 h0 s hsP z).symm
  have hcomp' : Φ r s z' = Φ r 0 (Φ 0 s z') :=
    (hΦ.composition r hr 0 h0 s hsP z').symm
  rw [hcomp, hcomp']
  calc dist (Φ r 0 (Φ 0 s z)) (Φ r 0 (Φ 0 s z'))
        ≤ M₁ * dist (Φ 0 s z) (Φ 0 s z') := hM₁ r hr _ _
    _ ≤ M₁ * (M₂ * dist z z') :=
        mul_le_mul_of_nonneg_left (hM₂ s hsP z z') hM₁0
    _ = M₁ * M₂ * dist z z' := by ring

/-- Uniform bound on `fderiv` of the shifted flow `z ↦ Φ r s z`. -/
lemma characteristic_shifted_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun y : Phase => Φ r s y) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := characteristic_shifted_lipschitz hbase hΦ hs
  refine ⟨M, hM0, fun r hr z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun y : Phase => Φ r s y) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
    exact hM r hr x y
  calc ‖fderiv ℝ (fun y : Phase => Φ r s y) z‖ ≤ (M.toNNReal : ℝ) :=
        norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
    _ = M := Real.coe_toNNReal _ hM0

/-! ## Base derivative input for the independent-flow path family, order `1` -/

/-- The independent path family `γ r z = Φ (s+r) s z` satisfies
`ScaledPathDerivInput` at order `1`, with derivative constant given by the
scaling norms times the uniform shifted-flow derivative bound. -/
noncomputable def scaledPathDerivInput_independent_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Icc 0 T) {b h lval : ℝ} (hhle : h ≤ 1) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) 1 := by
  classical
  have hbase : BaseProfile α T f := hf.toBaseProfile
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let Hex := characteristic_shifted_fderiv_bound hbase hΦ hs
  let M : ℝ := Classical.choose Hex
  have hMspec := Classical.choose_spec Hex
  have hM0 : 0 ≤ M := hMspec.1
  have hM : ∀ r ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun y : Phase => Φ r s y) z‖ ≤ M := hMspec.2
  let C : ℝ := ‖scalePhaseCLM b h‖ * M * ‖unscalePhaseCLM b h‖
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ ‖scalePhaseCLM b h‖ := norm_nonneg _
    have h2 : 0 ≤ ‖unscalePhaseCLM b h‖ := norm_nonneg _
    positivity
  refine ⟨fun m => if m = 1 then C else 0, ?_, ?_, ?_⟩
  · intro m
    by_cases hm : m = 1 <;> simp [hm, hC0]
  · intro r hr
    have hrP : s + r ∈ profileTimeInterval T := by
      constructor
      · linarith [hs.1, hr.1]
      · linarith [hs.2, hr.2, hhle]
    have hshift : ContDiff ℝ 1 (fun z : Phase => Φ (s + r) s z) :=
      characteristic_shifted_contDiff hΦ hrP hsP
    have h1 : ContDiff ℝ 1 (fun z : Phase => Φ (s + r) s (unscalePhase b h z)) := by
      have h := hshift.comp_continuousLinearMap (g := unscalePhaseCLM b h)
      simpa [unscalePhaseCLM_apply, Function.comp_def] using h
    have h2 : ContDiff ℝ 1 (fun z : Phase =>
        scalePhase b h (Φ (s + r) s (unscalePhase b h z))) :=
      (contDiff_scalePhase_CLM b h).comp h1
    change ContDiff ℝ 1 (fun z : Phase =>
      scalePhase b h (Φ (s + r) s (unscalePhase b h z)))
    exact h2
  · intro r hr m hm1 hmj z
    have hm : m = 1 := by omega
    subst hm
    simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, norm_iteratedFDeriv_one]
    have hrP : s + r ∈ profileTimeInterval T := by
      constructor
      · linarith [hs.1, hr.1]
      · linarith [hs.2, hr.2, hhle]
    have hshift : ContDiff ℝ 1 (fun z : Phase => Φ (s + r) s z) :=
      characteristic_shifted_contDiff hΦ hrP hsP
    let F : Phase → Phase := fun y => Φ (s + r) s y
    have hF : DifferentiableAt ℝ F (unscalePhaseCLM b h z) :=
      (hshift.differentiable (by norm_num)) (unscalePhaseCLM b h z)
    have hU : DifferentiableAt ℝ (⇑(unscalePhaseCLM b h)) z :=
      (unscalePhaseCLM b h).differentiableAt
    have hfun : scaledPath b h (fun r z => independentPath Φ s r z) r =
        (⇑(scalePhaseCLM b h)) ∘ (F ∘ ⇑(unscalePhaseCLM b h)) := by
      funext w
      rw [scaledPath_eq_clm]
      rfl
    rw [hfun]
    have hFU : DifferentiableAt ℝ (F ∘ ⇑(unscalePhaseCLM b h)) z := hF.comp z hU
    have hS : DifferentiableAt ℝ (⇑(scalePhaseCLM b h))
        ((F ∘ ⇑(unscalePhaseCLM b h)) z) :=
      (scalePhaseCLM b h).differentiableAt
    rw [fderiv_comp z hS hFU]
    rw [fderiv_comp z hF hU]
    simp only [ContinuousLinearMap.fderiv]
    have hcomp1 : ‖(scalePhaseCLM b h).comp
        ((fderiv ℝ F (unscalePhaseCLM b h z)).comp (unscalePhaseCLM b h))‖ ≤
        ‖scalePhaseCLM b h‖ *
          ‖(fderiv ℝ F (unscalePhaseCLM b h z)).comp (unscalePhaseCLM b h)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hcomp2 : ‖(fderiv ℝ F (unscalePhaseCLM b h z)).comp
        (unscalePhaseCLM b h)‖ ≤
        ‖fderiv ℝ F (unscalePhaseCLM b h z)‖ * ‖unscalePhaseCLM b h‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hFb : ‖fderiv ℝ F (unscalePhaseCLM b h z)‖ ≤ M :=
      hM (s + r) hrP (unscalePhaseCLM b h z)
    calc ‖(scalePhaseCLM b h).comp
          ((fderiv ℝ F (unscalePhaseCLM b h z)).comp (unscalePhaseCLM b h))‖
        ≤ ‖scalePhaseCLM b h‖ *
            ‖(fderiv ℝ F (unscalePhaseCLM b h z)).comp (unscalePhaseCLM b h)‖ := hcomp1
      _ ≤ ‖scalePhaseCLM b h‖ *
            (‖fderiv ℝ F (unscalePhaseCLM b h z)‖ * ‖unscalePhaseCLM b h‖) := by
          gcongr
      _ ≤ ‖scalePhaseCLM b h‖ * (M * ‖unscalePhaseCLM b h‖) := by
          gcongr
      _ = C := by ring

end RieszChaos
