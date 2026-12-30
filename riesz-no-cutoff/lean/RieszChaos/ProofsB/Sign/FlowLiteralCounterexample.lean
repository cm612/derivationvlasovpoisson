module

public import RieszChaos.ProofsB.S9.A4VlasovFrame
public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.Closing

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB

/-! ## Counterexample to the literal arbitrary-`ScalesRow` statement -/

noncomputable def replaceAtTime (t0 : ℝ) (f : ℝ → Phase → ℝ) (g : Phase → ℝ) :
    ℝ → Phase → ℝ :=
  fun t z => if t = t0 then g z else f t z

lemma replaceAtTime_eq_of_ne {t0 : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
    {t : ℝ} (ht : t ≠ t0) : replaceAtTime t0 f g t = f t := by
  funext z; simp [replaceAtTime, ht]

lemma strongProfile_replaceAtTime {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {t0 : ℝ} (ht0 : t0 ∉ profileTimeInterval T)
    (g : Phase → ℝ) :
    StrongProfile α T (replaceAtTime t0 f g) := by
  have heq : ∀ t ∈ profileTimeInterval T, replaceAtTime t0 f g t = f t := by
    intro t ht
    exact replaceAtTime_eq_of_ne (fun h => ht0 (h ▸ ht))
  have hzero : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hf.hT]⟩
  have hriesz : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      rieszField α (replaceAtTime t0 f g) t x = rieszField α f t x := by
    intro t ht x
    simp only [rieszField, spatialDensity]
    simp [heq t ht]
  have hscore : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      velocityScore (replaceAtTime t0 f g) t z = velocityScore f t z := by
    intro t ht z
    simp [velocityScore, heq t ht]
  have hclassical : IsClassicalVlasovOnInterval α T (replaceAtTime t0 f g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine hf.classical.contDiffOn.congr ?_
      intro p hp
      exact congrFun (heq p.1 hp.1) p.2
    · intro t ht
      rw [heq t ht]
      exact hf.classical.integrable t ht
    · intro t ht x
      simpa [heq t ht] using hf.classical.spatialDensity_integrable t ht x
    · intro t ht x
      have hsp : spatialDensity (replaceAtTime t0 f g) t = spatialDensity f t := by
        funext y
        simp only [spatialDensity]
        simp [heq t ht]
      simpa [hsp] using hf.classical.field_integrable t ht x
    · intro t ht z
      have hfun_eq : EqOn (fun p : ℝ × Phase => replaceAtTime t0 f g p.1 p.2)
          (fun p : ℝ × Phase => f p.1 p.2)
          (profileTimeInterval T ×ˢ Set.univ) := by
        intro p hp
        exact congrFun (heq p.1 hp.1) p.2
      have hfder : fderivWithin ℝ (fun p : ℝ × Phase => replaceAtTime t0 f g p.1 p.2)
            (profileTimeInterval T ×ˢ Set.univ) (t, z) =
          fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
            (profileTimeInterval T ×ˢ Set.univ) (t, z) :=
        fderivWithin_congr hfun_eq (hfun_eq ⟨ht, Set.mem_univ z⟩)
      rw [hfder]
      simpa [hriesz t ht, heq t ht] using hf.classical.equation t ht z
  have hschwartz : UniformSchwartz T (replaceAtTime t0 f g) := by
    refine ⟨?_, ?_⟩
    · intro t ht
      simpa [heq t ht] using hf.schwartz.contDiff t ht
    · intro n k
      obtain ⟨C, hC0, hC⟩ := hf.schwartz.bound n k
      refine ⟨C, hC0, fun t ht z => ?_⟩
      simpa [heq t ht] using hC t ht z
  have hfield : UniformBoundedLipschitzField α T (replaceAtTime t0 f g) := by
    obtain ⟨C, hC0, hC⟩ := hf.field_boundedLipschitz.bounded
    obtain ⟨L, hL0, hL⟩ := hf.field_boundedLipschitz.lipschitz
    refine ⟨⟨C, hC0, fun t ht z => ?_⟩, ⟨L, hL0, fun t ht z z' => ?_⟩⟩
    · simpa [hriesz t ht] using hC t ht z
    · simpa [hriesz t ht] using hL t ht z z'
  have hscore_bl : UniformBoundedLipschitzScore T (replaceAtTime t0 f g) := by
    obtain ⟨C, hC0, hC⟩ := hf.score_boundedLipschitz.bounded
    obtain ⟨L, hL0, hL⟩ := hf.score_boundedLipschitz.lipschitz
    refine ⟨⟨C, hC0, fun t ht z => ?_⟩, ⟨L, hL0, fun t ht z z' => ?_⟩⟩
    · simpa [hscore t ht] using hC t ht z
    · simpa [hscore t ht] using hL t ht z z'
  have hinit : (∫ z : Phase, replaceAtTime t0 f g 0 z) = 1 := by
    rw [heq 0 hzero]
    exact hf.initial_mass_one
  have hlog : UniformLogDerivativeBounds T (replaceAtTime t0 f g) := by
    refine ⟨fun n hn => ?_⟩
    obtain ⟨C, hC0, hC⟩ := hf.strong_log_derivatives.bound n hn
    refine ⟨C, hC0, fun t ht z => ?_⟩
    simpa [heq t ht] using hC t ht z
  exact ⟨⟨hf.hT, fun t ht z => by rw [heq t ht]; exact hf.positive t ht z,
      hclassical, hschwartz, hfield, hscore_bl, hinit⟩, hlog⟩

lemma gradient_inner_pos (x v : Pos) :
    gradient (fun w : Pos => ⟪w, x⟫_ℝ) v = x := by
  refine ext_inner_right ℝ (fun y => ?_)
  have hd : DifferentiableAt ℝ (fun w : Pos => w) v := differentiableAt_id
  have hc : DifferentiableAt ℝ (fun _ : Pos => x) v := differentiableAt_const x
  have hfder : fderiv ℝ (fun w : Pos => ⟪w, x⟫_ℝ) v = innerSL ℝ x := by
    ext y
    rw [fderiv_inner_apply ℝ hd hc y]
    simp [innerSL_apply_apply, real_inner_comm]
  rw [inner_gradient_left, hfder]
  simp [innerSL_apply_apply]

lemma velocityScore_replaceAtTime_exp {t0 : ℝ} {f : ℝ → Phase → ℝ} (z : Phase) :
    velocityScore (replaceAtTime t0 f (fun z : Phase => Real.exp ⟪velocity z, position z⟫_ℝ))
        t0 z = position z := by
  have hpos : 0 < replaceAtTime t0 f (fun z : Phase => Real.exp ⟪velocity z, position z⟫_ℝ) t0 z := by
    simpa [replaceAtTime] using Real.exp_pos ⟪velocity z, position z⟫_ℝ
  rw [velocityScore_of_pos _ _ _ hpos]
  have hfun : (fun w : Pos => Real.log
      (replaceAtTime t0 f (fun z : Phase => Real.exp ⟪velocity z, position z⟫_ℝ) t0 (z.1, w))) =
      fun w : Pos => ⟪w, position z⟫_ℝ := by
    funext w
    simp [replaceAtTime, velocity, position, Real.log_exp]
  rw [hfun]
  exact gradient_inner_pos (position z) (velocity z)

noncomputable def modifyTwo (Φ : ℝ → ℝ → Phase → Phase) (t0 s0 : ℝ)
    (za zb wa wb : Phase) : ℝ → ℝ → Phase → Phase :=
  fun t s z =>
    if ((t, s), z) = ((t0, s0), za) then wa
    else if ((t, s), z) = ((t0, s0), zb) then wb
    else Φ t s z

lemma modifyTwo_eq_on_strip {T : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {t0 s0 : ℝ} {za zb wa wb : Phase}
    (ht0 : t0 ∉ profileTimeInterval T) :
    ∀ t ∈ profileTimeInterval T, ∀ s z,
      modifyTwo Φ t0 s0 za zb wa wb t s z = Φ t s z := by
  intro t ht s z
  have hne : ((t, s), z) ≠ ((t0, s0), za) := by
    intro h
    have ht_eq : t = t0 := congrArg (fun q : (ℝ × ℝ) × Phase => q.1.1) h
    exact ht0 (ht_eq ▸ ht)
  have hne' : ((t, s), z) ≠ ((t0, s0), zb) := by
    intro h
    have ht_eq : t = t0 := congrArg (fun q : (ℝ × ℝ) × Phase => q.1.1) h
    exact ht0 (ht_eq ▸ ht)
  simp [modifyTwo, hne, hne']

lemma isVlasovCharacteristicFamily_congr_on_strip {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    (hEq : ∀ t ∈ profileTimeInterval T, ∀ s z, Ψ t s z = Φ t s z) :
    IsVlasovCharacteristicFamily α T f Ψ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs z
    rw [hEq s hs s z]
    exact hΦ.identity s hs z
  · intro t ht s hs r hr z
    rw [hEq t ht s (Ψ s r z), hEq s hs r z, hEq t ht r z]
    exact hΦ.composition t ht s hs r hr z
  · refine hΦ.contDiffOn.congr ?_
    intro p hp
    exact hEq p.1 hp.1 0 p.2
  · refine hΦ.contDiffOn_backward.congr ?_
    intro p hp
    exact hEq 0 h0 p.1 p.2
  · intro t ht s hs z
    have hder := hΦ.deriv t ht s hs z
    have hder' := hder.congr (fun r hr => hEq r hr s z)
    simpa [hEq t ht s z] using hder'

lemma modifyTwo_measurable {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (t0 s0 : ℝ) (za zb wa wb : Phase) :
    Measurable (fun p : (ℝ × ℝ) × Phase =>
      modifyTwo Φ t0 s0 za zb wa wb p.1.1 p.1.2 p.2) := by
  classical
  have hfun : (fun p : (ℝ × ℝ) × Phase =>
      modifyTwo Φ t0 s0 za zb wa wb p.1.1 p.1.2 p.2) =
      fun p : (ℝ × ℝ) × Phase =>
        if p = ((t0, s0), za) then wa
        else if p = ((t0, s0), zb) then wb
        else Φ p.1.1 p.1.2 p.2 := by
    funext p; rcases p with ⟨⟨t, s⟩, z⟩; simp [modifyTwo]
  rw [hfun]
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact hΦ

lemma predictedPath_zero_of_ne {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (u : ℝ) (Z : Config N) :
    predictedPath α χ row Φ 0 s N i j k u Z = independentPath Φ s u (Z k) := by
  unfold predictedPath
  rw [dite_eq_left hij]
  by_cases hki : k = i
  · subst hki
    rw [dite_eq_left rfl]
    simp [testedPath]
  · rw [dite_eq_right hki]
    by_cases hkj : k = j
    · subst hkj
      rw [dite_eq_left rfl]
      simp [testedPath]
    · rw [dite_eq_right hkj]
      simp [backgroundPath]

lemma signProduct_one_block {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f)
    (b : SignBlock 2) (s : ℝ) (u : Fin 1 → ℝ) (Z : Config 2) :
    signProduct row χ flow 0 (fun _ : Fin 1 => b) s u Z =
      SignBlock.value row χ flow 0 b s (u 0) Z := by
  simp [signProduct]

noncomputable def unitVec : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma norm_unitVec : ‖unitVec‖ = 1 := by
  simp [unitVec, EuclideanSpace.single]

lemma unitVec_ne_zero : unitVec ≠ 0 := by
  intro h
  have hn := norm_unitVec
  rw [h] at hn
  simp at hn

lemma inner_unitVec_self : ⟪unitVec, unitVec⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitVec]
  norm_num

noncomputable def counterRow : ScalesRow where
  d := 0
  h := -1
  Rstar := 0
  b := 0
  bPrime := 0
  m := 0
  a := 1
  w := 0

lemma signH_counterRow_two : signH counterRow 2 = 2 := by
  norm_num [signH, counterRow, lengthScale]

lemma signRstar_counterRow_two : signRstar counterRow 2 = 1 := by
  norm_num [signRstar, counterRow, lengthScale]

lemma signA_counterRow_two : signA counterRow 2 = 1 / 2 := by
  norm_num [signA, counterRow, lengthScale]

lemma signW_counterRow_two : signW counterRow 2 = 1 := by
  norm_num [signW, counterRow, lengthScale]

lemma predictionForce_counterRow (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) (α : ℝ) :
    predictionForce α χ counterRow 2 unitVec = unitVec := by
  have hnorm : ‖unitVec‖ = 1 := norm_unitVec
  have hne : unitVec ≠ 0 := unitVec_ne_zero
  have hchi1 : χ 1 = 1 := hχ.eq_one 1 (by norm_num) (by norm_num)
  have hchi2 : χ 2 = 0 := hχ.eq_zero 2 le_rfl
  have hR : signRstar counterRow 2 = 1 := signRstar_counterRow_two
  have hA : signA counterRow 2 = 1 / 2 := signA_counterRow_two
  have harg1 : ‖unitVec‖ / signRstar counterRow 2 = 1 := by rw [hnorm, hR]; norm_num
  have harg2 : ‖unitVec‖ / signA counterRow 2 = 2 := by rw [hnorm, hA]; norm_num
  rw [predictionForce, harg1, harg2, hchi1, hchi2]
  simp only [sub_zero, one_smul, rieszKernel]
  rw [ite_eq_right hne, hnorm]
  norm_num

lemma predictionL_zero_pair_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f)
    {s u : ℝ} {Z : Config 2} {zi zj : Phase}
    (hzi : predictedPath α χ row flow.Φ 0 s 2 0 1 0 u Z = zi)
    (hzj : predictedPath α χ row flow.Φ 0 s 2 0 1 1 u Z = zj) :
    predictionL row χ flow 0 s 0 1 u Z =
      ⟪velocityScore f (s + u) zi - velocityScore f (s + u) zj,
          predictionForce α χ row 2 (position zi - position zj)⟫_ℝ *
        (1 - χ (‖velocity zi - velocity zj‖ / signW row 2)) := by
  unfold predictionL
  simp only [hzi, hzj]

/-- The literal arbitrary-`ScalesRow` form (only `hN`, `hs`, `hu`) is false:
for a row with `h = -1`, `N = 2` has `signH = 2`, and `n = 0` sees the
characteristic family at the off-strip time `T + 2`. -/
theorem signProduct_congr_flow_literal_false :
    ¬ (∀ {α T : ℝ} {f : ℝ → Phase → ℝ} (_hbase : BaseProfile α T f)
        (row : ScalesRow) (χ : ℝ → ℝ)
        (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {N r : ℕ}
        (_hN : 1 ≤ N) (blocks : Fin r → SignBlock N) {s : ℝ}
        (_hs : s ∈ Set.Icc (0 : ℝ) T) (u : Fin r → ℝ)
        (_hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N),
        signProduct row χ flow₁ n blocks s u Z =
          signProduct row χ flow₂ n blocks s u Z) := by
  intro h
  obtain ⟨T, f, hT, hf⟩ :=
    RieszChaos.I1.AlphaTwo.exists_strongProfile_closed (3 / 2) (by norm_num) (by norm_num)
  have hα : IsRieszExponent (3 / 2) := ⟨by norm_num, by norm_num⟩
  let t0 : ℝ := T + 2
  have ht0 : t0 ∉ profileTimeInterval T := by
    intro hmem
    have hle : t0 ≤ T + 1 := hmem.2
    simp [t0] at hle
  let g : Phase → ℝ := fun z => Real.exp ⟪velocity z, position z⟫_ℝ
  let f' : ℝ → Phase → ℝ := replaceAtTime t0 f g
  have hf' : StrongProfile (3 / 2) T f' := strongProfile_replaceAtTime hf ht0 g
  have hbase : BaseProfile (3 / 2) T f' := hf'.toBaseProfile
  obtain ⟨Φ, hchar, hcont⟩ :=
    RieszChaos.ProofsB.exists_vlasovCharacteristicFamily_of_strongProfile hα hf'
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  have h0strip : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hT]⟩
  let za : Phase := (0, 0)
  let zb : Phase := (unitVec, (0 : Pos))
  have hza_ne_zb : za ≠ zb := by
    intro heq
    have h' : (0 : Pos) = unitVec := congrArg (fun p : Phase => p.1) heq
    exact unitVec_ne_zero h'.symm
  let Z : Config 2 := fun k => if k = 0 then za else zb
  have hZ0 : Z 0 = za := by simp [Z]
  have hZ1 : Z 1 = zb := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [Z, h10]
  let Φ₁ : ℝ → ℝ → Phase → Phase :=
    modifyTwo Φ t0 T za zb (unitVec, (2 : ℝ) • unitVec) (0, 0)
  let Φ₂ : ℝ → ℝ → Phase → Phase :=
    modifyTwo Φ t0 T za zb (unitVec, (0 : Pos)) (0, 0)
  have hEq₁ : ∀ t ∈ profileTimeInterval T, ∀ s z, Φ₁ t s z = Φ t s z :=
    modifyTwo_eq_on_strip (T := T) (Φ := Φ) (t0 := t0) (s0 := T)
      (za := za) (zb := zb) (wa := (unitVec, (2 : ℝ) • unitVec))
      (wb := (0, 0)) ht0
  have hEq₂ : ∀ t ∈ profileTimeInterval T, ∀ s z, Φ₂ t s z = Φ t s z :=
    modifyTwo_eq_on_strip (T := T) (Φ := Φ) (t0 := t0) (s0 := T)
      (za := za) (zb := zb) (wa := (unitVec, (0 : Pos)))
      (wb := (0, 0)) ht0
  have hchar₁ : IsVlasovCharacteristicFamily (3 / 2) T f' Φ₁ :=
    isVlasovCharacteristicFamily_congr_on_strip hchar h0strip hEq₁
  have hchar₂ : IsVlasovCharacteristicFamily (3 / 2) T f' Φ₂ :=
    isVlasovCharacteristicFamily_congr_on_strip hchar h0strip hEq₂
  have hmeasΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) :=
    hcont.measurable
  have hmeas₁ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ₁ p.1.1 p.1.2 p.2) :=
    modifyTwo_measurable hmeasΦ t0 T za zb (unitVec, (2 : ℝ) • unitVec) (0, 0)
  have hmeas₂ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ₂ p.1.1 p.1.2 p.2) :=
    modifyTwo_measurable hmeasΦ t0 T za zb (unitVec, (0 : Pos)) (0, 0)
  let flow₁ : IndependentVlasovFlow (3 / 2) T f' := ⟨Φ₁, hchar₁, hmeas₁⟩
  let flow₂ : IndependentVlasovFlow (3 / 2) T f' := ⟨Φ₂, hchar₂, hmeas₂⟩
  let blocks : Fin 1 → SignBlock 2 :=
    fun _ => SignBlock.pair (0 : Fin 2) (1 : Fin 2) (by decide)
  let u : Fin 1 → ℝ := fun _ => 2
  have hu : ∀ e : Fin 1, u e ∈ Set.Icc (0 : ℝ) (signH counterRow 2) := by
    intro e
    rw [signH_counterRow_two]
    exact ⟨by norm_num, by norm_num⟩
  have hs : T ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt hT, le_rfl⟩
  -- Values of the modified flows at the off-strip point.
  have hval₁a : independentPath Φ₁ T 2 (Z 0) = (unitVec, (2 : ℝ) • unitVec) := by
    simp [independentPath, Φ₁, modifyTwo, t0, Z, za]
  have hval₁b : independentPath Φ₁ T 2 (Z 1) = (0, 0) := by
    have hpt : ((T + 2, T), zb) ≠ ((T + 2, T), za) := by
      intro heq
      exact hza_ne_zb (congrArg (fun q : (ℝ × ℝ) × Phase => q.2) heq).symm
    simp [independentPath, Φ₁, modifyTwo, t0, Z, hZ1, hpt]
  have hval₂a : independentPath Φ₂ T 2 (Z 0) = (unitVec, (0 : Pos)) := by
    simp [independentPath, Φ₂, modifyTwo, t0, Z, za]
  have hval₂b : independentPath Φ₂ T 2 (Z 1) = (0, 0) := by
    have hpt : ((T + 2, T), zb) ≠ ((T + 2, T), za) := by
      intro heq
      exact hza_ne_zb (congrArg (fun q : (ℝ × ℝ) × Phase => q.2) heq).symm
    simp [independentPath, Φ₂, modifyTwo, t0, Z, hZ1, hpt]
  have hpair : (0 : Fin 2) ≠ 1 := by decide
  have hpred₁a : predictedPath (3 / 2) χ counterRow flow₁.Φ 0 T 2 0 1 0 2 Z =
      (unitVec, (2 : ℝ) • unitVec) := by
    rw [predictedPath_zero_of_ne hpair (u := 2) (Z := Z)]
    simpa [flow₁] using hval₁a
  have hpred₁b : predictedPath (3 / 2) χ counterRow flow₁.Φ 0 T 2 0 1 1 2 Z =
      (0, 0) := by
    rw [predictedPath_zero_of_ne hpair (u := 2) (Z := Z)]
    simpa [flow₁] using hval₁b
  have hpred₂a : predictedPath (3 / 2) χ counterRow flow₂.Φ 0 T 2 0 1 0 2 Z =
      (unitVec, (0 : Pos)) := by
    rw [predictedPath_zero_of_ne hpair (u := 2) (Z := Z)]
    simpa [flow₂] using hval₂a
  have hpred₂b : predictedPath (3 / 2) χ counterRow flow₂.Φ 0 T 2 0 1 1 2 Z =
      (0, 0) := by
    rw [predictedPath_zero_of_ne hpair (u := 2) (Z := Z)]
    simpa [flow₂] using hval₂b
  -- Velocity scores at the off-strip time.
  have hscore_a : velocityScore f' (T + 2) (unitVec, (2 : ℝ) • unitVec) = unitVec := by
    have h := velocityScore_replaceAtTime_exp (t0 := t0) (f := f)
      (z := (unitVec, (2 : ℝ) • unitVec))
    simpa [f', g, t0, position] using h
  have hscore_b : velocityScore f' (T + 2) (unitVec, (0 : Pos)) = unitVec := by
    have h := velocityScore_replaceAtTime_exp (t0 := t0) (f := f)
      (z := (unitVec, (0 : Pos)))
    simpa [f', g, t0, position] using h
  have hscore_zero : velocityScore f' (T + 2) (0, 0) = 0 := by
    have h := velocityScore_replaceAtTime_exp (t0 := t0) (f := f) (z := (0, 0))
    simpa [f', g, t0, position] using h
  have hforce : predictionForce (3 / 2) χ counterRow 2 unitVec = unitVec :=
    predictionForce_counterRow χ hχ (3 / 2)
  have hW : signW counterRow 2 = 1 := signW_counterRow_two
  have hchi0 : χ 0 = 1 := hχ.eq_one 0 le_rfl (by norm_num)
  have hchi2 : χ 2 = 0 := hχ.eq_zero 2 le_rfl
  have hp1 : predictionL counterRow χ flow₁ 0 T 0 1 2 Z = 1 := by
    rw [predictionL_zero_pair_eq counterRow χ flow₁ hpred₁a hpred₁b]
    simp only [position, velocity, hscore_a, hscore_zero, sub_zero]
    rw [hforce]
    have hnorm2 : ‖(2 : ℝ) • unitVec‖ = 2 := by
      rw [norm_smul, norm_unitVec]
      norm_num
    rw [hnorm2, hW, div_one, hchi2, sub_zero, mul_one, inner_unitVec_self]
  have hp2 : predictionL counterRow χ flow₂ 0 T 0 1 2 Z = 0 := by
    rw [predictionL_zero_pair_eq counterRow χ flow₂ hpred₂a hpred₂b]
    simp only [position, velocity, hscore_b, hscore_zero, sub_zero]
    rw [hforce]
    simp [hchi0]
  have hsp1 : signProduct counterRow χ flow₁ 0 blocks T u Z = 1 := by
    have hb := signProduct_one_block counterRow χ flow₁
      (SignBlock.pair (0 : Fin 2) (1 : Fin 2) (by decide)) T u Z
    rw [hb]
    simp only [SignBlock.value]
    simpa [u] using hp1
  have hsp2 : signProduct counterRow χ flow₂ 0 blocks T u Z = 0 := by
    have hb := signProduct_one_block counterRow χ flow₂
      (SignBlock.pair (0 : Fin 2) (1 : Fin 2) (by decide)) T u Z
    rw [hb]
    simp only [SignBlock.value]
    simpa [u] using hp2
  have heq := h hbase counterRow χ flow₁ flow₂ 0 (by norm_num : 1 ≤ (2 : ℕ))
    blocks hs u hu Z
  rw [hsp1, hsp2] at heq
  norm_num at heq

end RieszChaos
