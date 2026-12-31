module

public import RieszChaos.ProofsB.SignCore.SglPath
public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedStep
public import RieszChaos.ProofsB.S11.GoodComplement.Crude5
public import RieszChaos.ProofsB.S5.S5Background
public import RieszChaos.ProofsB.S5.S5Induction

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S5Additive

/-! ## Endpoint audit: global consequences of the clamped-flow hypothesis -/

lemma m3_clampedField_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) :
    ∃ K : NNReal, ∀ t : ℝ,
      LipschitzWith K (flowClampedRieszField α T f t) := by
  obtain ⟨L, hL0, hL⟩ := hf.field_boundedLipschitz.lipschitz
  refine ⟨⟨L, hL0⟩, fun t => LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have ht : flowClamp T t ∈ profileTimeInterval T := flowClamp_mem hf.hT t
  have h := hL (flowClamp T t) ht ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase)
  have hdist : phaseDist ((x, (0 : Pos)) : Phase) ((y, (0 : Pos)) : Phase) =
      ‖x - y‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    simp
  rw [dist_eq_norm, dist_eq_norm]
  change ‖rieszField α f (flowClamp T t) x - rieszField α f (flowClamp T t) y‖ ≤
    L * ‖x - y‖
  simpa [flowClampedRieszField, UniformBoundedLipschitzField, position, hdist] using h

lemma m3_clampedFlow_continuous_joint {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SgcPath α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ) :
    Continuous (fun p : ℝ × ℝ × Phase => Φ p.1 p.2.1 p.2.2) := by
  obtain ⟨K, hK⟩ := m3_clampedField_lipschitz hf
  have hF : ∀ t, LipschitzWith (max 1 K)
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f) t) :=
    fun t => CoulombCutoff.lipschitzWith_vlasovField hK t
  exact CoulombCutoff.IsTimeDepFlow.continuous_joint (K := max 1 K) hF hclamped

lemma m3_clamped_independentPath_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SgcPath α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (s : ℝ) (z : Phase) :
    Continuous (fun r : ℝ => independentPath Φ s r z) := by
  have hΦ := m3_clampedFlow_continuous_joint (f := f) hf hclamped
  have hmap : Continuous (fun r : ℝ => (s + r, s, z)) := by fun_prop
  exact hΦ.comp hmap

/-- The clamped-flow repair at the base time `s`: for every `s ∈ [0,T]`,
including `s = 0`, the offset derivative at zero is two-sided and equals the
Riesz Vlasov field.  This strengthens `m7_clamped_zero_hasDerivAt` from
`BaseProfile`/`s = 0` to `SgcPath`/all `s ∈ [0,T]`. -/
lemma m3_clamped_independentPath_hasDerivAt_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    HasDerivAt (fun r : ℝ => independentPath Φ s r z) (vlasovField α f s z) 0 := by
  let F : ℝ → Phase → Phase :=
    CoulombCutoff.vlasovField (flowClampedRieszField α T f)
  have hder : HasDerivAt (fun q : ℝ => Φ q s z) (F s (Φ s s z)) s :=
    hclamped.deriv s z s
  have hshift : HasDerivAt (fun r : ℝ => s + r) (1 : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  have hder' : HasDerivAt (fun q : ℝ => Φ q s z) (F s (Φ s s z)) (s + 0) := by
    simpa using hder
  have hcomp := HasDerivAt.scomp (0 : ℝ) hder' hshift
  have hmem : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hclamp : flowClamp T s = s := flowClamp_eq_of_mem hmem
  have hval : F s (Φ s s z) = vlasovField α f s z := by
    have hself : Φ s s z = z := hclamped.self s z
    simp only [F, hself, CoulombCutoff.vlasovField, vlasovField, flowClampedRieszField,
      hclamp, velocity, position]
  have hcomp' : HasDerivAt (fun r : ℝ => independentPath Φ s r z)
      (F s (Φ s s z)) 0 := by
    rw [show (fun r : ℝ => independentPath Φ s r z) =
      (fun q : ℝ => Φ q s z) ∘ (fun r : ℝ => s + r) from rfl]
    simpa using hcomp
  rwa [hval] at hcomp'

/-- Global offset derivative of an independent characteristic under the
clamped-flow hypothesis, at every real offset. -/
lemma m3_clamped_independentPath_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (s : ℝ) (z : Phase) (u : ℝ) :
    HasDerivAt (fun r : ℝ => independentPath Φ s r z)
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f) (s + u)
        (independentPath Φ s u z)) u := by
  have hder : HasDerivAt (fun q : ℝ => Φ q s z)
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f) (s + u)
        (Φ (s + u) s z)) (s + u) :=
    hclamped.deriv s z (s + u)
  have hshift : HasDerivAt (fun r : ℝ => s + r) (1 : ℝ) u := by
    simpa using (hasDerivAt_id u).const_add s
  have hcomp := HasDerivAt.scomp u hder hshift
  have hfun : (fun r : ℝ => independentPath Φ s r z) =
      (fun q : ℝ => Φ q s z) ∘ (fun r : ℝ => s + r) := rfl
  rw [hfun]
  simpa [independentPath] using hcomp

/-- Continuity of an integral update as a function of its upper time limit,
for a globally continuous acceleration. -/
lemma m3_continuous_integralUpdate (rhs : ℝ → Pos) (z0 : Phase)
    (hrhs : Continuous rhs) :
    Continuous (fun u : ℝ => integralUpdate rhs z0 u) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable rhs volume a b :=
    fun a b => hrhs.intervalIntegrable a b
  have hprim : Continuous (fun u : ℝ => ∫ r in (0 : ℝ)..u, rhs r) :=
    intervalIntegral.continuous_primitive hint 0
  have hVcont : Continuous (fun u : ℝ =>
      velocity z0 + ∫ r in (0 : ℝ)..u, rhs r) :=
    continuous_const.add hprim
  have hintV : ∀ a b : ℝ, IntervalIntegrable
      (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs q) volume a b :=
    fun a b => hVcont.intervalIntegrable a b
  have hXprim : Continuous (fun u : ℝ =>
      ∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)) :=
    intervalIntegral.continuous_primitive hintV 0
  have hXcont : Continuous (fun u : ℝ =>
      position z0 + ∫ r in (0 : ℝ)..u,
        (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)) :=
    continuous_const.add hXprim
  simpa [integralUpdate] using hXcont.prodMk hVcont

/-- Two-sided derivative of an integral update at every real offset, including
offset zero, for a globally continuous acceleration. -/
lemma m3_hasDerivAt_integralUpdate_of_continuous {rhs : ℝ → Pos} {z0 : Phase}
    (hrhs : Continuous rhs) (u : ℝ) :
    HasDerivAt (fun v : ℝ => integralUpdate rhs z0 v)
      (velocity (integralUpdate rhs z0 u), rhs u) u := by
  have hint : ∀ a b : ℝ, IntervalIntegrable rhs volume a b :=
    fun a b => hrhs.intervalIntegrable a b
  have hprim : Continuous (fun q : ℝ => ∫ r in (0 : ℝ)..q, rhs r) :=
    intervalIntegral.continuous_primitive hint 0
  have hGcont : Continuous (fun q : ℝ =>
      velocity z0 + ∫ r in (0 : ℝ)..q, rhs r) :=
    continuous_const.add hprim
  have hint_u : IntervalIntegrable rhs volume (0 : ℝ) u := hrhs.intervalIntegrable 0 u
  have hintG_u : IntervalIntegrable (fun q : ℝ =>
      velocity z0 + ∫ r in (0 : ℝ)..q, rhs r) volume (0 : ℝ) u :=
    hGcont.intervalIntegrable 0 u
  have hmeas_rhs : StronglyMeasurableAtFilter rhs (𝓝 u) volume :=
    hrhs.stronglyMeasurableAtFilter volume (𝓝 u)
  have hmeas_G : StronglyMeasurableAtFilter (fun q : ℝ =>
      velocity z0 + ∫ r in (0 : ℝ)..q, rhs r) (𝓝 u) volume :=
    hGcont.stronglyMeasurableAtFilter volume (𝓝 u)
  exact hasDerivAt_integralUpdate (rhs := rhs) (z0 := z0)
    hint_u hintG_u hrhs.continuousAt hGcont.continuousAt hmeas_rhs hmeas_G

lemma m3_continuous_bgRhs
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (k : Fin N)
    (hpaths : ∀ p' : Fin N, Continuous (fun r : ℝ =>
      backgroundPath α χ row Φ n s N i j t p' r Z)) :
    Continuous (fun r : ℝ => bgRhs α χ row Φ n s N i j t Z k r) := by
  classical
  let lval : ℝ := if t + 1 = n then signBPrime row N else signB row N
  have hQ : Continuous (fun p : Pos × Pos =>
      predictionQ α χ row N lval p.1 p.2) :=
    RieszChaos.continuous_predictionQ hχ row N lval
  unfold bgRhs
  refine Continuous.const_smul ?_ ((N : ℝ)⁻¹)
  refine continuous_finsetSum _ ?_
  intro p' hp'
  have hb : Continuous (fun r : ℝ =>
      backgroundPath α χ row Φ n s N i j t k r Z -
        backgroundPath α χ row Φ n s N i j t p' r Z) :=
    (hpaths k).sub (hpaths p')
  exact hQ.comp ((continuous_fst.comp hb).prodMk (continuous_snd.comp hb))

lemma m3_continuous_testedRhs
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (Z : Config N)
    (hT : Continuous (fun r : ℝ =>
      testedPath α χ row Φ n s N i j start t r Z))
    (hB : ∀ k : Fin N, Continuous (fun r : ℝ =>
      backgroundPath α χ row Φ n s N i j n k r Z)) :
    Continuous (fun r : ℝ => testedRhs α χ row Φ n s N i j start t Z r) := by
  classical
  have hQ : Continuous (fun p : Pos × Pos =>
      predictionQ α χ row N (signB row N) p.1 p.2) :=
    RieszChaos.continuous_predictionQ hχ row N (signB row N)
  unfold testedRhs
  refine Continuous.const_smul ?_ ((N : ℝ)⁻¹)
  refine continuous_finsetSum _ ?_
  intro k hk
  have hb : Continuous (fun r : ℝ =>
      testedPath α χ row Φ n s N i j start t r Z -
        backgroundPath α χ row Φ n s N i j n k r Z) :=
    hT.sub (hB k)
  exact hQ.comp ((continuous_fst.comp hb).prodMk (continuous_snd.comp hb))

/-- Under `SgcPath` plus the clamped-flow hypothesis, every background iterate
is globally continuous in the offset, including negative offsets. -/
lemma m3_clamped_backgroundPath_continuous
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (Z : Config N) :
    ∀ t (k : Fin N), Continuous (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j t k r Z) := by
  have hind : ∀ k : Fin N, Continuous (fun r : ℝ =>
      independentPath flow.Φ s r (Z k)) := fun k =>
    m3_clamped_independentPath_continuous (f := f) hf hclamped s (Z k)
  intro t
  induction t with
  | zero =>
    intro k
    simpa [backgroundPath] using hind k
  | succ t ih =>
    intro k
    by_cases hk : k ∈ predictionIndexSet i j
    · have hpaths : ∀ p' : Fin N, Continuous (fun r : ℝ =>
          backgroundPath α χ row flow.Φ n s N i j t p' r Z) := ih
      have hbg := m3_continuous_bgRhs hχ flow.Φ (n := n) (s := s) (N := N)
        (i := i) (j := j) (t := t) (Z := Z) (k := k) hpaths
      have hcont : Continuous (fun u : ℝ =>
          integralUpdate (bgRhs α χ row flow.Φ n s N i j t Z k) (Z k) u) :=
        m3_continuous_integralUpdate _ _ hbg
      have hEq : (fun r : ℝ =>
          backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z) =
          fun u : ℝ => integralUpdate
            (bgRhs α χ row flow.Φ n s N i j t Z k) (Z k) u := by
        funext u
        rw [backgroundPath_succ_eq_of_mem χ row flow.Φ hk t u Z]
        unfold bgRhs
        rw [erase_predictionIndexSet_eq_predictionOmitIndex]
      rw [hEq]
      exact hcont
    · have hkij : k = i ∨ k = j := by
        by_contra h
        push Not at h
        exact hk (mem_predictionIndexSet.mpr h)
      have hEq : (fun r : ℝ =>
          backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z) =
          fun r : ℝ => independentPath flow.Φ s r (Z k) := by
        funext u
        rw [backgroundPath_succ_eq_of_not_mem χ row flow.Φ hk t u Z]
      rw [hEq]
      exact hind k

/-- Under `SgcPath` plus the clamped-flow hypothesis, every tested iterate is
globally continuous in the offset, including negative offsets. -/
lemma m3_clamped_testedPath_continuous
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (Z : Config N) :
    ∀ t : ℕ, Continuous (fun r : ℝ =>
      testedPath α χ row flow.Φ n s N i j start t r Z) := by
  have hind : Continuous (fun r : ℝ => independentPath flow.Φ s r (Z start)) :=
    m3_clamped_independentPath_continuous (f := f) hf hclamped s (Z start)
  have hB : ∀ k : Fin N, Continuous (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j n k r Z) :=
    m3_clamped_backgroundPath_continuous (f := f) hf flow hclamped hχ n s N i j Z n
  intro t
  induction t with
  | zero =>
    simpa [testedPath] using hind
  | succ t ih =>
    have hrhs := m3_continuous_testedRhs (χ := χ) hχ flow.Φ
      (n := n) (s := s) (N := N) (i := i) (j := j) (start := start)
      (t := t) (Z := Z) (hT := ih) (hB := hB)
    have hcont : Continuous (fun u : ℝ =>
        integralUpdate (testedRhs α χ row flow.Φ n s N i j start t Z) (Z start) u) :=
      m3_continuous_integralUpdate _ _ hrhs
    have hEq : (fun r : ℝ =>
        testedPath α χ row flow.Φ n s N i j start (t + 1) r Z) =
        fun u : ℝ => integralUpdate
          (testedRhs α χ row flow.Φ n s N i j start t Z) (Z start) u := by
      funext u
      exact testedPath_succ_eq α χ row flow.Φ n s N i j start t u Z
    rw [hEq]
    exact hcont

/-- Two-sided offset derivative of a background successor iterate at every
real offset, including zero, under `SgcPath` plus clamped flow. -/
lemma m3_clamped_backgroundPath_succ_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (k : Fin N) (hk : k ∈ predictionIndexSet i j)
    (Z : Config N) (u : ℝ) :
    HasDerivAt (fun r : ℝ =>
        backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z)
      (velocity (backgroundPath α χ row flow.Φ n s N i j (t + 1) k u Z),
        bgRhs α χ row flow.Φ n s N i j t Z k u) u := by
  have hpaths : ∀ p' : Fin N, Continuous (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j t p' r Z) :=
    m3_clamped_backgroundPath_continuous (f := f) hf flow hclamped hχ n s N i j Z t
  have hcd := m3_continuous_bgRhs hχ flow.Φ (n := n) (s := s) (N := N)
    (i := i) (j := j) (t := t) (Z := Z) (k := k) hpaths
  have hder := m3_hasDerivAt_integralUpdate_of_continuous (rhs :=
    bgRhs α χ row flow.Φ n s N i j t Z k) (z0 := Z k) hcd u
  have hEq : (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j (t + 1) k r Z) =
      fun v : ℝ => integralUpdate
        (bgRhs α χ row flow.Φ n s N i j t Z k) (Z k) v := by
    funext v
    rw [backgroundPath_succ_eq_of_mem χ row flow.Φ hk t v Z]
    unfold bgRhs
    rw [erase_predictionIndexSet_eq_predictionOmitIndex]
  rw [hEq]
  have hval : velocity (backgroundPath α χ row flow.Φ n s N i j (t + 1) k u Z) =
      velocity (integralUpdate (bgRhs α χ row flow.Φ n s N i j t Z k) (Z k) u) :=
    congrArg (fun p : Phase => velocity p) (congrFun hEq u)
  rw [hval]
  exact hder

/-- Two-sided offset derivative of a tested successor iterate at every real
offset, including zero, under `SgcPath` plus clamped flow. -/
lemma m3_clamped_testedPath_succ_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hχ : SmoothCutoff χ) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N)
    (t : ℕ) (Z : Config N) (u : ℝ) :
    HasDerivAt (fun r : ℝ =>
        testedPath α χ row flow.Φ n s N i j start (t + 1) r Z)
      (velocity (testedPath α χ row flow.Φ n s N i j start (t + 1) u Z),
        testedRhs α χ row flow.Φ n s N i j start t Z u) u := by
  have hT : Continuous (fun r : ℝ =>
      testedPath α χ row flow.Φ n s N i j start t r Z) :=
    m3_clamped_testedPath_continuous (f := f) hf flow hclamped hχ n s N i j start Z t
  have hB : ∀ k : Fin N, Continuous (fun r : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j n k r Z) :=
    m3_clamped_backgroundPath_continuous (f := f) hf flow hclamped hχ n s N i j Z n
  have hcd := m3_continuous_testedRhs (χ := χ) hχ flow.Φ
    (n := n) (s := s) (N := N) (i := i) (j := j) (start := start)
    (t := t) (Z := Z) (hT := hT) (hB := hB)
  have hder := m3_hasDerivAt_integralUpdate_of_continuous (rhs :=
    testedRhs α χ row flow.Φ n s N i j start t Z) (z0 := Z start) hcd u
  have hEq : (fun r : ℝ =>
      testedPath α χ row flow.Φ n s N i j start (t + 1) r Z) =
      fun v : ℝ => integralUpdate
        (testedRhs α χ row flow.Φ n s N i j start t Z) (Z start) v := by
    funext v
    exact testedPath_succ_eq α χ row flow.Φ n s N i j start t v Z
  rw [hEq]
  have hval : velocity (testedPath α χ row flow.Φ n s N i j start (t + 1) u Z) =
      velocity (integralUpdate (testedRhs α χ row flow.Φ n s N i j start t Z) (Z start) u) :=
    congrArg (fun p : Phase => velocity p) (congrFun hEq u)
  rw [hval]
  exact hder

end RieszChaos.ProofsB.S11Migrate.M7
