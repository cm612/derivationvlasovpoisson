module

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs
public import RieszChaos.ProofsB.S11.Fields.M3Fields
public import RieszChaos.ProofsB.S11.Fields.M3LTUniform

/-!
# Bounded-multiplier versions of the good-term integrability lemmas

`m3_integrable_goodTerm`, `m3_intervalIntegrable_goodTerm` and
`m3_intervalIntegrable_tiny` only use that the good-event indicator lies in
`[0,1]` and is measurable.  This module records the same arguments for an
arbitrary bounded measurable multiplier `θ` (and the cutoff-free tiny term),
which is then instantiated at `goodIndRow` to obtain one-row versions without
touching the production proofs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- Good term with an arbitrary bounded multiplier `θ` (the cutoff form). -/
noncomputable def goodTermGen (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (θ : Config N → ℝ) (A : Config N → ℝ)
    (Z : Config N) : ℝ :=
  θ Z * ((1 - transEta χ row N u * switchCij χ row N i j Z) *
    (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z))

/-- Good term with an arbitrary bounded multiplier and the extended cutoff. -/
noncomputable def goodTermExtGen (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (θ : Config N → ℝ) (A : Config N → ℝ)
    (Z : Config N) : ℝ :=
  θ Z * ((1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
    (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z))

/-- Cutoff-free tiny term with an arbitrary bounded multiplier. -/
noncomputable def tinyTermGen (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (θ : Config N → ℝ) (A : Config N → ℝ)
    (Z : Config N) : ℝ :=
  θ Z * (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z)

lemma goodTermGen_goodIndRow_eq (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (A : Config N → ℝ) (Z : Config N) :
    goodTermGen α T f χ row flow n s N i j u
        (goodIndRow α T f χ row flow s N) A Z =
      goodTermRow α T f χ row flow n s N i j u A Z := rfl

lemma goodTermExtGen_eq (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (θ : Config N → ℝ) (A : Config N → ℝ)
    (Z : Config N) (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hu0 : 0 ≤ u) :
    goodTermGen α T f χ row flow n s N i j u θ A Z =
      goodTermExtGen α T f χ row flow n s N i j u θ A Z := by
  unfold goodTermGen goodTermExtGen
  rw [← m3_transEtaExt_eq hχ row hN hu0]

lemma goodTermExtGen_measurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ : Measurable θ)
    {A : Config N → ℝ} (hA : Measurable A) :
    Measurable (fun p : Config N × ℝ =>
      goodTermExtGen α T f χ row flow n s N i j p.2 θ A p.1) := by
  unfold goodTermExtGen
  have hθfst : Measurable (fun p : Config N × ℝ => θ p.1) := hθ.comp measurable_fst
  have hcut : Measurable (fun p : Config N × ℝ =>
      1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) :=
    measurable_const.sub
      (((m3_measurable_transEtaExt hχ row N).comp measurable_snd).mul
        ((m3_measurable_switchCij hχ row hN i j).comp measurable_fst))
  have hD := m3_measurable_derivFactor_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N) hχ hN i j
  have hA' : Measurable (fun p : Config N × ℝ => A p.1) := hA.comp measurable_fst
  exact hθfst.mul (hcut.mul (hD.mul hA'))

lemma goodTermGen_measurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (i j : Fin N) (u : ℝ)
    {θ : Config N → ℝ} (hθ : Measurable θ) :
    Measurable (fun Z : Config N =>
      θ Z * ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z))) := by
  have hcut : Measurable (fun Z : Config N =>
      1 - transEta χ row N u * switchCij χ row N i j Z) :=
    measurable_const.sub
      (measurable_const.mul (m3_measurable_switchCij hχ row hN i j))
  exact hθ.mul (hcut.mul (m2_measurable_D (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) hχ N i j u))

lemma goodTermExtGen_nonneg_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (i j : Fin N) {θ : Config N → ℝ}
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hA0 : ∀ Z, 0 ≤ A Z)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N) :
    0 ≤ goodTermExtGen α T f χ row flow n s N i j u θ A Z ∧
      goodTermExtGen α T f χ row flow n s N i j u θ A Z ≤
        (signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) * A Z := by
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hEt := m3_transEtaExt_eq hχ row hN hu.1
  have hcut := m3_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1 i j Z
  rw [← hEt] at hcut
  have hD0 : 0 ≤ derivFactor row N u
      (predRelPos χ row flow n s N i j u Z) :=
    m3_derivFactor_nonneg row hN hu.1 _
  have hDle : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤
      u * c1 + c2 := m2_derivFactor_le hrow hN hu.1 _
  have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
    calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
        ≤ u * c1 + c2 := hDle
      _ ≤ signH row N * c1 + c2 := by
          have := mul_le_mul_of_nonneg_right hu.2 hc10
          linarith
      _ = M := rfl
  have hAZ := hA0 Z
  unfold goodTermExtGen
  constructor
  · exact mul_nonneg (hθ0 Z) (mul_nonneg hcut.1 (mul_nonneg hD0 hAZ))
  · have hprod0 : 0 ≤ derivFactor row N u
        (predRelPos χ row flow n s N i j u Z) * A Z :=
      mul_nonneg hD0 hAZ
    have hmul1 : (1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z) ≤
        1 * (M * A Z) := by
      refine mul_le_mul hcut.2 ?_ hprod0 (by positivity)
      exact mul_le_mul_of_nonneg_right hDM hAZ
    have hmul2 : θ Z *
        ((1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z)) ≤
        1 * (1 * (M * A Z)) := by
      refine mul_le_mul (hθ1 Z) hmul1 (mul_nonneg hcut.1 hprod0) (by positivity)
    simpa [M, c1, c2, one_mul] using hmul2

set_option maxHeartbeats 400000 in
lemma integrable_goodTermGen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {θ : Config N → ℝ} (hθ_meas : Measurable θ)
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw f s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    Integrable (goodTermGen α T f χ row flow n s N i j u θ A)
      (productLaw f s N) := by
  classical
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hExtmeas : Measurable (fun Z : Config N =>
      goodTermExtGen α T f χ row flow n s N i j u θ A Z) :=
    (goodTermExtGen_measurable (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hχ hN i j hθ_meas hAmeas).comp (measurable_id.prodMk measurable_const)
  have hGoodmeas : Measurable (fun Z : Config N =>
      goodTermGen α T f χ row flow n s N i j u θ A Z) := by
    have heq : (fun Z : Config N =>
        goodTermGen α T f χ row flow n s N i j u θ A Z) =
        fun Z : Config N =>
          goodTermExtGen α T f χ row flow n s N i j u θ A Z := by
      funext Z
      exact goodTermExtGen_eq (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N)
        (i := i) (j := j) (u := u) (θ := θ) (A := A) (Z := Z)
        hχ hN hu.1
    rw [heq]
    exact hExtmeas
  have hAintM : Integrable (fun Z : Config N => M * A Z) (productLaw f s N) :=
    hAint.const_mul M
  refine hAintM.mono' hGoodmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have h := goodTermExtGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hrow hN i j hθ0 hθ1 hA0 hu Z
  have hEq := goodTermExtGen_eq (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N)
    (i := i) (j := j) (u := u) (θ := θ) (A := A) (Z := Z)
    hχ hN hu.1
  have hnn : 0 ≤ goodTermGen α T f χ row flow n s N i j u θ A Z := by
    rw [hEq]; exact h.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hEq]
  simpa [M, c1, c2] using h.2

lemma intervalIntegrable_goodTermGen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ_meas : Measurable θ)
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw f s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, goodTermGen α T f χ row flow n s N i j u θ A Z
        ∂(productLaw f s N)) volume 0 (signH row N) := by
  classical
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hFmeas := goodTermExtGen_measurable (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hN i j hθ_meas hAmeas
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ goodTermExtGen α T f χ row flow n s N i j u θ A Z ∧
        goodTermExtGen α T f χ row flow n s N i j u θ A Z ≤ M * A Z := by
    intro u hu Z
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have h := goodTermExtGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hχ hrow hN i j hθ0 hθ1 hA0 huIcc Z
    simpa [M, c1, c2] using h
  have hIntExt : IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, goodTermExtGen α T f χ row flow n s N i j u θ A Z
        ∂(productLaw f s N)) volume 0 (signH row N) :=
    m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
      (F := fun Z u => goodTermExtGen α T f χ row flow n s N i j u θ A Z)
      (A := A) (H := signH row N) (M := M)
      hH0 hM0 hFmeas hAint hA0 hbound
  refine hIntExt.congr_uIoo ?_
  intro u hu
  have hmin : min (0 : ℝ) (signH row N) = 0 := min_eq_left hH0
  have hlt : 0 < u := by
    have := hu.1
    rw [hmin] at this
    exact this
  have hu0 : 0 ≤ u := le_of_lt hlt
  have hEt := m3_transEtaExt_eq hχ row hN hu0
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  unfold goodTermExtGen goodTermGen
  rw [hEt]

lemma tinyTermGen_measurable_joint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ : Measurable θ)
    {A : Config N → ℝ} (hA : Measurable A) :
    Measurable (fun p : Config N × ℝ =>
      tinyTermGen α T f χ row flow n s N i j p.2 θ A p.1) := by
  unfold tinyTermGen
  have hθfst : Measurable (fun p : Config N × ℝ => θ p.1) := hθ.comp measurable_fst
  have hD := m3_measurable_derivFactor_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N) hχ hN i j
  have hA' : Measurable (fun p : Config N × ℝ => A p.1) := hA.comp measurable_fst
  exact hθfst.mul (hD.mul hA')

lemma tinyTermGen_nonneg_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hA0 : ∀ Z, 0 ≤ A Z)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N) :
    0 ≤ tinyTermGen α T f χ row flow n s N i j u θ A Z ∧
      tinyTermGen α T f χ row flow n s N i j u θ A Z ≤
        (signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) * A Z := by
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hJ0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  let M : ℝ := signH row N * c1 + c2
  have hD0 : 0 ≤ derivFactor row N u
      (predRelPos χ row flow n s N i j u Z) :=
    m3_derivFactor_nonneg row hN hu.1 _
  have hDle := m2_derivFactor_le hrow hN hu.1
    (predRelPos χ row flow n s N i j u Z)
  have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
    calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
        ≤ u * c1 + c2 := hDle
      _ ≤ signH row N * c1 + c2 := by
          have := mul_le_mul_of_nonneg_right hu.2 hc10
          linarith
      _ = M := rfl
  have hAZ := hA0 Z
  unfold tinyTermGen
  constructor
  · exact mul_nonneg (hθ0 Z) (mul_nonneg hD0 hAZ)
  · have hprod0 : 0 ≤ derivFactor row N u
        (predRelPos χ row flow n s N i j u Z) * A Z :=
      mul_nonneg hD0 hAZ
    have hmul1 : derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z ≤
        M * A Z := mul_le_mul_of_nonneg_right hDM hAZ
    have hmul2 : θ Z * (derivFactor row N u
        (predRelPos χ row flow n s N i j u Z) * A Z) ≤
        1 * (M * A Z) :=
      mul_le_mul (hθ1 Z) hmul1 hprod0 (by positivity)
    simpa [M, c1, c2, one_mul] using hmul2

lemma intervalIntegrable_tinyGen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ_meas : Measurable θ)
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw f s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, tinyTermGen α T f χ row flow n s N i j u θ A Z
        ∂(productLaw f s N)) volume 0 (signH row N) := by
  classical
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hFmeas := tinyTermGen_measurable_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hN i j hθ_meas hAmeas
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ tinyTermGen α T f χ row flow n s N i j u θ A Z ∧
        tinyTermGen α T f χ row flow n s N i j u θ A Z ≤ M * A Z := by
    intro u hu Z
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have h := tinyTermGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hrow hN i j hθ0 hθ1 hA0 huIcc Z
    simpa [M, c1, c2] using h
  exact m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
    (F := fun Z u => tinyTermGen α T f χ row flow n s N i j u θ A Z)
    (A := A) (H := signH row N) (M := M)
    hH0 hM0 hFmeas hAint hA0 hbound

end RieszChaos.ProofsB.S11RowMigrate
