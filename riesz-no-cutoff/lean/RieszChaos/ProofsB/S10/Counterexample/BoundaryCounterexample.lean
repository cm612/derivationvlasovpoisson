module

public import RieszChaos.ProofsB.S10.S10Defs

/-!
# Endpoint kink counterexample for `IsVlasovCharacteristicFamily`

`IsVlasovCharacteristicFamily` constrains `Φ t s z` only for
`t, s ∈ profileTimeInterval T = [0,T+1]`.  For the zero profile, modifying free
transport by replacing the time argument `t` with `max t 0` leaves all values
on the strip unchanged and keeps the flow globally continuous, while creating
a kink at `t = 0`: the left time derivative is `0`, the right derivative is
`(velocity z, 0)`.  Thus the axioms do not imply ambient differentiability at
the strip endpoints.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

noncomputable def badCharacteristic (t s : ℝ) (z : Phase) : Phase :=
  freeCharacteristic (max t 0) s z

lemma badCharacteristic_eq_free {t s : ℝ} (z : Phase) (ht : 0 ≤ t) :
    badCharacteristic t s z = freeCharacteristic t s z := by
  simp [badCharacteristic, max_eq_left ht]

lemma badCharacteristic_continuous :
    Continuous (fun p : (ℝ × ℝ) × Phase => badCharacteristic p.1.1 p.1.2 p.2) := by
  unfold badCharacteristic freeCharacteristic velocity
  fun_prop

lemma badCharacteristic_isVlasovCharacteristicFamily
    {α T : ℝ} (hα : IsRieszExponent α) :
    IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ)) badCharacteristic := by
  have hfree := freeCharacteristic_isVlasovCharacteristicFamily α T
  refine
    { identity := ?_
      composition := ?_
      contDiffOn := ?_
      contDiffOn_backward := ?_
      deriv := ?_ }
  · intro s hs z
    have hs0 : 0 ≤ s := hs.1
    simp [badCharacteristic, max_eq_left hs0, freeCharacteristic]
  · intro t ht s hs r hr z
    have ht0 : 0 ≤ t := ht.1
    have hs0 : 0 ≤ s := hs.1
    have hr0 : 0 ≤ r := hr.1
    have h := hfree.composition t ht s hs r hr z
    simpa [badCharacteristic, max_eq_left ht0, max_eq_left hs0, max_eq_left hr0] using h
  · refine hfree.contDiffOn.congr ?_
    intro p hp
    exact badCharacteristic_eq_free p.2 hp.1.1
  · refine hfree.contDiffOn_backward.congr ?_
    intro p hp
    have hp0 : 0 ≤ (0 : ℝ) := le_rfl
    simp [badCharacteristic, max_eq_left hp0]
  · intro t ht s hs z
    have ht0 : 0 ≤ t := ht.1
    have hfun : Set.EqOn (fun r : ℝ => badCharacteristic r s z)
        (fun r : ℝ => freeCharacteristic r s z) (profileTimeInterval T) := by
      intro r hr
      exact badCharacteristic_eq_free z hr.1
    have hder := (hfree.deriv t ht s hs z).congr hfun (hfun ht)
    simpa [badCharacteristic_eq_free z ht0] using hder

lemma badCharacteristic_not_differentiableAt
    {α T : ℝ} (hT : 0 < T) (z : Phase) (hv : velocity z ≠ 0) :
    ¬ DifferentiableAt ℝ (fun r : ℝ => badCharacteristic r 0 z) 0 := by
  intro hd
  let f : ℝ → Phase := fun r => badCharacteristic r 0 z
  have hf0 : f 0 = z := by simp [f, badCharacteristic, freeCharacteristic]
  -- right slope tends to `(velocity z, 0)`
  have hright : Tendsto (fun r : ℝ => (r⁻¹) • (f r - f 0))
      (𝓝[>] (0 : ℝ)) (𝓝 ((velocity z, (0 : Pos)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrpos : 0 < r := hr
    have hr0 : 0 ≤ r := hrpos.le
    have hfr : f r = z + r • (velocity z, (0 : Pos)) := by
      simp [f, badCharacteristic, max_eq_left hr0, freeCharacteristic, velocity]
    have hfzero : f 0 = z := hf0
    rw [hfr, hfzero, add_sub_cancel_left, smul_smul]
    rw [inv_mul_cancel₀ hrpos.ne', one_smul]
  -- left slope tends to `0`
  have hleft : Tendsto (fun r : ℝ => (r⁻¹) • (f r - f 0))
      (𝓝[<] (0 : ℝ)) (𝓝 (0 : Phase)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrneg : r < 0 := hr
    have hmax : max r 0 = 0 := max_eq_right (le_of_lt hrneg)
    have hfr : f r = z := by
      simp [f, badCharacteristic, hmax, freeCharacteristic, velocity, position, add_zero]
    rw [hfr, hf0, sub_self, smul_zero]
  have hEq : (fun r : ℝ => (r⁻¹) • (f r - f 0)) = slope f 0 := by
    funext r
    rw [slope_def_module, sub_zero]
  have hd' : HasDerivAt f (deriv f 0) 0 := by simpa [f] using hd.hasDerivAt
  have hright_slope : Tendsto (fun r : ℝ => (r⁻¹) • (f r - f 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    simpa [zero_add] using hd'.tendsto_slope_zero_right
  have hleft_slope : Tendsto (fun r : ℝ => (r⁻¹) • (f r - f 0))
      (𝓝[<] (0 : ℝ)) (𝓝 (deriv f 0)) := by
    simpa [zero_add] using hd'.tendsto_slope_zero_left
  have hd_right : deriv f 0 = (velocity z, (0 : Pos)) :=
    tendsto_nhds_unique hright_slope hright
  have hd_left : deriv f 0 = (0 : Phase) :=
    tendsto_nhds_unique hleft_slope hleft
  have hzero : (velocity z, (0 : Pos)) = 0 := by rw [← hd_right, hd_left]
  exact hv (congrArg Prod.fst hzero)


/-- The characteristic-family axioms do not force the endpoint identity
`deriv (fun r => Φ r 0 z) 0 = vlasovField α 0 z`: for the zero profile and any
phase point with nonzero velocity, the modified free flow is a globally
continuous characteristic family whose ambient derivative at `0` is `0`,
different from the nonzero Vlasov field. -/
theorem exists_endpoint_kink_characteristicFamily
    {α T : ℝ} (hα : IsRieszExponent α) (hT : 0 < T)
    (z : Phase) (hv : velocity z ≠ 0) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ)) Φ ∧
      Continuous (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) ∧
      deriv (fun r : ℝ => Φ r 0 z) 0 = 0 ∧
      deriv (fun r : ℝ => Φ r 0 z) 0 ≠
        vlasovField α (fun _ _ => (0 : ℝ)) 0 z := by
  refine ⟨badCharacteristic, badCharacteristic_isVlasovCharacteristicFamily hα,
    badCharacteristic_continuous, ?_, ?_⟩
  · exact deriv_zero_of_not_differentiableAt (by
      intro hd
      exact badCharacteristic_not_differentiableAt (α := α) (T := T) hT z hv hd)
  · rw [deriv_zero_of_not_differentiableAt (by
      intro hd
      exact badCharacteristic_not_differentiableAt (α := α) (T := T) hT z hv hd)]
    intro hzero
    apply hv
    have h := congrArg Prod.fst hzero.symm
    simpa [vlasovField, rieszField, spatialDensity] using h

end RieszChaos

namespace RieszChaos

/-! ## Upper endpoint `t = T + 1`: failure of `hTu` -/

/-- The free flow with the time argument clamped at `T + 1`.  It agrees with
free transport on the whole profile strip `[0, T+1]`, and is constant in time
for `t > T + 1`. -/
noncomputable def badCharacteristicUpper (T t s : ℝ) (z : Phase) : Phase :=
  freeCharacteristic (min t (T + 1)) s z

lemma badCharacteristicUpper_eq_free {T t s : ℝ} (z : Phase) (ht : t ≤ T + 1) :
    badCharacteristicUpper T t s z = freeCharacteristic t s z := by
  simp [badCharacteristicUpper, min_eq_left ht]

lemma badCharacteristicUpper_continuous (T : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × Phase =>
      badCharacteristicUpper T p.1.1 p.1.2 p.2) := by
  unfold badCharacteristicUpper freeCharacteristic velocity
  fun_prop

lemma badCharacteristicUpper_isVlasovCharacteristicFamily
    {α T : ℝ} (hα : IsRieszExponent α) :
    IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ))
      (badCharacteristicUpper T) := by
  have hfree := freeCharacteristic_isVlasovCharacteristicFamily α T
  refine
    { identity := ?_
      composition := ?_
      contDiffOn := ?_
      contDiffOn_backward := ?_
      deriv := ?_ }
  · intro s hs z
    have hsT : s ≤ T + 1 := hs.2
    simp [badCharacteristicUpper, min_eq_left hsT, freeCharacteristic]
  · intro t ht s hs r hr z
    have htT : t ≤ T + 1 := ht.2
    have hsT : s ≤ T + 1 := hs.2
    have hrT : r ≤ T + 1 := hr.2
    have h := hfree.composition t ht s hs r hr z
    simpa [badCharacteristicUpper, min_eq_left htT, min_eq_left hsT,
      min_eq_left hrT] using h
  · refine hfree.contDiffOn.congr ?_
    intro p hp
    exact badCharacteristicUpper_eq_free p.2 hp.1.2
  · refine hfree.contDiffOn_backward.congr ?_
    intro p hp
    have h0 : (0 : ℝ) ≤ T + 1 := by linarith [hp.1.1, hp.1.2]
    simp [badCharacteristicUpper, min_eq_left h0]
  · intro t ht s hs z
    have htT : t ≤ T + 1 := ht.2
    have hfun : Set.EqOn (fun r : ℝ => badCharacteristicUpper T r s z)
        (fun r : ℝ => freeCharacteristic r s z) (profileTimeInterval T) := by
      intro r hr
      exact badCharacteristicUpper_eq_free z hr.2
    have hder := (hfree.deriv t ht s hs z).congr hfun (hfun ht)
    simpa [badCharacteristicUpper_eq_free z htT] using hder

lemma badCharacteristicUpper_not_differentiableAt
    {T : ℝ} (z : Phase) (hv : velocity z ≠ 0) :
    ¬ DifferentiableAt ℝ (fun r : ℝ => badCharacteristicUpper T (T + r) T z) 1 := by
  intro hd
  let f : ℝ → Phase := fun r => badCharacteristicUpper T (T + r) T z
  have hf1 : f 1 = z + (velocity z, (0 : Pos)) := by
    simp [f, badCharacteristicUpper, freeCharacteristic]
  -- right slope tends to `0`
  have hright : Tendsto (fun r : ℝ => (r - 1)⁻¹ • (f r - f 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : Phase)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr1 : 1 ≤ r := le_of_lt hr
    have hmin : min (T + r) (T + 1) = T + 1 := min_eq_right (by linarith)
    have hfr : f r = z + (1 : ℝ) • (velocity z, (0 : Pos)) := by
      simp [f, badCharacteristicUpper, hmin, freeCharacteristic]
    rw [hfr, hf1]
    simp
  -- left slope tends to `(velocity z, 0)`
  have hleft : Tendsto (fun r : ℝ => (r - 1)⁻¹ • (f r - f 1))
      (𝓝[<] (1 : ℝ)) (𝓝 ((velocity z, (0 : Pos)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr1 : r ≤ 1 := le_of_lt hr
    have hmin : min (T + r) (T + 1) = T + r := min_eq_left (by linarith)
    have hfr : f r = z + r • (velocity z, (0 : Pos)) := by
      simp [f, badCharacteristicUpper, hmin, freeCharacteristic]
    have hsub : f r - f 1 = (r - 1) • (velocity z, (0 : Pos)) := by
      calc f r - f 1 = (z + r • (velocity z, (0 : Pos))) -
            (z + (velocity z, (0 : Pos))) := by rw [hfr, hf1]
        _ = r • (velocity z, (0 : Pos)) - (velocity z, (0 : Pos)) := by abel
        _ = (r - 1) • (velocity z, (0 : Pos)) := by
            rw [sub_smul, one_smul]
    rw [hsub, smul_smul]
    have hrlt : r < 1 := hr
    have hne : (r - 1 : ℝ) ≠ 0 := by linarith
    rw [inv_mul_cancel₀ hne, one_smul]
  have hd' : HasDerivAt f (deriv f 1) 1 := by simpa [f] using hd.hasDerivAt
  have hright_deriv : Tendsto (fun r : ℝ => (r - 1)⁻¹ • (f r - f 1))
      (𝓝[>] (1 : ℝ)) (𝓝 (deriv f 1)) := by
    have h := hd'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (1 : ℝ))
    refine h.congr' ?_
    filter_upwards with r
    exact slope_def_module f 1 r
  have hleft_deriv : Tendsto (fun r : ℝ => (r - 1)⁻¹ • (f r - f 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (deriv f 1)) := by
    have h := hd'.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
    refine h.congr' ?_
    filter_upwards with r
    exact slope_def_module f 1 r
  have hd_right : deriv f 1 = 0 := tendsto_nhds_unique hright_deriv hright
  have hd_left : deriv f 1 = (velocity z, (0 : Pos)) :=
    tendsto_nhds_unique hleft_deriv hleft
  have hzero : (velocity z, (0 : Pos)) = 0 := by rw [← hd_left, hd_right]
  exact hv (congrArg Prod.fst hzero)

/-- The characteristic-family axioms do not force the upper-corner identity
`hTu`: `deriv (fun r => Φ (T + r) T z) 1 = vlasovField α 0 (T+1) (Φ(T+1,T) z)`.
For the clamped free flow and any phase point of nonzero velocity, the ambient
derivative at the upper corner is `0`, while the Vlasov field is nonzero. -/
theorem exists_hTu_hypothesis_failure
    {α T : ℝ} (hα : IsRieszExponent α) (hT : 0 < T)
    (z : Phase) (hv : velocity z ≠ 0) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ)) Φ ∧
      Continuous (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) ∧
      deriv (fun r : ℝ => Φ (T + r) T z) 1 = 0 ∧
      deriv (fun r : ℝ => Φ (T + r) T z) 1 ≠
        vlasovField α (fun _ _ => (0 : ℝ)) (T + 1) (Φ (T + 1) T z) ∧
      ¬ (∀ w : Phase,
        deriv (fun r : ℝ => Φ (T + r) T w) 1 =
          vlasovField α (fun _ _ => (0 : ℝ)) (T + 1) (Φ (T + 1) T w)) := by
  let Φ := badCharacteristicUpper T
  have hnd : ¬ DifferentiableAt ℝ (fun r : ℝ => Φ (T + r) T z) 1 :=
    badCharacteristicUpper_not_differentiableAt (T := T) z hv
  have hder0 : deriv (fun r : ℝ => Φ (T + r) T z) 1 = 0 :=
    deriv_zero_of_not_differentiableAt hnd
  have hval : vlasovField α (fun _ _ => (0 : ℝ)) (T + 1) (Φ (T + 1) T z) =
      (velocity z, (0 : Pos)) := by
    have hΦ : Φ (T + 1) T z = z + (1 : ℝ) • (velocity z, (0 : Pos)) := by
      simp [Φ, badCharacteristicUpper, freeCharacteristic]
    simp [vlasovField, rieszField, spatialDensity, velocity, hΦ]
  refine ⟨Φ, badCharacteristicUpper_isVlasovCharacteristicFamily hα,
    badCharacteristicUpper_continuous T, hder0, ?_, ?_⟩
  · rw [hder0, hval]
    intro hzero
    exact hv (congrArg Prod.fst hzero.symm)
  · intro hall
    have h := hall z
    rw [hder0, hval] at h
    exact hv (congrArg Prod.fst h.symm)

end RieszChaos

namespace RieszChaos

/-- Explicit negation of the lower-corner hypothesis `h0` at `z`: the clamped
free flow has derivative `0` at `t = 0`, whereas the Vlasov field is nonzero. -/
theorem exists_h0_hypothesis_failure
    {α T : ℝ} (hα : IsRieszExponent α) (hT : 0 < T)
    (z : Phase) (hv : velocity z ≠ 0) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α T (fun _ _ => (0 : ℝ)) Φ ∧
      deriv (fun r : ℝ => Φ r 0 z) 0 = 0 ∧
      ¬ (∀ w : Phase,
        deriv (fun r : ℝ => Φ r 0 w) 0 =
          vlasovField α (fun _ _ => (0 : ℝ)) 0 w) := by
  obtain ⟨Φ, hchar, _, h0, hne⟩ :=
    exists_endpoint_kink_characteristicFamily hα hT z hv
  refine ⟨Φ, hchar, h0, ?_⟩
  intro hall
  exact hne (hall z)

end RieszChaos
