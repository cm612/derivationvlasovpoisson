module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationCore
public import RieszChaos.ProofsB.SignCore.SglPath

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-! ## Clamped-field geometry -/

/-- On the profile interval the clamped Riesz field agrees with the bare
Riesz field. -/
lemma flowClampedRieszField_eq_rieszField_of_mem
    {α T : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    flowClampedRieszField α T f t = rieszField α f t := by
  funext x
  unfold flowClampedRieszField
  rw [flowClamp_eq_of_mem ht]

/-- On the profile interval the Vlasov field of the clamped Riesz field
agrees with the bare Riesz Vlasov field. -/
lemma vlasovField_flowClamped_eq_vlasovField_of_mem
    {α T : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    CoulombCutoff.vlasovField (flowClampedRieszField α T f) t =
      RieszChaos.vlasovField α f t := by
  funext z
  simp [CoulombCutoff.vlasovField, RieszChaos.vlasovField, velocity, position,
    flowClampedRieszField_eq_rieszField_of_mem ht]

/-- Uniform norm bound for the clamped Riesz field inherited from the
uniform boundedness of the bare field on `[0,T+1]`. -/
lemma flowClampedRieszField_norm_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbl : UniformBoundedLipschitzField α T f)
    (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Pos), ‖flowClampedRieszField α T f t x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := hbl.bounded
  refine ⟨C, hC0, fun t x => ?_⟩
  have h := hC (flowClamp T t) (flowClamp_mem hT t) (x, (0 : Pos))
  simpa [flowClampedRieszField, position] using h

/-- Uniform Lipschitz bound for the clamped Riesz field inherited from the
uniform bounded-Lipschitz field on `[0,T+1]`. -/
lemma flowClampedRieszField_lipschitz
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbl : UniformBoundedLipschitzField α T f)
    (hT : 0 < T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : Pos),
      ‖flowClampedRieszField α T f t x - flowClampedRieszField α T f t y‖ ≤
        L * ‖x - y‖ := by
  obtain ⟨L, hL0, hL⟩ := hbl.lipschitz
  refine ⟨L, hL0, fun t x y => ?_⟩
  have h := hL (flowClamp T t) (flowClamp_mem hT t) (x, (0 : Pos)) (y, (0 : Pos))
  have hdist : phaseDist (x, (0 : Pos)) (y, (0 : Pos)) = ‖x - y‖ := by
    unfold phaseDist phaseNorm phaseNormSq
    have hsub : ((x, (0 : Pos)) - (y, (0 : Pos)) : Phase) =
        (x - y, (0 : Pos)) := by ext <;> simp
    rw [hsub]
    simp [Real.sqrt_sq (norm_nonneg (x - y))]
  simpa [flowClampedRieszField, position, hdist] using h


/-- `SgcPath` specialization of the clamped-field norm bound. -/
lemma sgcPath_flowClampedRieszField_norm_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (x : Pos), ‖flowClampedRieszField α T f t x‖ ≤ C :=
  flowClampedRieszField_norm_le hf.field_boundedLipschitz hf.hT

/-- `SgcPath` specialization of the clamped-field Lipschitz bound. -/
lemma sgcPath_flowClampedRieszField_lipschitz
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ) (x y : Pos),
      ‖flowClampedRieszField α T f t x - flowClampedRieszField α T f t y‖ ≤
        L * ‖x - y‖ :=
  flowClampedRieszField_lipschitz hf.field_boundedLipschitz hf.hT

/-! ## Two-sided time derivatives of a clamped flow -/

/-- The clamped Vlasov flow has a genuine two-sided time derivative at every
time in the profile interval, equal to the bare Vlasov field. -/
lemma clamped_flow_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ r t z) (RieszChaos.vlasovField α f t z) t := by
  have h := hclamped.deriv t z t
  rw [hclamped.self t z] at h
  have hF := vlasovField_flowClamped_eq_vlasovField_of_mem
    (α := α) (T := T) (f := f) ht
  simpa [hF] using h

/-- The independent path of a clamped flow has a genuine two-sided offset
derivative at every offset `r` for which `s + r` lies in the profile
interval, equal to the bare Vlasov field at the endpoint. -/
lemma clamped_independentPath_hasDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    {s r : ℝ} (hsr : s + r ∈ profileTimeInterval T) (z : Phase) :
    HasDerivAt (fun q : ℝ => independentPath Φ s q z)
      (RieszChaos.vlasovField α f (s + r) (independentPath Φ s r z)) r := by
  have hbase : HasDerivAt (fun t : ℝ => Φ t s z)
      (RieszChaos.vlasovField α f (s + r) (Φ (s + r) s z)) (s + r) := by
    have h := hclamped.deriv s z (s + r)
    have hF := vlasovField_flowClamped_eq_vlasovField_of_mem
      (α := α) (T := T) (f := f) hsr
    simpa [hF] using h
  have hshift : HasDerivAt (fun q : ℝ => s + q) 1 r := by
    simpa using (hasDerivAt_id r).const_add s
  have hcomp := HasDerivAt.scomp r hbase hshift
  simpa [Function.comp_def, independentPath] using hcomp

/-- Closed-offset form: for `s ∈ [0,T]` and `u ∈ [0,1]`, the independent
path has the two-sided Vlasov derivative at offset `u`. -/
lemma clamped_independentPath_hasDerivAt_Icc
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : Phase) :
    HasDerivAt (fun q : ℝ => independentPath Φ s q z)
      (RieszChaos.vlasovField α f (s + u) (independentPath Φ s u z)) u := by
  have hmem : s + u ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
  exact clamped_independentPath_hasDerivAt hclamped hmem z

/-- Endpoint form at `u = 0`: under the clamped-flow hypothesis the two-sided
derivative of the independent path at `s ∈ [0,T]` is the bare Vlasov field,
including at `s = 0`. -/
lemma clamped_independentPath_hasDerivAt_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    HasDerivAt (fun q : ℝ => independentPath Φ s q z)
      (RieszChaos.vlasovField α f s z) 0 := by
  have hmem : s + (0 : ℝ) ∈ profileTimeInterval T := by
    simpa using (show s ∈ profileTimeInterval T from ⟨hs.1, by linarith [hs.2]⟩)
  have h := clamped_independentPath_hasDerivAt
    (α := α) (T := T) (f := f) (Φ := Φ) hclamped (s := s) (r := 0) hmem z
  have hself : independentPath Φ s (0 : ℝ) z = z := by
    simp [independentPath, hclamped.self s z]
  simpa [hself] using h

/-- Corrected `mathcalTs` at the endpoint `u = 0` on the independent path,
under the clamped-flow hypothesis, without any positivity hypothesis on the
profile: the value is the velocity kick `(0, Δ_k)`. -/
lemma clamped_mathcalTs_independentPath_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} {k : Fin N} :
    mathcalTs α T N s 0 Z (fun σ r Z' => independentPath Φ σ r (Z' k)) =
      (fderiv ℝ (fun z : Phase => Φ s s z) (Z k))
        (0, predictionDelta α f s N Z k) := by
  have hder := clamped_independentPath_hasDerivAt_zero
    (α := α) (T := T) (f := f) (Φ := Φ) hclamped hs (Z k)
  exact mathcalTs_independentPath_zero_of_hasDerivAt hΦ hs
    (Z := Z) (k := k) hder


/-- The `s = 0` endpoint derivative of the forward characteristic of a
clamped flow, with the bare Vlasov field as derivative. -/
lemma clamped_zero_deriv_independentPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (hT : 0 < T) (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ r 0 z) (RieszChaos.vlasovField α f 0 z) 0 := by
  have ht0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  exact clamped_flow_hasDerivAt (α := α) (T := T) (f := f) (Φ := Φ) hclamped ht0 z

/-- `SgcPath` wrapper for the `s = 0` endpoint derivative. -/
lemma sgcPath_clamped_zero_deriv_independentPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) Φ)
    (z : Phase) :
    HasDerivAt (fun r : ℝ => Φ r 0 z) (RieszChaos.vlasovField α f 0 z) 0 :=
  clamped_zero_deriv_independentPath (α := α) (T := T) (f := f) (Φ := Φ) hclamped hf.hT z


/-! ## Joint regularity of a characteristic family -/

/-- A `C¹` characteristic family on the closed profile strip is jointly
`C¹` in both times and the phase variable on the product of two profile
intervals.  This follows from the forward/backward semigroup factorisation
`Φ t s z = Φ t 0 (Φ 0 s z)` and does not require any smoothness of the
field beyond the characteristic-family axioms. -/
lemma characteristic_contDiffOn_joint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × Phase => Φ p.1 p.2.1 p.2.2)
      ((profileTimeInterval T) ×ˢ
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))) := by
  let S : Set (ℝ × Phase) := (profileTimeInterval T) ×ˢ (Set.univ : Set Phase)
  let S3 : Set (ℝ × ℝ × Phase) := (profileTimeInterval T) ×ˢ S
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hB : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ × Phase => Φ 0 p.2.1 p.2.2) S3 := by
    refine ContDiffOn.comp (g := fun q : ℝ × Phase => Φ 0 q.1 q.2)
      (f := fun p : ℝ × ℝ × Phase => ((p.2.1, p.2.2) : ℝ × Phase))
      (t := S) (s := S3) hΦ.contDiffOn_backward
      (by exact contDiffOn_snd) (fun p hp => hp.2)
  have hA : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ × Phase => (p.1, Φ 0 p.2.1 p.2.2)) S3 :=
    contDiffOn_fst.prodMk hB
  have hcomp : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ × Phase =>
        Φ p.1 0 (Φ 0 p.2.1 p.2.2)) S3 :=
    ContDiffOn.comp (g := fun q : ℝ × Phase => Φ q.1 0 q.2)
      (f := fun p : ℝ × ℝ × Phase => (p.1, Φ 0 p.2.1 p.2.2))
      (t := S) (s := S3) hΦ.contDiffOn hA
      (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  refine hcomp.congr (fun p hp => ?_)
  exact (hΦ.composition p.1 hp.1 0 h0 p.2.1 hp.2.1 p.2.2).symm


end RieszChaos.ProofsB.S11Migrate.M7
