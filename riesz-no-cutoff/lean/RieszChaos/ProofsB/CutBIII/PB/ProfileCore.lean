module

public import RieszChaos.ProofsB.CutBIII.PB.MixFacts
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

/-!
# A minimal common profile bundle for every `CutTrial`

Every crude path bound used for `m3` only needs:
* `0 < T`;
* continuity and a uniform bound of the profile Riesz field;
* a uniform Lipschitz constant for the shifted characteristic
  `z ↦ Φ r s z`, `r ∈ [0,T+1]`, `s ∈ [0,T]`.

The base regimes supply these from `BaseProfile`; the mixture regime from
`FlatProfile` + `zlgPhi` and `FlatM4.pr_G_lipschitz`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology Real InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB

/-- The minimal profile bundle consumed by the crude path estimates. -/
structure CutProfileCore (α T : ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  hT : 0 < T
  riesz_cont : ContinuousOn (fun p : ℝ × Pos => rieszField α g p.1 p.2)
    (profileTimeInterval T ×ˢ (Set.univ : Set Pos))
  field_bound : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
    ‖rieszField α g t x‖ ≤ CE
  shifted_lip : ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T,
    ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ M * dist z z'

/-- Forward characteristic Lipschitz bound from a Lipschitz Vlasov field on the
profile strip. -/
lemma forward_flow_dist_le_of_field_lip
    {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T g Φ)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (vlasovField α g t z) (vlasovField α g t z') ≤ L * dist z z') :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ M * dist z z' := by
  have hC0 : 0 ≤ max 1 L := le_max_of_le_left zero_le_one
  have hK : ((max 1 L).toNNReal : ℝ) = max 1 L := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith (max 1 L).toNNReal (vlasovField α g t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    have h := hLip t ht x y
    have h' : ‖vlasovField α g t x - vlasovField α g t y‖ ≤ L * ‖x - y‖ := by
      simpa [dist_eq_norm] using h
    have hnorm : ‖x - y‖ ≥ 0 := norm_nonneg _
    calc ‖vlasovField α g t x - vlasovField α g t y‖ ≤ L * ‖x - y‖ := h'
      _ ≤ max 1 L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right 1 L) hnorm
  have hcont : ∀ w : Phase, ContinuousOn (fun r : ℝ => Φ r 0 w) (profileTimeInterval T) := by
    intro w
    have hc := hΦ.contDiffOn.continuousOn
    exact hc.comp (f := fun r : ℝ => (r, w))
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ⟨hr, mem_univ _⟩)
  have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r : ℝ => Φ r 0 w) (vlasovField α g r (Φ r 0 w)) (Ici r) r := by
    intro w r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
    have h := hΦ.deriv r hrS 0 h0 w
    have hnhds : profileTimeInterval T ∈ 𝓝[Ici r] r := by
      apply Filter.mem_of_superset (Icc_mem_nhdsGE (show r < T + 1 from hr.2))
      exact Icc_subset_Icc_left hr.1
    exact h.mono_of_mem_nhdsWithin hnhds
  refine ⟨Real.exp (max 1 L * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have ha : dist (Φ 0 0 z) (Φ 0 0 z') ≤ dist z z' := by
    rw [hΦ.identity 0 h0 z, hΦ.identity 0 h0 z']
  have hg := dist_le_of_trajectories_ODE_of_mem
    (s := fun _ => (univ : Set Phase))
    (v := fun r => vlasovField α g r) (K := (max 1 L).toNNReal)
    (a := 0) (b := T + 1)
    (f := fun r => Φ r 0 z) (g := fun r => Φ r 0 z') (δ := dist z z')
    (fun r hr => hvLip r ⟨hr.1, hr.2.le⟩) (hcont z) (hder z) (fun _ _ => mem_univ _)
    (hcont z') (hder z') (fun _ _ => mem_univ _) ha
  have hgt := hg t ⟨ht.1, ht.2⟩
  have hexp : Real.exp ((max 1 L).toNNReal * (t - 0)) ≤
      Real.exp (max 1 L * (T + 1)) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [ht.2, hC0]
  have hd0 : 0 ≤ dist z z' := dist_nonneg
  calc dist (Φ t 0 z) (Φ t 0 z')
        ≤ dist z z' * Real.exp ((max 1 L).toNNReal * (t - 0)) := hgt
    _ ≤ dist z z' * Real.exp (max 1 L * (T + 1)) :=
        mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 L * (T + 1)) * dist z z' := by ring

/-- Shifted characteristic Lipschitz bound from forward and backward Lipschitz
bounds. -/
lemma shifted_flow_dist_le_of_parts
    {α T : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T g Φ) (hT : 0 < T)
    {Mf Mb : ℝ} (hMf0 : 0 ≤ Mf) (hMb0 : 0 ≤ Mb)
    (hf : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r 0 z) (Φ r 0 z') ≤ Mf * dist z z')
    (hb : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ 0 s z) (Φ 0 s z') ≤ Mb * dist z z') :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T,
      ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
        dist (Φ r s z) (Φ r s z') ≤ M * dist z z' := by
  refine ⟨Mf * Mb, mul_nonneg hMf0 hMb0, fun r hr s hs z z' => ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hsP : s ∈ profileTimeInterval T := hs
  have hcomp : Φ r s z = Φ r 0 (Φ 0 s z) :=
    (hΦ.composition r hr 0 h0 s hsP z).symm
  have hcomp' : Φ r s z' = Φ r 0 (Φ 0 s z') :=
    (hΦ.composition r hr 0 h0 s hsP z').symm
  rw [hcomp, hcomp']
  calc dist (Φ r 0 (Φ 0 s z)) (Φ r 0 (Φ 0 s z'))
      ≤ Mf * dist (Φ 0 s z) (Φ 0 s z') := hf r hr _ _
    _ ≤ Mf * (Mb * dist z z') :=
        mul_le_mul_of_nonneg_left (hb s hsP z z') hMf0
    _ = Mf * Mb * dist z z' := by ring

/-- Backward flow Lipschitz bound for the flat-profile flow from
`zlg_flow_bound`. -/
lemma flat_backward_flow_dist_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (h : FlatProfile α T g) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (zlgPhi hα h 0 s z) (zlgPhi hα h 0 s z') ≤ Mb * dist z z' := by
  have hflow : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T g))
      (zlgPhi hα h) := (zlgPhi_spec hα h).2
  obtain ⟨hcdφ, K, hK0, hK⟩ := zlg_flow_bound hα h hflow (j := 1) (by norm_num)
  let C : ℝ := max K 0
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC0, fun s hs z z' => ?_⟩
  have hf : ∀ w, ‖fderiv ℝ (fun y : Phase => zlgPhi hα h 0 s y) w‖ ≤ C := by
    intro w
    have h1 := hK s hs w 1 (by norm_num) le_rfl
    rw [norm_iteratedFDeriv_one] at h1
    exact h1.trans (le_max_left _ _)
  have hdiff : ∀ w, DifferentiableAt ℝ (fun y : Phase => zlgPhi hα h 0 s y) w := by
    intro w
    exact ((hcdφ s hs).differentiable (by norm_num)) w
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun y : Phase => zlgPhi hα h 0 s y) (s := (univ : Set Phase)) (C := C)
    (fun w _ => hdiff w) (fun w _ => hf w) convex_univ (mem_univ z') (mem_univ z)
  simpa [dist_eq_norm] using hmv


/-- The minimal profile bundle for every trial `D`. -/
theorem profileCore_of_trial (D : CutTrial) : CutProfileCore D.α D.T D.g D.flow.Φ := by
  rcases D.regime with ⟨_, hb, _⟩ | ⟨hm, _⟩
  · refine ⟨D.hT, ?_, ?_, ?_⟩
    · exact RieszChaos.ProofsB.rieszField_continuousOn D.hα hb.toC2
    · refine ⟨profileFieldBound hb,
        profileFieldBound_nonneg hb, ?_⟩
      intro t ht x
      exact norm_rieszField_le_profileFieldBound hb ht x
    · obtain ⟨L, hL0, hL⟩ := hb.field_boundedLipschitz.lipschitz
      have hLipVF : ∀ t ∈ profileTimeInterval D.T, ∀ z z' : Phase,
          dist (vlasovField D.α D.g t z) (vlasovField D.α D.g t z') ≤
            max 1 (2 * L) * dist z z' := by
        intro t ht z z'
        have h := RieszChaos.Proofs.rk_vlasovField_lipschitz (α := D.α)
          (f := D.g) (t := t) (L := L) hL0 (fun z z' => hL t ht z z') z z'
        simpa [dist_eq_norm] using h
      obtain ⟨Mf, hMf0, hf⟩ :=
        forward_flow_dist_le_of_field_lip D.hT D.flow.characteristic
          (le_trans zero_le_one (le_max_left 1 (2 * L))) hLipVF
      obtain ⟨Mb, hMb0, hbdist⟩ :=
        characteristic_flow_back_dist_le hb D.flow.characteristic
      exact shifted_flow_dist_le_of_parts D.flow.characteristic D.hT hMf0 hMb0
        hf hbdist
  · let hFlat := flatProfile_of_mixture D.hT hm
    refine ⟨D.hT, ?_, ?_, ?_⟩
    · exact RieszChaos.FlatM4.rieszField_continuousOn D.hα hFlat
    · obtain ⟨M, hM0, hM⟩ := zlg_fieldBound D.hα hFlat
      exact ⟨M, hM0, hM⟩
    · have hΦ : D.flow.Φ = zlgPhi D.hα hFlat := flow_eq_zlgPhi D hm
      obtain ⟨Kpr, hKpr⟩ := RieszChaos.FlatM4.pr_G_lipschitz D.hα hFlat
      let L : ℝ := (Kpr : ℝ)
      have hL0 : 0 ≤ L := Kpr.coe_nonneg
      have hLipVF : ∀ t ∈ profileTimeInterval D.T, ∀ z z' : Phase,
          dist (vlasovField D.α D.g t z) (vlasovField D.α D.g t z') ≤
            max 1 (2 * L) * dist z z' := by
        intro t ht z z'
        have hpr : ∀ x : Pos,
            RieszChaos.FlatM4.pr_G D.α D.T D.g t x = rieszField D.α D.g t x := by
          intro x
          simp [RieszChaos.FlatM4.pr_G, flowClamp_eq_of_mem ht]
        have hfield : ∀ z z' : Phase,
            ‖rieszField D.α D.g t (position z) -
                rieszField D.α D.g t (position z')‖ ≤ L * phaseDist z z' := by
          intro z z'
          have h1 : dist (RieszChaos.FlatM4.pr_G D.α D.T D.g t z.1)
              (RieszChaos.FlatM4.pr_G D.α D.T D.g t z'.1) ≤
              L * dist z.1 z'.1 := by
            have := (hKpr t).dist_le_mul z.1 z'.1
            simpa [L, NNReal.coe_mk] using this
          rw [hpr z.1, hpr z'.1] at h1
          have hpos : ‖position z - position z'‖ ≤ phaseDist z z' := by
            change ‖position (z - z')‖ ≤ phaseNorm (z - z')
            have hps : phaseNormSq (z - z') =
                ‖position (z - z')‖ ^ 2 + ‖velocity (z - z')‖ ^ 2 := rfl
            have hsq : ‖position (z - z')‖ ^ 2 ≤ phaseNormSq (z - z') := by
              rw [hps]; nlinarith [sq_nonneg ‖velocity (z - z')‖]
            have := Real.sqrt_le_sqrt hsq
            rw [Real.sqrt_sq (norm_nonneg _)] at this
            simpa [phaseNorm] using this
          have hdistpos : dist (rieszField D.α D.g t z.1)
              (rieszField D.α D.g t z'.1) =
              ‖rieszField D.α D.g t (position z) -
                rieszField D.α D.g t (position z')‖ := by
            rw [dist_eq_norm]; rfl
          rw [hdistpos] at h1
          have h2 : L * dist z.1 z'.1 ≤ L * phaseDist z z' := by
            refine mul_le_mul_of_nonneg_left ?_ hL0
            rw [dist_eq_norm]
            change ‖z.1 - z'.1‖ ≤ phaseDist z z'
            simpa [position] using hpos
          exact h1.trans h2
        have h := RieszChaos.Proofs.rk_vlasovField_lipschitz (α := D.α)
          (f := D.g) (t := t) (L := L) hL0 hfield z z'
        simpa [dist_eq_norm] using h
      obtain ⟨Mf, hMf0, hf⟩ :=
        forward_flow_dist_le_of_field_lip D.hT D.flow.characteristic
          (le_trans zero_le_one (le_max_left 1 (2 * L))) hLipVF
      obtain ⟨Mb, hMb0, hb_phi⟩ := flat_backward_flow_dist_le D.hα hFlat
      have hb : ∀ s ∈ profileTimeInterval D.T, ∀ z z' : Phase,
          dist (D.flow.Φ 0 s z) (D.flow.Φ 0 s z') ≤ Mb * dist z z' := by
        intro s hs z z'
        rw [hΦ]
        exact hb_phi s hs z z'
      exact shifted_flow_dist_le_of_parts D.flow.characteristic D.hT hMf0 hMb0 hf hb

end RieszChaos.ProofsB.CutBIII.PB
