module

public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.Zero.ZflJoint
public import RieszChaos.ProofsB.FlatVlasovFrame

/-! # Flat-profile jets of the Riesz Vlasov field and of its characteristic flow. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

lemma zfl_jetH_prG {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {m : ℕ} :
    JetH unitW 0 m Pos (fun t x => rieszField α f (flowClamp T t) x) := by
  have hT : 0 < T := hf.hT
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  refine jetH_of_iterated (ι := ℝ) (V := Pos) (W := Pos) m ?_ ?_ ?_
  · intro t
    exact zfl_contDiff_rieszField hα hf (flowClamp_mem hT t) m
  · intro k hk
    by_cases hk0 : k = 0
    · subst k
      have hval : Continuous (fun p : ℝ × Pos => G p.1 p.2) := by
        simpa [G, RieszChaos.FlatM4.pr_G] using (RieszChaos.FlatM4.pr_G_continuous hα hf)
      have hfun : (fun p : ℝ × Pos =>
          iteratedFDeriv ℝ 0 (fun x => G p.1 x) p.2) =
          fun p : ℝ × Pos =>
            (continuousMultilinearCurryFin0 ℝ Pos Pos).symm (G p.1 p.2) := by
        funext p
        rw [iteratedFDeriv_zero_eq_comp]
        rfl
      rw [hfun]
      exact (continuousMultilinearCurryFin0 ℝ Pos Pos).symm.continuous.comp hval
    · have hkpos : 1 ≤ k := by omega
      have hj := zfl_joint_continuous_iteratedFDeriv_rieszField hα hf k hkpos
      have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
        ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
      have hcomp : ContinuousOn (fun p : ℝ × Pos =>
          iteratedFDeriv ℝ k (fun x => G p.1 x) p.2)
          (Set.univ : Set (ℝ × Pos)) := by
        have hmapOn : ContinuousOn (fun p : ℝ × Pos => (flowClamp T p.1, p.2))
            (Set.univ : Set (ℝ × Pos)) := hmap.continuousOn
        have hraw := hj.comp hmapOn (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
        refine hraw.congr (fun p _ => ?_)
        rfl
      exact continuousOn_univ.mp hcomp
  · intro k hk
    obtain ⟨K, hK0, hK⟩ := zfl_exists_rieszFieldIter_bound hα hf k
    refine ⟨K, fun t x => hK (flowClamp T t) (flowClamp_mem hT t) x⟩


lemma zfl_jetH_vlasovField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {m : ℕ} (hm : 1 ≤ m) :
    JetH unitW 0 m Phase (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f)) := by
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  have hG : JetH unitW 0 m Pos (fun t x => RieszChaos.FlatM4.pr_G α T f t x) := by
    have h := zfl_jetH_prG (α := α) (T := T) (f := f) hα hf (m := m)
    simpa [G, RieszChaos.FlatM4.pr_G] using h
  let L0 : Phase →L[ℝ] Phase :=
    (ContinuousLinearMap.snd ℝ Pos Pos).prod (0 : Phase →L[ℝ] Pos)
  let in2 : Pos →L[ℝ] Phase :=
    (0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)
  let fstL : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hGpre : JetH unitW 0 m Pos (fun t (z : Phase) => RieszChaos.FlatM4.pr_G α T f t z.1) := by
    have h := jet_precomp_affine (β := 0) le_rfl m fstL (0 : Pos) hG
    simpa [fstL] using h
  have hGpost : JetH unitW 0 m Phase (fun t (z : Phase) => in2 (RieszChaos.FlatM4.pr_G α T f t z.1)) :=
    jet_postcomp m in2 hGpre
  have hlin : JetH unitW 0 m Phase (fun (_ : ℝ) (z : Phase) => L0 z) :=
    jet_linear (W := Phase) (β := 0) le_rfl hm L0
  have hsum := jet_add m hlin hGpost
  have hfeq : (fun (t : ℝ) (z : Phase) => L0 z + in2 (RieszChaos.FlatM4.pr_G α T f t z.1)) =
      CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f) := by
    funext t z
    rcases z with ⟨x, v⟩
    simp [L0, in2, CoulombCutoff.vlasovField]
  rw [hfeq] at hsum
  exact hsum



/-- Uniform bounds on all derivatives of order `1..j` of the flat characteristic flow `z ↦ φ 0 t z`,
`t ∈ [0,T+1]`, together with its `C^j` regularity. -/
theorem zfl_flow_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {j : ℕ} (hj : 1 ≤ j) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily α T f φ ∧
      CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f)) φ ∧
      (∀ t ∈ profileTimeInterval T, ContDiff ℝ (j : WithTop ℕ∞) (fun z : Phase => φ 0 t z)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ∀ m : ℕ, 1 ≤ m → m ≤ j →
        ‖iteratedFDeriv ℝ m (fun w : Phase => φ 0 t w) z‖ ≤ K := by
  obtain ⟨φ, hφchar, hφflow⟩ := RieszChaos.FlatM4.pr_vlasov_characteristics hα hf
  have hFjet : JetH unitW 0 j Phase
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f)) :=
    zfl_jetH_vlasovField hα hf hj
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hflowJ : JetH unitW 0 j Phase (fun p : S => φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hj hFjet hφflow S hS
  obtain ⟨hcdφ, hbdφ, -, -⟩ := jet_to_contDiff j hflowJ
  refine ⟨φ, hφchar, hφflow, ?_, ?_⟩
  · intro t ht
    have hp : ((0 : ℝ), t) ∈ S := ⟨h0, ht⟩
    have h := hcdφ ⟨((0 : ℝ), t), hp⟩
    simpa using h
  · obtain ⟨K, hK⟩ := hbdφ
    refine ⟨max K 0, le_max_right K 0, ?_⟩
    intro t ht z m hm1 hmj
    have hp : ((0 : ℝ), t) ∈ S := ⟨h0, ht⟩
    have h := hK ⟨((0 : ℝ), t), hp⟩ z m hm1 hmj
    have h' : ‖iteratedFDeriv ℝ m (fun w : Phase => φ 0 t w) z‖ ≤ K := by
      simpa [unitW] using h
    exact h'.trans (le_max_left K 0)

/-- The density along characteristics: `f t = f 0 ∘ φ 0 t` on `[0,T+1]`. -/
theorem zfl_density_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφchar : IsVlasovCharacteristicFamily α T f φ)
    (hφflow : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f)) φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Phase) :
    f t w = f 0 (φ 0 t w) := by
  have h1 := RieszChaos.FlatM4.pr_density_identity hα hf hφflow ht (φ 0 t w)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  rw [hφchar.composition t ht 0 h0 t ht w, hφchar.identity t ht w] at h1
  exact h1.symm

end RieszChaos
