module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.TwoLaw.ProofsVlasovFrame
public import RieszChaos.ProofsB.TwoLaw.S5RegularityS5DerivativeContinuity
public import RieszChaos.ProofsB.TwoLaw.S5RegularityS5FieldJets

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

lemma characteristic_eq_clampedFlow_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {φ : ℝ → ℝ → Phase → Phase} (hφchar : IsVlasovCharacteristicFamily α T f φ)
    (hφflow : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ) :
    ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      Φ t s z = φ t s z := by
  have hT : 0 < T := hbase.hT
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hK0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  let K : ℝ := max 1 (2 * L)
  have hlip : ∀ t ∈ profileTimeInterval T, ∀ a b : Phase,
      ‖vlasovField α f t a - vlasovField α f t b‖ ≤ K * ‖a - b‖ := by
    intro t ht a b
    exact rk_vlasovField_lipschitz hL0 (fun x y => hL t ht x y) a b
  
  have h0eq : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, Φ t 0 z = φ t 0 z := by
    intro t ht z
    let w : ℝ → Phase := fun t => Φ t 0 z - φ t 0 z
    have hcontΦ : ContinuousOn (fun t : ℝ => Φ t 0 z) (profileTimeInterval T) := by
      have hc := hΦ.contDiffOn.continuousOn
      exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, mem_univ _⟩)
    have hcontφ : Continuous (fun t : ℝ => φ t 0 z) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (hφflow.deriv 0 z t).continuousAt
    have hwcont : ContinuousOn w (Icc (0 : ℝ) (T + 1)) := hcontΦ.sub hcontφ.continuousOn
    have hw0 : w 0 = 0 := by
      simp [w, hΦ.identity 0 h0mem z, hφchar.identity 0 h0mem z]
    have hder : ∀ t ∈ Ico (0 : ℝ) (T + 1),
        HasDerivWithinAt w
          (vlasovField α f t (Φ t 0 z) - vlasovField α f t (φ t 0 z))
          (Ici t) t := by
      intro t htIco
      have ht : t ∈ profileTimeInterval T := ⟨htIco.1, htIco.2.le⟩
      have hnhds : profileTimeInterval T ∈ 𝓝[Ici t] t := by
        refine Filter.mem_of_superset (Icc_mem_nhdsGE (show t < T + 1 from htIco.2)) ?_
        intro r hr
        exact ⟨le_trans htIco.1 hr.1, hr.2⟩
      have hdΦ : HasDerivWithinAt (fun r : ℝ => Φ r 0 z)
          (vlasovField α f t (Φ t 0 z)) (Ici t) t :=
        (hΦ.deriv t ht 0 h0mem z).mono_of_mem_nhdsWithin hnhds
      have hdφ0 : HasDerivAt (fun r : ℝ => φ r 0 z)
          (CoulombCutoff.vlasovField (pr_G α T f) t (φ t 0 z)) t :=
        hφflow.deriv 0 z t
      have hval : CoulombCutoff.vlasovField (pr_G α T f) t (φ t 0 z) =
          vlasovField α f t (φ t 0 z) := by
        simp [CoulombCutoff.vlasovField, pr_G, flowClamp_eq_of_mem ht, vlasovField,
          velocity, position]
      have hdφ : HasDerivAt (fun r : ℝ => φ r 0 z)
          (vlasovField α f t (φ t 0 z)) t := by
        rw [← hval]
        exact hdφ0
      exact hdΦ.sub hdφ.hasDerivWithinAt
    have hbound : ∀ t ∈ Ico (0 : ℝ) (T + 1),
        ‖vlasovField α f t (Φ t 0 z) - vlasovField α f t (φ t 0 z)‖ ≤
          K * ‖w t‖ := by
      intro t htIco
      have ht : t ∈ profileTimeInterval T := ⟨htIco.1, htIco.2.le⟩
      simpa [w] using hlip t ht (Φ t 0 z) (φ t 0 z)
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := w) (f' := fun t => vlasovField α f t (Φ t 0 z) - vlasovField α f t (φ t 0 z))
      (K := K) hwcont hder hw0 hbound
    have htI : t ∈ Icc (0 : ℝ) (T + 1) := ⟨ht.1, ht.2⟩
    have h := hzero t htI
    simpa [w] using sub_eq_zero.mp h
  intro t ht s hs z
  let B : Phase := Φ 0 s z
  let A : Phase := φ 0 s z
  have hBcomp : Φ s 0 B = z := by
    dsimp [B]
    rw [hΦ.composition s hs 0 h0mem s hs z, hΦ.identity s hs z]
  have hAcomp : φ s 0 A = z := by
    dsimp [A]
    rw [hφchar.composition s hs 0 h0mem s hs z, hφchar.identity s hs z]
  have hBA : B = A := by
    calc B = φ 0 s (φ s 0 B) := by
          rw [hφchar.composition 0 h0mem s hs 0 h0mem B, hφchar.identity 0 h0mem B]
      _ = φ 0 s z := by rw [show φ s 0 B = z from by rw [← h0eq s hs B, hBcomp]]
      _ = φ 0 s (φ s 0 A) := by rw [hAcomp]
      _ = A := by
          rw [hφchar.composition 0 h0mem s hs 0 h0mem A, hφchar.identity 0 h0mem A]
  calc Φ t s z = Φ t 0 B := by
        dsimp [B]
        rw [hΦ.composition t ht 0 h0mem s hs z]
    _ = φ t 0 B := h0eq t ht B
    _ = φ t 0 A := by rw [hBA]
    _ = φ t s z := by
        dsimp [A]
        rw [hφchar.composition t ht 0 h0mem s hs z]

lemma jetH_prG_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f) {m : ℕ} :
    JetH unitW 0 m Pos (fun t x => rieszField α f (flowClamp T t) x) := by
  have hT : 0 < T := hf.hT
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  refine jetH_of_iterated (ι := ℝ) (V := Pos) (W := Pos) m ?_ ?_ ?_
  · intro t
    exact contDiff_rieszField_gen hα hf (flowClamp_mem hT t) m
  · intro k hk
    by_cases hk0 : k = 0
    · subst k
      have hval : Continuous (fun p : ℝ × Pos => G p.1 p.2) := by
        simpa [G, pr_G] using (pr_G_continuous_gen (f := f) (T := T) hα (hf))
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
      have hj := joint_continuous_iteratedFDeriv_rieszField_gen hα hf k hkpos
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
    obtain ⟨K, hK0, hK⟩ := exists_rieszFieldIter_bound_gen hα hf k
    refine ⟨K, fun t x => hK (flowClamp T t) (flowClamp_mem hT t) x⟩

lemma jetH_vlasovField_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f) {m : ℕ} (hm : 1 ≤ m) :
    JetH unitW 0 m Phase (CoulombCutoff.vlasovField (pr_G α T f)) := by
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  have hG : JetH unitW 0 m Pos (fun t x => pr_G α T f t x) := by
    have h := jetH_prG_gen (α := α) (T := T) (f := f) hα hf (m := m)
    simpa [G, pr_G] using h
  let L0 : Phase →L[ℝ] Phase :=
    (ContinuousLinearMap.snd ℝ Pos Pos).prod (0 : Phase →L[ℝ] Pos)
  let in2 : Pos →L[ℝ] Phase :=
    (0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)
  let fstL : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hGpre : JetH unitW 0 m Pos (fun t (z : Phase) => pr_G α T f t z.1) := by
    have h := jet_precomp_affine (β := 0) le_rfl m fstL (0 : Pos) hG
    simpa [fstL] using h
  have hGpost : JetH unitW 0 m Phase (fun t (z : Phase) => in2 (pr_G α T f t z.1)) :=
    jet_postcomp m in2 hGpre
  have hlin : JetH unitW 0 m Phase (fun (_ : ℝ) (z : Phase) => L0 z) :=
    jet_linear (W := Phase) (β := 0) le_rfl hm L0
  have hsum := jet_add m hlin hGpost
  have hfeq : (fun (t : ℝ) (z : Phase) => L0 z + in2 (pr_G α T f t z.1)) =
      CoulombCutoff.vlasovField (pr_G α T f) := by
    funext t z
    rcases z with ⟨x, v⟩
    simp [L0, in2, CoulombCutoff.vlasovField]
  rw [hfeq] at hsum
  exact hsum

theorem characteristicHigherRegularity_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {j : ℕ} (hj : 1 ≤ j) :
    CharacteristicHigherRegularity α T f Φ j := by
  have hbase : GPath α T f := hf
  obtain ⟨φ, hφchar, hφflow⟩ := pr_vlasov_characteristics_gen hα (hf)
  have hFjet : JetH unitW 0 j Phase (CoulombCutoff.vlasovField (pr_G α T f)) :=
    jetH_vlasovField_gen (α := α) (T := T) (f := f) hα hf hj
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hflowJ : JetH unitW 0 j Phase (fun p : S => φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hj hFjet hφflow S hS
  obtain ⟨hcdφ, hbdφ, -, -⟩ := jet_to_contDiff j hflowJ
  have hclamp := characteristic_eq_clampedFlow_gen hbase hΦ hφchar hφflow
  constructor
  · intro t ht s hs
    have hp : (t, s) ∈ S := ⟨ht, hs⟩
    have h := hcdφ ⟨(t, s), hp⟩
    have heq : (fun z : Phase => Φ t s z) = fun z : Phase => φ t s z :=
      funext (hclamp t ht s hs)
    have h' : ContDiff ℝ (j : WithTop ℕ∞) (fun z : Phase => φ t s z) := by
      simpa using h
    simpa [heq] using h'
  · intro m hm1 hmj
    obtain ⟨K, hK⟩ := hbdφ
    refine ⟨max K 0, le_max_right K 0, ?_⟩
    intro t ht s hs z
    have hp : (t, s) ∈ S := ⟨ht, hs⟩
    have h := hK ⟨(t, s), hp⟩ z m hm1 hmj
    have heq : (fun w : Phase => Φ t s w) = fun w : Phase => φ t s w :=
      funext (hclamp t ht s hs)
    have h' : ‖iteratedFDeriv ℝ m (fun w : Phase => φ t s w) z‖ ≤ K := by
      simpa [unitW] using h
    rw [heq]
    exact h'.trans (le_max_left K 0)

noncomputable def scaledPathDerivInput_independent_of_strongProfile_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {j : ℕ} (hj : 1 ≤ j)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {b h lval : ℝ}
    (hb : 0 < b) (hl : 0 < lval) (hhle : h ≤ 1) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) j :=
  scaledPathDerivInput_independent_of_regularity hΦ
    (characteristicHigherRegularity_gen hα hf hΦ hj) hs hb hl hhle

end RieszChaos
