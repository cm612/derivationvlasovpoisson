module

public import RieszChaos.ProofsB.S5.Regularity.S5DerivativeContinuity

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

lemma continuous_uncurry_of_iteratedFDeriv_zero {ι V W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ι → V → W}
    (h : Continuous (fun p : ι × V => iteratedFDeriv ℝ 0 (g p.1) p.2)) :
    Continuous (fun p : ι × V => g p.1 p.2) := by
  have hc := (continuousMultilinearCurryFin0 ℝ V W).continuous.comp h
  refine hc.congr (fun p => ?_)
  change (continuousMultilinearCurryFin0 ℝ V W) (iteratedFDeriv ℝ 0 (g p.1) p.2) = g p.1 p.2
  rw [iteratedFDeriv_zero_eq_comp]
  simp

lemma jetH_of_iterated {ι V W : Type} [TopologicalSpace ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : ℕ) {g : ι → V → W}
    (hcd : ∀ i, ContDiff ℝ (m : WithTop ℕ∞) (g i))
    (hcont : ∀ k ≤ m, Continuous (fun p : ι × V => iteratedFDeriv ℝ k (g p.1) p.2))
    (hbound : ∀ k ≤ m, ∃ K : ℝ, ∀ i y, ‖iteratedFDeriv ℝ k (g i) y‖ ≤ K) :
    JetH unitW 0 m W g := by
  revert hbound hcont hcd
  revert W
  induction m with
  | zero =>
    intro W _ _ g hcd hcont hbound
    rw [JetH.eq_def]
    refine ⟨continuous_uncurry_of_iteratedFDeriv_zero (hcont 0 le_rfl), ?_, ?_⟩
    · obtain ⟨K, hK⟩ := hbound 0 le_rfl
      exact ⟨K, fun i y => by
        have := hK i y
        rw [norm_iteratedFDeriv_zero] at this
        simpa [unitW] using this⟩
    · obtain ⟨K, hK⟩ := hbound 0 le_rfl
      refine ⟨2 * max K 0 + 1, fun i y y' _ => ?_⟩
      have hKi : ∀ i y, ‖g i y‖ ≤ K := fun i y => by
        have := hK i y
        rwa [norm_iteratedFDeriv_zero (𝕜 := ℝ)] at this
      calc ‖g i y - g i y'‖ ≤ ‖g i y‖ + ‖g i y'‖ := norm_sub_le _ _
        _ ≤ K + K := add_le_add (hKi i y) (hKi i y')
        _ ≤ (2 * max K 0 + 1) * ‖y - y'‖ ^ (0 : ℝ) * unitW y := by
            have hle : K ≤ max K 0 := le_max_left _ _
            rw [Real.rpow_zero, mul_one]
            simp only [unitW]
            linarith
  | succ m ih =>
    intro W _ _ g hcd hcont hbound
    let g₁ : ι → V → (V →L[ℝ] W) := fun i y => fderiv ℝ (g i) y
    have hcd₁ : ∀ i, ContDiff ℝ (m : WithTop ℕ∞) (g₁ i) := by
      intro i
      have hcdi : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (g i) := by simpa using hcd i
      exact (contDiff_succ_iff_fderiv.mp hcdi).2.2
    have hrel : ∀ (k : ℕ) (i : ι) (y : V),
        iteratedFDeriv ℝ k (g₁ i) y =
          continuousMultilinearCurryRightEquiv' ℝ k V W
            (iteratedFDeriv ℝ (k + 1) (g i) y) := by
      intro k i y
      let R := continuousMultilinearCurryRightEquiv' ℝ k V W
      have h := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g i) (x := y) (n := k)
      have h' : R (iteratedFDeriv ℝ (k + 1) (g i) y) =
          iteratedFDeriv ℝ k (fun y' => fderiv ℝ (g i) y') y := by
        rw [h]
        simp [R]
      exact h'.symm
    have hcont₁ : ∀ k ≤ m, Continuous (fun p : ι × V => iteratedFDeriv ℝ k (g₁ p.1) p.2) := by
      intro k hk
      let R := continuousMultilinearCurryRightEquiv' ℝ k V W
      have hshift := hcont (k + 1) (by omega)
      have hcontR : Continuous (fun p : ι × V =>
          R (iteratedFDeriv ℝ (k + 1) (g p.1) p.2)) :=
        R.continuous.comp hshift
      refine hcontR.congr (fun p => ?_)
      exact (hrel k p.1 p.2).symm
    have hbound₁ : ∀ k ≤ m, ∃ K : ℝ, ∀ i y, ‖iteratedFDeriv ℝ k (g₁ i) y‖ ≤ K := by
      intro k hk
      obtain ⟨K, hK⟩ := hbound (k + 1) (by omega)
      refine ⟨K, fun i y => ?_⟩
      rw [hrel k i y]
      have hnorm := (continuousMultilinearCurryRightEquiv' ℝ k V W).norm_map
        (iteratedFDeriv ℝ (k + 1) (g i) y)
      rw [hnorm]
      exact hK i y
    have ihg : JetH unitW 0 m (V →L[ℝ] W) g₁ := ih hcd₁ hcont₁ hbound₁
    rw [JetH.eq_def]
    refine ⟨continuous_uncurry_of_iteratedFDeriv_zero
      (hcont 0 (Nat.zero_le (m + 1))), ?_, ?_, ?_⟩
    · intro i
      exact (hcd i).differentiable (by simp)
    · obtain ⟨K, hK⟩ := hbound 1 (Nat.succ_le_succ (Nat.zero_le m))
      exact ⟨K, fun i y => by simpa [unitW, g₁, ← norm_iteratedFDeriv_one] using hK i y⟩
    · exact ihg


lemma characteristic_eq_clampedFlow
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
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
  -- equality at initial time 0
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

lemma jetH_prG {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) {m : ℕ} :
    JetH unitW 0 m Pos (fun t x => rieszField α f (flowClamp T t) x) := by
  have hT : 0 < T := hf.hT
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  refine jetH_of_iterated (ι := ℝ) (V := Pos) (W := Pos) m ?_ ?_ ?_
  · intro t
    exact contDiff_rieszField hα hf (flowClamp_mem hT t) m
  · intro k hk
    by_cases hk0 : k = 0
    · subst k
      have hval : Continuous (fun p : ℝ × Pos => G p.1 p.2) := by
        simpa [G, pr_G] using (pr_G_continuous (f := f) (T := T) hα (hf.toBaseProfile.toC2))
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
      have hj := joint_continuous_iteratedFDeriv_rieszField hα hf k hkpos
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
    obtain ⟨K, hK0, hK⟩ := exists_rieszFieldIter_bound hα hf k
    refine ⟨K, fun t x => hK (flowClamp T t) (flowClamp_mem hT t) x⟩


lemma jetH_vlasovField {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f) {m : ℕ} (hm : 1 ≤ m) :
    JetH unitW 0 m Phase (CoulombCutoff.vlasovField (pr_G α T f)) := by
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  have hG : JetH unitW 0 m Pos (fun t x => pr_G α T f t x) := by
    have h := jetH_prG (α := α) (T := T) (f := f) hα hf (m := m)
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


theorem characteristicHigherRegularity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {j : ℕ} (hj : 1 ≤ j) :
    CharacteristicHigherRegularity α T f Φ j := by
  have hbase : BaseProfile α T f := hf.toBaseProfile
  obtain ⟨φ, hφchar, hφflow⟩ := pr_vlasov_characteristics hα (hf.toBaseProfile.toC2)
  have hFjet : JetH unitW 0 j Phase (CoulombCutoff.vlasovField (pr_G α T f)) :=
    jetH_vlasovField (α := α) (T := T) (f := f) hα hf hj
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hflowJ : JetH unitW 0 j Phase (fun p : S => φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hj hFjet hφflow S hS
  obtain ⟨hcdφ, hbdφ, -, -⟩ := jet_to_contDiff j hflowJ
  have hclamp := characteristic_eq_clampedFlow hbase hΦ hφchar hφflow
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

theorem characteristicHigherRegularity_two
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) :
    CharacteristicHigherRegularity α T f Φ 2 :=
  characteristicHigherRegularity hα hf hΦ (by norm_num)



/-- The order-`j` independent-flow base `ScaledPathDerivInput`, with the
higher-regularity input of `scaledPathDerivInput_independent_of_regularity`
discharged from `StrongProfile` and `IsRieszExponent`. -/
noncomputable def scaledPathDerivInput_independent_of_strongProfile
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {j : ℕ} (hj : 1 ≤ j)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {b h lval : ℝ}
    (hb : 0 < b) (hl : 0 < lval) (hhle : h ≤ 1) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) j :=
  scaledPathDerivInput_independent_of_regularity hΦ
    (characteristicHigherRegularity hα hf hΦ hj) hs hb hl hhle

end RieszChaos
