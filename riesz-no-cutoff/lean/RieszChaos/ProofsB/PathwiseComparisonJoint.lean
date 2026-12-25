module

public import RieszChaos.ProofsB.PathwiseComparisonReduction
public import RieszChaos.Loss.PathLossGaussianSupport

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Carathéodory joint measurability for Banach/Pi-valued maps -/

section Caratheodory

variable {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
  [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β]

private lemma m3p_tendsto_floor_div_nat_succ (s : ℝ) :
    Tendsto (fun n : ℕ => (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 s) := by
  have hupper : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
  have hlower : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (tendsto_const_nhds (x := s) (f := (atTop : Filter ℕ))).sub h1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper ?_ ?_
  · intro n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    have hlt : ((n + 1 : ℕ) : ℝ) * s <
        (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) + 1 := Int.lt_floor_add_one _
    have hlt' : ((n + 1 : ℕ) : ℝ) * s - 1 <
        (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) := by linarith
    have heq : s - 1 / ((n : ℝ) + 1) =
        (((n + 1 : ℕ) : ℝ) * s - 1) / ((n + 1 : ℕ) : ℝ) := by
      rw [hcast]
      field_simp [hnpos.ne']
    change s - 1 / ((n : ℝ) + 1) ≤
      (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) / ((n + 1 : ℕ) : ℝ)
    rw [heq]
    exact div_le_div_of_nonneg_right hlt'.le hnpos.le
  · intro n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * s := Int.floor_le _
    rw [div_le_iff₀ hnpos]
    simpa [mul_comm] using hle

private lemma m3p_measurable_floorStep_Ioc
    {X : Type*} [MeasurableSpace X] [AddCommMonoid β] [MeasurableAdd₂ β]
    (F : ℝ → X → β) {t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ s ∈ Set.Icc 0 t, Measurable (F s))
    {n : ℕ} (hn : 1 ≤ n) :
    Measurable (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then
        F ((Int.floor ((n : ℝ) * p.1) : ℝ) / (n : ℝ)) p.2
      else 0) := by
  classical
  let M : ℕ := Int.toNat (Int.floor ((n : ℝ) * t))
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM_nonneg : 0 ≤ Int.floor ((n : ℝ) * t) := by
    rw [Int.floor_nonneg]
    positivity
  have hM_int : (M : ℤ) = Int.floor ((n : ℝ) * t) := by
    dsimp [M]
    exact Int.toNat_of_nonneg hM_nonneg
  have hM_le : (M : ℝ) ≤ (n : ℝ) * t := by
    have := Int.floor_le ((n : ℝ) * t)
    rw [← hM_int] at this
    simpa using this
  let term : ℕ → ℝ × X → β := fun k p =>
    if Int.floor ((n : ℝ) * p.1) = (k : ℤ) then
      (if p.1 ∈ Set.Ioc 0 t then F (((k : ℝ) / (n : ℝ))) p.2 else 0)
    else 0
  have hterm : ∀ k ∈ Finset.range (M + 1), Measurable (term k) := by
    intro k hk
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hkIcc : ((k : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) t := by
      refine ⟨div_nonneg (by positivity) hnpos.le, ?_⟩
      rw [div_le_iff₀ hnpos]
      have hk_le_k : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_le
      have : (k : ℝ) ≤ (n : ℝ) * t := le_trans hk_le_k hM_le
      nlinarith
    have hfl : Measurable (fun p : ℝ × X => Int.floor ((n : ℝ) * p.1)) :=
      Int.measurable_floor.comp (measurable_fst.const_mul (n : ℝ))
    have hset : MeasurableSet {p : ℝ × X |
        Int.floor ((n : ℝ) * p.1) = (k : ℤ)} :=
      MeasurableSet.preimage (measurableSet_singleton (k : ℤ)) hfl
    have hpIoc : MeasurableSet {p : ℝ × X | p.1 ∈ Set.Ioc (0 : ℝ) t} :=
      MeasurableSet.preimage measurableSet_Ioc measurable_fst
    have hFk : Measurable (fun p : ℝ × X => F (((k : ℝ) / (n : ℝ))) p.2) :=
      (hmeas _ hkIcc).comp measurable_snd
    have hinner : Measurable (fun p : ℝ × X =>
        if p.1 ∈ Set.Ioc (0 : ℝ) t then F (((k : ℝ) / (n : ℝ))) p.2 else 0) :=
      Measurable.ite hpIoc hFk measurable_const
    exact Measurable.ite hset hinner measurable_const
  have hsum : Measurable (fun p : (ℝ × X) => Finset.sum (Finset.range (M + 1)) (fun k => term k p)) :=
    Finset.measurable_sum _ hterm
  have heq : (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then
        F ((Int.floor ((n : ℝ) * p.1) : ℝ) / (n : ℝ)) p.2
      else 0) =
      fun p : ℝ × X => Finset.sum (Finset.range (M + 1)) (fun k => term k p) := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc 0 t
    · have hfl_nonneg : 0 ≤ Int.floor ((n : ℝ) * p.1) := by
        rw [Int.floor_nonneg]
        exact mul_nonneg (by positivity) (le_of_lt hp.1)
      have hfl_le : Int.floor ((n : ℝ) * p.1) ≤ Int.floor ((n : ℝ) * t) :=
        Int.floor_mono (mul_le_mul_of_nonneg_left hp.2 hnpos.le)
      have hfl_le_M : Int.toNat (Int.floor ((n : ℝ) * p.1)) ≤ M :=
        Int.toNat_le_toNat hfl_le
      let k0 := Int.toNat (Int.floor ((n : ℝ) * p.1))
      have hk0mem : k0 ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hfl_le_M)
      rw [Finset.sum_eq_single k0]
      · have hfl_eq : Int.floor ((n : ℝ) * p.1) = (k0 : ℤ) := by
          dsimp [k0]
          exact (Int.toNat_of_nonneg hfl_nonneg).symm
        have hcastk : (((k0 : ℤ)) : ℝ) = (k0 : ℝ) := by simp
        simp only [term, hp, ite_true, hfl_eq, hcastk]
      · intro j hj hne
        have hne' : Int.floor ((n : ℝ) * p.1) ≠ (j : ℤ) := by
          intro h
          apply hne
          have hnat : Int.toNat (Int.floor ((n : ℝ) * p.1)) =
              Int.toNat (j : ℤ) := by rw [h]
          have hjnonneg : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
          simpa [k0, Int.toNat_of_nonneg hjnonneg] using hnat.symm
        simp [term, hne']
      · intro hk0
        exact absurd hk0mem hk0
    · have hinner_zero : ∀ k : ℕ,
          (if p.1 ∈ Set.Ioc (0 : ℝ) t then
            F (((k : ℝ) / (n : ℝ))) p.2 else 0) = 0 := fun k => by simp [hp]
      have : ∀ k ∈ Finset.range (M + 1), term k p = 0 := by
        intro k hk
        dsimp [term]
        rw [hinner_zero k]
        split_ifs <;> rfl
      simp [hp, Finset.sum_congr rfl this]
  rw [heq]
  exact hsum

private lemma m3p_measurable_Ioc_of_continuousOn
    {X : Type*} [MeasurableSpace X] [AddCommMonoid β] [MeasurableAdd₂ β]
    (F : ℝ → X → β) {t : ℝ} (ht : 0 ≤ t)
    (hmeas : ∀ s ∈ Set.Icc 0 t, Measurable (F s))
    (hcont : ∀ x : X, ContinuousOn (fun s => F s x) (Set.Icc 0 t)) :
    Measurable (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then F p.1 p.2 else 0) := by
  classical
  let q : ℕ → ℝ → ℝ := fun n s =>
    (Int.floor (((n + 1 : ℕ) : ℝ) * s) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hstep : ∀ n : ℕ, Measurable (fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then F (q n p.1) p.2 else 0) := by
    intro n
    exact m3p_measurable_floorStep_Ioc F ht hmeas (n := n + 1) (by omega)
  have hlim : Tendsto (fun n : ℕ => fun p : ℝ × X =>
      if p.1 ∈ Set.Ioc 0 t then F (q n p.1) p.2 else 0) atTop
      (𝓝 (fun p : ℝ × X => if p.1 ∈ Set.Ioc 0 t then F p.1 p.2 else 0)) := by
    rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p.1 ∈ Set.Ioc 0 t
    · have hsIcc : p.1 ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hp.1, hp.2⟩
      have hq_tend : Tendsto (fun n : ℕ => q n p.1) atTop (𝓝 p.1) :=
        m3p_tendsto_floor_div_nat_succ p.1
      have hq_mem : ∀ᶠ n : ℕ in atTop, q n p.1 ∈ Set.Icc (0 : ℝ) t := by
        filter_upwards with n
        have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hfl_nonneg : 0 ≤ Int.floor (((n + 1 : ℕ) : ℝ) * p.1) := by
          rw [Int.floor_nonneg]
          exact mul_nonneg (by positivity) (le_of_lt hp.1)
        have hfl_le : Int.floor (((n + 1 : ℕ) : ℝ) * p.1) ≤
            Int.floor (((n + 1 : ℕ) : ℝ) * t) :=
          Int.floor_mono (mul_le_mul_of_nonneg_left hp.2 hnpos.le)
        refine ⟨div_nonneg (by positivity) hnpos.le, ?_⟩
        rw [div_le_iff₀ hnpos]
        have hle : (Int.floor (((n + 1 : ℕ) : ℝ) * p.1) : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * t := le_trans (Int.floor_le _)
              (by simpa using mul_le_mul_of_nonneg_left hsIcc.2 hnpos.le)
        nlinarith
      have hq_within : Tendsto (fun n : ℕ => q n p.1) atTop
          (𝓝[Set.Icc (0 : ℝ) t] p.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨hq_tend, hq_mem⟩
      have hcomp := ((hcont p.2).continuousWithinAt hsIcc).tendsto.comp hq_within
      simpa [hp, Function.comp_def] using hcomp
    · simp only [hp, ite_false]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hstep hlim

end Caratheodory

/-! ## Joint measurability of the modified flow -/

/-- The flow modified to be the identity on the collision set. -/
noncomputable def m3pFlowMod {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ)
    (Z : Config N) : Config N := by
  classical
  exact
  if Z ∈ collisionSet N then Z else S s Z

lemma m3p_measurable_flowMod_joint {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc 0 (T + 1) then m3pFlowMod S p.1 p.2 else 0) := by
  classical
  have ht : 0 ≤ T + 1 := by linarith
  let F : ℝ → Config N → Config N := fun s Z => m3pFlowMod S s Z
  have hmeas : ∀ s ∈ Set.Icc 0 (T + 1), Measurable (F s) := by
    intro s hs
    have h1 : Measurable (fun Z : Config N =>
        if Z ∈ collisionSet N then Z else S s Z) :=
      Measurable.ite (pathLoss_measurableSet_collisionSet N) measurable_id
        (hS.measurable s)
    exact h1
  have hcont : ∀ Z : Config N,
      ContinuousOn (fun s => F s Z) (Set.Icc 0 (T + 1)) := by
    intro Z
    by_cases hZ : Z ∈ collisionSet N
    · have hconst : (fun s : ℝ => F s Z) = fun _ => Z := by
        funext s
        simp [F, m3pFlowMod, hZ]
      rw [hconst]
      exact continuousOn_const
    · have hfree : IsCollisionFree Z :=
        (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
      have hdiff : Differentiable ℝ (fun s : ℝ => S s Z) := fun t =>
        (hS.deriv t Z hfree).differentiableAt
      have hcont' : Continuous (fun s : ℝ => S s Z) := hdiff.continuous
      have heq : (fun s : ℝ => F s Z) = fun s => S s Z := by
        funext s
        simp [F, m3pFlowMod, hZ]
      rw [heq]
      exact hcont'.continuousOn
  exact m3p_measurable_Ioc_of_continuousOn F ht hmeas hcont


lemma m3p_continuousOn_flowMod {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {T : ℝ} (Z : Config N) :
    ContinuousOn (fun s : ℝ => m3pFlowMod S s Z) (Set.Icc 0 (T + 1)) := by
  classical
  by_cases hZ : Z ∈ collisionSet N
  · have hconst : (fun s : ℝ => m3pFlowMod S s Z) = fun _ => Z := by
      funext s
      simp [m3pFlowMod, hZ]
    rw [hconst]
    exact continuousOn_const
  · have hfree : IsCollisionFree Z :=
      (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    have hdiff : Differentiable ℝ (fun s : ℝ => S s Z) := fun t =>
      (hS.deriv t Z hfree).differentiableAt
    have hcont' : Continuous (fun s : ℝ => S s Z) := hdiff.continuous
    have heq : (fun s : ℝ => m3pFlowMod S s Z) = fun s => S s Z := by
      funext s
      simp [m3pFlowMod, hZ]
    rw [heq]
    exact hcont'.continuousOn

lemma m3p_measurable_flowMod_at {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {T s : ℝ} (hT : 0 ≤ T)
    (hs : s ∈ Set.Icc 0 (T + 1)) : Measurable (m3pFlowMod S s) := by
  classical
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    have hid : m3pFlowMod S 0 = id := by
      funext Z
      by_cases hZ : Z ∈ collisionSet N
      · simp [m3pFlowMod, hZ]
      · simp [m3pFlowMod, hZ, hS.zero Z]
    rw [hid]
    exact measurable_id
  · have hmem : s ∈ Set.Ioc 0 (T + 1) := ⟨hpos, hs.2⟩
    have hSjoint := m3p_measurable_flowMod_joint hS hT
    have hm : Measurable (fun Z : Config N => (s, Z)) :=
      Measurable.prodMk measurable_const measurable_id
    have hcomp : Measurable (fun Z : Config N =>
        if (s, Z).1 ∈ Set.Ioc 0 (T + 1) then m3pFlowMod S (s, Z).1 (s, Z).2 else 0) :=
      hSjoint.comp hm
    simpa [hmem] using hcomp

noncomputable def m3pSJoint {N : ℕ} {T : ℝ} (S : ℝ → Config N → Config N)
    (p : ℝ × Config N) : Config N := by
  classical
  exact if p.1 ∈ Set.Ioc 0 (T + 1) then m3pFlowMod S p.1 p.2 else 0

noncomputable def m3pFJoint {T : ℝ} (f : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ := by
  classical
  exact if q.1 ∈ profileTimeInterval T then f q.1 q.2 else 0

noncomputable def m3pACompBackward {T : ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) (q : ℝ × Phase) : ℝ := by
  classical
  exact if q.1 ∈ profileTimeInterval T then a q.1 (Φ 0 q.1 q.2) else 0

noncomputable def m3pFCompFlowMod {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (i : Fin N) (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.1 ∈ Set.Ioc 0 (T + 1) then f p.1 (m3pFlowMod S p.1 p.2 i) else 0

noncomputable def m3pFieldObsJoint {T : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ}
    (S : ℝ → Config N → Config N) (a : ℝ → Phase → ℝ)
    (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.1 ∈ Set.Ioc 0 (T + 1) then
    pathLossFieldObservable Φ a p.1 (m3pFlowMod S p.1 p.2)
  else 0

noncomputable def m3pPathRatioJoint {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (S : ℝ → Config N → Config N) (p : ℝ × Config N) : ℝ := by
  classical
  exact if p.1 ∈ Set.Ioc 0 (T + 1) then
    pathReferenceRatio (m3pFlowMod S) f (fun _ => 0) .gaussian p.1 p.2
  else 0

lemma m3p_measurable_SJoint {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (m3pSJoint (T := T) S) := by
  have h0 := m3p_measurable_flowMod_joint hS hT
  have hfun : (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc 0 (T + 1) then m3pFlowMod S p.1 p.2 else 0) =
      m3pSJoint (T := T) S := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc 0 (T + 1) <;> simp [m3pSJoint, hp]
  rw [← hfun]
  exact h0

lemma m3p_measurable_f_joint {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    Measurable (m3pFJoint (T := T) f) := by
  classical
  let D : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hD : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  have hcont : ContinuousOn (fun q : ℝ × Phase => f q.1 q.2) D :=
    hbase.classical.contDiffOn.continuousOn
  have hpiece := ContinuousOn.measurable_piecewise (f := fun q : ℝ × Phase => f q.1 q.2)
    (g := fun _ => (0 : ℝ)) (s := D) hcont continuousOn_const hD
  have hfun : D.piecewise (fun q : ℝ × Phase => f q.1 q.2) (fun _ => (0 : ℝ))
      = m3pFJoint (T := T) f := by
    funext q
    by_cases hq : q.1 ∈ profileTimeInterval T
    · simp [Set.piecewise, D, m3pFJoint, hq]
    · simp [Set.piecewise, D, m3pFJoint, hq]
  rwa [hfun] at hpiece

lemma m3p_measurable_a_comp_backward {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a) :
    Measurable (m3pACompBackward (T := T) Φ a) := by
  classical
  let D : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hD : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  have ha_cont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2) D :=
    ha.contDiffOn.continuousOn
  have hΦ_cont : ContinuousOn (fun q : ℝ × Phase => Φ 0 q.1 q.2) D :=
    hframe.characteristics.contDiffOn_backward.continuousOn
  have hpair : ContinuousOn (fun q : ℝ × Phase => (q.1, Φ 0 q.1 q.2)) D :=
    continuousOn_fst.prodMk hΦ_cont
  have hmaps : Set.MapsTo (fun q : ℝ × Phase => (q.1, Φ 0 q.1 q.2)) D D := by
    intro q hq
    exact ⟨hq.1, Set.mem_univ _⟩
  have hcomp : ContinuousOn (fun q : ℝ × Phase => a q.1 (Φ 0 q.1 q.2)) D :=
    ha_cont.comp hpair hmaps
  have hpiece := ContinuousOn.measurable_piecewise
    (f := fun q : ℝ × Phase => a q.1 (Φ 0 q.1 q.2)) (g := fun _ => (0 : ℝ))
    (s := D) hcomp continuousOn_const hD
  have hfun : D.piecewise (fun q : ℝ × Phase => a q.1 (Φ 0 q.1 q.2)) (fun _ => (0 : ℝ))
      = m3pACompBackward (T := T) Φ a := by
    funext q
    by_cases hq : q.1 ∈ profileTimeInterval T
    · simp [Set.piecewise, D, m3pACompBackward, hq]
    · simp [Set.piecewise, D, m3pACompBackward, hq]
  rwa [hfun] at hpiece

lemma m3p_measurable_f_comp_flowMod {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) (i : Fin N) :
    Measurable (m3pFCompFlowMod (T := T) (f := f) S i) := by
  classical
  have hT0 : 0 ≤ T := le_of_lt hbase.hT
  have hSjoint : Measurable (m3pSJoint (T := T) S) := by
    have h0 := m3p_measurable_flowMod_joint hS hT0
    have hfun : (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc 0 (T + 1) then m3pFlowMod S p.1 p.2 else 0) =
        m3pSJoint (T := T) S := by
      funext p
      by_cases hp : p.1 ∈ Set.Ioc 0 (T + 1) <;> simp [m3pSJoint, hp]
    rw [← hfun]
    exact h0
  have hfJ := m3p_measurable_f_joint hbase
  have hpair : Measurable (fun p : ℝ × Config N => (p.1, (m3pSJoint (T := T) S p) i)) :=
    Measurable.prodMk measurable_fst ((measurable_pi_apply i).comp hSjoint)
  have hcomp : Measurable (fun p : ℝ × Config N =>
      m3pFJoint (T := T) f (p.1, (m3pSJoint (T := T) S p) i)) :=
    hfJ.comp hpair
  have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)} :=
    MeasurableSet.preimage measurableSet_Ioc measurable_fst
  have hite : Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
        m3pFJoint (T := T) f (p.1, (m3pSJoint (T := T) S p) i)
      else 0) :=
    Measurable.ite hIoc hcomp measurable_const
  have hfun : (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then
        m3pFJoint (T := T) f (p.1, (m3pSJoint (T := T) S p) i)
      else 0) = m3pFCompFlowMod (T := T) (f := f) S i := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)
    · have hprof : p.1 ∈ profileTimeInterval T := ⟨le_of_lt hp.1, hp.2⟩
      simp [m3pFCompFlowMod, m3pSJoint, m3pFJoint, hp, hprof]
    · simp [m3pFCompFlowMod, m3pSJoint, m3pFJoint, hp]
  rwa [hfun] at hite

lemma m3p_measurable_fieldObs_joint {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {a : ℝ → Phase → ℝ}
    (ha : IsBackwardTest 2 T f Φ a) :
    Measurable (m3pFieldObsJoint (T := T) (Φ := Φ) S a) := by
  classical
  have hT0 : 0 ≤ T := le_of_lt hbase.hT
  have hSjoint : Measurable (m3pSJoint (T := T) S) := by
    have h0 := m3p_measurable_flowMod_joint hS hT0
    have hfun : (fun p : ℝ × Config N =>
        if p.1 ∈ Set.Ioc 0 (T + 1) then m3pFlowMod S p.1 p.2 else 0) =
        m3pSJoint (T := T) S := by
      funext p
      by_cases hp : p.1 ∈ Set.Ioc 0 (T + 1) <;> simp [m3pSJoint, hp]
    rw [← hfun]
    exact h0
  have haJ := m3p_measurable_a_comp_backward hframe ha
  let Hfun : ℝ × Config N → ℝ := fun p =>
    (N : ℝ) ^ (-(1 / 2 : ℝ)) *
      ∑ i : Fin N, m3pACompBackward (T := T) Φ a (p.1, (m3pSJoint (T := T) S p) i)
  have hHfun : Measurable Hfun := by
    refine measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    have hpair : Measurable (fun p : ℝ × Config N =>
        (p.1, (m3pSJoint (T := T) S p) i)) :=
      Measurable.prodMk measurable_fst ((measurable_pi_apply i).comp hSjoint)
    exact haJ.comp hpair
  have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)} :=
    MeasurableSet.preimage measurableSet_Ioc measurable_fst
  have hite : Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then Hfun p else 0) :=
    Measurable.ite hIoc hHfun measurable_const
  have hfun : (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then Hfun p else 0) =
      m3pFieldObsJoint (T := T) (Φ := Φ) S a := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)
    · have hprof : p.1 ∈ profileTimeInterval T := ⟨le_of_lt hp.1, hp.2⟩
      have hfield : pathLossFieldObservable Φ a p.1 (m3pFlowMod S p.1 p.2) = Hfun p := by
        dsimp [Hfun]
        unfold pathLossFieldObservable pulledBackEmpiricalField empiricalField
          vlasovPullback
        change (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i : Fin N, a p.1 (Φ 0 p.1 (m3pFlowMod S p.1 p.2 i)))
          = (N : ℝ) ^ (-(1 / 2 : ℝ)) *
            (∑ i : Fin N,
              m3pACompBackward (T := T) Φ a (p.1, (m3pSJoint (T := T) S p) i))
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [m3pACompBackward, m3pSJoint, hp, hprof]
      simp [m3pFieldObsJoint, hp, hfield]
    · simp [m3pFieldObsJoint, hp]
  rwa [hfun] at hite

lemma m3p_measurable_pathReferenceRatio_gaussian_joint {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) :
    Measurable (m3pPathRatioJoint (T := T) (f := f) S) := by
  classical
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hf0 : Measurable (f 0) := hbase.measurable_of_mem h0mem
  have hIoc : MeasurableSet {p : ℝ × Config N | p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)} :=
    MeasurableSet.preimage measurableSet_Ioc measurable_fst
  let Num : ℝ × Config N → ℝ := fun p => ∏ i : Fin N, f 0 (p.2 i)
  have hNum : Measurable Num := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hf0.comp ((measurable_pi_apply i).comp measurable_snd)
  let Den : ℝ × Config N → ℝ := fun p => ∏ i : Fin N, m3pFCompFlowMod (T := T) (f := f) S i p
  have hDen : Measurable Den :=
    Finset.measurable_prod _ fun i _ => m3p_measurable_f_comp_flowMod hbase hS i
  have hquot : Measurable (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then Num p / Den p else 0) :=
    Measurable.ite hIoc (hNum.div hDen) measurable_const
  have hfun : (fun p : ℝ × Config N =>
      if p.1 ∈ Set.Ioc (0 : ℝ) (T + 1) then Num p / Den p else 0) =
      m3pPathRatioJoint (T := T) (f := f) S := by
    funext p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ) (T + 1)
    · have hprof : p.1 ∈ profileTimeInterval T := ⟨le_of_lt hp.1, hp.2⟩
      have hDenVal : Den p = ∏ i : Fin N, f p.1 (m3pFlowMod S p.1 p.2 i) := by
        dsimp [Den]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [m3pFCompFlowMod, hp]
      have hpr : m3pPathRatioJoint (T := T) (f := f) S p = Num p / Den p := by
        simp only [m3pPathRatioJoint, hp, ite_true]
        unfold pathReferenceRatio
        rw [hDenVal]
        simp [Num, referenceOneParticleDensity]
      rw [hpr]
      simp [hp]
    · simp [m3pPathRatioJoint, hp]
  rwa [hfun] at hquot

end RieszChaos.ProofsB
