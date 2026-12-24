module
public import RepulsiveChaos.Blocks.ImpulseDefs
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Infra.Flow
public import RepulsiveChaos.Infra.Flow.Density

/-! Exterior bound from crossing (RC7): combinatorial and measurability ingredients. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

lemma launchGroup_eq_of_sameLaunch {N : ℕ} (δ : ℝ) (Z : Config N) {i j : Fin N}
    (h : sameLaunchGroup δ Z i j) : launchGroup δ Z j = launchGroup δ Z i := by
  unfold launchGroup
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hk
    exact sameLaunchGroup_trans δ Z h hk
  · intro hk
    exact sameLaunchGroup_trans δ Z (sameLaunchGroup_symm δ Z h) hk

/-- Active sets are unions of launch groups: a label active at `t` brings its whole launch group. -/
lemma blockActive_closed {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hes : EntryTraceValid b es) (t : ℝ) {i j : Fin N} (hi : i ∈ blockActive b es t)
    (hij : sameLaunchGroup b.δ (blockInitial b) i j) : j ∈ blockActive b es t := by
  unfold blockActive at hi ⊢
  rw [mem_activePrefix_iff] at hi ⊢
  rcases hi with hI | ⟨e, he, hie⟩
  · left
    unfold initialBlockSet initialExceptional at hI ⊢
    rw [Finset.mem_filter] at hI ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [launchGroup_eq_of_sameLaunch b.δ (blockInitial b) hij]
    exact hI.2
  · right
    obtain ⟨l, hl, hel⟩ := List.mem_iff_getElem.1 (List.mem_of_mem_filter he)
    have hlab : (es[l]).labels = launchGroup b.δ (blockInitial b) (causeLabel (es[l]).cause) :=
      (hes.1 l hl).2.2.1
    refine ⟨e, he, ?_⟩
    rw [hel] at hlab
    have hi' : i ∈ launchGroup b.δ (blockInitial b) (causeLabel e.cause) := by
      rw [hlab] at hie
      exact hie
    have hc : sameLaunchGroup b.δ (blockInitial b) (causeLabel e.cause) i := by
      unfold launchGroup at hi'
      rw [Finset.mem_filter] at hi'
      exact hi'.2
    have hcj : sameLaunchGroup b.δ (blockInitial b) (causeLabel e.cause) j :=
      sameLaunchGroup_trans b.δ (blockInitial b) hc hij
    have hjmem : j ∈ launchGroup b.δ (blockInitial b) (causeLabel e.cause) := by
      unfold launchGroup
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcj⟩
    rw [hlab]
    exact hjmem

/-- Splitting a sum over a subset of a union of nonnegative terms. -/
lemma sum_le_sum_union_of_subset {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (X Y Z : Finset ι) (h : X ⊆ Y ∪ Z) :
    ∑ i ∈ X, f i ≤ ∑ i ∈ Y, f i + ∑ i ∈ Z, f i := by
  have h1 : ∑ i ∈ X, f i ≤ ∑ i ∈ Y ∪ Z, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hf i)
  have h2 := Finset.sum_union_inter (s₁ := Y) (s₂ := Z) (f := f)
  have h3 : 0 ≤ ∑ i ∈ Y ∩ Z, f i := Finset.sum_nonneg (fun i _ => hf i)
  linarith

/-- Indicator of membership in the active set is monotone in time. -/
lemma blockActive_indicator_measurable {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (i : Fin N) : Measurable (fun u : ℝ => if i ∈ blockActive b es u then (1:ℝ) else 0) := by
  have hmono : Monotone (fun u : ℝ => if i ∈ blockActive b es u then (1:ℝ) else 0) := by
    intro s u hsu
    dsimp only
    split_ifs with h1 h2
    · norm_num
    · exact absurd (blockActive_mono b es hsu h1) h2
    · norm_num
    · norm_num
  exact hmono.measurable

/-- The position coordinate of a label along a block path is measurable in time. -/
lemma blockPath_coord_measurable {N : ℕ} (b : PhysicalBlock N) (hN : 1 ≤ N)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (i : Fin N) :
    Measurable (fun u : ℝ => (blockPath b u i).1) := by
  have hj := particleFlow_joint_measurable (N := N) hN (δ := b.δ) (σ := b.σ) hσ hσ'
  have hp : Measurable (fun u : ℝ => ((b.t₀ + u, b.initial) : ℝ × Config N)) :=
    (measurable_const.add measurable_id).prodMk measurable_const
  have hc : Measurable (fun u : ℝ => particleFlow b.δ b.σ (b.t₀ + u) b.initial) := hj.comp hp
  exact measurable_fst.comp ((measurable_pi_apply i).comp hc)

/-- The pair force along a block path is measurable in time and bounded by `charge N ε⁻²`. -/
lemma physicalPairForce_measurable {N : ℕ} (b : PhysicalBlock N) (hN : 1 ≤ N)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (i j : Fin N) :
    Measurable (fun u : ℝ => physicalPairForce b.δ b.σ (blockPath b u) i j) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius b.δ N := by
    unfold coreRadius
    positivity
  have hcont := (RepulsiveChaos.coreForce_bound hε hσ hσ').1
  have hdiff : Measurable (fun u : ℝ => (blockPath b u i).1 - (blockPath b u j).1) :=
    (blockPath_coord_measurable b hN hσ hσ' i).sub (blockPath_coord_measurable b hN hσ hσ' j)
  unfold physicalPairForce
  exact measurable_const.mul (hcont.measurable.comp hdiff).norm

lemma physicalPairForce_le {N : ℕ} (δ σ : ℝ) (hε : 0 < coreRadius δ N) (hσ : 0 < σ) (hσ' : σ < 1)
    (Z : Config N) (i j : Fin N) :
    0 ≤ physicalPairForce δ σ Z i j ∧
      physicalPairForce δ σ Z i j ≤ charge N * (coreRadius δ N)^(-2:ℝ) := by
  have hb := (RepulsiveChaos.coreForce_bound hε hσ hσ').2 ((Z i).1 - (Z j).1)
  have hc : 0 ≤ charge N := by
    unfold charge
    exact inv_nonneg.2 (Nat.cast_nonneg N)
  unfold physicalPairForce
  refine ⟨mul_nonneg hc (norm_nonneg _), ?_⟩
  exact mul_le_mul_of_nonneg_left hb hc

lemma physicalPairForce_nonneg {N : ℕ} (δ σ : ℝ) (Z : Config N) (i j : Fin N) :
    0 ≤ physicalPairForce δ σ Z i j := by
  unfold physicalPairForce charge
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (norm_nonneg _)

/-- Pairs outside a set `S` containing `i`: far pairs (`c ≤ dist`) or near pairs (`dist ≤ gR`). -/
lemma split_outside {N : ℕ} (δ σ : ℝ) (Z : Config N) (S : Finset (Fin N)) (i : Fin N)
    (hi : i ∈ S) (c gR : ℝ) (hd : c ≤ gR) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), physicalPairForce δ σ Z i j ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ c ≤ pairDist Z i j), physicalPairForce δ σ Z i j +
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ S ∧ pairDist Z i j ≤ gR), physicalPairForce δ σ Z i j := by
  apply sum_le_sum_union_of_subset (fun j => physicalPairForce δ σ Z i j)
    (fun j => physicalPairForce_nonneg δ σ Z i j)
  intro j hj
  rw [Finset.mem_filter] at hj
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_cases h : c ≤ pairDist Z i j
  · left
    refine ⟨Finset.mem_univ _, ?_, h⟩
    intro hji
    exact hj.2 (hji ▸ hi)
  · right
    refine ⟨Finset.mem_univ _, hj.2, ?_⟩
    exact le_trans (not_le.1 h).le hd

/-- Sum over a finset of a function with the indicator form. -/
lemma sum_mem_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ S, g i = ∑ i, if i ∈ S then g i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

lemma sum_sum_filter_eq {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    [∀ i j, Decidable (Q i j)] (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ S, ∑ j ∈ Finset.univ.filter (Q i), F i j =
      ∑ i, if i ∈ S then ∑ j, if Q i j then F i j else 0 else 0 := by
  simp only [Finset.sum_filter]
  exact sum_mem_eq S _

lemma measurableSet_mem_blockActive {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (i : Fin N) : MeasurableSet {u : ℝ | i ∈ blockActive b es u} := by
  have h := (blockActive_indicator_measurable b es i) (measurableSet_singleton (1:ℝ))
  convert h using 1
  ext u
  by_cases hu : i ∈ blockActive b es u <;> simp [hu]

lemma measurable_pairDist {N : ℕ} (b : PhysicalBlock N) (hN : 1 ≤ N)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (i j : Fin N) :
    Measurable (fun u : ℝ => pairDist (blockPath b u) i j) := by
  unfold pairDist
  exact ((blockPath_coord_measurable b hN hσ hσ' i).sub
    (blockPath_coord_measurable b hN hσ hσ' j)).norm

lemma measurable_filter_sum {N : ℕ} (Q : ℝ → Fin N → Prop) [∀ u j, Decidable (Q u j)]
    (hQ : ∀ j, MeasurableSet {u | Q u j})
    (F : Fin N → ℝ → ℝ) (hF : ∀ j, Measurable (F j)) :
    Measurable (fun u => ∑ j ∈ Finset.univ.filter (fun j => Q u j), F j u) := by
  have e : (fun u => ∑ j ∈ Finset.univ.filter (fun j => Q u j), F j u) =
      fun u => ∑ j, if Q u j then F j u else 0 := by
    funext u
    exact Finset.sum_filter _ _
  rw [e]
  exact Finset.measurable_sum _ (fun j _ => Measurable.ite (hQ j) (hF j) measurable_const)

lemma sum_le_N_mul {N : ℕ} (T : Finset (Fin N)) (g : Fin N → ℝ) (M : ℝ) (hg : ∀ j, g j ≤ M)
    (hM : 0 ≤ M) : ∑ j ∈ T, g j ≤ N * M := by
  have hcard : (T.card : ℝ) ≤ N := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  calc ∑ j ∈ T, g j ≤ ∑ j ∈ T, M := Finset.sum_le_sum (fun j _ => hg j)
    _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * M := mul_le_mul_of_nonneg_right hcard hM

lemma integrableOn_of_meas_bdd {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (h0 : ∀ u, 0 ≤ f u) (hM : ∀ u, f u ≤ M) (t : ℝ) : IntegrableOn f (Icc 0 t) := by
  refine Integrable.mono' (g := fun _ => M) (integrable_const M) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (h0 u)]
  exact hM u

lemma sum_ite_mem_le {ι : Type*} [DecidableEq ι] (S T : Finset ι) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ i ∈ S, (if i ∈ T then g i else 0) ≤ ∑ i ∈ T, g i := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ _ => hg i)

/-- Near pairs of `i ∈ A_t` at time `u ≤ t`: either `i` is active at `u`, or the pair is not in one
launch group (closure of active sets under launch groups). -/
lemma near_bound {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hes : EntryTraceValid b es) (t u : ℝ) (hu : u ≤ t) (i : Fin N) (hi : i ∈ blockActive b es t)
    (gR : ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es t ∧ pairDist (blockPath b u) i j ≤ gR),
        physicalPairForce b.δ b.σ (blockPath b u) i j ≤
      (if i ∈ blockActive b es u then
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ gR),
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0) +
      (if i ∈ blockActive b es u then 0 else
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ gR),
          physicalPairForce b.δ b.σ (blockPath b u) i j) := by
  by_cases hiu : i ∈ blockActive b es u
  · simp only [if_pos hiu, add_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h => hj.1 (blockActive_mono b es hu h), hj.2⟩
    · intro j _ _
      exact physicalPairForce_nonneg _ _ _ _ _
  · simp only [if_neg hiu, zero_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h => hj.1 (blockActive_mono b es hu h),
        fun hsl => hj.1 (blockActive_closed b es hes t hi hsl), hj.2⟩
    · intro j _ _
      exact physicalPairForce_nonneg _ _ _ _ _

/-- (RC7) Exterior bound from crossing. Variant of the blueprint statement with the
additional hypothesis `hes : EntryTraceValid b es` (launch-group closure of active sets). -/
theorem exterior_from_crossing {N : ℕ} (δ σ C Cocc : ℝ) (K : ℕ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (t : ℝ) (htl : t ∈ Icc 0 b.len)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hb : b.δ = δ ∧ b.σ = σ) (hlen : b.len ≤ blockH N)
    (hes : EntryTraceValid b es)
    (hcross : ∀ i, regularCrossImpulse b es 0 t i ≤
      C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+t/groupRadius N))
    (hfar : ∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤
        pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cocc)
    (hscale : C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+blockH N/groupRadius N) ≤ blockH N)
    (hd : stepSide b.tuning N ≤ groupRadius N) :
    blockExterior b es t ≤ (2*Cocc+2)*(((blockActive b es t).card:ℝ)*blockH N+mixedImpulse b es t) := by
  obtain ⟨hbδ, hbσ⟩ := hb
  subst hbδ hbσ
  have ht0 : 0 ≤ t := htl.1
  have htH : t ≤ blockH N := le_trans htl.2 hlen
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · subst hN0
    have hA : ∀ s : Finset (Fin 0), s = ∅ := fun s => Finset.eq_empty_of_forall_notMem (fun x => Fin.elim0 x)
    simp [blockExterior, physicalExterior, mixedImpulse, hA (blockActive b es t)]
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hNge : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hε : 0 < coreRadius b.δ N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hNpos _
  have hW : 0 < bumpW b.δ N := by
    unfold bumpW
    exact Real.rpow_pos_of_pos hNpos _
  have hgR : 0 < groupRadius N := by
    unfold groupRadius logScale spacingD
    apply mul_pos
    · apply Real.log_pos
      linarith
    · exact Real.rpow_pos_of_pos hNpos _
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hcharge : 0 ≤ charge N := by
    unfold charge
    exact inv_nonneg.2 (Nat.cast_nonneg N)
  have hKK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg hcharge (Real.rpow_nonneg hε.le _)
  have hFb : ∀ u i j, physicalPairForce b.δ b.σ (blockPath b u) i j ≤
      charge N * (coreRadius b.δ N)^(-2:ℝ) := fun u i j =>
    (physicalPairForce_le b.δ b.σ hε hσ0 hσ1 (blockPath b u) i j).2
  have hFn : ∀ u i j, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j := fun u i j =>
    physicalPairForce_nonneg _ _ _ _ _
  have hFm : ∀ i j, Measurable (fun u => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    fun i j => physicalPairForce_measurable b hN1 hσ0 hσ1 i j
  -- Cocc is nonnegative (N ≥ 1, the far sum at label 0 is a nonnegative sum)
  have hCocc : 0 ≤ Cocc := by
    have h := hfar 0 ⟨le_refl 0, ht0⟩ ⟨0, hN1⟩
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ (⟨0, hN1⟩ : Fin N) ∧
        stepSide b.tuning N ≤ pairDist (blockPath b 0) ⟨0, hN1⟩ j),
        physicalPairForce b.δ b.σ (blockPath b 0) ⟨0, hN1⟩ j :=
      Finset.sum_nonneg (fun j _ => hFn 0 _ _)
    linarith
  have hcard0 : (0:ℝ) ≤ ((blockActive b es t).card : ℝ) := Nat.cast_nonneg _
  -- the integrands
  obtain ⟨Mf, hMf⟩ : ∃ f : ℝ → ℝ, ∀ u, f u = ∑ i ∈ blockActive b es u,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j := ⟨_, fun u => rfl⟩
  obtain ⟨Rf, hRf⟩ : ∃ f : Fin N → ℝ → ℝ, ∀ i u, f i u = if i ∈ blockActive b es u then 0 else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j := ⟨_, fun i u => rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f : ℝ → ℝ, ∀ u, f u = ∑ i ∈ blockActive b es u,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j := ⟨_, fun u => rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : ℝ → ℝ, ∀ u, f u = ∑ i ∈ blockActive b es t,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es t),
        physicalPairForce b.δ b.σ (blockPath b u) i j := ⟨_, fun u => rfl⟩
  have hMn : ∀ u, 0 ≤ Mf u := fun u => by
    rw [hMf u]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hFn u _ _))
  have hRn : ∀ i u, 0 ≤ Rf i u := fun i u => by
    rw [hRf i u]
    split_ifs
    · exact le_refl _
    · exact Finset.sum_nonneg (fun j _ => hFn u _ _)
  have hf1n : ∀ u, 0 ≤ f1 u := fun u => by
    rw [hf1 u]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hFn u _ _))
  have hf2n : ∀ u, 0 ≤ f2 u := fun u => by
    rw [hf2 u]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hFn u _ _))
  -- bounds
  have hMb : ∀ u, Mf u ≤ N * (N * (charge N * (coreRadius b.δ N)^(-2:ℝ))) := fun u => by
    rw [hMf u]
    have hin : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j ≤ N * (charge N * (coreRadius b.δ N)^(-2:ℝ)) :=
      fun i => sum_le_N_mul _ _ _ (fun j => hFb u i j) hKK0
    exact sum_le_N_mul _ _ _ hin (mul_nonneg hNpos.le hKK0)
  have hRb : ∀ i u, Rf i u ≤ N * (charge N * (coreRadius b.δ N)^(-2:ℝ)) := fun i u => by
    rw [hRf i u]
    split_ifs
    · exact mul_nonneg hNpos.le hKK0
    · exact sum_le_N_mul _ _ _ (fun j => hFb u i j) hKK0
  -- measurability
  have hMm : Measurable Mf := by
    have e : Mf = fun u => ∑ i, if i ∈ blockActive b es u then
        ∑ j, if (j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N) then
          physicalPairForce b.δ b.σ (blockPath b u) i j else 0 else 0 := by
      funext u
      rw [hMf u]
      exact sum_sum_filter_eq (blockActive b es u)
        (fun i j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)
        (fun i j => physicalPairForce b.δ b.σ (blockPath b u) i j)
    rw [e]
    refine Finset.measurable_sum _ (fun i _ => Measurable.ite (measurableSet_mem_blockActive b es i) ?_ measurable_const)
    refine Finset.measurable_sum _ (fun j _ => Measurable.ite ?_ (hFm i j) measurable_const)
    exact (measurableSet_mem_blockActive b es j).compl.inter
      (measurableSet_le (measurable_pairDist b hN1 hσ0 hσ1 i j) measurable_const)
  have hRm : ∀ i, Measurable (Rf i) := fun i => by
    have e : Rf i = fun u => if i ∈ blockActive b es u then 0 else
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j := funext (fun u => hRf i u)
    rw [e]
    have hQi : ∀ j, MeasurableSet {u : ℝ | j ∉ blockActive b es u ∧
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N} :=
      fun j => (measurableSet_mem_blockActive b es j).compl.inter
        ((MeasurableSet.const _).inter (measurableSet_le (measurable_pairDist b hN1 hσ0 hσ1 i j) measurable_const))
    exact Measurable.ite (measurableSet_mem_blockActive b es i) measurable_const
      (measurable_filter_sum (fun u j => j ∉ blockActive b es u ∧
          ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N)
        hQi (fun j u => physicalPairForce b.δ b.σ (blockPath b u) i j) (fun j => hFm i j))
  have hIM : IntegrableOn Mf (Icc 0 t) :=
    integrableOn_of_meas_bdd hMm hMn hMb t
  have hIR : ∀ i, IntegrableOn (Rf i) (Icc 0 t) := fun i =>
    integrableOn_of_meas_bdd (hRm i) (hRn i) (fun u => hRb i u) t
  have hIC : IntegrableOn (fun _ : ℝ => ((blockActive b es t).card : ℝ) * Cocc) (Icc 0 t) :=
    integrableOn_of_meas_bdd measurable_const (fun _ => mul_nonneg hcard0 hCocc) (fun _ => le_refl _) t
  -- pointwise bounds for the two exterior integrands
  have P1 : ∀ u ∈ Icc 0 t, f1 u ≤ ((blockActive b es t).card : ℝ) * Cocc + Mf u := by
    intro u hu
    have hsum : f1 u ≤ ∑ i ∈ blockActive b es u, (Cocc + ∑ j ∈ Finset.univ.filter (fun j =>
        j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) := by
      rw [hf1 u]
      apply Finset.sum_le_sum
      intro i hi
      exact le_trans (split_outside b.δ b.σ (blockPath b u) (blockActive b es u) i hi
        (stepSide b.tuning N) (groupRadius N) hd) (add_le_add (hfar u hu i) le_rfl)
    have hcardle : ((blockActive b es u).card : ℝ) ≤ ((blockActive b es t).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (blockActive_mono b es hu.2)
    calc f1 u ≤ ∑ i ∈ blockActive b es u, (Cocc + ∑ j ∈ Finset.univ.filter (fun j =>
            j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
            physicalPairForce b.δ b.σ (blockPath b u) i j) := hsum
      _ = ((blockActive b es u).card : ℝ) * Cocc + Mf u := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hMf u]
      _ ≤ ((blockActive b es t).card : ℝ) * Cocc + Mf u := by
          have := mul_le_mul_of_nonneg_right hcardle hCocc
          linarith
  have P2 : ∀ u ∈ Icc 0 t, f2 u ≤ ((blockActive b es t).card : ℝ) * Cocc + Mf u +
      ∑ i ∈ blockActive b es t, Rf i u := by
    intro u hu
    have hper : ∀ i ∈ blockActive b es t,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es t),
          physicalPairForce b.δ b.σ (blockPath b u) i j ≤
        Cocc + ((if i ∈ blockActive b es u then
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
            pairDist (blockPath b u) i j ≤ groupRadius N),
            physicalPairForce b.δ b.σ (blockPath b u) i j else 0) + Rf i u) := by
      intro i hi
      rw [hRf i u]
      refine le_trans (split_outside b.δ b.σ (blockPath b u) (blockActive b es t) i hi
        (stepSide b.tuning N) (groupRadius N) hd) (add_le_add (hfar u hu i) ?_)
      exact near_bound b es hes t u hu.2 i hi (groupRadius N)
    rw [hf2 u]
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hite : ∑ i ∈ blockActive b es t, (if i ∈ blockActive b es u then
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
            pairDist (blockPath b u) i j ≤ groupRadius N),
            physicalPairForce b.δ b.σ (blockPath b u) i j else 0) ≤ Mf u := by
      rw [hMf u]
      exact sum_ite_mem_le _ _ _ (fun i => Finset.sum_nonneg (fun j _ => hFn u _ _))
    linarith
  -- integrals
  have hI1 : ∫ u in Icc 0 t, f1 u ≤ ((blockActive b es t).card : ℝ) * Cocc * t + ∫ u in Icc 0 t, Mf u := by
    have hle : ∫ u in Icc 0 t, f1 u ≤ ∫ u in Icc 0 t, (((blockActive b es t).card : ℝ) * Cocc + Mf u) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => hf1n u)) (hIC.add hIM)
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun u hu => P1 u hu)))
    rw [integral_add hIC hIM, setIntegral_const, Real.volume_real_Icc_of_le ht0, smul_eq_mul] at hle
    linarith
  have hI2 : (∫ u in Icc 0 t, f2 u) ≤ ((blockActive b es t).card : ℝ) * Cocc * t +
      (∫ u in Icc 0 t, Mf u) + ∑ i ∈ blockActive b es t, ∫ u in Icc 0 t, Rf i u := by
    have hsumR : IntegrableOn (fun u => ∑ i ∈ blockActive b es t, Rf i u) (Icc 0 t) :=
      integrableOn_of_meas_bdd (Finset.measurable_sum _ (fun i _ => hRm i))
        (fun u => Finset.sum_nonneg (fun i _ => hRn i u))
        (fun u => sum_le_N_mul _ _ _ (fun i => hRb i u) (mul_nonneg hNpos.le hKK0)) t
    have hle : ∫ u in Icc 0 t, f2 u ≤ ∫ u in Icc 0 t,
        (((blockActive b es t).card : ℝ) * Cocc + Mf u + ∑ i ∈ blockActive b es t, Rf i u) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun u => hf2n u)) ((hIC.add hIM).add hsumR)
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun u hu => P2 u hu)))
    have hA : IntegrableOn (fun u => ((blockActive b es t).card : ℝ) * Cocc + Mf u) (Icc 0 t) :=
      hIC.add hIM
    have hsumEq : (∫ u in Icc 0 t, ∑ i ∈ blockActive b es t, Rf i u) =
        ∑ i ∈ blockActive b es t, ∫ u in Icc 0 t, Rf i u :=
      integral_finsetSum _ (fun i _ => hIR i)
    have e1 : (t - 0) * (((blockActive b es t).card : ℝ) * Cocc) =
        ((blockActive b es t).card : ℝ) * Cocc * t := by ring
    rw [integral_add hA hsumR, integral_add hIC hIM, hsumEq, setIntegral_const,
      Real.volume_real_Icc_of_le ht0, smul_eq_mul, e1] at hle
    exact hle
  have hE : blockExterior b es t = (∫ u in Icc 0 t, f1 u) + ∫ u in Icc 0 t, f2 u := by
    have e1 : (∫ u in Icc 0 t, f1 u) = ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
          physicalPairForce b.δ b.σ (blockPath b u) i j := by
      congr 1
      funext u
      exact hf1 u
    have e2 : (∫ u in Icc 0 t, f2 u) = ∫ u in Icc 0 t, ∑ i ∈ blockActive b es t,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es t),
          physicalPairForce b.δ b.σ (blockPath b u) i j := by
      congr 1
      funext u
      exact hf2 u
    rw [e1, e2]
    rfl
  have hRI : ∀ i, ∫ u in Icc 0 t, Rf i u = regularCrossImpulse b es 0 t i := by
    intro i
    unfold regularCrossImpulse
    congr 1
    funext u
    exact hRf i u
  have hM : mixedImpulse b es t = ∫ u in Icc 0 t, Mf u := by
    unfold mixedImpulse
    congr 1
    funext u
    exact (hMf u).symm
  have hM0 : 0 ≤ ∫ u in Icc 0 t, Mf u := setIntegral_nonneg_of_ae (Filter.Eventually.of_forall hMn)
  -- the crossing constant is nonnegative (its integrals are nonnegative, the window is nonempty)
  have hpos : 0 < (bumpW b.δ N)⁻¹ + t/groupRadius N :=
    add_pos_of_pos_of_nonneg (inv_pos.2 hW) (div_nonneg ht0 hgR.le)
  have hX0 : 0 ≤ C*logScale N^K*(scatterS b.δ N)^2 := by
    have hnn : 0 ≤ ∫ u in Icc 0 t, Rf ⟨0, hN1⟩ u :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (fun u => hRn ⟨0, hN1⟩ u))
    have h0 : ∫ u in Icc 0 t, Rf ⟨0, hN1⟩ u ≤
        C*logScale N^K*(scatterS b.δ N)^2*((bumpW b.δ N)⁻¹+t/groupRadius N) := by
      rw [hRI]
      exact hcross ⟨0, hN1⟩
    have h1 : 0 ≤ C*logScale N^K*(scatterS b.δ N)^2*((bumpW b.δ N)⁻¹+t/groupRadius N) :=
      le_trans hnn h0
    exact (mul_nonneg_iff_of_pos_right hpos).1 h1
  have hRsum : ∑ i ∈ blockActive b es t, ∫ u in Icc 0 t, Rf i u ≤
      ((blockActive b es t).card : ℝ) * blockH N := by
    calc ∑ i ∈ blockActive b es t, ∫ u in Icc 0 t, Rf i u
        = ∑ i ∈ blockActive b es t, regularCrossImpulse b es 0 t i :=
          Finset.sum_congr rfl (fun i _ => hRI i)
      _ ≤ ∑ i ∈ blockActive b es t, (C*logScale N^K*(scatterS b.δ N)^2*
            ((bumpW b.δ N)⁻¹+t/groupRadius N)) := Finset.sum_le_sum (fun i _ => hcross i)
      _ = ((blockActive b es t).card : ℝ) * (C*logScale N^K*(scatterS b.δ N)^2*
            ((bumpW b.δ N)⁻¹+t/groupRadius N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((blockActive b es t).card : ℝ) * (C*logScale N^K*(scatterS b.δ N)^2*
            ((bumpW b.δ N)⁻¹+blockH N/groupRadius N)) := by
          apply mul_le_mul_of_nonneg_left _ hcard0
          apply mul_le_mul_of_nonneg_left _ hX0
          gcongr
      _ ≤ ((blockActive b es t).card : ℝ) * blockH N :=
          mul_le_mul_of_nonneg_left hscale hcard0
  have hct : ((blockActive b es t).card : ℝ) * Cocc * t ≤ ((blockActive b es t).card : ℝ) * Cocc * blockH N :=
    mul_le_mul_of_nonneg_left htH (mul_nonneg hcard0 hCocc)
  have h5 : 0 ≤ Cocc * ∫ u in Icc 0 t, Mf u := mul_nonneg hCocc hM0
  have h6 : 0 ≤ ((blockActive b es t).card : ℝ) * Cocc * blockH N :=
    mul_nonneg (mul_nonneg hcard0 hCocc) hH0
  have h7 : 0 ≤ ((blockActive b es t).card : ℝ) * blockH N := mul_nonneg hcard0 hH0
  rw [hE, hM]
  have expand : (2*Cocc+2)*(((blockActive b es t).card : ℝ) * blockH N + ∫ u in Icc 0 t, Mf u) =
      2*(((blockActive b es t).card : ℝ) * Cocc * blockH N) + 2*(Cocc * ∫ u in Icc 0 t, Mf u) +
        2*(((blockActive b es t).card : ℝ) * blockH N) + 2*∫ u in Icc 0 t, Mf u := by ring
  rw [expand]
  linarith [hI1, hI2, hRsum, hct, h5, h6, h7, hM0]



end RepulsiveChaos
