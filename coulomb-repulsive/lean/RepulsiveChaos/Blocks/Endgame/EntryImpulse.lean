module
public import RepulsiveChaos.Blocks.Entries.Prefix
public import RepulsiveChaos.Blocks.Launch.Forest
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.ImpulseDefs
public import RepulsiveChaos.Blocks.Endgame.Velocity

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical

/-- Reindexing of the active-near pair sum: for a symmetric predicate `P` and a set `A` of labels
disjoint from `G`, the pairs `(i ∈ G, l ∈ A, P i l)` are counted once in each orientation. -/
theorem ec2_reindex {N : ℕ} (F : Fin N → Fin N → ℝ) (hsym : ∀ a b, F a b = F b a)
    (P : Fin N → Fin N → Prop) (hP : ∀ a b, P a b ↔ P b a) (G A : Finset (Fin N))
    (hGA : ∀ i ∈ G, i ∉ A) :
    ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => P i l ∧ l ∈ A), F i l =
      ∑ a ∈ A, ∑ b ∈ G.filter (fun b => b ∉ A ∧ P a b), F a b := by
  rw [Finset.sum_comm' (t' := A) (s' := fun y => G.filter (fun x => x ∉ A ∧ P y x))]
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact hsym b a
  · intro x y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hPxy, hyA⟩
      exact ⟨⟨hx, hGA x hx, (hP x y).1 hPxy⟩, hyA⟩
    · rintro ⟨⟨hx, _, hPyx⟩, hyA⟩
      exact ⟨hx, (hP x y).2 hPyx, hyA⟩

/-- Per-label pointwise split of the external pair sum of `i ∈ G`. -/
theorem ec2_per_label {N : ℕ} (F : Fin N → Fin N → ℝ) (hnn : ∀ a b, 0 ≤ F a b)
    (D : Fin N → Fin N → ℝ) (s gR Cfar : ℝ) (hgR : s ≤ gR) (A : Finset (Fin N))
    (G : Finset (Fin N)) (Sg : Fin N → Fin N → Prop) [DecidableRel Sg]
    (hfar : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ s ≤ D i j), F i j ≤ Cfar)
    (hSg : ∀ i ∈ G, ∀ l ∉ G, ¬ Sg i l) (i : Fin N) (hi : i ∈ G) :
    ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), F i l ≤
      Cfar + (∑ l ∈ Finset.univ.filter (fun l => D i l ≤ gR ∧ l ∈ A), F i l)
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ D i j ≤ gR), F i j := by
  set U := Finset.univ.filter (fun l => l ∉ G) with hU
  rw [← Finset.sum_filter_add_sum_filter_not U (fun l => s ≤ D i l)]
  have hfarpart : ∑ l ∈ U.filter (fun l => s ≤ D i l), F i l ≤ Cfar := by
    refine le_trans ?_ (hfar i)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact ⟨fun h => hl.1 (h ▸ hi), hl.2⟩
    · intro l _ _; exact hnn i l
  rw [← Finset.sum_filter_add_sum_filter_not (U.filter (fun l => ¬ s ≤ D i l)) (fun l => l ∈ A)]
  have hA : ∑ l ∈ (U.filter (fun l => ¬ s ≤ D i l)).filter (fun l => l ∈ A), F i l ≤
      ∑ l ∈ Finset.univ.filter (fun l => D i l ≤ gR ∧ l ∈ A), F i l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl ⊢
      exact ⟨le_of_lt (lt_of_lt_of_le hl.1.2 hgR), hl.2⟩
    · intro l _ _; exact hnn i l
  have hN : ∑ l ∈ (U.filter (fun l => ¬ s ≤ D i l)).filter (fun l => l ∉ A), F i l ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ D i j ≤ gR), F i j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro l hl
      simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl ⊢
      refine ⟨hl.2, hSg i hi l hl.1.1, le_of_lt (lt_of_lt_of_le hl.1.2 hgR)⟩
    · intro l _ _; exact hnn i l
  linarith

/-- Filtering a trace only shrinks its active set. -/
theorem ec2_filter_sub {N : ℕ} (b : PhysicalBlock N) (L : List (GroupEntry N)) (p : GroupEntry N → Bool)
    {x : Fin N} (hx : x ∈ activePrefix b (L.filter p)) : x ∈ activePrefix b L := by
  rw [mem_activePrefix_iff] at hx ⊢
  rcases hx with h | ⟨e, he, hxe⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, (List.mem_filter.1 he).1, hxe⟩

/-- Before `u` the truncated trace has the same active sets (local copy of `blockActive_take`). -/
theorem blockActive_take_ec {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (l : ℕ) (u : ℝ)
    (hd : ∀ e ∈ es.drop l, u < e.time) :
    blockActive b (es.take l) u = blockActive b es u := by
  unfold blockActive
  congr 1
  conv_rhs => rw [← List.take_append_drop l es, List.filter_append]
  have : (es.drop l).filter (fun e => decide (e.time ≤ u)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simpa using hd e he
  rw [this, List.append_nil]

/-- Labels of an entry are inactive strictly before the entry time. -/
theorem ec2_not_active {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hes : EntryTraceValid b es) (e : GroupEntry N) (he : e ∈ es) (u : ℝ) (hu : u < e.time)
    (i : Fin N) (hi : i ∈ e.labels) : i ∉ blockActive b es u := by
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he
  have hspec := hes.1 l hl
  have hdisj : Disjoint (activePrefix b (es.take l)) (es[l]).labels := hspec.2.1
  have hd : ∀ x ∈ es.drop l, u < x.time := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [List.getElem_drop]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simpa using hu
    · have hj' : l + j < es.length := by simp only [List.length_drop] at hj; omega
      have hsort := (hes.1 (l + j) hj').2.2.2.2.1 l (by omega) hl
      exact lt_of_lt_of_le hu hsort
  have hblk : blockActive b es u = blockActive b (es.take l) u :=
    (blockActive_take_ec b es l u hd).symm
  intro hact
  rw [hblk] at hact
  have hsub : i ∈ activePrefix b (es.take l) :=
    ec2_filter_sub b (es.take l) (fun e => decide (e.time ≤ u)) hact
  exact Finset.disjoint_left.1 hdisj hsub hi

/-- The flow is continuous in time (constant when the initial configuration is not good). -/
theorem ec2_flow_cont {N : ℕ} (δ σ : ℝ) (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) (Z : Config N) :
    Continuous (fun t => particleFlow δ σ t Z) := by
  by_cases hZ : Z ∈ goodInitial δ σ
  · have hpath := (particleFlow_facts (δ := δ) hN hσ hσ').2.1 Z hZ
    exact continuous_iff_continuousAt.2 fun u => (hpath.2.2 u).continuousAt
  · have h : (fun t => particleFlow δ σ t Z) = fun _ => Z := by
      funext t
      simp [particleFlow, hZ]
    rw [h]
    exact continuous_const

theorem ec2_pairDist_symm {N : ℕ} (Y : Config N) (a b : Fin N) : pairDist Y a b = pairDist Y b a := by
  unfold pairDist
  rw [norm_sub_rev]

/-- Uniform bound on the pair force. -/
theorem ec2_pair_bound {N : ℕ} (δ σ : ℝ) (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) (Y : Config N)
    (i j : Fin N) : physicalPairForce δ σ Y i j ≤ (coreRadius δ N)^(-2:ℝ) := by
  have hε := coreRadius_pos hN δ
  have hK := (coreForce_bound hε hσ hσ').2
  unfold physicalPairForce charge
  have hc : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  calc (N:ℝ)⁻¹ * ‖coreForce (coreRadius δ N) σ ((Y i).1 - (Y j).1)‖
      ≤ 1 * (coreRadius δ N)^(-2:ℝ) :=
        mul_le_mul hc (hK _) (norm_nonneg _) zero_le_one
    _ = (coreRadius δ N)^(-2:ℝ) := one_mul _

/-- Bounded double sums of nonnegative terms. -/
theorem ec2_sum2_bound {N : ℕ} (S : Finset (Fin N)) (T : Fin N → Finset (Fin N))
    (f : Fin N → Fin N → ℝ) (B : ℝ) (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ B) (hB : 0 ≤ B) :
    ∑ a ∈ S, ∑ b ∈ T a, f a b ≤ (N:ℝ) * ((N:ℝ) * B) := by
  have hcard : ∀ a, ((T a).card : ℝ) ≤ N := fun a => by
    exact_mod_cast (Finset.card_le_univ (T a)).trans (by simp)
  have h1 : ∀ a ∈ S, ∑ b ∈ T a, f a b ≤ (N:ℝ) * B := fun a _ => by
    calc ∑ b ∈ T a, f a b ≤ ∑ b ∈ T a, B := Finset.sum_le_sum fun b _ => (hf a b).2
      _ = ((T a).card : ℝ) * B := by simp
      _ ≤ (N:ℝ) * B := mul_le_mul_of_nonneg_right (hcard a) hB
  have hS : ((S.card : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  calc ∑ a ∈ S, ∑ b ∈ T a, f a b ≤ ∑ a ∈ S, (N:ℝ) * B := Finset.sum_le_sum h1
    _ = (S.card : ℝ) * ((N:ℝ) * B) := by simp
    _ ≤ (N:ℝ) * ((N:ℝ) * B) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by positivity) hB)

/-- Measurability of the mixed integrand, with the active set moving in time. -/
theorem ec2_meas_mixed {N : ℕ} (A : ℝ → Finset (Fin N)) (hA : ∀ i, MeasurableSet {u | i ∈ A u})
    (G : Finset (Fin N)) (P : Fin N → Fin N → ℝ → Prop) (hP : ∀ a b, MeasurableSet {u | P a b u})
    (F : Fin N → Fin N → ℝ → ℝ) (hF : ∀ a b, Measurable (F a b)) :
    Measurable (fun u => ∑ a ∈ A u, ∑ b ∈ G.filter (fun b => b ∉ A u ∧ P a b u), F a b u) := by
  have h1 : ∀ u a, ∑ b ∈ G.filter (fun b => b ∉ A u ∧ P a b u), F a b u
      = ∑ b, if (b ∈ G ∧ b ∉ A u ∧ P a b u) then F a b u else 0 := by
    intro u a
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp [Finset.mem_filter]
  have hsA : ∀ (t : Finset (Fin N)) (f : Fin N → ℝ), ∑ a ∈ t, f a = ∑ a, if a ∈ t then f a else 0 := by
    intro t f
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : ∀ u, ∑ a ∈ A u, ∑ b ∈ G.filter (fun b => b ∉ A u ∧ P a b u), F a b u
      = ∑ a, if a ∈ A u then ∑ b, (if (b ∈ G ∧ b ∉ A u ∧ P a b u) then F a b u else 0) else 0 := by
    intro u
    rw [hsA (A u)]
    exact Finset.sum_congr rfl (fun a _ => by simp only [h1 u a])
  have h3 : Measurable (fun u => ∑ a, if a ∈ A u then
      ∑ b, (if (b ∈ G ∧ b ∉ A u ∧ P a b u) then F a b u else 0) else 0) := by
    refine Finset.measurable_sum _ (fun a _ => ?_)
    refine Measurable.ite (hA a) (Finset.measurable_sum _ (fun b _ => ?_)) measurable_const
    refine Measurable.ite ?_ (hF a b) measurable_const
    exact (MeasurableSet.const (b ∈ G)).inter (((hA b).compl).inter (hP a b))
  have hfun : (fun u => ∑ a ∈ A u, ∑ b ∈ G.filter (fun b => b ∉ A u ∧ P a b u), F a b u)
      = fun u => ∑ a, if a ∈ A u then ∑ b, (if (b ∈ G ∧ b ∉ A u ∧ P a b u) then F a b u else 0) else 0 :=
    funext h2
  rw [hfun]
  exact h3

/-- Measurability of one regular-cross integrand (the indicator of activity times a filtered sum). -/
theorem ec2_meas_ite {N : ℕ} (A : ℝ → Finset (Fin N)) (hA : ∀ i, MeasurableSet {u | i ∈ A u})
    (Q : Fin N → Fin N → ℝ → Prop) [DQ : ∀ i j u, Decidable (Q i j u)]
    (hQ : ∀ i j, MeasurableSet {u | Q i j u})
    (F : Fin N → Fin N → ℝ → ℝ) (hF : ∀ a b, Measurable (F a b)) (i : Fin N) :
    Measurable (fun u => if i ∈ A u then (0:ℝ)
      else ∑ j ∈ Finset.univ.filter (fun j => j ∉ A u ∧ Q i j u), F i j u) := by
  have hsum : (fun u => ∑ j ∈ Finset.univ.filter (fun j => j ∉ A u ∧ Q i j u), F i j u)
      = fun u => ∑ j, if (j ∉ A u ∧ Q i j u) then F i j u else 0 :=
    funext fun u => Finset.sum_filter _ _
  refine Measurable.ite (hA i) measurable_const ?_
  rw [hsum]
  refine Finset.measurable_sum _ (fun j _ => ?_)
  refine Measurable.ite ?_ (hF i j) measurable_const
  exact ((hA j).compl).inter (hQ i j)

/-- A sum over one label of a nonnegative bounded family is at most `N B`. -/
theorem ec2_sum1_bound {N : ℕ} (T : Finset (Fin N)) (f : Fin N → ℝ) (B : ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ B) (hB : 0 ≤ B) : ∑ j ∈ T, f j ≤ (N:ℝ) * B := by
  have hcard : ((T.card : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ T).trans (by simp)
  calc ∑ j ∈ T, f j ≤ ∑ j ∈ T, B := Finset.sum_le_sum fun j _ => (hf j).2
    _ = (T.card : ℝ) * B := by simp
    _ ≤ (N:ℝ) * B := mul_le_mul_of_nonneg_right hcard hB

/-- Integrability on a bounded interval of a measurable function bounded everywhere. -/
theorem ec2_integrable {f : ℝ → ℝ} (hf : Measurable f) (M T : ℝ) (hM : ∀ u, ‖f u‖ ≤ M) :
    IntegrableOn f (Ico 0 T) := by
  refine IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable M (ae_of_all _ fun u => hM u)

/-- Pointwise bound of the external sum for a fixed time (`Y` the configuration at that time). -/
theorem ec2_pointwise_all {N : ℕ} (δ σ : ℝ) (Y : Config N) (A G : Finset (Fin N))
    (Sg : Fin N → Fin N → Prop) [DecidableRel Sg] (s gR Cfar : ℝ) (hgR : s ≤ gR)
    (hfar : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ s ≤ pairDist Y i j),
      physicalPairForce δ σ Y i j ≤ Cfar)
    (hGA : ∀ i ∈ G, i ∉ A) (hSg : ∀ i ∈ G, ∀ l ∉ G, ¬ Sg i l) :
    ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ Y i l
      ≤ (G.card:ℝ) * Cfar + ∑ a ∈ A, ∑ b ∈ G.filter (fun b => b ∉ A ∧ pairDist Y a b ≤ gR),
          physicalPairForce δ σ Y a b
        + ∑ i ∈ G, (if i ∈ A then (0:ℝ) else
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ pairDist Y i j ≤ gR),
              physicalPairForce δ σ Y i j) := by
  have hper : ∀ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ Y i l
      ≤ Cfar + (∑ l ∈ Finset.univ.filter (fun l => pairDist Y i l ≤ gR ∧ l ∈ A),
          physicalPairForce δ σ Y i l)
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ pairDist Y i j ≤ gR),
          physicalPairForce δ σ Y i j := fun i hi =>
    ec2_per_label (fun a b => physicalPairForce δ σ Y a b) (fun a b => ec_pair_nonneg δ σ Y a b)
      (fun a b => pairDist Y a b) s gR Cfar hgR A G Sg hfar hSg i hi
  have hX : ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => pairDist Y i l ≤ gR ∧ l ∈ A),
      physicalPairForce δ σ Y i l
      = ∑ a ∈ A, ∑ b ∈ G.filter (fun b => b ∉ A ∧ pairDist Y a b ≤ gR), physicalPairForce δ σ Y a b :=
    ec2_reindex (fun a b => physicalPairForce δ σ Y a b) (fun a b => ec_pair_symm δ σ Y a b)
      (fun a b => pairDist Y a b ≤ gR) (fun a b => by simp only [ec2_pairDist_symm Y a b]) G A hGA
  have hsplit : ∑ i ∈ G, (Cfar + (∑ l ∈ Finset.univ.filter (fun l => pairDist Y i l ≤ gR ∧ l ∈ A),
          physicalPairForce δ σ Y i l)
        + ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ pairDist Y i j ≤ gR),
          physicalPairForce δ σ Y i j)
      = (G.card:ℝ) * Cfar
        + ∑ i ∈ G, (∑ l ∈ Finset.univ.filter (fun l => pairDist Y i l ≤ gR ∧ l ∈ A),
          physicalPairForce δ σ Y i l)
        + ∑ i ∈ G, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ pairDist Y i j ≤ gR),
          physicalPairForce δ σ Y i j := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hite : ∑ i ∈ G, (if i ∈ A then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ pairDist Y i j ≤ gR),
        physicalPairForce δ σ Y i j)
      = ∑ i ∈ G, ∑ j ∈ Finset.univ.filter (fun j => j ∉ A ∧ ¬ Sg i j ∧ pairDist Y i j ≤ gR),
          physicalPairForce δ σ Y i j :=
    Finset.sum_congr rfl fun i hi => if_neg (hGA i hi)
  have hsum := Finset.sum_le_sum hper
  linarith

/-- (EC2) External impulse on a regular entering group (deterministic given RC6 and the far row): for an entry `e` of a valid trace with `e.time ≤ t`, `G = e.labels` (`|G| ≤ m₀` for `G ∩ initialBlockSet = ∅`),
`∫_0^{e.time} ∑_{i ∈ G} ∑_{l ∉ G} F_il ≤ m₀ Cfar H + ∫_0^{e.time} ∑_{i ∈ active} ∑_{l ∈ G, l ∉ active, ‖X_i - X_l‖ ≤ gR} F_il + m₀ C L^K s²(W⁻¹ + H/gR)`.
Added edge hypotheses `0 < σ < 1` (needed for the bounds on the core force; the frozen `velocity_entry_charge` provides them). -/
theorem entering_group_external_impulse {N : ℕ} (δ σ Cfar C Cocc : ℝ) (K : ℕ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (e : GroupEntry N) (he : e ∈ es)
    (hδ : b.δ = δ ∧ b.σ = σ) (hσ : 0 < σ) (hσ' : σ < 1)
    (hfar : ∀ u ∈ Icc 0 e.time, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfar)
    (hcross : ∀ i, regularCrossImpulse b es 0 e.time i ≤ C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+e.time/groupRadius N))
    (hd : stepSide b.tuning N ≤ groupRadius N) (hH : e.time ≤ blockH N) :
    (∫ u in Icc 0 e.time, ∑ i ∈ e.labels, ∑ l ∈ Finset.univ.filter (fun l => l ∉ e.labels), physicalPairForce δ σ (blockPath b u) i l) ≤
      (e.labels.card:ℝ)*Cfar*blockH N +
      (∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
        physicalPairForce δ σ (blockPath b u) i l) +
      (e.labels.card:ℝ)*C*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+blockH N/groupRadius N) := by
  obtain ⟨rfl, rfl⟩ := hδ
  obtain ⟨l0, hl0, hel⟩ := List.mem_iff_getElem.1 he
  have hT : e.time ∈ Icc 0 b.len := by rw [← hel]; exact (hes.1 l0 hl0).1
  have hT0 : 0 ≤ e.time := hT.1
  have hlab : e.labels = launchGroup b.δ (blockInitial b) (causeLabel e.cause) := by
    rw [← hel]; exact (hes.1 l0 hl0).2.2.1
  have hmemG : ∀ i, i ∈ e.labels ↔ sameLaunchGroup b.δ (blockInitial b) (causeLabel e.cause) i := by
    intro i; rw [hlab]; simp [launchGroup]
  have hcG : causeLabel e.cause ∈ e.labels := (hmemG _).2 (Relation.ReflTransGen.refl)
  have hN1 : 1 ≤ N := (causeLabel e.cause).pos
  have hSg : ∀ i ∈ e.labels, ∀ l ∉ e.labels, ¬ sameLaunchGroup b.δ (blockInitial b) i l := by
    intro i hi l hl hil
    exact hl ((hmemG l).2 (Relation.ReflTransGen.trans ((hmemG i).1 hi) hil))
  have hCf0 : 0 ≤ Cfar := le_trans (Finset.sum_nonneg fun j _ => ec_pair_nonneg _ _ _ _ _)
    (hfar 0 ⟨le_refl 0, hT0⟩ (causeLabel e.cause))
  have hγ : Continuous (blockPath b) :=
    (ec2_flow_cont b.δ b.σ hN1 hσ hσ' b.initial).comp (continuous_const.add continuous_id)
  have hK : Continuous (coreForce (coreRadius b.δ N) b.σ) :=
    (coreForce_bound (coreRadius_pos hN1 b.δ) hσ hσ').1
  -- pointwise bound on [0, e.time)
  have hpt : ∀ u ∈ Ico 0 e.time,
      ∑ i ∈ e.labels, ∑ l ∈ Finset.univ.filter (fun l => l ∉ e.labels), physicalPairForce b.δ b.σ (blockPath b u) i l
      ≤ (e.labels.card:ℝ)*Cfar + (∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i l)
        + ∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
              physicalPairForce b.δ b.σ (blockPath b u) i j) := by
    intro u hu
    have hfu : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce b.δ b.σ (blockPath b u) i j ≤ Cfar :=
      fun i => hfar u ⟨hu.1, le_of_lt hu.2⟩ i
    exact ec2_pointwise_all b.δ b.σ (blockPath b u) (blockActive b es u) e.labels
      (fun i j => sameLaunchGroup b.δ (blockInitial b) i j) (stepSide b.tuning N) (groupRadius N) Cfar hd hfu
      (fun i hi => ec2_not_active b es hes e he u hu.2 i hi) hSg
  -- integrability and bounds
  have hcontL : Continuous (fun u => ∑ i ∈ e.labels, ∑ l ∈ Finset.univ.filter (fun l => l ∉ e.labels),
      physicalPairForce b.δ b.σ (blockPath b u) i l) :=
    ec_E_cont b.δ b.σ hK (blockPath b) hγ e.labels
  have hint_L : IntegrableOn (fun u => ∑ i ∈ e.labels, ∑ l ∈ Finset.univ.filter (fun l => l ∉ e.labels),
      physicalPairForce b.δ b.σ (blockPath b u) i l) (Ico 0 e.time) :=
    (hcontL.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hB0 : 0 ≤ (coreRadius b.δ N)^(-2:ℝ) := Real.rpow_nonneg (coreRadius_pos hN1 b.δ).le _
  have hF_nn : ∀ u i j, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i j :=
    fun u i j => ec_pair_nonneg _ _ _ _ _
  have hF_le : ∀ u i j, physicalPairForce b.δ b.σ (blockPath b u) i j ≤ (coreRadius b.δ N)^(-2:ℝ) :=
    fun u i j => ec2_pair_bound b.δ b.σ hN1 hσ hσ' (blockPath b u) i j
  have hcontD : ∀ a l, Continuous (fun u => pairDist (blockPath b u) a l) := by
    intro a l
    unfold pairDist
    exact continuous_norm.comp ((continuous_fst.comp ((continuous_apply a).comp hγ)).sub
      (continuous_fst.comp ((continuous_apply l).comp hγ)))
  have hFmeas : ∀ a l, Measurable (fun u => physicalPairForce b.δ b.σ (blockPath b u) a l) :=
    fun a l => (ec_pair_cont b.δ b.σ hK (blockPath b) hγ a l).measurable
  -- mixed integrand
  have hmixM : Measurable (fun u => ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter
      (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i l) :=
    ec2_meas_mixed (fun u => blockActive b es u) (fun i => measurableSet_mem_blockActive b es i)
      e.labels (fun a l u => pairDist (blockPath b u) a l ≤ groupRadius N)
      (fun a l => measurableSet_le (hcontD a l).measurable measurable_const)
      (fun a l u => physicalPairForce b.δ b.σ (blockPath b u) a l) hFmeas
  have hmixB : ∀ u, ‖∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter
      (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i l‖ ≤ (N:ℝ) * ((N:ℝ) * (coreRadius b.δ N)^(-2:ℝ)) := by
    intro u
    have hnn : 0 ≤ ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter
        (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i l :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hF_nn u i l
    rw [Real.norm_of_nonneg hnn]
    exact ec2_sum2_bound _ _ (fun a l => physicalPairForce b.δ b.σ (blockPath b u) a l)
      _ (fun a l => ⟨hF_nn u a l, hF_le u a l⟩) hB0
  have hint_M := ec2_integrable hmixM _ (e.time) hmixB
  -- regular cross integrands
  have hite_meas : ∀ i, Measurable (fun u => if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    fun i => ec2_meas_ite (fun u => blockActive b es u) (fun i => measurableSet_mem_blockActive b es i)
      (fun i j u => ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N)
      (fun i j => (MeasurableSet.const _).inter (measurableSet_le (hcontD i j).measurable measurable_const))
      (fun a l u => physicalPairForce b.δ b.σ (blockPath b u) a l) hFmeas i
  have hite_bd : ∀ i u, 0 ≤ (if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) ∧
      (if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) ≤ (N:ℝ) * (coreRadius b.δ N)^(-2:ℝ) := by
    intro i u
    have hNB : 0 ≤ (N:ℝ) * (coreRadius b.δ N)^(-2:ℝ) := mul_nonneg (Nat.cast_nonneg _) hB0
    split_ifs with h
    · exact ⟨le_refl 0, hNB⟩
    · exact ⟨Finset.sum_nonneg fun j _ => hF_nn u i j,
        ec2_sum1_bound _ (fun j => physicalPairForce b.δ b.σ (blockPath b u) i j)
          _ (fun j => ⟨hF_nn u i j, hF_le u i j⟩) hB0⟩
  have hRC_meas : Measurable (fun u => ∑ i ∈ e.labels, if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    Finset.measurable_sum _ (fun i _ => hite_meas i)
  have hRC_bd : ∀ u, ‖∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j)‖ ≤ (N:ℝ) * ((N:ℝ) * (coreRadius b.δ N)^(-2:ℝ)) := by
    intro u
    have hnn : 0 ≤ ∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
          physicalPairForce b.δ b.σ (blockPath b u) i j) :=
      Finset.sum_nonneg fun i _ => (hite_bd i u).1
    rw [Real.norm_of_nonneg hnn]
    exact ec2_sum1_bound _ (fun i => if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j) _ (fun i => hite_bd i u) (mul_nonneg (Nat.cast_nonneg _) hB0)
  -- regular-cross integrals
  have hreg_nn : ∀ i, 0 ≤ regularCrossImpulse b es 0 e.time i := fun i => by
    unfold regularCrossImpulse
    exact setIntegral_nonneg measurableSet_Icc (fun u _ => by
      split_ifs
      · exact le_refl 0
      · exact Finset.sum_nonneg fun j _ => hF_nn u i j)
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hWpos : 0 < bumpW b.δ N := by
    unfold bumpW; exact Real.rpow_pos_of_pos (by linarith) _
  have hgR0 : 0 ≤ groupRadius N := by
    unfold groupRadius logScale spacingD
    exact mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hXpos : 0 < (bumpW b.δ N)⁻¹ + e.time / groupRadius N := by
    have h1 := div_nonneg hT0 hgR0
    have h2 := inv_pos.2 hWpos
    linarith
  have hK0 : 0 ≤ C*logScale N^K*(scatterS b.δ N)^2 := by
    have h3 : 0 ≤ (C*logScale N^K*(scatterS b.δ N)^2) * ((bumpW b.δ N)⁻¹+e.time/groupRadius N) :=
      le_trans (hreg_nn (causeLabel e.cause)) (hcross _)
    exact (mul_nonneg_iff_of_pos_right hXpos).1 h3
  have hRC_int : ∫ u in Ico 0 e.time, ∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j)
      = ∑ i ∈ e.labels, regularCrossImpulse b es 0 e.time i := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      unfold regularCrossImpulse
      rw [integral_Icc_eq_integral_Ico]
    · intro i _
      exact ec2_integrable (hite_meas i) _ e.time (fun u => by
        rw [Real.norm_of_nonneg (hite_bd i u).1]; exact (hite_bd i u).2)
  have hregsum : ∑ i ∈ e.labels, regularCrossImpulse b es 0 e.time i
      ≤ (e.labels.card:ℝ) * ((C*logScale N^K*(scatterS b.δ N)^2) *
          ((bumpW b.δ N)⁻¹+e.time/groupRadius N)) := by
    calc ∑ i ∈ e.labels, regularCrossImpulse b es 0 e.time i
        ≤ ∑ i ∈ e.labels, ((C*logScale N^K*(scatterS b.δ N)^2) *
            ((bumpW b.δ N)⁻¹+e.time/groupRadius N)) := Finset.sum_le_sum fun i _ => hcross i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hXle : (bumpW b.δ N)⁻¹+e.time/groupRadius N ≤ (bumpW b.δ N)⁻¹+blockH N/groupRadius N :=
    add_le_add (le_refl _) (div_le_div_of_nonneg_right hH hgR0)
  have hmono : (e.labels.card:ℝ) * ((C*logScale N^K*(scatterS b.δ N)^2) *
      ((bumpW b.δ N)⁻¹+e.time/groupRadius N)) ≤ (e.labels.card:ℝ) * ((C*logScale N^K*(scatterS b.δ N)^2) *
      ((bumpW b.δ N)⁻¹+blockH N/groupRadius N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXle hK0) (Nat.cast_nonneg _)
  have hint_RC := ec2_integrable hRC_meas _ e.time hRC_bd
  have hCf0' : 0 ≤ (e.labels.card:ℝ) * Cfar := mul_nonneg (Nat.cast_nonneg _) hCf0
  have hconst_int : IntegrableOn (fun _ : ℝ => (e.labels.card:ℝ) * Cfar) (Ico 0 e.time) :=
    (continuous_const.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hLchain : ∫ u in Ico 0 e.time, ∑ i ∈ e.labels, ∑ l ∈ Finset.univ.filter (fun l => l ∉ e.labels), physicalPairForce b.δ b.σ (blockPath b u) i l
      ≤ ∫ u in Ico 0 e.time, (((e.labels.card:ℝ) * Cfar + (∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l))
          + ∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
              physicalPairForce b.δ b.σ (blockPath b u) i j)) :=
    setIntegral_mono_on hint_L ((hconst_int.add hint_M).add hint_RC) measurableSet_Ico
      (fun u hu => by
        have := hpt u hu
        linarith)
  have hsplit_int : ∫ u in Ico 0 e.time, (((e.labels.card:ℝ) * Cfar + (∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l))
          + ∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
              physicalPairForce b.δ b.σ (blockPath b u) i j))
      = (∫ u in Ico 0 e.time, (e.labels.card:ℝ) * Cfar)
        + (∫ u in Ico 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l)
        + ∫ u in Ico 0 e.time, ∑ i ∈ e.labels, (if i ∈ blockActive b es u then (0:ℝ) else
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
              physicalPairForce b.δ b.σ (blockPath b u) i j) := by
    have hfg : IntegrableOn (fun u => (e.labels.card:ℝ) * Cfar + (∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l)) (Ico 0 e.time) :=
      hconst_int.add hint_M
    rw [integral_add (f := fun u => (e.labels.card:ℝ) * Cfar + (∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l)) hfg hint_RC]
    rw [integral_add (f := fun _ => (e.labels.card:ℝ) * Cfar) hconst_int hint_M]
  have hconst_val : ∫ u in Ico 0 e.time, (e.labels.card:ℝ) * Cfar = e.time * ((e.labels.card:ℝ) * Cfar) := by
    rw [setIntegral_const]
    simp [Real.volume_Ico, hT0]
  have hcf : e.time * ((e.labels.card:ℝ) * Cfar) ≤ blockH N * ((e.labels.card:ℝ) * Cfar) :=
    mul_le_mul_of_nonneg_right hH hCf0'
  rw [integral_Icc_eq_integral_Ico]
  have hcast : (e.labels.card:ℝ) * C * logScale N^K * (scatterS b.δ N)^2 * ((bumpW b.δ N)⁻¹+blockH N/groupRadius N)
      = (e.labels.card:ℝ) * ((C*logScale N^K*(scatterS b.δ N)^2) * ((bumpW b.δ N)⁻¹+blockH N/groupRadius N)) := by
    ring
  have hcfH : (e.labels.card:ℝ)*Cfar*blockH N = blockH N * ((e.labels.card:ℝ) * Cfar) := by ring
  rw [integral_Icc_eq_integral_Ico] at *
  linarith [hLchain, hsplit_int, hconst_val, hcf, hregsum, hmono, hRC_int, hcast, hcfH]

end RepulsiveChaos
