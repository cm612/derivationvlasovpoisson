module
public import RepulsiveChaos.Blocks.Bumps.Count
public import RepulsiveChaos.Blocks.Endgame.EntryImpulse

/-! # Part BE, velocity entries: `velocity_count_bound` (BE2).
The label sets of distinct trace entries are disjoint, so the charges of the velocity entries up to `t`
add up to at most the integral of the mixed integrand over `[0,t]`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- The label sets of the entries of a trace are pairwise disjoint. -/
theorem trace_labels_pairwise {b : PhysicalBlock N} {es : List (GroupEntry N)} (hes : EntryTraceValid b es) :
    (es.map GroupEntry.labels).Pairwise Disjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < es.length := by simpa using hi
  have hj' : j < es.length := by simpa using hj
  simp only [List.getElem_map]
  have hmem : es[i] ∈ es.take j := by
    refine List.mem_take_iff_getElem.2 ⟨i, by simp; omega, ?_⟩
    simp
  have hsub : es[i].labels ⊆ activePrefix b (es.take j) := fun x hx =>
    (mem_activePrefix_iff b (es.take j) x).2 (Or.inr ⟨es[i], hmem, hx⟩)
  exact Disjoint.mono_left hsub (trace_disjoint hes j hj')

/-- Sum over the labels of a list of entries with pairwise disjoint label sets. -/
theorem labels_sum_le (f : Fin N → ℝ) (hf : ∀ x, 0 ≤ f x) (p : GroupEntry N → Prop) [DecidablePred p] :
    ∀ (L : List (GroupEntry N)) (T : Finset (Fin N)), (L.map GroupEntry.labels).Pairwise Disjoint →
      (∀ e ∈ L, e.labels ⊆ T) →
      (L.map (fun e => if p e then ∑ x ∈ e.labels, f x else 0)).sum ≤ ∑ x ∈ T, f x := by
  intro L
  induction L with
  | nil =>
    intro T _ _
    simpa using Finset.sum_nonneg (fun x _ => hf x)
  | cons e L ih =>
    intro T hP hT
    rw [List.map_cons, List.pairwise_cons] at hP
    have hsub : e.labels ⊆ T := hT e List.mem_cons_self
    have h1 := ih (T \ e.labels) hP.2 (fun e' he' x hx => by
      rw [Finset.mem_sdiff]
      refine ⟨hT e' (List.mem_cons_of_mem _ he') hx, fun hxe => ?_⟩
      exact Finset.disjoint_left.1 (hP.1 _ (List.mem_map_of_mem he')) hxe hx)
    have h2 := Finset.sum_sdiff hsub (f := f)
    have h3 : (if p e then ∑ x ∈ e.labels, f x else 0) ≤ ∑ x ∈ e.labels, f x := by
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg (fun x _ => hf x)
    rw [List.map_cons, List.sum_cons]
    linarith

/-- A finite sum inside a list sum can be moved outside. -/
theorem list_sum_finset_swap {ι α : Type*} (S : Finset ι) (L : List α) (p : α → Prop) [DecidablePred p]
    (X : ι → α → ℝ) :
    (L.map (fun e => if p e then ∑ a ∈ S, X a e else 0)).sum =
      ∑ a ∈ S, (L.map (fun e => if p e then X a e else 0)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases h : p e
    · simp [h, ih, Finset.sum_add_distrib]
    · simp [h, ih]

/-- Integrability of a finite list sum of integrable functions. -/
theorem integrableOn_list_sum {α : Type*} (s : Set ℝ) (L : List α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ L, IntegrableOn (f a) s) :
    IntegrableOn (fun u => (L.map (fun a => f a u)).sum) s := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)))

/-- The integral of a finite list sum is the list sum of the integrals. -/
theorem integral_list_sum_eq {α : Type*} (s : Set ℝ) (L : List α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ L, IntegrableOn (f a) s) :
    ∫ u in s, (L.map (fun a => f a u)).sum = (L.map (fun a => ∫ u in s, f a u)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hr : ∀ b ∈ L, IntegrableOn (f b) s := fun b hb => hf b (List.mem_cons_of_mem _ hb)
    rw [integral_add (hf a List.mem_cons_self) (integrableOn_list_sum s L f hr), ih hr]

/-- Integrand of `mixedImpulse` restricted to the labels in `L`. -/
noncomputable def mixedIntegrandOn {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (L : Finset (Fin N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ l ∈ L.filter (fun l => l ∉ blockActive b es u ∧
    pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l

/-- The restricted integrand as a sum over all labels with an indicator. -/
theorem mixedIntegrandOn_eq {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (L : Finset (Fin N)) (u : ℝ) :
    mixedIntegrandOn b es L u = ∑ i ∈ blockActive b es u, ∑ l ∈ L,
      (if l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N then
        physicalPairForce b.δ b.σ (blockPath b u) i l else 0) := by
  unfold mixedIntegrandOn
  simp only [Finset.sum_filter]

theorem mixedIntegrandOn_nonneg {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (L : Finset (Fin N)) (u : ℝ) : 0 ≤ mixedIntegrandOn b es L u :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => by
    unfold physicalPairForce charge
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (norm_nonneg _)))

/-- Velocity entries of a trace up to time `t`. -/
noncomputable def velocityEntries (es : List (GroupEntry N)) (t : ℝ) : List (GroupEntry N) :=
  es.filter (fun e => decide (e.time ≤ t ∧ ∃ j, e.cause = EntryCause.velocity j))

theorem velocityCount_eq_length (es : List (GroupEntry N)) (t : ℝ) :
    velocityCount es t = (velocityEntries es t).length := rfl

theorem mem_velocityEntries {es : List (GroupEntry N)} {t : ℝ} {e : GroupEntry N} :
    e ∈ velocityEntries es t ↔ e ∈ es ∧ e.time ≤ t ∧ ∃ j, e.cause = EntryCause.velocity j := by
  unfold velocityEntries
  simp only [List.mem_filter, decide_eq_true_eq]

theorem coreRadius_pos' (δ : ℝ) (hN : 1 ≤ N) : 0 < coreRadius δ N := by
  have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold coreRadius
  exact Real.rpow_pos_of_pos this _

/-- Pointwise bound of the mixed integrand (`N ≥ 1`, `0 < σ < 1`). -/
theorem mixedIntegrandOn_bound (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (es : List (GroupEntry N)) (L : Finset (Fin N)) (u : ℝ) :
    mixedIntegrandOn b es L u ≤ (N:ℝ) * ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ))) := by
  have hε := coreRadius_pos' b.δ hN
  have hB : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Real.rpow_nonneg hε.le _)
  unfold mixedIntegrandOn
  exact ec2_sum2_bound (blockActive b es u)
    (fun i => L.filter (fun l => l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N))
    (fun i l => physicalPairForce b.δ b.σ (blockPath b u) i l)
    _ (fun i l => physicalPairForce_le b.δ b.σ hε hσ hσ' (blockPath b u) i l) hB

/-- Measurability of the restricted mixed integrand in time. -/
theorem mixedIntegrandOn_meas (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (es : List (GroupEntry N)) (L : Finset (Fin N)) :
    Measurable (mixedIntegrandOn b es L) :=
  ec2_meas_mixed (blockActive b es) (measurableSet_mem_blockActive b es) L
    (fun a l u => pairDist (blockPath b u) a l ≤ groupRadius N)
    (fun a l => measurableSet_le (measurable_pairDist b hN hσ hσ' a l) measurable_const)
    (fun a l u => physicalPairForce b.δ b.σ (blockPath b u) a l)
    (fun a l => physicalPairForce_measurable b hN hσ hσ' a l)

/-- An interval integral of the restricted integrand is an integral over `[0,t]` of its indicator. -/
theorem integral_Icc_eq_indicator (G : ℝ → ℝ) (c t : ℝ) (hc : c ≤ t) :
    ∫ u in Icc 0 c, G u = ∫ u in Icc 0 t, (Icc 0 c).indicator G u := by
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 (Icc_subset_Icc le_rfl hc)]

/-- Pointwise: the list of indicators of the velocity labels is at most the full mixed integrand. -/
theorem indicator_list_le (b : PhysicalBlock N) (es : List (GroupEntry N)) (V : List (GroupEntry N))
    (hV : (V.map GroupEntry.labels).Pairwise Disjoint) (u : ℝ) (hu : 0 ≤ u) :
    (V.map (fun e => (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u)).sum ≤
      mixedIntegrandOn b es (Finset.univ : Finset (Fin N)) u := by
  have hrw : ∀ e : GroupEntry N, (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u =
      if u ≤ e.time then ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels,
        (if l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N then
          physicalPairForce b.δ b.σ (blockPath b u) i l else 0) else 0 := by
    intro e
    by_cases h : u ≤ e.time
    · rw [Set.indicator_of_mem (show u ∈ Icc 0 e.time from ⟨hu, h⟩), mixedIntegrandOn_eq]
      simp only [h, ↓reduceIte]
    · have hn : u ∉ Icc 0 e.time := fun hm => h hm.2
      rw [Set.indicator_of_notMem hn]
      simp only [h, ↓reduceIte]
  simp only [hrw]
  rw [mixedIntegrandOn_eq, list_sum_finset_swap (p := fun e : GroupEntry N => u ≤ e.time)]
  apply Finset.sum_le_sum
  intro i _
  refine labels_sum_le
    (fun l => if l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N then
      physicalPairForce b.δ b.σ (blockPath b u) i l else 0)
    (fun l => by
      split_ifs
      · exact physicalPairForce_nonneg _ _ _ _ _
      · exact le_rfl)
    (fun e => u ≤ e.time) V (Finset.univ : Finset (Fin N)) hV (fun e _ => Finset.subset_univ _)

/-- BE2: velocity entries are paid by the mixed impulse. -/
theorem velocity_count_bound {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (t Cext : ℝ) (hext : 0 < Cext)
    (hcharge : ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
        blockH N ≤ Cext*(∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
            physicalPairForce b.δ b.σ (blockPath b u) i l)) :
    (velocityCount es t:ℝ)*blockH N ≤ Cext*mixedImpulse b es t := by
  have hmixeq : mixedImpulse b es t = ∫ u in Icc 0 t, mixedIntegrandOn b es (Finset.univ : Finset (Fin N)) u := rfl
  have hmix0 : 0 ≤ mixedImpulse b es t :=
    hmixeq ▸ setIntegral_nonneg measurableSet_Icc (fun u _ => mixedIntegrandOn_nonneg b es (Finset.univ : Finset (Fin N)) u)
  rw [velocityCount_eq_length]
  rcases Nat.eq_zero_or_pos (velocityEntries es t).length with h0 | hpos
  · rw [h0]
    simpa using mul_nonneg hext.le hmix0
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
  obtain ⟨-, -, j, -⟩ := mem_velocityEntries.1 he
  have hN : 1 ≤ N := by have := Fin.pos j; omega
  have hdisj : ((velocityEntries es t).map GroupEntry.labels).Pairwise Disjoint :=
    List.Pairwise.sublist (List.Sublist.map GroupEntry.labels List.filter_sublist) (trace_labels_pairwise hes)
  have hM0 : (0:ℝ) ≤ (N:ℝ) * ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ))) :=
    (mixedIntegrandOn_nonneg b es (Finset.univ : Finset (Fin N)) 0).trans (mixedIntegrandOn_bound b hN hσ hσ' es (Finset.univ : Finset (Fin N)) 0)
  -- the integrals of the velocity charges over `[0, e.time]`
  have hIe : ∀ e ∈ velocityEntries es t, ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u =
      ∫ u in Icc 0 t, (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u := by
    intro e he
    exact integral_Icc_eq_indicator _ _ _ (mem_velocityEntries.1 he).2.1
  have hmeasI : ∀ e : GroupEntry N, Measurable ((Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels)) :=
    fun e => (mixedIntegrandOn_meas b hN hσ hσ' es e.labels).indicator measurableSet_Icc
  have hintI : ∀ e ∈ velocityEntries es t,
      IntegrableOn (fun u => (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u) (Icc 0 t) := by
    intro e _
    refine integrableOn_of_meas_bdd (hmeasI e) (M := (N:ℝ) * ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ))))
      (fun u => ?_) (fun u => ?_) t
    · exact Set.indicator_nonneg (fun x _ => mixedIntegrandOn_nonneg b es e.labels x) u
    · by_cases hu : u ∈ Icc 0 e.time
      · rw [Set.indicator_of_mem hu]; exact mixedIntegrandOn_bound b hN hσ hσ' es e.labels u
      · rw [Set.indicator_of_notMem hu]; exact hM0
  have hintT : IntegrableOn (fun u => mixedIntegrandOn b es (Finset.univ : Finset (Fin N)) u) (Icc 0 t) :=
    integrableOn_of_meas_bdd (mixedIntegrandOn_meas b hN hσ hσ' es (Finset.univ : Finset (Fin N)))
      (M := (N:ℝ) * ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ))))
      (fun u => mixedIntegrandOn_nonneg b es (Finset.univ : Finset (Fin N)) u) (fun u => mixedIntegrandOn_bound b hN hσ hσ' es (Finset.univ : Finset (Fin N)) u) t
  have hle2 : ((velocityEntries es t).map (fun e => ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u)).sum ≤
      mixedImpulse b es t := by
    calc ((velocityEntries es t).map (fun e => ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u)).sum
        = ((velocityEntries es t).map (fun e => ∫ u in Icc 0 t,
            (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u)).sum :=
          congrArg List.sum (List.map_congr_left (fun e he => hIe e he))
      _ = ∫ u in Icc 0 t, ((velocityEntries es t).map (fun e =>
            (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u)).sum :=
          (integral_list_sum_eq (Icc 0 t) (velocityEntries es t)
            (fun e u => (Icc 0 e.time).indicator (mixedIntegrandOn b es e.labels) u) hintI).symm
      _ ≤ ∫ u in Icc 0 t, mixedIntegrandOn b es (Finset.univ : Finset (Fin N)) u :=
          setIntegral_mono_on (integrableOn_list_sum _ _ _ hintI) hintT measurableSet_Icc
            (fun u hu => indicator_list_le b es _ hdisj u hu.1)
      _ = mixedImpulse b es t := hmixeq.symm
  have hle1 : ((velocityEntries es t).map (fun _ => blockH N)).sum ≤
      ((velocityEntries es t).map (fun e => Cext * ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u)).sum := by
    apply List.sum_le_sum
    intro e he
    obtain ⟨hes', hte, j, hj⟩ := mem_velocityEntries.1 he
    exact hcharge e hes' hte j hj
  have hL : ∀ L : List (GroupEntry N), (L.map (fun _ => blockH N)).sum = (L.length : ℝ) * blockH N := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
  have hmul : ((velocityEntries es t).map (fun e => Cext * ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u)).sum =
      Cext * ((velocityEntries es t).map (fun e => ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u)).sum := by
    rw [List.sum_map_mul_left]
  calc ((velocityEntries es t).length : ℝ) * blockH N
      = ((velocityEntries es t).map (fun _ => blockH N)).sum := (hL _).symm
    _ ≤ _ := hle1
    _ = Cext * ((velocityEntries es t).map (fun e => ∫ u in Icc 0 e.time, mixedIntegrandOn b es e.labels u)).sum := hmul
    _ ≤ Cext * mixedImpulse b es t := mul_le_mul_of_nonneg_left hle2 hext.le

end RepulsiveChaos.BlockTestSplit
