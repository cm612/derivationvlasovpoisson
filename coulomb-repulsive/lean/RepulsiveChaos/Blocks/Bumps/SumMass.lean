module
public import RepulsiveChaos.Blocks.Bumps.SumBalance
public import RepulsiveChaos.Blocks.Bumps.VelocityCount

/-! # Part BE, mass: the bump mass balance (BS8). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- Total bump mass of the active labels. -/
noncomputable def bumpPhi (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, encounterBump ψ b es u (blockPath b u i)

/-- Mass removed by the encounter entries up to `t`. -/
noncomputable def bumpRem (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  (bumpW b.δ N)^2 * (((encList es).filter (fun p => p.1.time ≤ t)).map (fun p =>
    ∑ i ∈ (blockActive b es t).filter (fun i => enterMoment b es i < p.1.time),
      bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i))).sum

/-- A finite sum inside a list sum, exchanged. -/
theorem finset_sum_list {ι α : Type*} (S : Finset ι) (L : List α) (G : ι → α → ℝ) :
    ∑ i ∈ S, (L.map (G i)).sum = (L.map (fun p => ∑ i ∈ S, G i p)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, ih]

/-- Inner product with a fixed vector commutes with list sums. -/
theorem inner_list_sum' {α : Type*} (x : Pos) (L : List α) (G : α → Pos) :
    inner ℝ x (L.map G).sum = (L.map (fun a => inner ℝ x (G a))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [inner_add_right, ih]

/-- Additivity of a list sum of sums. -/
theorem list_sum_map_add' {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A list sum of the filtered list is the list sum of the gated values. -/
theorem list_filter_gate {α : Type*} (L : List α) (q : α → Prop) [DecidablePred q] (G : α → ℝ) :
    ((L.filter (fun p => decide (q p))).map G).sum = (L.map (fun p => if q p then G p else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : q a
    · simp [h, ih]
    · simp [h, ih]

/-- Integrability of a gated continuous function on `[0,t]`. -/
theorem gated_integrable (D : ℝ → ℝ) (hD : Continuous D) (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {u | P u}) (t : ℝ) :
    IntegrableOn (fun u => if P u then D u else 0) (Icc 0 t) := by
  have h : (fun u => if P u then D u else 0) = {u | P u}.indicator D := by
    funext u
    simp [Set.indicator_apply]
  rw [h]
  exact (hD.integrableOn_Icc).indicator hP

/-- Gradient is additive at a point where both summands are differentiable. -/
theorem gradient_add' {x : Pos} {f g : Pos → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun v => f v + g v) x = gradient f x + gradient g x := by
  have h : fderiv ℝ (fun v => f v + g v) x = fderiv ℝ f x + fderiv ℝ g x := fderiv_add hf hg
  unfold gradient
  rw [h, map_add]

/-- Gradient of a scalar multiple. -/
theorem gradient_const_mul' {x : Pos} (c : ℝ) {f : Pos → ℝ} (hf : DifferentiableAt ℝ f x) :
    gradient (fun v => c * f v) x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul hf, map_smul]

/-- Gradient of a finite list sum of differentiable functions. -/
theorem gradient_list_sum {α : Type*} (L : List α) (g : α → Pos → ℝ) (x : Pos)
    (hg : ∀ a ∈ L, DifferentiableAt ℝ (g a) x) :
    DifferentiableAt ℝ (fun v => (L.map (fun a => g a v)).sum) x ∧
      gradient (fun v => (L.map (fun a => g a v)).sum) x = (L.map (fun a => gradient (g a) x)).sum := by
  induction L with
  | nil => simp [gradient]
  | cons a L ih =>
    have ha : DifferentiableAt ℝ (g a) x := hg a List.mem_cons_self
    obtain ⟨hL, hLg⟩ := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    refine ⟨ha.add hL, ?_⟩
    have h := gradient_add' ha hL
    rw [h, hLg]

/-- The gradient in the velocity variable of the encounter bump of one label, as a list sum over `encList`. -/
theorem bump_grad_pair (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (u : ℝ) (i : Fin N) (ha : enterMoment b es i ≤ u) :
    inner ℝ (force b.δ b.σ (blockPath b u) i)
      (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2) =
    (bumpW b.δ N)^2 * ((encList es).map (fun p =>
      if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)).sum := by
  have hdiffv : ∀ j : Fin N, Differentiable ℝ (fun v : Pos => bumpAt ψ b j u ((blockPath b u i).1, v)) := by
    intro j
    exact ((bumpAt_contDiff ψ hψ b j u).differentiable (by norm_num)).comp
      ((differentiable_const _).prodMk differentiable_id)
  have hfun : (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) =
      fun v => (bumpW b.δ N)^2 * ((encList es).map (fun p =>
        if u < p.1.time then bumpAt ψ b p.2 u ((blockPath b u i).1, v) else 0)).sum := by
    funext v
    rw [encounterBump_eq_sum]
  have hdiff : ∀ p ∈ encList es, DifferentiableAt ℝ
      (fun v : Pos => if u < p.1.time then bumpAt ψ b p.2 u ((blockPath b u i).1, v) else 0)
      (blockPath b u i).2 := by
    intro p _
    by_cases h : u < p.1.time
    · simp only [h, ↓reduceIte]
      exact (hdiffv p.2) _
    · simp only [h, ↓reduceIte]
      exact differentiableAt_const _
  obtain ⟨hG, hGg⟩ := gradient_list_sum (encList es)
    (fun p (v : Pos) => if u < p.1.time then bumpAt ψ b p.2 u ((blockPath b u i).1, v) else 0)
    (blockPath b u i).2 hdiff
  rw [hfun, gradient_const_mul' _ hG, hGg, real_inner_smul_right, inner_list_sum']
  congr 1
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h : u < p.1.time
  · simp only [h, ↓reduceIte, ha, true_and]
    rfl
  · simp [h]

/-- (BS8) Mass balance: for `t ∈ [0,len]`, `bumpPhi t + bumpRem t = ∫_{[0,t]} ∑_{i ∈ B u} ⟨acc_i(u), ∇_v encounterBump⟩`.
Route: the pointwise identity `bump_grad_pair` and `B u ⊆ B t` (monotonicity, `a_i ≤ u` on `B t`), the sum over `B t`
exchanged with the integral, and the per-pair identity `pair_balance` (BS7). Extra hypothesis `0 < C₀` as in BS5/BS7. -/
theorem mass_balance (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1)
    (hC₀ : 0 < C₀) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        bumpPhi ψ b es t + bumpRem ψ b es t =
          ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i)
            (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2) := by
  obtain ⟨N₀, h7⟩ := pair_balance δ C₀ hδ hδ' σ hσ hσ' hC₀ ψ hψ
  refine ⟨N₀, fun N hN hN1 b hδb hσb hC0b hg hlen0 hlen es hes t ht => ?_⟩
  have hσp : 0 < b.σ := hσb ▸ hσ
  have hσl : b.σ < 1 := hσb ▸ hσ'
  have htl : t ≤ b.len := ht.2
  -- pointwise identity in the integrand
  have hpt : ∀ u ∈ Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i)
      (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2) =
      (bumpW b.δ N)^2 * ∑ i ∈ blockActive b es t, ((encList es).map (fun p =>
        if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)).sum := by
    intro u hu
    have hut : u ≤ t := hu.2
    have huL : u ∈ Icc 0 b.len := ⟨hu.1, hut.trans htl⟩
    have hsub : blockActive b es u ⊆ blockActive b es t := fun i hi => mono_blockActive b es hi hut
    have hz : ∀ i ∈ blockActive b es t, i ∉ blockActive b es u →
        (bumpW b.δ N)^2 * ((encList es).map (fun p =>
          if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)).sum = 0 := by
      intro i hi hnu
      have hiL : i ∈ blockActive b es b.len := mono_blockActive b es hi htl
      have hna : ¬ enterMoment b es i ≤ u := fun ha =>
        hnu ((((mem_blockActive_iff_enterMoment' b es hes hlen0 i).2 u huL)).2 ⟨hiL, ha⟩)
      have h0 : ∀ p : GroupEntry N × Fin N,
          (if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0) = 0 :=
        fun p => ite_eq_right (fun h => hna h.1)
      simp [h0]
    rw [Finset.mul_sum, ← Finset.sum_subset hsub hz]
    apply Finset.sum_congr rfl
    intro i hi
    have ha : enterMoment b es i ≤ u := (((mem_blockActive_iff_enterMoment' b es hes hlen0 i).2 u huL).1 hi).2
    exact bump_grad_pair ψ hψ b es u i ha
  -- left side as a weighted list sum over the active labels
  have hLHS : bumpPhi ψ b es t + bumpRem ψ b es t = (bumpW b.δ N)^2 * ∑ i ∈ blockActive b es t,
      ((encList es).map (fun p => (if t < p.1.time then bumpAt ψ b p.2 t (blockPath b t i) else 0) +
        (if p.1.time ≤ t ∧ enterMoment b es i < p.1.time then
          bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i) else 0))).sum := by
    have e1 : bumpPhi ψ b es t = (bumpW b.δ N)^2 * ∑ i ∈ blockActive b es t,
        ((encList es).map (fun p => if t < p.1.time then bumpAt ψ b p.2 t (blockPath b t i) else 0)).sum := by
      unfold bumpPhi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [encounterBump_eq_sum]
    have e2 : bumpRem ψ b es t = (bumpW b.δ N)^2 * ∑ i ∈ blockActive b es t,
        ((encList es).map (fun p =>
          if p.1.time ≤ t ∧ enterMoment b es i < p.1.time then
            bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i) else 0)).sum := by
      unfold bumpRem
      congr 1
      rw [list_filter_gate (encList es) (fun p => p.1.time ≤ t), finset_sum_list]
      congr 1
      apply List.map_congr_left
      intro p _
      by_cases hq : p.1.time ≤ t
      · simp [hq, Finset.sum_filter]
      · simp [hq]
    rw [e1, e2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (list_sum_map_add' _ _ _).symm
  -- integrability of the gated pair derivatives
  have hint : ∀ i ∈ blockActive b es t, ∀ p ∈ encList es,
      IntegrableOn (fun u => if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)
        (Icc 0 t) := by
    intro i _ p _
    have hmeas : MeasurableSet {u : ℝ | enterMoment b es i ≤ u ∧ u < p.1.time} :=
      (measurableSet_le measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)
    exact gated_integrable _ (bumpDeriv_continuous ψ hψ b hg hσp hσl hN1 p.2 i) _ hmeas t
  -- right side: exchange sum and integral
  have hRHS : ∫ u in Icc 0 t, (bumpW b.δ N)^2 * ∑ i ∈ blockActive b es t,
      ((encList es).map (fun p =>
        if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)).sum =
      (bumpW b.δ N)^2 * ∑ i ∈ blockActive b es t,
        ((encList es).map (fun p => ∫ u in Icc 0 t,
          if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)).sum := by
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_list_sum_eq (Icc 0 t) (encList es)
        (fun p u => if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0)
        (fun p hp => hint i hi p hp)
    · intro i hi
      exact integrableOn_list_sum _ _ _ (fun p hp => hint i hi p hp)
  rw [setIntegral_congr_fun measurableSet_Icc hpt, hLHS, hRHS]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply List.map_congr_left
  intro p hp
  exact h7 N hN hN1 b hδb hσb hC0b hg hlen0 hlen es hes t ht i hi p hp

/-- The bump profile values are nonnegative. -/
theorem bumpAt_nonneg' (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N) (u : ℝ) (z : Phase) :
    0 ≤ bumpAt ψ b j u z := by
  unfold bumpAt
  exact mul_nonneg (hψ.2.1 _).1 (hψ.2.1 _).1

/-- The encounter list filtered by time has the length of `encounterCount`. -/
theorem encList_filter_length (es : List (GroupEntry N)) (t : ℝ) :
    ((encList es).filter (fun p => decide (p.1.time ≤ t))).length = encounterCount es t := by
  induction es with
  | nil => simp [encList, encounterCount]
  | cons e es ih =>
    unfold encounterCount at ih ⊢
    rcases e with ⟨s, L, c⟩
    cases c with
    | velocity j =>
      have hfm : encList (⟨s, L, EntryCause.velocity j⟩ :: es) = encList es := by
        simp [encList]
      rw [hfm, List.filter_cons_of_neg (by simp), ih]
    | encounter i j =>
      have hfm : encList (⟨s, L, EntryCause.encounter i j⟩ :: es) =
          (⟨s, L, EntryCause.encounter i j⟩, j) :: encList es := by
        simp [encList]
      rw [hfm]
      by_cases h : s ≤ t
      · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_pos (by simp [h]),
          List.length_cons, List.length_cons, ih]
      · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_neg (by simp [h]), ih]

/-- A list of length `n` whose values are at least `1` has sum at least `n`. -/
theorem length_le_sum_of_one_le {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ a ∈ L, 1 ≤ f a) :
    (L.length : ℝ) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

/-- (BS9) Removal loss: `bumpRem ψ b es t ≥ W² * encounterCount es t`.  Each encounter entry with `e.time ≤ t` contributes
`∑_{i ∈ B t, a_i < e.time} bumpAt ≥ bumpAt (trigger) = 1` (BS6 gives the trigger on the plateau with `a_i < e.time`; the trigger
lies in `B(e.time) ⊆ B t`), and `bumpAt ≥ 0`. -/
theorem removal_loss (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (bumpW b.δ N)^2 * (encounterCount es t : ℝ) ≤ bumpRem ψ b es t := by
  obtain ⟨N₀, hT⟩ := trigger_strict δ C₀ hδ hδ' ψ hψ
  refine ⟨N₀, fun N hN b hδb hC0b hg hlen0 hlen es hes t ht => ?_⟩
  have hsum : ∀ p ∈ (encList es).filter (fun p => decide (p.1.time ≤ t)),
      (1 : ℝ) ≤ (fun p : GroupEntry N × Fin N => ∑ i ∈ (blockActive b es t).filter
        (fun i => enterMoment b es i < p.1.time), bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i)) p := by
    rintro ⟨e, j⟩ hp
    rw [List.mem_filter] at hp
    obtain ⟨hpm, hdec⟩ := hp
    have hpt' : e.time ≤ t := by simpa using hdec
    obtain ⟨he, i, hc⟩ := mem_encList.1 hpm
    have hc' : e.cause = EntryCause.encounter i j := hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    obtain ⟨-, -, -, htrig, -, -⟩ := hes.1 k hk
    rw [hc'] at htrig
    obtain ⟨-, hA, hval⟩ := hT N hN b hδb hC0b hg hlen0 hlen es hes (es[k]) (List.getElem_mem hk) i j hc'
    have htrig' : i ∈ activePrefix b (es.take k) := htrig.1
    have hiT : i ∈ blockActive b es (es[k]).time :=
      prefix_sub_active b es (es.take k) (fun x hx => List.mem_of_mem_take hx) _
        (take_time_le b es hes k hk) i htrig'
    have hiT' : i ∈ blockActive b es t := mono_blockActive b es hiT hpt'
    show (1 : ℝ) ≤ ∑ i ∈ (blockActive b es t).filter
        (fun i => enterMoment b es i < (es[k]).time), bumpAt ψ b j (es[k]).time (blockPath b (es[k]).time i)
    have hmem : i ∈ (blockActive b es t).filter (fun i => enterMoment b es i < (es[k]).time) :=
      Finset.mem_filter.2 ⟨hiT', hA⟩
    have hle := Finset.single_le_sum (f := fun x => bumpAt ψ b j (es[k]).time (blockPath b (es[k]).time x))
      (fun x _ => bumpAt_nonneg' ψ hψ b j (es[k]).time (blockPath b (es[k]).time x)) hmem
    calc (1 : ℝ) = bumpAt ψ b j (es[k]).time (blockPath b (es[k]).time i) := hval.symm
      _ ≤ _ := hle
  have hlow := length_le_sum_of_one_le _ _ hsum
  rw [← encList_filter_length es t]
  unfold bumpRem
  exact mul_le_mul_of_nonneg_left hlow (sq_nonneg _)

end RepulsiveChaos.BlockTestSplit
