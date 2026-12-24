module
public import RepulsiveChaos.Blocks.Bumps.SumMass
public import RepulsiveChaos.Blocks.Bumps.SumPacking

/-! # Part BE, gradient: the uniform gradient bound of the encounter bumps (BS12). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- The derivative of a bump profile is bounded on all of `Pos`. -/
theorem psi_fderiv_bound (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Pos, ‖fderiv ℝ ψ x‖ ≤ M := by
  obtain ⟨hsm, hnn, -, hzero⟩ := hψ
  have hcont : Continuous (fun x : Pos => ‖fderiv ℝ ψ x‖) :=
    (hsm.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Pos) 10).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 10
  · have h1 := hC x (by simpa using hx)
    rw [norm_norm] at h1
    exact h1.trans (le_max_left _ _)
  · simp only [not_le] at hx
    have hl : IsLocalMin ψ x :=
      Filter.Eventually.of_forall (fun y => by rw [hzero x hx.le]; exact (hnn y).1)
    rw [hl.fderiv_eq_zero, norm_zero]
    exact le_max_right _ _

/-- A nonnegative function with value `0` at a point has zero gradient there. -/
theorem gradient_zero_of_min (f : Pos → ℝ) (x : Pos) (hnn : ∀ y, 0 ≤ f y) (h0 : f x = 0) :
    gradient f x = 0 := by
  have hl : IsLocalMin f x := Filter.Eventually.of_forall (fun y => by rw [h0]; exact hnn y)
  unfold gradient
  rw [hl.fderiv_eq_zero, map_zero]

/-- The norm of a gradient is the norm of the derivative. -/
theorem norm_gradient_eq (f : Pos → ℝ) (x : Pos) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _

/-- A derivative is bounded by any Lipschitz-type constant of the function. -/
theorem fderiv_norm_le_of_dist (K : ℝ) (hK : 0 ≤ K) (f : Pos → ℝ)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) (x : Pos) : ‖fderiv ℝ f x‖ ≤ K := by
  have hL : LipschitzWith (Real.toNNReal K) f := LipschitzWith.of_dist_le' h
  have := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hL
  rwa [Real.coe_toNNReal K hK] at this

/-- The profile `ψ` is `M`-Lipschitz. -/
theorem psi_abs_sub_le (ψ : Pos → ℝ) (hψ : EntryBump ψ) (M : ℝ) (hM : ∀ x : Pos, ‖fderiv ℝ ψ x‖ ≤ M)
    (x y : Pos) : |ψ x - ψ y| ≤ M * ‖x - y‖ := by
  have hdiff : ∀ z : Pos, DifferentiableAt ℝ ψ z := fun z =>
    (hψ.1.differentiable (by simp)).differentiableAt
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Set.univ)
    (fun z _ => hdiff z) (fun z _ => hM z) convex_univ (mem_univ x) (mem_univ y)
  rw [Real.norm_eq_abs] at this
  rw [abs_sub_comm]
  simpa [norm_sub_rev] using this

/-- A label is relevant at `(u,z)` when both `ψ`-factors of its bump can be nonzero. -/
def bumpRel (b : PhysicalBlock N) (u : ℝ) (z : Phase) (j : Fin N) : Prop :=
  ‖((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2 - (blockInitial b j).1)‖ < 10 ∧
    ‖(bumpW b.δ N)⁻¹ • (z.2 - (blockInitial b j).2)‖ < 10

/-- An irrelevant label has vanishing bump. -/
theorem bumpAt_eq_zero_of_not_rel (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (u : ℝ) (z : Phase)
    (j : Fin N) (h : ¬ bumpRel b u z j) : bumpAt ψ b j u z = 0 := by
  unfold bumpAt
  unfold bumpRel at h
  by_cases h1 : ‖((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2 - (blockInitial b j).1)‖ < 10
  · have h2 : ¬ ‖(bumpW b.δ N)⁻¹ • (z.2 - (blockInitial b j).2)‖ < 10 := fun h2 => h ⟨h1, h2⟩
    rw [hψ.2.2.2 _ (not_lt.1 h2), mul_zero]
  · rw [hψ.2.2.2 _ (not_lt.1 h1), zero_mul]

/-- The bump, as a function of the velocity, is Lipschitz with constant `2M/W`. -/
theorem bumpAt_lip (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hN : 1 ≤ N) (j : Fin N)
    (u : ℝ) (z1 : Pos) (hu0 : 0 ≤ u) (huH : u ≤ blockH N) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x : Pos, ‖fderiv ℝ ψ x‖ ≤ M) (v w : Pos) :
    dist (bumpAt ψ b j u (z1, v)) (bumpAt ψ b j u (z1, w)) ≤ (2 * M / bumpW b.δ N) * dist v w := by
  obtain ⟨hW, hH⟩ := bump_scales_pos b hN
  have hs := psi_abs_sub_le ψ hψ M hM
  have hpos : 0 ≤ ψ := fun x => (hψ.2.1 x).1
  have hbd : ∀ x, |ψ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hψ.2.1 x).1]; exact (hψ.2.1 x).2
  have hA : ‖((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • v - (blockInitial b j).1) -
      ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • w - (blockInitial b j).1)‖ ≤
      (bumpW b.δ N)⁻¹ * ‖v - w‖ := by
    have e : ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • v - (blockInitial b j).1) -
        ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • w - (blockInitial b j).1) =
        (-(((blockH N * bumpW b.δ N)⁻¹) * u)) • (v - w) := by module
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hk : ((blockH N * bumpW b.δ N)⁻¹) * u ≤ (bumpW b.δ N)⁻¹ := by
      calc ((blockH N * bumpW b.δ N)⁻¹) * u ≤ ((blockH N * bumpW b.δ N)⁻¹) * blockH N :=
            mul_le_mul_of_nonneg_left huH (by positivity)
        _ = (bumpW b.δ N)⁻¹ := by field_simp
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hB : ‖(bumpW b.δ N)⁻¹ • (v - (blockInitial b j).2) - (bumpW b.δ N)⁻¹ • (w - (blockInitial b j).2)‖ ≤
      (bumpW b.δ N)⁻¹ * ‖v - w‖ := by
    have e : (bumpW b.δ N)⁻¹ • (v - (blockInitial b j).2) - (bumpW b.δ N)⁻¹ • (w - (blockInitial b j).2) =
        (bumpW b.δ N)⁻¹ • (v - w) := by module
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [Real.dist_eq, dist_eq_norm]
  unfold bumpAt
  dsimp only
  have key : |ψ (((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • v - (blockInitial b j).1)) *
      ψ ((bumpW b.δ N)⁻¹ • (v - (blockInitial b j).2)) -
      ψ (((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • w - (blockInitial b j).1)) *
      ψ ((bumpW b.δ N)⁻¹ • (w - (blockInitial b j).2))| ≤
      M * ‖((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • v - (blockInitial b j).1) -
        ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • w - (blockInitial b j).1)‖ * 1 +
      1 * (M * ‖(bumpW b.δ N)⁻¹ • (v - (blockInitial b j).2) -
        (bumpW b.δ N)⁻¹ • (w - (blockInitial b j).2)‖) := by
    set a1 := ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • v - (blockInitial b j).1)
    set a2 := ((blockH N * bumpW b.δ N)⁻¹) • (z1 - u • w - (blockInitial b j).1)
    set b1 := (bumpW b.δ N)⁻¹ • (v - (blockInitial b j).2)
    set b2 := (bumpW b.δ N)⁻¹ • (w - (blockInitial b j).2)
    have e : ψ a1 * ψ b1 - ψ a2 * ψ b2 = (ψ a1 - ψ a2) * ψ b1 + ψ a2 * (ψ b1 - ψ b2) := by ring
    rw [e]
    calc |(ψ a1 - ψ a2) * ψ b1 + ψ a2 * (ψ b1 - ψ b2)|
        ≤ |(ψ a1 - ψ a2) * ψ b1| + |ψ a2 * (ψ b1 - ψ b2)| := abs_add_le _ _
      _ = |ψ a1 - ψ a2| * |ψ b1| + |ψ a2| * |ψ b1 - ψ b2| := by rw [abs_mul, abs_mul]
      _ ≤ (M * ‖a1 - a2‖) * 1 + 1 * (M * ‖b1 - b2‖) :=
          add_le_add (mul_le_mul (hs _ _) (hbd _) (abs_nonneg _) (mul_nonneg hM0 (norm_nonneg _)))
            (mul_le_mul (hbd _) (hs _ _) (abs_nonneg _) zero_le_one)
  have e2 : 2 * M / bumpW b.δ N * ‖v - w‖ =
      M * ((bumpW b.δ N)⁻¹ * ‖v - w‖) + M * ((bumpW b.δ N)⁻¹ * ‖v - w‖) := by ring
  rw [e2]
  linarith [key, mul_le_mul_of_nonneg_left hA hM0, mul_le_mul_of_nonneg_left hB hM0]

/-- Per-entry gradient bound: the gated bump has gradient at most `2M/W` if its label is relevant, and `0` otherwise. -/
theorem bump_grad_entry_le (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hN : 1 ≤ N) (j : Fin N)
    (u : ℝ) (z : Phase) (hu0 : 0 ≤ u) (huH : u ≤ blockH N) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x : Pos, ‖fderiv ℝ ψ x‖ ≤ M) (g : Prop) [Decidable g] :
    ‖gradient (fun v => if g then bumpAt ψ b j u (z.1, v) else 0) z.2‖ ≤
      if bumpRel b u z j then 2 * M / bumpW b.δ N else 0 := by
  have hW := (bump_scales_pos b hN).1
  have hnn : ∀ v, 0 ≤ bumpAt ψ b j u (z.1, v) := fun v => bumpAt_nonneg' ψ hψ b j u (z.1, v)
  by_cases hg : g
  · simp only [hg, ite_true]
    by_cases hr : bumpRel b u z j
    · rw [ite_eq_left hr, norm_gradient_eq]
      exact fderiv_norm_le_of_dist _ (div_nonneg (mul_nonneg (by norm_num) hM0) hW.le) _
        (fun x y => bumpAt_lip ψ hψ b hN j u z.1 hu0 huH M hM0 hM x y) z.2
    · rw [ite_eq_right hr, gradient_zero_of_min _ z.2 hnn (bumpAt_eq_zero_of_not_rel ψ hψ b u z j hr)]
      simp
  · simp only [hg, ite_false]
    rw [gradient_zero_of_min (fun _ => (0 : ℝ)) z.2 (fun _ => le_refl _) rfl]
    split_ifs with hr
    · simpa using div_nonneg (mul_nonneg (by norm_num) hM0) hW.le
    · simp

/-- A list sum of gated constants is the count times the constant. -/
theorem list_sum_ite_const {α : Type*} (L : List α) (q : α → Prop) [DecidablePred q] (c : ℝ) :
    (L.map (fun p => if q p then c else 0)).sum = ((L.filter (fun p => decide (q p))).length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : q a
    · simp [h, ih, add_mul]; ring
    · simp [h, ih]

/-- The norm of a list sum is at most the list sum of the norms. -/
theorem norm_list_sum_le' {α : Type*} (L : List α) (f : α → Pos) :
    ‖(L.map f).sum‖ ≤ (L.map (fun a => ‖f a‖)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The bump of one label is differentiable in the velocity variable. -/
theorem bumpAt_slice_diff (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (j : Fin N) (u : ℝ)
    (z1 : Pos) : Differentiable ℝ (fun v : Pos => bumpAt ψ b j u (z1, v)) :=
  ((bumpAt_contDiff ψ hψ b j u).differentiable (by norm_num)).comp
    ((differentiable_const z1).prodMk differentiable_id)

/-- The relevant labels of a trace are at most the packing constant. -/
theorem relevant_count_le (b : PhysicalBlock N) (hN : 1 ≤ N) (es : List (GroupEntry N))
    (hes : EntryTraceValid b es) (u : ℝ) (z : Phase) (K : ℕ)
    (hK : ∀ (S : Finset Phase) (c : Phase), (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ phaseEuclideanNorm (x - y)) →
      (∀ x ∈ S, phaseEuclideanNorm (x - c) ≤ 20) → S.card ≤ K) :
    ((encList es).filter (fun p => decide (bumpRel b u z p.2))).length ≤ K := by
  have hpw := encList_pairwise_aux b.δ (blockInitial b) es (initialBlockSet b)
    (trace_disjoint hes) (trace_group hes)
  set Lr := (encList es).filter (fun p => decide (bumpRel b u z p.2)) with hLr
  have hsub : List.Sublist Lr (encList es) := List.filter_sublist
  have hpwL : Lr.Pairwise (fun p q => ¬ sameLaunchGroup b.δ (blockInitial b) p.2 q.2) :=
    List.Pairwise.sublist hsub hpw
  have hnd : (Lr.map (fun p => encCenter b p.2)).Nodup := by
    refine List.Pairwise.map _ (fun p q h heq => ?_) hpwL
    have h1 := encCenter_separated b hN p.2 q.2 h
    rw [heq, sub_self] at h1
    unfold phaseEuclideanNorm at h1
    norm_num at h1
  have hsym : ∀ p ∈ Lr, ∀ q ∈ Lr, p ≠ q →
      ¬ sameLaunchGroup b.δ (blockInitial b) p.2 q.2 :=
    fun p hp q hq hpq => by
      have : Std.Symm (fun p q : GroupEntry N × Fin N => ¬ sameLaunchGroup b.δ (blockInitial b) p.2 q.2) :=
        ⟨fun x y h hs => h ((sameLaunchGroup_equivalence b.δ (blockInitial b)).symm hs)⟩
      exact hpwL.forall hp hq hpq
  have hcard : (Lr.map (fun p => encCenter b p.2)).toFinset.card = Lr.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hsep : ∀ x ∈ (Lr.map (fun p => encCenter b p.2)).toFinset,
      ∀ y ∈ (Lr.map (fun p => encCenter b p.2)).toFinset, x ≠ y → 1 ≤ phaseEuclideanNorm (x - y) := by
    intro x hx y hy hxy
    rw [List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    have hpq : p ≠ q := fun h => hxy (by rw [h])
    exact encCenter_separated b hN p.2 q.2 (hsym p hp q hq hpq)
  have hball : ∀ x ∈ (Lr.map (fun p => encCenter b p.2)).toFinset,
      phaseEuclideanNorm (x - (((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2),
        (bumpW b.δ N)⁻¹ • z.2)) ≤ 20 := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hr : bumpRel b u z p.2 := by simpa using (List.mem_filter.1 hp).2
    obtain ⟨h1, h2⟩ := hr
    have e1 : (encCenter b p.2 - (((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2),
        (bumpW b.δ N)⁻¹ • z.2)).1 =
        -(((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2 - (blockInitial b p.2).1)) := by
      simp only [encCenter, Prod.fst_sub]; module
    have e2 : (encCenter b p.2 - (((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2),
        (bumpW b.δ N)⁻¹ • z.2)).2 =
        -((bumpW b.δ N)⁻¹ • (z.2 - (blockInitial b p.2).2)) := by
      simp only [encCenter, Prod.snd_sub]; module
    unfold phaseEuclideanNorm
    rw [e1, e2, norm_neg, norm_neg]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [norm_nonneg (((blockH N * bumpW b.δ N)⁻¹) • (z.1 - u • z.2 - (blockInitial b p.2).1)),
        norm_nonneg ((bumpW b.δ N)⁻¹ • (z.2 - (blockInitial b p.2).2))]
  have := hK _ _ hsep hball
  rw [hcard] at this
  exact this

/-- (BS12) Gradient bound: `‖∇_v encounterBump ψ b es u (z.1,·)(z.2)‖ ≤ Cψ W` for `u ∈ [0,len]`, `len ≤ H`, all `z`.
Route: only relevant labels (both `ψ`-factors possibly nonzero at `z`) contribute, each with gradient at most `2M/W`
(`bumpAt_lip`), and the relevant labels are `1`-separated in the phase space (`encCenter_separated`, `encList_pairwise_aux`),
hence at most `K` of them (`phase_packing`).  `Cψ = 2MK + 1` with `M` a bound on `‖∇ψ‖`. -/
theorem bump_gradient_bound (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : PhysicalBlock N, 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es →
      ∀ u ∈ Icc 0 b.len, ∀ z : Phase,
        ‖gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2‖ ≤ Cψ * bumpW b.δ N := by
  obtain ⟨M, hM0, hM⟩ := psi_fderiv_bound ψ hψ
  obtain ⟨K, hK⟩ := phase_packing
  refine ⟨2 * M * (K : ℝ) + 1, by positivity, fun N hN b hl0 hlH es hes u hu z => ?_⟩
  have hW := (bump_scales_pos b hN).1
  have hu0 : 0 ≤ u := hu.1
  have huH : u ≤ blockH N := hu.2.trans hlH
  have hfun : (fun v => encounterBump ψ b es u (z.1, v)) = fun v => (bumpW b.δ N)^2 *
      ((encList es).map (fun p => if u < p.1.time then bumpAt ψ b p.2 u (z.1, v) else 0)).sum := by
    funext v
    rw [encounterBump_eq_sum]
  have hdiff : ∀ p ∈ encList es, DifferentiableAt ℝ
      (fun v : Pos => if u < p.1.time then bumpAt ψ b p.2 u (z.1, v) else 0) z.2 := by
    intro p _
    by_cases h : u < p.1.time
    · simp only [h, ite_true]
      exact (bumpAt_slice_diff ψ hψ b p.2 u z.1) z.2
    · simp only [h, ite_false]
      exact differentiableAt_const _
  obtain ⟨hG, hGg⟩ := gradient_list_sum (encList es)
    (fun p (v : Pos) => if u < p.1.time then bumpAt ψ b p.2 u (z.1, v) else 0) z.2 hdiff
  have hX : ‖((encList es).map (fun a => gradient
      (fun v : Pos => if u < a.1.time then bumpAt ψ b a.2 u (z.1, v) else 0) z.2)).sum‖ ≤
      ((encList es).filter (fun p => decide (bumpRel b u z p.2))).length * (2 * M / bumpW b.δ N) := by
    refine (norm_list_sum_le' _ _).trans ?_
    refine (List.sum_le_sum (g := fun a => if bumpRel b u z a.2 then 2 * M / bumpW b.δ N else 0) ?_).trans ?_
    · intro a _
      exact bump_grad_entry_le ψ hψ b hN a.2 u z hu0 huH M hM0 hM (u < a.1.time)
    · refine le_of_eq ?_
      rw [list_sum_ite_const]
  have hlen : ((encList es).filter (fun p => decide (bumpRel b u z p.2))).length ≤ K :=
    relevant_count_le b hN es hes u z K hK
  have hlenR : (((encList es).filter (fun p => decide (bumpRel b u z p.2))).length : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast hlen
  have hc : 0 ≤ 2 * M / bumpW b.δ N := div_nonneg (by linarith) hW.le
  rw [hfun, gradient_const_mul' _ hG, hGg, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  refine le_trans (mul_le_mul_of_nonneg_left hX (sq_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlenR hc) (sq_nonneg _)) ?_
  have e : (bumpW b.δ N)^2 * ((K : ℝ) * (2 * M / bumpW b.δ N)) = 2 * M * K * bumpW b.δ N := by
    field_simp
  rw [e]
  nlinarith

end RepulsiveChaos.BlockTestSplit
