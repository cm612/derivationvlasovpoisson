module
public import RepulsiveChaos.Blocks.Bumps.SumExterior
public import RepulsiveChaos.Blocks.Bumps.SumForce

/-! # Part BE, integrability: measurability and bounds of the integrands of `bump_sum_identity` (BE4). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- A list sum of measurable Phase-valued functions is measurable. -/
theorem measurable_list_sum_pos {α : Type*} (L : List α) (f : α → ℝ → Pos) (hf : ∀ a ∈ L, Measurable (f a)) :
    Measurable (fun u => (L.map (fun a => f a u)).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)))

/-- A sum over the active labels of measurable functions is measurable. -/
theorem active_sum_meas {M : Type*} [AddCommMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    (b : PhysicalBlock N) (es : List (GroupEntry N)) (F : Fin N → ℝ → M) (hF : ∀ i, Measurable (F i)) :
    Measurable (fun u => ∑ i ∈ blockActive b es u, F i u) := by
  have e : (fun u => ∑ i ∈ blockActive b es u, F i u) =
      fun u => ∑ i, if i ∈ blockActive b es u then F i u else 0 := by
    funext u
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite (measurableSet_mem_blockActive b es i) (hF i) measurable_const)

/-- Sums over the inactive labels of measurable functions are measurable. -/
theorem inactive_sum_meas (b : PhysicalBlock N) (es : List (GroupEntry N)) (G : Fin N → ℝ → Pos)
    (hG : ∀ l, Measurable (G l)) :
    Measurable (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u), G l u) := by
  have e : (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u), G l u) =
      fun u => ∑ l, if l ∉ blockActive b es u then G l u else 0 := by
    funext u
    exact Finset.sum_filter _ _
  rw [e]
  exact Finset.measurable_sum _ (fun l _ =>
    Measurable.ite (measurableSet_mem_blockActive b es l).compl (hG l) measurable_const)

/-- Continuity of the gradient of the bump along the path. -/
theorem grad_path_cont (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (j i : Fin N) :
    Continuous (fun u : ℝ => gradient (fun v => bumpAt ψ b j u ((blockPath b u i).1, v)) (blockPath b u i).2) := by
  have hsm := hψ.1
  set H : ℝ × Pos × Pos → ℝ := fun q => bumpAt ψ b j q.1 (q.2.1, q.2.2) with hHdef
  have hH : ContDiff ℝ 1 H := by
    have h1 : ContDiff ℝ 1 (fun q : ℝ × Pos × Pos =>
        ((blockH N * bumpW b.δ N)⁻¹) • (q.2.1 - q.1 • q.2.2 - (blockInitial b j).1)) := by fun_prop
    have h2 : ContDiff ℝ 1 (fun q : ℝ × Pos × Pos => ((bumpW b.δ N)⁻¹) • (q.2.2 - (blockInitial b j).2)) := by
      fun_prop
    exact ((hsm.of_le (by simp)).comp h1).mul ((hsm.of_le (by simp)).comp h2)
  have hcont := (blockPath_regular b hg).1
  have hx : Continuous (fun u => (blockPath b u i).1) := continuous_fst.comp ((continuous_apply i).comp hcont)
  have hv : Continuous (fun u => (blockPath b u i).2) := continuous_snd.comp ((continuous_apply i).comp hcont)
  have hpt : Continuous (fun u : ℝ => (u, (blockPath b u i).1, (blockPath b u i).2)) :=
    continuous_id.prodMk (hx.prodMk hv)
  have h3 := (grad_cont_three H hH).comp hpt
  exact h3

/-- The gradient of the encounter bump is the gated sum of the gradients of the single bumps. -/
theorem encGrad_eq (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (es : List (GroupEntry N))
    (u : ℝ) (z : Phase) :
    gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2 =
      (bumpW b.δ N)^2 • ((encList es).map (fun p =>
        if u < p.1.time then gradient (fun v => bumpAt ψ b p.2 u (z.1, v)) z.2 else 0)).sum := by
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
  rw [hfun, gradient_const_mul' _ hG, hGg]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h : u < p.1.time
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    exact gradient_zero_of_min (fun _ => (0 : ℝ)) z.2 (fun _ => le_refl _) rfl

/-- The gradient of the encounter bump along the path is measurable in the time. -/
theorem encGrad_path_meas (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (es : List (GroupEntry N)) (i : Fin N) :
    Measurable (fun u : ℝ => gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2) := by
  have e : (fun u : ℝ => gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2) =
      fun u => (bumpW b.δ N)^2 • ((encList es).map (fun p =>
        if u < p.1.time then gradient (fun v => bumpAt ψ b p.2 u ((blockPath b u i).1, v)) (blockPath b u i).2
        else 0)).sum := funext (fun u => encGrad_eq ψ hψ b es u (blockPath b u i))
  rw [e]
  have hL := measurable_list_sum_pos (encList es) (fun p u =>
      if u < p.1.time then gradient (fun v => bumpAt ψ b p.2 u ((blockPath b u i).1, v)) (blockPath b u i).2
      else 0) (fun p _ => Measurable.ite measurableSet_Iio (grad_path_cont ψ hψ b hg p.2 i).measurable
        measurable_const)
  exact hL.const_smul ((bumpW b.δ N)^2)

/-- Coordinates of a path are continuous. -/
theorem coord_cont (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) (i : Fin N) :
    Continuous (fun u : ℝ => (blockPath b u i).1) ∧ Continuous (fun u : ℝ => (blockPath b u i).2) := by
  have hcont := (blockPath_regular b hg).1
  exact ⟨continuous_fst.comp ((continuous_apply i).comp hcont),
    continuous_snd.comp ((continuous_apply i).comp hcont)⟩

/-- A bounded measurable real function is integrable on `[0,t]`. -/
theorem integrableOn_bdd_real (f : ℝ → ℝ) (hf : Measurable f) (t M : ℝ)
    (hb : ∀ u ∈ Icc 0 t, |f u| ≤ M) : IntegrableOn f (Icc 0 t) := by
  refine Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun u hu => ?_))
  rw [Real.norm_eq_abs]
  exact hb u hu

/-- Sum over a finite set of uniformly bounded reals. -/
theorem abs_sum_le_N' (S : Finset (Fin N)) (g : Fin N → ℝ) (M : ℝ) (hM : 0 ≤ M) (hg : ∀ i, |g i| ≤ M) :
    |∑ i ∈ S, g i| ≤ N * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_N_mul S (fun i => |g i|) M hg hM)

/-- Sum over a finite set of uniformly bounded vectors. -/
theorem norm_sum_le_N' (S : Finset (Fin N)) (g : Fin N → Pos) (M : ℝ) (hM : 0 ≤ M) (hg : ∀ i, ‖g i‖ ≤ M) :
    ‖∑ i ∈ S, g i‖ ≤ N * M :=
  (norm_sum_le _ _).trans (sum_le_N_mul S (fun i => ‖g i‖) M hg hM)

/-- The uniform bound on the forces along the path on `[0,t]`. -/
theorem force_uniform_bound (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (t : ℝ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ i : Fin N, ∀ u ∈ Icc 0 t, ‖force b.δ b.σ (blockPath b u) i‖ ≤ Cf := by
  have hF : ∀ i : Fin N, ∃ C : ℝ, ∀ u ∈ Icc 0 t, ‖force b.δ b.σ (blockPath b u) i‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (path_facts b hg hσ hσ' hN i).1.continuousOn
  choose Cf hCf using hF
  refine ⟨∑ i, |Cf i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), fun i u hu => ?_⟩
  exact (hCf i u hu).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Cf j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

/-- The pair force of a single pair is bounded uniformly. -/
theorem pair_force_bound (δ σ : ℝ) (hε : 0 < coreRadius δ N) (hσ : 0 < σ) (hσ' : σ < 1)
    (x : Pos) : ‖charge N • coreForce (coreRadius δ N) σ x‖ ≤ charge N * (coreRadius δ N)^(-2:ℝ) := by
  rw [norm_smul, Real.norm_of_nonneg (charge_nonneg' N)]
  exact mul_le_mul_of_nonneg_left ((RepulsiveChaos.coreForce_bound hε hσ hσ').2 x) (charge_nonneg' N)

/-- Measurability of one pair force along the path. -/
theorem pair_G_meas (b : PhysicalBlock N) (hN : 1 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ : 0 < b.σ)
    (hσ' : b.σ < 1) (i j : Fin N) :
    Measurable (fun u : ℝ => charge N • coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1 - (blockPath b u j).1)) := by
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hcf := (RepulsiveChaos.coreForce_bound hε hσ hσ').1
  exact ((hcf.comp ((coord_cont b hg i).1.sub (coord_cont b hg j).1)).const_smul (charge N)).measurable

/-- The set of times at which `j` is an active label above `i`. -/
theorem meas_set_filter_mem (b : PhysicalBlock N) (es : List (GroupEntry N)) (i j : Fin N) :
    MeasurableSet {u : ℝ | j ∈ (blockActive b es u).filter (fun j => i < j)} := by
  by_cases hij : i < j
  · have e : {u : ℝ | j ∈ (blockActive b es u).filter (fun j => i < j)} = {u : ℝ | j ∈ blockActive b es u} := by
      ext u; simp [hij]
    rw [e]; exact measurableSet_mem_blockActive b es j
  · have e : {u : ℝ | j ∈ (blockActive b es u).filter (fun j => i < j)} = ∅ := by
      ext u; simp [hij]
    rw [e]; exact MeasurableSet.empty

/-- (BE4a) The force integrand is integrable on `[0,t]`. -/
theorem hint1_integrable (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (hl0 : 0 ≤ b.len) (hlH : b.len ≤ blockH N)
    (es : List (GroupEntry N)) (t : ℝ) (ht : t ∈ Icc 0 b.len) (Cψ : ℝ) (hCψ0 : 0 ≤ Cψ)
    (hC : ∀ u ∈ Icc 0 b.len, ∀ z : Phase,
      ‖gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2‖ ≤ Cψ * bumpW b.δ N) :
    IntegrableOn (fun u => ∑ i ∈ blockActive b es u, inner ℝ (force b.δ b.σ (blockPath b u) i)
      (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)) (Icc 0 t) := by
  obtain ⟨Cf, hCf0, hCf⟩ := force_uniform_bound b hg hσ hσ' hN t
  have hW := (bump_scales_pos b hN).1
  have hMc : 0 ≤ Cψ * bumpW b.δ N := mul_nonneg hCψ0 hW.le
  have hsub : ∀ u ∈ Icc 0 t, u ∈ Icc 0 b.len := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  refine integrableOn_bdd_real _ ?_ t (N * (Cf * (Cψ * bumpW b.δ N))) ?_
  · exact active_sum_meas b es (fun i u => inner ℝ (force b.δ b.σ (blockPath b u) i)
      (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2))
      (fun i => ((path_facts b hg hσ hσ' hN i).1.measurable).inner (encGrad_path_meas ψ hψ b hg es i))
  · intro u hu
    refine abs_sum_le_N' _ _ _ (mul_nonneg hCf0 hMc) (fun i => ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (hCf i u hu) (hC u (hsub u hu) (blockPath b u i))
      (norm_nonneg _) hCf0)

/-- (BE4b) The exterior integrand is integrable on `[0,t]`. -/
theorem hint2_integrable (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (hl0 : 0 ≤ b.len) (hlH : b.len ≤ blockH N)
    (es : List (GroupEntry N)) (t : ℝ) (ht : t ∈ Icc 0 b.len) (Cψ : ℝ) (hCψ0 : 0 ≤ Cψ)
    (hC : ∀ u ∈ Icc 0 b.len, ∀ z : Phase,
      ‖gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2‖ ≤ Cψ * bumpW b.δ N) :
    IntegrableOn (fun u => ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
        charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1))
        (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)) (Icc 0 t) := by
  have hW := (bump_scales_pos b hN).1
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (charge_nonneg' N) (Real.rpow_nonneg hε.le _)
  have hMc : 0 ≤ Cψ * bumpW b.δ N := mul_nonneg hCψ0 hW.le
  have hsub : ∀ u ∈ Icc 0 t, u ∈ Icc 0 b.len := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  refine integrableOn_bdd_real _ ?_ t (N * ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ)) * (Cψ * bumpW b.δ N))) ?_
  · refine active_sum_meas b es (fun i u => inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
        charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1))
        (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)) (fun i => ?_)
    exact (inactive_sum_meas b es (fun l u => charge N • coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1 - (blockPath b u l).1)) (fun l => pair_G_meas b hN hg hσ hσ' i l)).inner
      (encGrad_path_meas ψ hψ b hg es i)
  · intro u hu
    refine abs_sum_le_N' _ _ _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hK0) hMc) (fun i => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine mul_le_mul ?_ (hC u (hsub u hu) (blockPath b u i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg N) hK0)
    exact norm_sum_le_N' _ _ _ hK0 (fun l => pair_force_bound b.δ b.σ hε hσ hσ' _)

/-- (BE4c) The signed integrand is integrable on `[0,t]`. -/
theorem hint3_integrable (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hN : 1 ≤ N) (hl0 : 0 ≤ b.len) (hlH : b.len ≤ blockH N)
    (es : List (GroupEntry N)) (t : ℝ) (ht : t ∈ Icc 0 b.len) (Cψ : ℝ) (hCψ0 : 0 ≤ Cψ)
    (hC : ∀ u ∈ Icc 0 b.len, ∀ z : Phase,
      ‖gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2‖ ≤ Cψ * bumpW b.δ N) :
    IntegrableOn (fun u => ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
        inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u j).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2 -
            gradient (fun v => encounterBump ψ b es u ((blockPath b u j).1, v)) (blockPath b u j).2)) (Icc 0 t) := by
  have hW := (bump_scales_pos b hN).1
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (charge_nonneg' N) (Real.rpow_nonneg hε.le _)
  have hMc : 0 ≤ Cψ * bumpW b.δ N := mul_nonneg hCψ0 hW.le
  have hsub : ∀ u ∈ Icc 0 t, u ∈ Icc 0 b.len := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  -- the inner sum rewritten as a sum over all labels with an indicator
  set H : Fin N → Fin N → ℝ → ℝ := fun i j u => inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
    ((blockPath b u i).1 - (blockPath b u j).1))
    (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2 -
      gradient (fun v => encounterBump ψ b es u ((blockPath b u j).1, v)) (blockPath b u j).2) with hHdef
  have hHm : ∀ i j, Measurable (H i j) := fun i j =>
    (pair_G_meas b hN hg hσ hσ' i j).inner
      ((encGrad_path_meas ψ hψ b hg es i).sub (encGrad_path_meas ψ hψ b hg es j))
  have e : (fun u => ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j), H i j u) =
      fun u => ∑ i ∈ blockActive b es u, ∑ j, if j ∈ (blockActive b es u).filter (fun j => i < j) then H i j u else 0 := by
    funext u
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine integrableOn_bdd_real _ ?_ t (N * (N * (charge N * (coreRadius b.δ N)^(-2:ℝ) * (2 * (Cψ * bumpW b.δ N))))) ?_
  · rw [e]
    refine active_sum_meas b es (fun i u => ∑ j, if j ∈ (blockActive b es u).filter (fun j => i < j) then H i j u else 0)
      (fun i => Finset.measurable_sum _ (fun j _ =>
        Measurable.ite (meas_set_filter_mem b es i j) (hHm i j) measurable_const))
  · intro u hu
    have hA : ∀ i : Fin N, ‖gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2‖
        ≤ Cψ * bumpW b.δ N := fun i => hC u (hsub u hu) (blockPath b u i)
    refine abs_sum_le_N' _ _ ((N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ) * (2 * (Cψ * bumpW b.δ N))))
      (mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hK0 (mul_nonneg zero_le_two hMc))) (fun i => ?_)
    refine abs_sum_le_N' _ _ (charge N * (coreRadius b.δ N)^(-2:ℝ) * (2 * (Cψ * bumpW b.δ N)))
      (mul_nonneg hK0 (mul_nonneg zero_le_two hMc)) (fun j => ?_)
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul (pair_force_bound b.δ b.σ hε hσ hσ' _) ?_
      (norm_nonneg _) hK0)
    refine (norm_sub_le _ _).trans ?_
    linarith [hA i, hA j]

end RepulsiveChaos.BlockTestSplit
