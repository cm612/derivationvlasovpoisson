module
public import RepulsiveChaos.Blocks.Mixed.Path
public import RepulsiveChaos.Blocks.Mixed.Kernel

/-! Slice estimates of the mixed-impulse split (MS18-MS21). -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set
open Classical

/-! ### Helpers for MS20 -/

lemma coreForce_norm_neg (ε σ : ℝ) (x : Pos) : ‖coreForce ε σ (-x)‖ = ‖coreForce ε σ x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hx' : -x ≠ 0 := neg_ne_zero.2 hx
    unfold coreForce
    rw [if_neg hx', if_neg hx]
    simp only [norm_neg]
    split_ifs
    · simp [CoulombCutoff.coulombKernel, norm_smul]
    · simp [norm_smul]

/-- The core force points along `x` with the norm `‖coreForce‖`. -/
lemma coreForce_eq_norm_smul (ε σ : ℝ) (hε : 0 < ε) (x : Pos) :
    coreForce ε σ x = ‖coreForce ε σ x‖ • (‖x‖⁻¹ • x) := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set c : ℝ := if ε ≤ ‖x‖ then (‖x‖ ^ 3)⁻¹ else ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ) with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    split_ifs
    · exact inv_nonneg.2 (pow_nonneg (norm_nonneg _) 3)
    · exact mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hε.le) _)
  have hcf : coreForce ε σ x = c • x := by
    unfold coreForce
    rw [if_neg hx, hcdef]
    split_ifs with h
    · rw [coulomb_kernel_one_eq]
    · rfl
  rw [hcf, norm_smul, Real.norm_of_nonneg hc0, smul_smul]
  congr 1
  field_simp

lemma velJ_selfadj (W : ℝ) (hW : 0 < W) (v x y : Pos) :
    inner ℝ (fderiv ℝ (velocityJ W) v x) y = inner ℝ x (fderiv ℝ (velocityJ W) v y) := by
  rw [velocityJ_fderiv W hW v x, velocityJ_fderiv W hW v y]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x v, real_inner_comm y v]
  ring

/-- The number of sources in the support of `i` is at most `|Cocc| L³` (packing at `X_i(u)`). -/
lemma sup_card_le {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t Cocc : ℝ)
    (hS : MixedSetting b es t Cocc) (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin N) :
    (((mixedJ b).filter (fun j => ‖relX b es u i j‖ < 2 * groupRadius N)).card : ℝ) ≤
      |Cocc| * logScale N ^ 3 := by
  obtain ⟨hε, -, -, -, -, -, -, hL1⟩ := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  have hL0 : 0 ≤ logScale N := by linarith
  have hsub : (mixedJ b).filter (fun j => ‖relX b es u i j‖ < 2 * groupRadius N) ⊆
      Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
        ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2 * groupRadius N) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj1).2, hj2.le⟩
  have hc := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
  refine hc.trans ((hS.packing u hu ((blockPath b u i).1)).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_abs_self Cocc) (pow_nonneg hL0 3)


/-! ### Pair facts for MS20 -/

lemma pf_symm {N : ℕ} (δ σ : ℝ) (Z : Fin N → Pos × Pos) (i l : Fin N) :
    physicalPairForce δ σ Z l i = physicalPairForce δ σ Z i l := by
  unfold physicalPairForce
  rw [← neg_sub (Z i).1 (Z l).1, coreForce_norm_neg]

lemma pn_antisymm (x y : Pos) :
    ‖y - x‖⁻¹ • (y - x) = -(‖x - y‖⁻¹ • (x - y)) := by
  rw [← neg_sub x y, norm_neg, smul_neg]

lemma pf_smul_eq {N : ℕ} (δ σ : ℝ) (hε : 0 < coreRadius δ N) (x y : Pos) :
    charge N • coreForce (coreRadius δ N) σ (x - y) =
      (charge N * ‖coreForce (coreRadius δ N) σ (x - y)‖) • (‖x - y‖⁻¹ • (x - y)) := by
  have h := coreForce_eq_norm_smul (coreRadius δ N) σ hε (x - y)
  conv_lhs => rw [h]
  exact smul_smul _ _ _

lemma pf_dist {N : ℕ} (δ σ : ℝ) (hδ : 0 < δ) (hσ : σ ≤ 1) (hN : 2 ≤ N) (x y : Pos) :
    (charge N * ‖coreForce (coreRadius δ N) σ (x - y)‖) * ‖x - y‖ ≤ scatterS δ N ^ 2 := by
  have hN0 : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc : 0 < charge N := inv_pos.2 hN0
  have hε : 0 < coreRadius δ N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hb := (core_force_bounds (coreRadius δ N) σ hε hσ (x - y)).2
  have hs2 : scatterS δ N ^ 2 = charge N / coreRadius δ N := by
    unfold scatterS
    rw [Real.sq_sqrt (div_nonneg hc.le hε.le)]
  rw [hs2]
  have e : charge N * ‖coreForce (coreRadius δ N) σ (x - y)‖ * ‖x - y‖ =
      charge N * (‖coreForce (coreRadius δ N) σ (x - y)‖ * ‖x - y‖) := by ring
  rw [e, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hb hc.le


/-- (MS19) Exterior acceleration. -/
theorem slice_exterior_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      ∀ u ∈ Icc 0 t,
      |∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))| ≤
        K * logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u := by
  obtain ⟨K0, hK0, hK⟩ := cutG_bounds χ hχ
  refine ⟨3 * K0 * (|Cocc| + 1), ?_, ?_⟩
  · nlinarith [abs_nonneg Cocc]
  intro N b es t hS u hu
  obtain ⟨hε, hεg, -, -, -, hW0, -, hL1⟩ := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  have hgR : 0 < groupRadius N := lt_of_lt_of_le hε hεg
  have hc0 : 0 ≤ charge N := inv_nonneg.2 (Nat.cast_nonneg N)
  have hL0 : 0 ≤ logScale N := by linarith
  -- pointwise bound on each term
  have key_term : ∀ i j, |inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))| ≤
      (if ‖relX b es u i j‖ < 2 * groupRadius N then
        (3 * K0 * logScale N / bumpW b.δ N ^ 2) * ‖accelExt b es u i‖ else 0) := by
    intro i j
    split_ifs with h
    · have h1 : ‖cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j)‖ ≤ K0 * logScale N :=
        ((hK b.δ N hS.delta_pos hS.delta_le hS.two_le (relX b es u i j) 0).1)
      have h2 : ‖fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i)‖ ≤
          3 / bumpW b.δ N ^ 2 * ‖accelExt b es u i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (velocityJ_fderiv_opNorm_le _ hW0 _) (norm_nonneg _))
      calc |inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))|
          ≤ ‖cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j)‖ *
              ‖fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (K0 * logScale N) * (3 / bumpW b.δ N ^ 2 * ‖accelExt b es u i‖) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by linarith) hL0)
        _ = (3 * K0 * logScale N / bumpW b.δ N ^ 2) * ‖accelExt b es u i‖ := by ring
    · have h0 : cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j) = 0 :=
        cutG_eq_zero_of_far χ hχ _ _ hgR _ (by linarith [not_lt.1 h])
      rw [h0, inner_zero_left, abs_zero]
  -- the number of supported sources is at most `|Cocc| L³` (packing at `X_i(u)`)
  have hcount : ∀ i, (((mixedJ b).filter (fun j => ‖relX b es u i j‖ < 2 * groupRadius N)).card : ℝ) ≤
      |Cocc| * logScale N ^ 3 := by
    intro i
    have hsub : (mixedJ b).filter (fun j => ‖relX b es u i j‖ < 2 * groupRadius N) ⊆
        Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
          ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2 * groupRadius N) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj1).2, hj2.le⟩
    have hc := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
    refine hc.trans ((hS.packing u hu ((blockPath b u i).1)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_abs_self Cocc) (pow_nonneg hL0 3)
  -- the norm of the exterior acceleration is at most the sum of the pair forces
  have hacc : ∀ i, ‖accelExt b es u i‖ ≤
      ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u), physicalPairForce b.δ b.σ (blockPath b u) i l := by
    intro i
    unfold accelExt
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg hc0]
    exact le_of_eq rfl
  have hpf : ∀ i l, 0 ≤ physicalPairForce b.δ b.σ (blockPath b u) i l := fun i l =>
    mul_nonneg hc0 (norm_nonneg _)
  have hextY : 0 ≤ extY b es u := by
    unfold extY
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hpf i l
  have hcst : 0 ≤ 3 * K0 * logScale N / bumpW b.δ N ^ 2 := by
    apply div_nonneg _ (sq_nonneg _)
    have : 0 ≤ K0 := by linarith
    positivity
  calc |∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))|
      ≤ ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          |inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelExt b es u i))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          (if ‖relX b es u i j‖ < 2 * groupRadius N then
            (3 * K0 * logScale N / bumpW b.δ N ^ 2) * ‖accelExt b es u i‖ else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key_term i j
    _ ≤ ∑ i ∈ blockActive b es u, (|Cocc| * logScale N ^ 3) *
          ((3 * K0 * logScale N / bumpW b.δ N ^ 2) * ‖accelExt b es u i‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount i) (mul_nonneg hcst (norm_nonneg _))
    _ ≤ ∑ i ∈ blockActive b es u, (|Cocc| * logScale N ^ 3) *
          ((3 * K0 * logScale N / bumpW b.δ N ^ 2) *
            ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u), physicalPairForce b.δ b.σ (blockPath b u) i l) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hacc i) hcst)
          (mul_nonneg (abs_nonneg _) (pow_nonneg hL0 3))
    _ = (|Cocc| * logScale N ^ 3 * (3 * K0 * logScale N / bumpW b.δ N ^ 2)) * extY b es u := by
        simp only [extY, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        ring
    _ ≤ 3 * K0 * (|Cocc| + 1) * logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u := by
        have hpos : 0 ≤ 3 * K0 * logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u := by
          apply mul_nonneg _ hextY
          apply div_nonneg _ (sq_nonneg _)
          have : 0 ≤ K0 := by linarith
          positivity
        have e : 3 * K0 * (|Cocc| + 1) * logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u =
            (|Cocc| * logScale N ^ 3 * (3 * K0 * logScale N / bumpW b.δ N ^ 2)) * extY b es u +
              3 * K0 * logScale N ^ 4 / bumpW b.δ N ^ 2 * extY b es u := by
          ring
        linarith

/-- (MS18) Radial part summed over the pairs `i ∈ B u`, `j ∈ J`. -/
theorem slice_radial_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      4 * K * logScale N * (b.C₀ * blockH N) ≤ bumpW b.δ N → b.C₀ * blockH N ≤ bumpW b.δ N / 4 →
      ∀ u ∈ Icc 0 t, RegTime b es u →
      (1/2) * gainSum b es u - 2 * K * logScale N / groupRadius N * (blockBudget b : ℝ) * (Cocc * logScale N ^ 3) ≤
        ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j) ((blockPath b u i).2 - contVel b es u j))
            (velocityJ (bumpW b.δ N) (relVel b u i j)) := by
  obtain ⟨K, hK1, hK⟩ := pair_radial_lower χ hχ
  refine ⟨K, hK1, ?_⟩
  intro N b es t hS hW1 hW2 u hu hreg
  obtain ⟨hε, hεg, -, -, -, hW0, -, hL1⟩ := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  have hgR : 0 < groupRadius N := lt_of_lt_of_le hε hεg
  have hL0 : 0 ≤ logScale N := by linarith
  have huI : u ∈ Icc 0 b.len := ⟨hu.1, hu.2.trans hS.t_mem.2⟩
  have hut : u ≤ t := hu.2
  set d0 := max (b.C₀ * blockH N) 0 with hd0def
  have hd0 : 0 ≤ d0 := le_max_right _ _
  have hWd : 4 * K * logScale N * d0 ≤ bumpW b.δ N := by
    rcases le_total (b.C₀ * blockH N) 0 with h | h
    · rw [hd0def, max_eq_right h, mul_zero]; exact hW0.le
    · rw [hd0def, max_eq_left h]; exact hW1
  -- the pairwise bound
  have hpair : ∀ i ∈ blockActive b es u, ∀ j ∈ mixedJ b,
      (1/2) * pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j) -
        (if groupRadius N < ‖relX b es u i j‖ ∧ ‖relX b es u i j‖ ≤ 2 * groupRadius N then
          2 * K * logScale N / groupRadius N else 0) ≤
      inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j) ((blockPath b u i).2 - contVel b es u j))
        (velocityJ (bumpW b.δ N) (relVel b u i j)) := by
    intro i hi j hj
    set δv := contVel b es u j - (blockInitial b j).2 with hδdef
    have he : relVel b u i j - δv = (blockPath b u i).2 - contVel b es u j := by
      rw [hδdef]; unfold relVel; abel
    have hsplit := (mem_blockActive_iff_enterMoment b es hS.valid hS.len_nonneg j)
    -- the source velocity offset
    have hδ : ‖δv‖ ≤ d0 := by
      by_cases hlt : u < enterMoment b es j
      · have hjB : j ∉ blockActive b es u := fun h =>
          absurd (((hsplit.2 u huI).1 h).2) (not_le.2 hlt)
        have hc : contVel b es u j = (blockPath b u j).2 := by
          unfold contVel; rw [if_pos hlt]
        rw [hδdef, hc]
        exact (hS.valid.2.1 u huI j hjB).trans (le_max_left _ _)
      · have hc : contVel b es u j = (blockInitial b j).2 := by
          unfold contVel; rw [if_neg hlt]
        rw [hδdef, hc, sub_self, norm_zero]
        exact hd0
    have hcond : ‖relX b es u i j‖ ≤ groupRadius N → δv = 0 ∨ bumpW b.δ N / 2 ≤ ‖relVel b u i j‖ := by
      intro hxg
      by_cases hlt : u < enterMoment b es j
      · have hjB : j ∉ blockActive b es u := fun h =>
          absurd (((hsplit.2 u huI).1 h).2) (not_le.2 hlt)
        have hcp : continuedPosition b es u j = (blockPath b u j).1 := by
          unfold continuedPosition; rw [if_pos hlt.le]
        have hpd : pairDist (blockPath b u) i j ≤ groupRadius N := by
          unfold pairDist
          rw [← hcp]
          exact hxg
        exact Or.inr (((source_structure hS hu hreg (j := j)).2.2 i hi hjB hpd).2 hW2)
      · left
        have hc : contVel b es u j = (blockInitial b j).2 := by
          unfold contVel; rw [if_neg hlt]
        rw [hδdef, hc, sub_self]
    have := hK b.δ N hS.delta_pos hS.delta_le hS.two_le d0 hd0 hWd (relX b es u i j) (relVel b u i j) δv hcond hδ
    rw [he] at this
    exact this
  have hcardB : ((blockActive b es u).card : ℝ) ≤ (blockBudget b : ℝ) := by
    have hsubB : blockActive b es u ⊆ blockActive b es t := fun i hi => BlockTestSplit.mono_blockActive b es hi hut
    exact_mod_cast (Finset.card_le_card hsubB).trans hS.card_le
  have hCL : 0 ≤ Cocc * logScale N ^ 3 := le_trans (Nat.cast_nonneg _) (hS.packing u hu 0)
  set c := 2 * K * logScale N / groupRadius N with hcdef
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hL0) hgR.le
  have hper : ∀ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
      (if groupRadius N < ‖relX b es u i j‖ ∧ ‖relX b es u i j‖ ≤ 2 * groupRadius N then c else 0) ≤
        c * (Cocc * logScale N ^ 3) := by
    intro i _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm c]
    apply mul_le_mul_of_nonneg_right _ hc0
    have hsub : (mixedJ b).filter (fun j => groupRadius N < ‖relX b es u i j‖ ∧
        ‖relX b es u i j‖ ≤ 2 * groupRadius N) ⊆
        Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
          ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2 * groupRadius N) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj1).2, hj2.2⟩
    have hc := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
    exact hc.trans (hS.packing u hu ((blockPath b u i).1))
  have hite : ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
      (if groupRadius N < ‖relX b es u i j‖ ∧ ‖relX b es u i j‖ ≤ 2 * groupRadius N then c else 0) ≤
        (blockBudget b : ℝ) * (c * (Cocc * logScale N ^ 3)) := by
    calc _ ≤ ∑ i ∈ blockActive b es u, c * (Cocc * logScale N ^ 3) :=
          Finset.sum_le_sum fun i hi => hper i hi
      _ = ((blockActive b es u).card : ℝ) * (c * (Cocc * logScale N ^ 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (blockBudget b : ℝ) * (c * (Cocc * logScale N ^ 3)) :=
          mul_le_mul_of_nonneg_right hcardB (mul_nonneg hc0 hCL)
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
  have hL : ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
      ((1/2) * pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j) -
        (if groupRadius N < ‖relX b es u i j‖ ∧ ‖relX b es u i j‖ ≤ 2 * groupRadius N then c else 0)) =
      (1/2) * gainSum b es u - ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
        (if groupRadius N < ‖relX b es u i j‖ ∧ ‖relX b es u i j‖ ≤ 2 * groupRadius N then c else 0) := by
    unfold gainSum
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  linarith [hsum, hL, hite]


/-! ### MS20 helpers -/

lemma relX_sub {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i l j : Fin N) :
    relX b es u i j - relX b es u l j = (blockPath b u i).1 - (blockPath b u l).1 := by
  unfold relX; abel

lemma relVel_sub {N : ℕ} (b : PhysicalBlock N) (u : ℝ) (i l j : Fin N) :
    relVel b u i j - relVel b u l j = (blockPath b u i).2 - (blockPath b u l).2 := by
  unfold relVel; abel

lemma pairGain_nonneg' (ε g W : ℝ) (x v : Pos) (hε : 0 < ε) (hW : 0 < W) :
    0 ≤ pairGain ε g W x v := by
  unfold pairGain
  split_ifs
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith [pow_pos hW 2, sq_nonneg ‖v‖]))
  · exact le_rfl

lemma sum_ind_le' {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t Cocc : ℝ)
    (hS : MixedSetting b es t Cocc) (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin N) :
    ∑ j ∈ mixedJ b, (if ‖relX b es u i j‖ < 2 * groupRadius N then (1:ℝ) else 0) ≤
      |Cocc| * logScale N ^ 3 := by
  rw [Finset.sum_boole]
  exact sup_card_le b es t Cocc hS u hu i

lemma ind_or_le (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∨ q then (1:ℝ) else 0) ≤ (if p then (1:ℝ) else 0) + (if q then (1:ℝ) else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma accelInt_eq_pairs {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ)
    (hε : 0 < coreRadius b.δ N) (i : Fin N) :
    accelInt b es u i = ∑ l ∈ (blockActive b es u).erase i,
      (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) •
        (‖(blockPath b u i).1 - (blockPath b u l).1‖⁻¹ • ((blockPath b u i).1 - (blockPath b u l).1)) := by
  unfold accelInt
  exact Finset.sum_congr rfl (fun l _ => pf_smul_eq b.δ b.σ hε _ _)

lemma swap3 {ι κ : Type*} (B : Finset ι) (F : ι → Finset ι) (J : Finset κ) (f : ι → ι → κ → ℝ) :
    ∑ j ∈ J, ∑ i ∈ B, ∑ l ∈ F i, f i l j = ∑ i ∈ B, ∑ l ∈ F i, ∑ j ∈ J, f i l j := by
  refine (Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- (MS20) Internal accelerations (`slice_internal_lower`). -/
theorem slice_internal_lower (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Cocc : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ), MixedSetting b es t Cocc →
      ∀ u ∈ Icc 0 t,
      -(K * logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u +
          K * logScale N ^ 4 * scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 / (groupRadius N * bumpW b.δ N ^ 2) +
          K * logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u) ≤
        ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
            (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i)) := by
  obtain ⟨K0, hK0, hpair⟩ := internal_pair_lower χ hχ
  refine ⟨2 * K0 * (|Cocc| + 1), by nlinarith [abs_nonneg Cocc], ?_⟩
  intro N b es t hS u hu
  obtain ⟨hε, hεg, -, -, -, hW0, -, hL1⟩ := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  have hg0 : 0 < groupRadius N := lt_of_lt_of_le hε hεg
  have hL0 : 0 < logScale N := by linarith
  have hδ := hS.delta_pos
  have hδ' := hS.delta_le
  have hN := hS.two_le
  have hσ := hS.sigma_le
  have hBk : (blockActive b es u).card ≤ blockBudget b :=
    (Finset.card_le_card (fun i hi => BlockTestSplit.mono_blockActive b es hi hu.2)).trans hS.card_le
  have hkR : ((blockActive b es u).card : ℝ) ≤ (blockBudget b : ℝ) := by exact_mod_cast hBk
  have hk0 : (0:ℝ) ≤ (blockBudget b : ℝ) := by positivity
  have hcardF : ∀ i : Fin N, (((blockActive b es u).filter (fun l => i < l)).card : ℝ) ≤ (blockBudget b : ℝ) := by
    intro i
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hBk
  have hdist : ∀ i l : Fin N, i ≠ l → (blockPath b u i).1 ≠ (blockPath b u l).1 :=
    fun i l h => (blockPath_regular b hS.good).2.1 u i l h
  have hsup : ∀ l : Fin N, ∑ j ∈ mixedJ b, (if ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0)
      ≤ |Cocc| * logScale N ^ 3 := fun l => sum_ind_le' b es t Cocc hS u hu l
  have hM0 : 0 ≤ |Cocc| * logScale N ^ 3 := mul_nonneg (abs_nonneg _) (pow_nonneg hL0.le 3)
  have hphys : ∀ i l : Fin N,
      0 ≤ charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖ :=
    fun i l => mul_nonneg (by unfold charge; positivity) (norm_nonneg _)
  have hG0 : ∀ i : Fin N, 0 ≤ ∑ j ∈ mixedJ b,
      pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j) :=
    fun i => Finset.sum_nonneg (fun j _ => pairGain_nonneg' _ _ _ _ _ hε hW0)
  have hGS0 : 0 ≤ gainSum b es u := Finset.sum_nonneg (fun i _ => hG0 i)
  have hY0 : 0 ≤ impY b es u :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hphys i j) (norm_nonneg _)))
  have hD : ∀ j : Fin N, ∀ i : Fin N, ∀ x y : Pos,
      inner ℝ (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) x) y =
        inner ℝ x (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) y) :=
    fun j i x y => velJ_selfadj _ hW0 _ x y
  have hF : ∀ i l : Fin N,
      charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖ =
        charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u l).1 - (blockPath b u i).1)‖ := by
    intro i l
    rw [← neg_sub (blockPath b u i).1 (blockPath b u l).1, coreForce_norm_neg]
  have hn : ∀ i l : Fin N,
      ‖(blockPath b u l).1 - (blockPath b u i).1‖⁻¹ • ((blockPath b u l).1 - (blockPath b u i).1) =
        -(‖(blockPath b u i).1 - (blockPath b u l).1‖⁻¹ • ((blockPath b u i).1 - (blockPath b u l).1)) :=
    fun i l => pn_antisymm _ _
  obtain ⟨Xt, hXt⟩ : ∃ Xt : Fin N → Fin N → Fin N → ℝ, ∀ i l j, Xt i l j =
      (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
          ‖relVel b u i j - relVel b u l j‖ / bumpW b.δ N ^ 3 *
            (if ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0) +
        scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j) +
            (if ‖relX b es u i j‖ < 2 * groupRadius N ∨ ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0)
              / groupRadius N) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Qt, hQt⟩ : ∃ Q : Fin N → Fin N → Fin N → ℝ, ∀ i l j, Q i l j =
      (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
        inner ℝ (‖(blockPath b u i).1 - (blockPath b u l).1‖⁻¹ • ((blockPath b u i).1 - (blockPath b u l).1))
          (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j)
              (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j)) -
            fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u l j)
              (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u l j))) := ⟨_, fun _ _ _ => rfl⟩
  -- the symmetrization identity, summed over `j` first
  have hid : ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
      inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
        (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i)) =
      ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b, Qt i l j := by
    refine (Finset.sum_comm).trans ?_
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans
      (swap3 (blockActive b es u) (fun i => (blockActive b es u).filter (fun l => i < l)) (mixedJ b) Qt)
    have hL : ∀ i ∈ blockActive b es u,
        inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
          (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelInt b es u i)) =
        inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
          (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j)
            (∑ l ∈ (blockActive b es u).erase i,
              (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) •
                (‖(blockPath b u i).1 - (blockPath b u l).1‖⁻¹ • ((blockPath b u i).1 - (blockPath b u l).1)))) :=
      fun i _ => by rw [accelInt_eq_pairs b es u hε i]
    rw [Finset.sum_congr rfl hL]
    have hsym := internal_symmetrize (blockActive b es u)
      (fun i => cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (fun i => fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j)) (hD j)
      (fun i l => charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖)
      hF
      (fun i l => ‖(blockPath b u i).1 - (blockPath b u l).1‖⁻¹ • ((blockPath b u i).1 - (blockPath b u l).1))
      hn
    simp only [hQt]
    exact hsym
  -- the pointwise bound from `internal_pair_lower`
  have hQ : ∀ i ∈ blockActive b es u, ∀ l ∈ (blockActive b es u).filter (fun l => i < l), ∀ j ∈ mixedJ b,
      -(K0 * logScale N * Xt i l j) ≤ Qt i l j := by
    intro i _ l hl j _
    have hil : i < l := (Finset.mem_filter.1 hl).2
    have hne : relX b es u i j ≠ relX b es u l j := by
      intro h
      apply hdist i l (ne_of_lt hil)
      have h0 : relX b es u i j - relX b es u l j = 0 := by rw [h, sub_self]
      rw [relX_sub] at h0
      exact sub_eq_zero.1 h0
    have hFd : (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
        ‖relX b es u i j - relX b es u l j‖ ≤ scatterS b.δ N ^ 2 := by
      rw [relX_sub]; exact pf_dist b.δ b.σ hδ hσ hN _ _
    have h := hpair b.δ N hδ hδ' hN (relX b es u i j) (relX b es u l j) (relVel b u i j) (relVel b u l j)
      _ (hphys i l) hne hFd
    rw [relX_sub] at h
    rw [hXt, hQt]
    exact h
  -- per-pair count bound, summed over the sources `j`
  have hper : ∀ i ∈ blockActive b es u, ∀ l ∈ (blockActive b es u).filter (fun l => i < l),
      ∑ j ∈ mixedJ b, Xt i l j ≤
        (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
            ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 * (|Cocc| * logScale N ^ 3) +
          scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (∑ j ∈ mixedJ b, pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
                (relX b es u i j) (relVel b u i j)) +
          scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * (2 * (|Cocc| * logScale N ^ 3) / groupRadius N) := by
    intro i _ l _
    have hc0 : 0 ≤ (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
        ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 :=
      div_nonneg (mul_nonneg (hphys i l) (norm_nonneg _)) (pow_nonneg hW0.le 3)
    have hA : ∑ j ∈ mixedJ b,
        ((charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
          ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3) *
            (if ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0) ≤
        ((charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
          ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3) * (|Cocc| * logScale N ^ 3) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsup l) hc0
    have hB : ∑ j ∈ mixedJ b, scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j) +
            (if ‖relX b es u i j‖ < 2 * groupRadius N ∨ ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0)
              / groupRadius N) ≤
        scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (∑ j ∈ mixedJ b, pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
                (relX b es u i j) (relVel b u i j)) +
          scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * (2 * (|Cocc| * logScale N ^ 3) / groupRadius N) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hg0.le
      calc ∑ j ∈ mixedJ b, (if ‖relX b es u i j‖ < 2 * groupRadius N ∨ ‖relX b es u l j‖ < 2 * groupRadius N
              then (1:ℝ) else 0)
          ≤ ∑ j ∈ mixedJ b, ((if ‖relX b es u i j‖ < 2 * groupRadius N then (1:ℝ) else 0) +
              (if ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0)) :=
            Finset.sum_le_sum (fun j _ => ind_or_le _ _)
        _ = ∑ j ∈ mixedJ b, (if ‖relX b es u i j‖ < 2 * groupRadius N then (1:ℝ) else 0) +
              ∑ j ∈ mixedJ b, (if ‖relX b es u l j‖ < 2 * groupRadius N then (1:ℝ) else 0) :=
            Finset.sum_add_distrib
        _ ≤ |Cocc| * logScale N ^ 3 + |Cocc| * logScale N ^ 3 := add_le_add (hsup i) (hsup l)
        _ = 2 * (|Cocc| * logScale N ^ 3) := by ring
    simp only [hXt, relVel_sub]
    rw [Finset.sum_add_distrib]
    linarith [hA, hB]
  -- the sum over `l` for fixed `i`
  have hstep : ∀ i ∈ blockActive b es u,
      ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b, Xt i l j ≤
        ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
          (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
            ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 * (|Cocc| * logScale N ^ 3) +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (∑ j ∈ mixedJ b, pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
                (relX b es u i j) (relVel b u i j))) +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (2 * (|Cocc| * logScale N ^ 3) / groupRadius N)) := by
    intro i hi
    have hCi : 0 ≤ scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
        (∑ j ∈ mixedJ b, pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
            (relX b es u i j) (relVel b u i j)) :=
      mul_nonneg (by positivity) (hG0 i)
    have hDi : 0 ≤ scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
        (2 * (|Cocc| * logScale N ^ 3) / groupRadius N) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hM0) hg0.le)
    refine (Finset.sum_le_sum (fun l hl => hper i hi l hl)).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hcardF i) hCi))
      (mul_le_mul_of_nonneg_right (hcardF i) hDi)
  -- the total count bound
  have hImp0 : ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
      (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
        ‖(blockPath b u i).2 - (blockPath b u l).2‖ = impY b es u := by
    simp only [impY, physicalPairForce, pairSpeed]
  have hTot : ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b,
      Xt i l j ≤
        (|Cocc| * logScale N ^ 3) / bumpW b.δ N ^ 3 * impY b es u +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * gainSum b es u) +
          (blockBudget b : ℝ) * (blockBudget b : ℝ) *
            (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * (2 * (|Cocc| * logScale N ^ 3) / groupRadius N)) := by
    have hImp : ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
        (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
          ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 * (|Cocc| * logScale N ^ 3) =
        (|Cocc| * logScale N ^ 3) / bumpW b.δ N ^ 3 * impY b es u := by
      have e1 : ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
          (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
            ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 * (|Cocc| * logScale N ^ 3) =
          ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
            (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
              ‖(blockPath b u i).2 - (blockPath b u l).2‖ * ((|Cocc| * logScale N ^ 3) / bumpW b.δ N ^ 3) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
      rw [e1]
      simp only [← Finset.sum_mul]
      rw [hImp0]
      ring
    have hC : ∑ i ∈ blockActive b es u,
        (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (∑ j ∈ mixedJ b, pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
              (relX b es u i j) (relVel b u i j))) =
        (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * gainSum b es u) := by
      unfold gainSum
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hD : ∑ i ∈ blockActive b es u, (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N)) =
        ((blockActive b es u).card : ℝ) * ((blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcd : ((blockActive b es u).card : ℝ) * ((blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) ≤
        (blockBudget b : ℝ) * (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N)) := by
      have hDn : 0 ≤ scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N) :=
        mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hM0) hg0.le)
      have := mul_le_mul_of_nonneg_right hkR (mul_nonneg hk0 hDn)
      linarith [this, show (blockBudget b : ℝ) * ((blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) = (blockBudget b : ℝ) * (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
          (2 * (|Cocc| * logScale N ^ 3) / groupRadius N)) by ring]
    calc _ ≤ ∑ i ∈ blockActive b es u, (∑ l ∈ (blockActive b es u).filter (fun l => i < l),
            (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
              ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 * (|Cocc| * logScale N ^ 3) +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (∑ j ∈ mixedJ b, pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
                (relX b es u i j) (relVel b u i j))) +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) := Finset.sum_le_sum hstep
      _ = (∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
            (charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖) *
              ‖(blockPath b u i).2 - (blockPath b u l).2‖ / bumpW b.δ N ^ 3 * (|Cocc| * logScale N ^ 3)) +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * gainSum b es u) +
          ((blockActive b es u).card : ℝ) * ((blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 *
            (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) := by
          simp only [Finset.sum_add_distrib]
          rw [hC, hD]
      _ ≤ _ := by
          rw [hImp]
          linarith [hcd]
  -- sign flip of the bound
  have hS' : ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b,
      -(K0 * logScale N * Xt i l j) =
        -(K0 * logScale N) * ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l),
          ∑ j ∈ mixedJ b, Xt i l j := by
    simp only [Finset.mul_sum, neg_mul]
  have hsumQ : ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b,
      -(K0 * logScale N * Xt i l j) ≤
        ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b, Qt i l j :=
    Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun l hl => Finset.sum_le_sum
      (fun j hj => hQ i hi l hl j hj)))
  have hc : -(K0 * logScale N) ≤ 0 := neg_nonpos.2 (mul_nonneg (by linarith) hL0.le)
  have hmain : -(K0 * logScale N * ((|Cocc| * logScale N ^ 3) / bumpW b.δ N ^ 3 * impY b es u +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * gainSum b es u) +
          (blockBudget b : ℝ) * (blockBudget b : ℝ) *
            (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * (2 * (|Cocc| * logScale N ^ 3) / groupRadius N)))) ≤
      ∑ i ∈ blockActive b es u, ∑ l ∈ (blockActive b es u).filter (fun l => i < l), ∑ j ∈ mixedJ b,
        -(K0 * logScale N * Xt i l j) := by
    rw [hS']
    have := mul_le_mul_of_nonpos_left hTot hc
    simpa only [neg_mul] using this
  -- the algebra against the target constants
  have hX1 : 0 ≤ logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u :=
    mul_nonneg (div_nonneg (pow_nonneg hL0.le 4) (pow_nonneg hW0.le 3)) hY0
  have hX2 : 0 ≤ logScale N ^ 4 * scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 /
      (groupRadius N * bumpW b.δ N ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hL0.le 4) (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg hg0.le (sq_nonneg _))
  have hX3 : 0 ≤ logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u :=
    mul_nonneg (mul_nonneg (mul_nonneg hL0.le (div_nonneg (sq_nonneg _) (sq_nonneg _))) hk0) hGS0
  have ha1 : K0 * |Cocc| ≤ 2 * K0 * (|Cocc| + 1) := by nlinarith [abs_nonneg Cocc]
  have ha2 : 2 * K0 * |Cocc| ≤ 2 * K0 * (|Cocc| + 1) := by nlinarith [abs_nonneg Cocc]
  have ha3 : K0 ≤ 2 * K0 * (|Cocc| + 1) := by nlinarith [abs_nonneg Cocc]
  have halg : K0 * logScale N * ((|Cocc| * logScale N ^ 3) / bumpW b.δ N ^ 3 * impY b es u +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * gainSum b es u) +
          (blockBudget b : ℝ) * (blockBudget b : ℝ) *
            (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) ≤
      2 * K0 * (|Cocc| + 1) * (logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u) +
        2 * K0 * (|Cocc| + 1) * (logScale N ^ 4 * scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 /
          (groupRadius N * bumpW b.δ N ^ 2)) +
        2 * K0 * (|Cocc| + 1) * (logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) *
          gainSum b es u) := by
    have e1 : K0 * logScale N * ((|Cocc| * logScale N ^ 3) / bumpW b.δ N ^ 3 * impY b es u +
          (blockBudget b : ℝ) * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * gainSum b es u) +
          (blockBudget b : ℝ) * (blockBudget b : ℝ) *
            (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2 * (2 * (|Cocc| * logScale N ^ 3) / groupRadius N))) =
        K0 * |Cocc| * (logScale N ^ 4 / bumpW b.δ N ^ 3 * impY b es u) +
        K0 * (logScale N * (scatterS b.δ N ^ 2 / bumpW b.δ N ^ 2) * (blockBudget b : ℝ) * gainSum b es u) +
        2 * K0 * |Cocc| * (logScale N ^ 4 * scatterS b.δ N ^ 2 * (blockBudget b : ℝ) ^ 2 /
          (groupRadius N * bumpW b.δ N ^ 2)) := by
      field_simp
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right ha1 hX1, mul_le_mul_of_nonneg_right ha2 hX2,
      mul_le_mul_of_nonneg_right ha3 hX3]
  rw [hid]
  refine le_trans (neg_le_neg ?_) (le_trans hmain hsumQ)
  exact le_trans halg (le_of_eq (by ring))

end RepulsiveChaos.MixedSplit
