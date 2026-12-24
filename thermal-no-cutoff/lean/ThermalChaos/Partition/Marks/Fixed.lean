module
public import ThermalChaos.Partition.Marks.Tail
public import ThermalChaos.Infra.OneSided
public import ThermalChaos.Infra.OneSided.Partition.Split
public import ThermalChaos.Setting.Equilibrium

/-! Gate E2b, block P, FM3-FM7 and `fixed_marks_partition` (P6, `rem:fixed`). -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

/-- Positions with a singular difference coincide (both lie in the cell, or the trap). -/
theorem sub_singular_eq (g : Geometry) (x y : Position g) (h : x.val - y.val ∈ singularSet g) :
    x = y := by
  cases g with
  | torus =>
    have hl : x.val - y.val ∈ lattice := h
    apply Subtype.ext
    ext i
    obtain ⟨n, hn⟩ := hl i
    have hx : 0 ≤ x.val i ∧ x.val i < 1 := x.2 i
    have hy : 0 ≤ y.val i ∧ y.val i < 1 := y.2 i
    have hn' : x.val i - y.val i = (n : ℝ) := by simpa using hn
    have h1 : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
    have h2 : (-1 : ℝ) < (n : ℝ) := by linarith [hx.1, hy.2]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    have h5 : n = 0 := by omega
    subst h5
    simp at hn'
    linarith
  | trap ω =>
    have h0 : x.val - y.val = 0 := h
    apply Subtype.ext
    exact sub_eq_zero.1 h0

theorem zero_mem_sing (g : Geometry) : (0 : Pos) ∈ singularSet g := by
  cases g with
  | torus => exact fun i => ⟨0, by simp⟩
  | trap ω => exact Set.mem_singleton _

theorem dist_zero_iff (g : Geometry) (x y : Pos) : distance g x y = 0 ↔ x - y ∈ singularSet g := by
  obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := geometry_facts
  exact (hd g x y).2.2

theorem distance_pos_of_ne (g : Geometry) (x y : Position g) (h : x ≠ y) :
    0 < distance g x.val y.val := by
  have h0 : 0 ≤ distance g x.val y.val := by
    obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := geometry_facts
    exact (hd g x.val y.val).1
  refine lt_of_le_of_ne h0 (fun e => h ?_)
  exact sub_singular_eq g x y ((dist_zero_iff g _ _).1 e.symm)

theorem posDistinct_sub_nonsingular (g : Geometry) {N : ℕ} (X : Fin N → Position g)
    (hX : PosDistinct g X) (i j : Fin N) (hij : i ≠ j) :
    (X i).val - (X j).val ∉ singularSet g := by
  intro hs
  have h0 := (dist_zero_iff g _ _).2 hs
  have := hX i j hij
  linarith

/-- Mass one of the product law of marks and free coordinates is preserved by the coordinate box. -/
theorem pi_coord_null (g : Geometry) {N : ℕ} (F : Fin N → Measure (Position g))
    [∀ j, IsProbabilityMeasure (F j)] (i : Fin N) (s : Set (Position g)) (hs : F i s = 0) :
    Measure.pi F {X : Fin N → Position g | X i ∈ s} = 0 := by
  have e : {X : Fin N → Position g | X i ∈ s} =
      Set.pi univ (Function.update (fun _ => univ) i s) := by
    ext X
    simp only [mem_setOf_eq, mem_univ_pi]
    constructor
    · intro hX j
      by_cases hj : j = i
      · subst hj; simpa using hX
      · simp [Function.update_of_ne hj]
    · intro hX
      simpa using hX i
  rw [e, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hs)

/-- `markedLaw` is a probability measure. -/
theorem fm_prob (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N k : ℕ) (x : Fin N → Position g) : IsProbabilityMeasure (markedLaw g ρ k x) := by
  haveI := mu_probability g Cρ ρ hρ
  unfold markedLaw
  haveI : ∀ i : Fin N, IsProbabilityMeasure
      (if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ) := fun i => by
    split_ifs <;> infer_instance
  infer_instance

/-- Null set of the mu-law: a fixed point is `mu`-a.e. not singular. -/
theorem mu_ae_not_singular (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (x : Position g) :
    ∀ᵐ y ∂mu g ρ, x.val - y.val ∉ singularSet g := by
  haveI := mu_probability g Cρ ρ hρ
  have h0 : mu g ρ {y : Position g | x.val - y.val ∈ singularSet g} = 0 :=
    measure_mono_null (fun y hy => mem_singleton_iff.2 (sub_singular_eq g x y hy).symm)
      (OneSidedProofs.oj_mu_singleton g ρ x)
  exact measure_eq_zero_iff_ae_notMem.1 h0

/-- FM3.  Each of the `≤ k N` mark terms is `≥ -2 b q` (`centered_facts`: `c ≥ -2b`). -/
theorem fm_marks_lower {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (X : Fin N → α) :
    -(2 * k * b) ≤ q N * ∑ i : Fin N,
      if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0 := by
  have hb : 0 ≤ b := hh.b_nonneg
  have hc : ∀ x y, -2 * b ≤ centered ν h x y := fun x y => ((centered_facts ν h b v hh).2.1 x y).2
  have hterm : ∀ i : Fin N, -(2 * b * N) * (if (i : ℕ) < k then (1:ℝ) else 0) ≤
      (if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0) := by
    intro i
    by_cases hi : (i : ℕ) < k
    · simp only [hi, ite_true, mul_one]
      have h1 : ∑ j ∈ Finset.Ioi i, (-2 * b) ≤ ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) :=
        Finset.sum_le_sum (fun j _ => hc _ _)
      have h2 : ((Finset.Ioi i).card : ℝ) ≤ N := by
        have := Finset.card_le_univ (Finset.Ioi i)
        simpa using (Nat.cast_le (α := ℝ)).2 this
      simp only [Finset.sum_const, nsmul_eq_mul] at h1
      nlinarith
    · simp [hi]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.mul_sum, Finset.sum_boole] at hsum
  have hcard : (((Finset.univ : Finset (Fin N)).filter (fun i : Fin N => (i : ℕ) < k)).card : ℝ) ≤ k := by
    have : ((Finset.univ : Finset (Fin N)).filter (fun i : Fin N => (i : ℕ) < k)).card ≤ (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin N => (i : ℕ)) ?_ ?_
      · intro i hi; simpa using hi
      · intro i _ j _ hij; exact Fin.ext (by simpa using hij)
    simpa using (Nat.cast_le (α := ℝ)).2 this
  have hq : q N * N = 1 := by
    unfold q; field_simp
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hq0 : 0 ≤ q N := by unfold q; positivity
  calc -(2 * (k:ℝ) * b) ≤ q N * (-(2 * b * N) * ((Finset.univ.filter (fun i : Fin N => (i:ℕ) < k)).card : ℝ)) := by
        have : -(2 * b * N) * (k:ℝ) ≤ -(2 * b * N) * ((Finset.univ.filter (fun i : Fin N => (i:ℕ) < k)).card : ℝ) := by
          apply mul_le_mul_of_nonpos_left hcard; have := mul_nonneg hb hNpos.le; linarith
        have h3 := mul_le_mul_of_nonneg_left this hq0
        have e : q N * (-(2 * b * N) * (k:ℝ)) = -(2 * (k:ℝ) * b) := by
          rw [show q N * (-(2 * b * N) * (k:ℝ)) = -(2 * b * k) * (q N * N) by ring, hq]; ring
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hq0

/-- FM4.  Measurability of `Bkernel` (needed for `lintegral_map`). -/
theorem bk_measurable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (N n : ℕ) :
    Measurable (fun X : Fin n → α => Bkernel ν h N X) := by
  have hc : Measurable (Function.uncurry (centered ν h)) := (centered_facts ν h b v hh).1
  have hij : ∀ i j : Fin n, Measurable fun X : Fin n → α => centered ν h (X i) (X j) := by
    intro i j
    have hp : Measurable fun X : Fin n → α => ((X i, X j) : α × α) :=
      Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
    have h2 := hc.comp hp
    simpa [Function.comp_def, Function.uncurry] using h2
  unfold Bkernel
  exact (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hij i j))).const_mul _

/-- FM5.  Almost every `markedLaw` array has pairwise distinct positions, if the marks are
distinct.  Pairs of marks are constant; a mark against a free coordinate, and two free coordinates
(through the tail law `fm_tail_law`), meet with probability zero. -/
theorem fm_ae_posDistinct (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) {N : ℕ} (k : ℕ) (x : Fin N → Position g)
    (hx : MarksDistinct g k x) : ∀ᵐ X ∂markedLaw g ρ k x, PosDistinct g X := by
  haveI := mu_probability g Cρ ρ hρ
  haveI := fm_prob g Cρ ρ hρ N k x
  have hxne : ∀ i j : Fin N, i ≠ j → (i : ℕ) < k → (j : ℕ) < k → x i ≠ x j := by
    intro i j hij hi hj e
    have h0 := hx i j hij hi hj
    have e2 : (x i).val = (x j).val := congrArg Subtype.val e
    rw [e2] at h0
    have hz : distance g (x j).val (x j).val = 0 :=
      (dist_zero_iff g _ _).2 (by rw [sub_self]; exact zero_mem_sing g)
    linarith
  -- a coordinate below `k` is `x m` almost surely
  have hmark : ∀ m : Fin N, (m : ℕ) < k → markedLaw g ρ k x {X | X m ∈ ({x m}ᶜ : Set (Position g))} = 0 := by
    intro m hm
    unfold markedLaw
    apply pi_coord_null g _ m _ 
    simp [hm]
  have hfree : ∀ m : Fin N, k ≤ (m : ℕ) → ∀ c : Position g,
      markedLaw g ρ k x {X | X m ∈ ({c} : Set (Position g))} = 0 := by
    intro m hm c
    unfold markedLaw
    apply pi_coord_null g _ m _
    simp [not_lt.2 hm, OneSidedProofs.oj_mu_singleton g ρ c]
  have hmix : ∀ i j : Fin N, (i : ℕ) < k → k ≤ (j : ℕ) →
      markedLaw g ρ k x {X | X i = X j} = 0 := by
    intro i j hi hj
    refine measure_mono_null (t := {X | X i ∈ ({x i}ᶜ : Set (Position g))} ∪
      {X | X j ∈ ({x i} : Set (Position g))}) ?_
      (measure_union_null (hmark i hi) (hfree j hj (x i)))
    intro X hX
    simp only [mem_setOf_eq] at hX
    by_cases h1 : X i = x i
    · exact Or.inr (mem_singleton_iff.2 (hX.symm.trans h1))
    · exact Or.inl h1
  have hmix' : ∀ i j : Fin N, k ≤ (i : ℕ) → (j : ℕ) < k →
      markedLaw g ρ k x {X | X i = X j} = 0 := by
    intro i j hi hj
    have e : {X : Fin N → Position g | X i = X j} = {X | X j = X i} := by
      ext X; exact eq_comm
    rw [e]; exact hmix j i hj hi
  have hmm : ∀ i j : Fin N, (i : ℕ) < k → (j : ℕ) < k → i ≠ j →
      markedLaw g ρ k x {X | X i = X j} = 0 := by
    intro i j hi hj hij
    refine measure_mono_null (t := {X | X i ∈ ({x i}ᶜ : Set (Position g))} ∪
      {X | X j ∈ ({x j}ᶜ : Set (Position g))}) ?_
      (measure_union_null (hmark i hi) (hmark j hj))
    intro X hX
    simp only [mem_setOf_eq] at hX
    by_cases h1 : X i = x i
    · by_cases h2 : X j = x j
      · exact absurd (h1.symm.trans (hX.trans h2)) (hxne i j hij hi hj)
      · exact Or.inr h2
    · exact Or.inl h1
  have hfree2 : ∀ i j : Fin N, k ≤ (i : ℕ) → k ≤ (j : ℕ) → i ≠ j →
      markedLaw g ρ k x {X | X i = X j} = 0 := by
    intro i j hi hj hij
    have hkN : k ≤ N := le_trans hi (Nat.le_of_lt i.2)
    have hS : MeasurableSet {Y : Fin (N - k) → Position g | Y ⟨(i : ℕ) - k, by omega⟩ = Y ⟨(j : ℕ) - k, by omega⟩} :=
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
    have hij' : (⟨(i : ℕ) - k, by omega⟩ : Fin (N - k)) ≠ ⟨(j : ℕ) - k, by omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp only at this; omega))
    have e : {X : Fin N → Position g | X i = X j} = tail k hkN ⁻¹'
        {Y : Fin (N - k) → Position g | Y ⟨(i : ℕ) - k, by omega⟩ = Y ⟨(j : ℕ) - k, by omega⟩} := by
      ext X
      simp only [mem_setOf_eq, mem_preimage]
      have hi2 : tail k hkN X ⟨(i : ℕ) - k, by omega⟩ = X i :=
        congrArg X (Fin.ext (by simp only [tail]; omega))
      have hj2 : tail k hkN X ⟨(j : ℕ) - k, by omega⟩ = X j :=
        congrArg X (Fin.ext (by simp only [tail]; omega))
      rw [hi2, hj2]
    rw [e, ← Measure.map_apply (measurable_tail k hkN) hS, fm_tail_law g Cρ ρ hρ k hkN x]
    exact OneSidedProofs.oj_pi_pair_null g ρ hij'
  have hnull : ∀ i j : Fin N, i ≠ j → markedLaw g ρ k x {X | X i = X j} = 0 := by
    intro i j hij
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · exact hmm i j hi hj hij
    · exact hmix i j hi (not_lt.1 hj)
    · exact hmix' i j (not_lt.1 hi) hj
    · exact hfree2 i j (not_lt.1 hi) (not_lt.1 hj) hij
  have hall : ∀ᵐ X ∂markedLaw g ρ k x, ∀ i j : Fin N, i ≠ j → X i ≠ X j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun X h => absurd hij h
    · exact (measure_eq_zero_iff_ae_notMem.1 (hnull i j hij)).mono fun X hX _ => hX
  filter_upwards [hall] with X hX i j hij
  exact distance_pos_of_ne g (X i) (X j) (hX i j hij)


/-- FM6 (shared with `partition_estimate`, OJ2, and `split_decomposition`).  `BG = L + B_short` on
every `PosDistinct` array (pointwise: the off-diagonal entries are nonsingular). -/
theorem bg_eq_smooth_add_short (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ (N : ℕ) (X : Fin N → Position g), PosDistinct g X →
        BG g ρ X = Bkernel (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) N X +
          Bkernel (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) N X := by
  intro a ha ha' ρ hρ N X hX
  haveI := mu_probability g Cρ ρ hρ
  obtain ⟨C, hC0, hall⟩ := green_split g hg Cρ hCρ
  obtain ⟨hcd, hsmooth, -, -, -, ⟨c, hc⟩, -⟩ := hall a ha ha'
  obtain ⟨C', hC', hKD⟩ :=
    OneSidedProofs.oj_kernelData_short_of g hg Cρ hCρ (green_split g hg Cρ hCρ)
  have hkT := hKD a ha ha' ρ hρ
  have hSm : Measurable (Function.uncurry fun x y : Position g => smoothGreen g a (x.val - y.val)) := by
    show Measurable (fun p : Position g × Position g => smoothGreen g a (p.1.val - p.2.val))
    exact hcd.continuous.measurable.comp
      ((measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd))
  have hSint : ∀ x : Position g,
      Integrable (fun y : Position g => smoothGreen g a (x.val - y.val)) (mu g ρ) := by
    intro x
    refine Integrable.of_bound ?_ (C / a) (Filter.Eventually.of_forall fun y => ?_)
    · exact (hcd.continuous.measurable.comp (measurable_const.sub measurable_subtypeVal)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hsmooth _
  have hrS : Integrable (rowMean (mu g ρ) fun x y : Position g => smoothGreen g a (x.val - y.val))
      (mu g ρ) := by
    have hmeas := OneSidedProofs.oa_rowMean_meas (mu g ρ) _ hSm
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C / a) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := mu g ρ)
      (f := fun y : Position g => smoothGreen g a (z.val - y.val)) (C := C / a)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hsmooth _)
    simpa [rowMean] using this
  have hrT : Integrable (rowMean (mu g ρ) fun x y : Position g => shortGreen g a (x.val - y.val))
      (mu g ρ) :=
    OneSidedProofs.oa_rowMean_int (mu g ρ) _ _ _ hkT
  have hTrow : ∀ x : Position g, Integrable (fun y : Position g => shortGreen g a (x.val - y.val)) (mu g ρ) :=
    fun x => hkT.rowInt x
  have hGrow : ∀ x : Position g, ∀ᵐ y ∂(mu g ρ),
      green g (x.val - y.val) = smoothGreen g a (x.val - y.val) + shortGreen g a (x.val - y.val) + c := by
    intro x
    filter_upwards [OneSidedProofs.oj_ae_ne g ρ x] with y hy
    exact hc _ (OneSidedProofs.oj_sub_ne_singular g x y hy.symm)
  unfold BG Bkernel
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact OneSidedProofs.oj_centered_split (mu g ρ) (fun x y : Position g => green g (x.val - y.val))
    (fun x y : Position g => smoothGreen g a (x.val - y.val))
    (fun x y : Position g => shortGreen g a (x.val - y.val)) c hSint hTrow hrS hrT hGrow (X i) (X j)
    (hc _ (posDistinct_sub_nonsingular g X hX i j (Finset.mem_Ioi.mp hj).ne))

/-- FM7 (shared with OJ).  `KernelData` of the short part. -/
theorem fm_kernelData_short (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      probabilityDensity g Cρ ρ →
        KernelData (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val))
          (C * a^2) (C * a) :=
  OneSidedProofs.oj_kernelData_short_of g hg Cρ hCρ (green_split g hg Cρ hCρ)

/-- P6, `fixed_marks_partition`.  The constant is `exp (s C₂ / a + 2 s k C₁ a² + C₃ s² C₁ a)`. -/
theorem fixed_marks_partition_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ)
    (hCρ : 0 < Cρ) (s : ℝ) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x ≤
          ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hkd⟩ := fm_kernelData_short g hg Cρ hCρ
  obtain ⟨C₂, hC₂, hsm⟩ := smooth_B_lower g hg Cρ hCρ
  obtain ⟨c, C₃, hc, hC₃, h4c, hos⟩ := one_sided_exponential 1 le_rfl
  set a : ℝ := min (1/32) (Real.sqrt (c / (s * C₁ + 1))) with ha
  have hden : 0 < s * C₁ + 1 := by positivity
  have ha0 : 0 < a := lt_min (by norm_num) (Real.sqrt_pos.2 (div_pos hc hden))
  have ha1 : a < 1/16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsa : s * (C₁ * a^2) ≤ c := by
    have h1 : a ≤ Real.sqrt (c / (s * C₁ + 1)) := min_le_right _ _
    have h2 : a^2 ≤ c / (s * C₁ + 1) := by
      calc a^2 ≤ (Real.sqrt (c / (s * C₁ + 1)))^2 := by gcongr
        _ = c / (s * C₁ + 1) := Real.sq_sqrt (div_pos hc hden).le
    have h3 : a^2 * (s * C₁ + 1) ≤ c := by rwa [le_div_iff₀ hden] at h2
    nlinarith [sq_nonneg a]
  refine ⟨Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2) + C₃ * s^2 * (C₁ * a)),
    Real.exp_pos _, ?_⟩
  intro ρ hρ N hN hkN x hx
  haveI := mu_probability g Cρ ρ hρ
  haveI := fm_prob g Cρ ρ hρ N k x
  set hk : Position g → Position g → ℝ := fun x y => shortGreen g a (x.val - y.val) with hhk
  have hh : KernelData (mu g ρ) hk (C₁ * a^2) (C₁ * a) := hkd a ha0 ha1 ρ hρ
  have hN1 : 1 ≤ N := by omega
  have hpt : ∀ X : Fin N → Position g, PosDistinct g X →
      -s * BG g ρ X ≤ s * C₂ / a + 2 * s * k * (C₁ * a^2) +
        (-s) * Bkernel (mu g ρ) hk N (tail k hkN X) := by
    intro X hX
    have e1 := bg_eq_smooth_add_short g hg Cρ hCρ a ha0 ha1 ρ hρ N X hX
    have e2 := hsm a ha0 ha1 ρ hρ N hN1 X
    have e3 := fm_bkernel_tail (mu g ρ) hk (N := N) k hkN X
    have e4 := fm_marks_lower (mu g ρ) hk _ _ hh hN1 k X
    have : -(C₂ / a + 2 * k * (C₁ * a^2)) ≤ BG g ρ X - Bkernel (mu g ρ) hk N (tail k hkN X) := by
      rw [e1, e3]; simp only [hk] at *; have := neg_div a C₂; linarith
    have h5 := mul_le_mul_of_nonneg_left this hs
    have : s * C₂ / a = s * (C₂ / a) := by ring
    nlinarith [h5]
  have hae := fm_ae_posDistinct g hg Cρ ρ hρ k x hx
  have hmeas := bk_measurable (mu g ρ) hk _ _ hh N (N - k)
  calc ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x
      ≤ ∫⁻ X, ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2))) *
          ENNReal.ofReal (Real.exp ((-s) * Bkernel (mu g ρ) hk N (tail k hkN X)))
          ∂markedLaw g ρ k x := by
        refine lintegral_mono_ae (hae.mono fun X hX => ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hpt X hX]))
    _ = ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2))) *
          ∫⁻ Y, ENNReal.ofReal (Real.exp ((-s) * Bkernel (mu g ρ) hk N Y))
            ∂Measure.pi (fun _ : Fin (N - k) => (mu g ρ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← fm_tail_law g Cρ ρ hρ k hkN x,
          lintegral_map (by fun_prop : Measurable fun Y => ENNReal.ofReal
            (Real.exp ((-s) * Bkernel (mu g ρ) hk N Y)))
            (measurable_tail k hkN)]
    _ ≤ ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2))) *
          ENNReal.ofReal (Real.exp (C₃ * (-s)^2 * (C₁ * a))) := by
        gcongr
        have hl : |(-s)| * (C₁ * a^2) ≤ c := by rwa [abs_neg, abs_of_nonneg hs]
        have hrest := negative_restriction (mu g ρ) hk _ _ hh N (N - k) hN1 (Nat.sub_le N k) (-s) 1
          (by linarith) le_rfl (by rw [abs_neg, abs_of_nonneg hs]; nlinarith)
        have := hos (Position g) (mu g ρ) hk _ _ hh N (N - k) hN1 (Nat.sub_le N k) (-s) hl
        rw [hrest, Measure.restrict_univ] at this
        exact this
    _ = ENNReal.ofReal (Real.exp (s * C₂ / a + 2 * s * k * (C₁ * a^2) +
          C₃ * s^2 * (C₁ * a))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

end ThermalChaos.PartitionProofs
