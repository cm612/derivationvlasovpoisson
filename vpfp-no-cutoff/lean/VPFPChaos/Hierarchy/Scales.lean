module

public import VPFPChaos.Hierarchy.FluxGeom

/-!
# Scales: continuity and closedness of the good and discard sets, and the row bound (S1, S2)

Blueprint `harness/blueprint/HIERARCHY.md`, section S1 (`rd_continuous`, `good_isOpen`,
`disc_isClosed`) and S2 (`row_bound`, paper `eq:row`). The definitions `Good`, `rd`, `Qf`, `Qi`,
`Uij`, `Rr`, `Dd` are in `Hierarchy/Defs.lean`; the elementary facts on `Qf`, `Dd`, `Rr` are in
`Hierarchy/FluxGeom.lean`.

Besides the section statement `good_isOpen` (for a fixed mark `B0`), the joint version
`good_isOpen_joint` (open in the pair `(z, B0)`) is proved: the stopping time `ζ_1` of `Stop.lean`
is the hitting time of the fixed closed set `{(z, B0) : ¬Good}` of the product space.

Main declarations: `rd_continuous`, `Disc`, `good_isOpen`, `good_isOpen_joint`, `disc_isClosed`,
`row_bound`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

/-- The spatial distance `rd` is jointly continuous in the two positions. -/
theorem rd_continuous (G : Geometry) : Continuous fun q : Pos × Pos => rd G q.1 q.2 := by
  unfold rd
  exact (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_snd)

/-- The initial discard (paper L350-354): some `Q_i ≥ A_0`, or some pair at distance `≤ D²`. -/
def Disc (G : Geometry) (N : ℕ) (A0 : ℝ) (z : Config N) : Prop :=
  (∃ i, A0 ≤ Qi G N z i) ∨ ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2

/-- `Dd N > 0` for `N ≥ 1`. -/
theorem Dd_pos (N : ℕ) [NeZero N] : 0 < Dd N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold Dd
  exact Real.rpow_pos_of_pos hN _

/-- `Q(r) = (r ∨ D)^{-2}` is continuous in `r` for `N ≥ 1`. -/
theorem Qf_continuous (N : ℕ) [NeZero N] : Continuous (Qf N) := by
  have hf : Qf N = fun a => ((max a (Dd N)) ^ 2)⁻¹ := funext (Qf_eq N)
  rw [hf]
  refine Continuous.inv₀ ((continuous_id.max continuous_const).pow 2) fun a => ?_
  have : 0 < max a (Dd N) := lt_max_of_lt_right (Dd_pos N)
  positivity

/-- A family of open sets indexed by a finite type: the set where all hold is open. -/
theorem isOpen_forall_finite {ι X : Type*} [Finite ι] [TopologicalSpace X] (P : ι → X → Prop)
    (hP : ∀ i, IsOpen {x | P i x}) : IsOpen {x | ∀ i, P i x} := by
  have : {x | ∀ i, P i x} = ⋂ i, {x | P i x} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite hP

/-- `{x | p → x ∈ U}` is open when `U` is open (for either truth value of `p`). -/
theorem isOpen_imp_mem {X : Type*} [TopologicalSpace X] {p : Prop} {U : Set X} (hU : IsOpen U) :
    IsOpen {x : X | p → x ∈ U} := by
  by_cases hp : p <;> simp [hp, hU, isOpen_univ]

/-- `{x | p ∧ x ∈ F}` is closed when `F` is closed. -/
theorem isClosed_and_mem {X : Type*} [TopologicalSpace X] {p : Prop} {F : Set X}
    (hF : IsClosed F) : IsClosed {x : X | p ∧ x ∈ F} := by
  by_cases hp : p <;> simp [hp, hF, isClosed_empty]

/-- The position of particle `i` is continuous in the configuration. -/
theorem continuous_posCoord {N : ℕ} (i : Fin N) : Continuous fun z : Config N => (z i).1 :=
  continuous_fst.comp (continuous_apply i)

/-- The distance of particles `i` and `j` is continuous in the configuration. -/
theorem continuous_rd_config (G : Geometry) {N : ℕ} (i j : Fin N) :
    Continuous fun z : Config N => rd G (z i).1 (z j).1 :=
  by
    have h := (rd_continuous G).comp ((continuous_posCoord i).prodMk (continuous_posCoord j))
    exact h

/-- The row sums of the configuration are continuous in the configuration (`N ≥ 1`). -/
theorem Qi_continuous (G : Geometry) (N : ℕ) [NeZero N] (i : Fin N) :
    Continuous fun z : Config N => Qi G N z i := by
  unfold Qi
  refine continuous_const.mul ?_
  exact continuous_finsetSum _ fun j _ => (Qf_continuous N).comp (continuous_rd_config G i j)

/-- The good set, jointly in the configuration and the mark `B_0` (paper L355-361). For `N = 0`
all conditions are vacuous. -/
theorem good_isOpen_joint (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) :
    IsOpen {q : Config N × Pos | Good ε G N M A q.2 q.1} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : {q : Config 0 × Pos | Good ε G 0 M A q.2 q.1} = univ := by
      ext q
      simp only [Good, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rw [this]
    exact isOpen_univ
  have : NeZero N := ⟨hN.ne'⟩
  have hB : Continuous fun b : Pos => B0eff G b := by
    unfold B0eff
    split_ifs
    · exact continuous_const
    · exact continuous_id
  have hrd : ∀ i j : Fin N, Continuous fun q : Config N × Pos => rd G (q.1 i).1 (q.1 j).1 :=
    fun i j => (continuous_rd_config G i j).comp continuous_fst
  have hQ : ∀ i : Fin N, Continuous fun q : Config N × Pos => Qi G N q.1 i := fun i =>
    (Qi_continuous G N i).comp continuous_fst
  have hcomp : {q : Config N × Pos | Good ε G N M A q.2 q.1} =
      {q : Config N × Pos | ∀ i j, i ≠ j → rStarE N ε < rd G (q.1 i).1 (q.1 j).1} ∩
      ({q : Config N × Pos | ∀ i, ‖(q.1 i).2 - B0eff G q.2‖ < M * Real.sqrt (Lg N)} ∩
      ({q : Config N × Pos | ∀ i, Qi G N q.1 i < A} ∩
      {q : Config N × Pos | ∀ i j j', j ≠ i → j' ≠ i → j ≠ j' →
        ¬ (rd G (q.1 i).1 (q.1 j).1 ≤ Rr N ∧ rd G (q.1 i).1 (q.1 j').1 ≤ Rr N)})) := by
    ext q
    simp only [Good, mem_ofPred_eq, mem_inter_iff]
  rw [hcomp]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))
  · refine isOpen_forall_finite _ fun i => ?_
    refine isOpen_forall_finite _ fun j => ?_
    exact isOpen_imp_mem (isOpen_lt continuous_const (hrd i j))
  · refine isOpen_forall_finite _ fun i => ?_
    exact isOpen_lt
      (continuous_norm.comp ((continuous_snd.comp ((continuous_apply i).comp continuous_fst)).sub
        (hB.comp continuous_snd)))
      continuous_const
  · refine isOpen_forall_finite _ fun i => ?_
    exact isOpen_lt (hQ i) continuous_const
  · refine isOpen_forall_finite _ fun i => ?_
    refine isOpen_forall_finite _ fun j => ?_
    refine isOpen_forall_finite _ fun j' => ?_
    have hU : IsOpen {q : Config N × Pos | ¬ (rd G (q.1 i).1 (q.1 j).1 ≤ Rr N ∧
        rd G (q.1 i).1 (q.1 j').1 ≤ Rr N)} := by
      simp only [not_and_or, not_le]
      exact (isOpen_lt continuous_const (hrd i j)).union (isOpen_lt continuous_const (hrd i j'))
    have := isOpen_imp_mem (p := j ≠ i ∧ j' ≠ i ∧ j ≠ j') hU
    simpa only [and_imp, mem_ofPred_eq] using this

/-- The good set in the configuration, for a fixed mark `B_0` (blueprint S1). -/
theorem good_isOpen (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) :
    IsOpen {z : Config N | Good ε G N M A B0 z} := by
  have h := (good_isOpen_joint ε G N M A).preimage
    (continuous_id.prodMk (continuous_const (y := B0)))
  exact h

/-- The discard set is closed (blueprint S1). -/
theorem disc_isClosed (G : Geometry) (N : ℕ) (A0 : ℝ) : IsClosed {z : Config N | Disc G N A0 z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : {z : Config 0 | Disc G 0 A0 z} = ∅ := by
      ext z
      simp [Disc]
    rw [this]
    exact isClosed_empty
  have : NeZero N := ⟨hN.ne'⟩
  have h1 : IsClosed {z : Config N | ∃ i, A0 ≤ Qi G N z i} := by
    have : {z : Config N | ∃ i, A0 ≤ Qi G N z i} = ⋃ i, {z | A0 ≤ Qi G N z i} := by
      ext z; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (Qi_continuous G N i)
  have h2 : IsClosed {z : Config N | ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2} := by
    have : {z : Config N | ∃ i j, i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2} =
        ⋃ i, ⋃ j, {z : Config N | i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2} := by
      ext z; simp
    rw [this]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    refine isClosed_and_mem (p := i ≠ j) (F := {z : Config N | rd G (z i).1 (z j).1 ≤ Dd N ^ 2}) ?_
    exact isClosed_le (continuous_rd_config G i j) continuous_const
  have : {z : Config N | Disc G N A0 z} =
      {z : Config N | ∃ i, A0 ≤ Qi G N z i} ∪ {z : Config N | ∃ i j, i ≠ j ∧
        rd G (z i).1 (z j).1 ≤ Dd N ^ 2} := by
    ext z; simp [Disc]
  rw [this]
  exact h1.union h2

/-- For `N ≥ 1` and `R ≤ r`, `(N r)^{-1}` is bounded by `(Q(r) + 1)/N`. -/
theorem Uij_le_term (N : ℕ) [NeZero N] (G : Geometry) (x y : Pos) :
    (if Rr N ≤ rd G x y then Uij G N x y else 0) ≤ (Qf N (rd G x y) + 1) / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hQ : 0 ≤ Qf N (rd G x y) := Qf_nonneg N _
  split_ifs with h
  · set a := rd G x y with ha
    have ha0 : 0 < a := lt_of_lt_of_le (Rr_pos_aux N) h
    have hsq : Dd N ^ 2 ≤ a := le_trans (Dd_sq_le_Rr N) h
    have key : a⁻¹ ≤ Qf N a + 1 := by
      rw [Qf_eq]
      rcases le_total 1 a with h1 | h1
      · have h2 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        have : 0 ≤ ((max a (Dd N)) ^ 2)⁻¹ := by positivity
        linarith
      · have hm2 : max a (Dd N) ^ 2 ≤ a := by
          rcases le_total a (Dd N) with h2 | h2
          · rw [max_eq_right h2]; exact hsq
          · rw [max_eq_left h2]; nlinarith
        have hmpos : 0 < max a (Dd N) ^ 2 := by
          have : 0 < max a (Dd N) := lt_max_of_lt_left ha0
          positivity
        have h3 : a⁻¹ ≤ 1 / max a (Dd N) ^ 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hmpos hm2
        have h4 : (max a (Dd N) ^ 2)⁻¹ = 1 / max a (Dd N) ^ 2 := (one_div _).symm
        linarith
    unfold Uij
    rw [← ha]
    calc ((N : ℝ) * a)⁻¹ = a⁻¹ / N := by rw [mul_inv, div_eq_inv_mul]
      _ ≤ (Qf N a + 1) / N := by gcongr
  · exact div_nonneg (by linarith) hNpos.le

/-- **eq:row** (paper L367-369): on `Good`, the row sum of `U_ij` over the pairs at distance
`≥ R` is at most `1 + A`. -/
theorem row_bound (ε : ℝ) (G : Geometry) {N : ℕ} {M A : ℝ} {B0 : Pos} {z : Config N}
    (hz : Good ε G N M A B0 z) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd G (z i).1 (z j).1 then Uij G N (z i).1 (z j).1 else 0)
      ≤ 1 + A := by
  have : NeZero N := ⟨(Nat.pos_of_ne_zero (Fin.pos i).ne').ne'⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hQi : Qi G N z i < A := hz.2.2.1 i
  have hsum : ∑ j ∈ Finset.univ.erase i, (Qf N (rd G (z i).1 (z j).1) + 1) / N
      = (∑ j ∈ Finset.univ.erase i, Qf N (rd G (z i).1 (z j).1)) / N +
        ((Finset.univ.erase i).card : ℝ) / N := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]
    simp
  have hsub : ∑ j ∈ Finset.univ.erase i, Qf N (rd G (z i).1 (z j).1) ≤
      ∑ j, Qf N (rd G (z i).1 (z j).1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ => Qf_nonneg N _)
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hQdef : Qi G N z i = (∑ j, Qf N (rd G (z i).1 (z j).1)) / N := by
    unfold Qi; rw [div_eq_inv_mul]
  calc ∑ j ∈ Finset.univ.erase i, (if Rr N ≤ rd G (z i).1 (z j).1 then Uij G N (z i).1 (z j).1 else 0)
      ≤ ∑ j ∈ Finset.univ.erase i, (Qf N (rd G (z i).1 (z j).1) + 1) / N :=
        Finset.sum_le_sum fun j _ => Uij_le_term N G _ _
    _ = (∑ j ∈ Finset.univ.erase i, Qf N (rd G (z i).1 (z j).1)) / N +
        ((Finset.univ.erase i).card : ℝ) / N := hsum
    _ ≤ Qi G N z i + 1 := by
        rw [hQdef]
        have h1 : (∑ j ∈ Finset.univ.erase i, Qf N (rd G (z i).1 (z j).1)) / N ≤
            (∑ j, Qf N (rd G (z i).1 (z j).1)) / N := by gcongr
        have h2 : ((Finset.univ.erase i).card : ℝ) / N ≤ 1 := by
          rw [div_le_one hNpos]; exact hcard
        linarith
    _ ≤ 1 + A := by linarith

end VPFPChaos.Hierarchy
