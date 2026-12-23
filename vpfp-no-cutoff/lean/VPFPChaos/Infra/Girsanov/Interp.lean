module

public import VPFPChaos.Infra.Dynkin.Mesh
public import VPFPChaos.Infra.Girsanov.Freeze
public import VPFPChaos.Infra.ODE.OnePath

/-!
# Piecewise linear interpolation of the noise steps and the one-particle map

Blueprint `harness/blueprint/GIRSANOV.md` (interpolation and solution map sections).

* `interp T n y`: the piecewise linear path through the partial sums of the steps `y_m` on the
  uniform mesh of `[0,T]`; `interp_mesh` gives its values at mesh points and
  `continuous_interp` its continuity in the steps.
* `supDist_interp_le`: the interpolated increments of a path `w` with `w 0 = 0` are within the
  modulus `η` of `w` in the sup norm on `[0,T]`.
* `onePath_lipschitz` and `aemeasurable_onePath`: the one-particle map of `OnePath.lean`
  stated with the sup distance `supDist`, and its measurability for the Wiener product.

Corrections relative to the blueprint (see the report): `interp_mesh` needs `T ≠ 0` (for `T = 0`
all weights vanish); `supDist_interp_le` needs `w 0 = 0` (for a constant nonzero `w` the
increments vanish); the measurability is almost everywhere under the Wiener law, the form proved
in `OnePath.lean`.

Main declarations: `interp`, `interp_mesh`, `continuous_interp`, `supDist`, `supDist_interp_le`,
`onePath_lipschitz`, `aemeasurable_onePath`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory Filter Topology Metric
open scoped NNReal
open VPFPChaos.Dynkin

section interp

variable {N : ℕ}

/-- Piecewise linear path through the partial sums of the steps `y_m`. -/
noncomputable def interp (T : ℝ≥0) (n : ℕ) (y : Fin n → Fin N → Pos) : Fin N → C(ℝ≥0, Pos) :=
  fun i => ⟨fun s => ∑ m : Fin n,
      (max 0 (min 1 (((s : ℝ) - ((mesh 0 T n m : ℝ≥0) : ℝ)) / ((T / n : ℝ≥0) : ℝ)))) • y m i,
    by fun_prop⟩

/-- At a mesh point `t_k`, `k ≤ n`, the interpolation is the sum of the first `k` steps
(for `T ≠ 0`, so that the mesh has positive step). -/
theorem interp_mesh (T : ℝ≥0) (hT : T ≠ 0) (n : ℕ) (hn : 0 < n) (y : Fin n → Fin N → Pos)
    (k : ℕ) (hk : k ≤ n) (i : Fin N) :
    interp T n y i (mesh 0 T n k) = ∑ m : Fin n, if m.val < k then y m i else 0 := by
  have hh : (0 : ℝ) < ((T / n : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (div_pos (pos_iff_ne_zero.2 hT) (Nat.cast_pos.2 hn))
  simp only [interp, ContinuousMap.coe_mk]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coe_mesh_div, coe_mesh_div]
  have key : (((T / n : ℝ≥0) : ℝ) * (k : ℝ) - ((T / n : ℝ≥0) : ℝ) * (m : ℝ)) /
      ((T / n : ℝ≥0) : ℝ) = (k : ℝ) - (m : ℝ) := by
    field_simp
  rw [key]
  by_cases hmk : m.val < k
  · have h1 : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
      have : m.val + 1 ≤ k := hmk
      have : ((m.val : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    rw [if_pos hmk, min_eq_left h1, max_eq_right zero_le_one, one_smul]
  · have hk' : (k : ℝ) ≤ (m.val : ℝ) := by
      have : k ≤ m.val := not_lt.1 hmk
      exact_mod_cast this
    rw [if_neg hmk, min_eq_right (by linarith), max_eq_left (by linarith), zero_smul]

/-- Continuity of the interpolation in the steps. -/
theorem continuous_interp (T : ℝ≥0) (n : ℕ) : Continuous (interp (N := N) T n) := by
  refine continuous_pi fun i => ?_
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  unfold Function.uncurry
  simp only [interp, ContinuousMap.coe_mk]
  fun_prop

/-- Sup distance of two noise paths on `[0,T]`. -/
noncomputable def supDist (T : ℝ≥0) (w w' : C(ℝ≥0, Pos)) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ≥0) T, ‖w s - w' s‖

end interp

section supDistInterp

variable {N : ℕ}

/-- Sup distance of two noise paths equals the sup norm of the restricted difference. -/
theorem supDist_eq_dist_restrict (T : ℝ≥0) (w w' : C(ℝ≥0, Pos)) :
    supDist T w w' = dist (w.restrict (Set.Icc (0 : ℝ≥0) T))
      (w'.restrict (Set.Icc (0 : ℝ≥0) T)) := by
  unfold supDist
  rw [ContinuousMap.dist_eq_iSup]
  simp [dist_eq_norm]

end supDistInterp

section interpFormula

variable {N : ℕ}

/-- Explicit form of the interpolation on a cell: with `u = x / h`, `j = ⌊u⌋₊`, the value at `x`
is `w(t_j) + (u - j) (w(t_{j+1}) - w(t_j))`, for `w 0 = 0`, `T ≠ 0`, `x ≤ T`. -/
theorem interp_formula (T : ℝ≥0) (hT : T ≠ 0) (n : ℕ) (hn : 0 < n) (w : C(ℝ≥0, Pos))
    (hw0 : w 0 = 0) (i : Fin N) (x : ℝ≥0) (hx : x ≤ T) :
    interp T n (fun m _ => w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) i x
      = w (mesh 0 T n ⌊(x : ℝ) / ((T / n : ℝ≥0) : ℝ)⌋₊)
        + ((x : ℝ) / ((T / n : ℝ≥0) : ℝ) - (⌊(x : ℝ) / ((T / n : ℝ≥0) : ℝ)⌋₊ : ℝ)) •
          (w (mesh 0 T n (⌊(x : ℝ) / ((T / n : ℝ≥0) : ℝ)⌋₊ + 1))
            - w (mesh 0 T n ⌊(x : ℝ) / ((T / n : ℝ≥0) : ℝ)⌋₊)) := by
  have hh : (0 : ℝ) < ((T / n : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (div_pos (pos_iff_ne_zero.2 hT) (Nat.cast_pos.2 hn))
  have hT' : (T : ℝ) = ((T / n : ℝ≥0) : ℝ) * n := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  set h : ℝ := ((T / n : ℝ≥0) : ℝ) with hhdef
  set u : ℝ := (x : ℝ) / h with hudef
  set j : ℕ := ⌊u⌋₊ with hjdef
  have hu0 : 0 ≤ u := div_nonneg (NNReal.coe_nonneg x) hh.le
  have hfl1 : (j : ℝ) ≤ u := Nat.floor_le hu0
  have hfl2 : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
  have hun : u ≤ n := by
    rw [hudef, div_le_iff₀ hh]
    have : (x : ℝ) ≤ (T : ℝ) := by exact_mod_cast hx
    linarith
  have hjn : j ≤ n := by
    have : (j : ℝ) ≤ n := hfl1.trans hun
    exact_mod_cast this
  have hmesh : ∀ m : ℕ, ((mesh 0 T n m : ℝ≥0) : ℝ) = h * m := fun m => coe_mesh_div T n m
  -- Step 1: the sum over `Fin n` is a sum over `range n` with clamped weights.
  have S1 : interp T n (fun m _ => w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) i x
      = ∑ m ∈ Finset.range n, (max 0 (min 1 (u - (m : ℝ))))
          • (w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) := by
    simp only [interp, ContinuousMap.coe_mk]
    rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => (max 0 (min 1 (u - (m : ℝ))))
      • (w (mesh 0 T n (m + 1)) - w (mesh 0 T n m))) n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hmesh m]
    have : ((x : ℝ) - h * (m : ℝ)) / h = u - (m : ℝ) := by
      rw [hudef]
      field_simp
    rw [this]
  -- Step 2: pointwise splitting of the clamped weights.
  have S2 : ∀ m ∈ Finset.range n, (max 0 (min 1 (u - (m : ℝ))))
          • (w (mesh 0 T n (m + 1)) - w (mesh 0 T n m))
        = (if m < j then w (mesh 0 T n (m + 1)) - w (mesh 0 T n m) else 0)
          + (if m = j then (u - (j : ℝ)) • (w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) else 0) := by
    intro m _
    rcases lt_trichotomy m j with hlt | heq | hgt
    · have hm1 : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have h1 : (1 : ℝ) ≤ u - (m : ℝ) := by linarith
      rw [if_pos hlt, if_neg (by omega), min_eq_left h1, max_eq_right zero_le_one, one_smul,
        add_zero]
    · have hmj : (m : ℝ) = (j : ℝ) := by rw [heq]
      have hlam1 : min 1 (u - (m : ℝ)) = u - (m : ℝ) := min_eq_right (by linarith)
      have hlam0 : max 0 (u - (m : ℝ)) = u - (m : ℝ) := max_eq_right (by linarith)
      rw [if_neg (by omega), if_pos heq, zero_add, hlam1, hlam0, hmj]
    · have hm1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      have hneg : u - (m : ℝ) ≤ 0 := by linarith
      have hlam1 : min 1 (u - (m : ℝ)) = u - (m : ℝ) := min_eq_right (by linarith)
      have hlam0 : max 0 (u - (m : ℝ)) = 0 := max_eq_left hneg
      rw [if_neg (by omega), if_neg (by omega), hlam1, hlam0, zero_smul, add_zero]
  -- Step 3: the first family of terms telescopes.
  have S3 : ∑ m ∈ Finset.range n, (if m < j then w (mesh 0 T n (m + 1)) - w (mesh 0 T n m) else 0)
      = w (mesh 0 T n j) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hf : (Finset.range n).filter (fun m => m < j) = Finset.range j := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    have := Finset.sum_range_sub (fun m : ℕ => w (mesh 0 T n m)) j
    rw [this, mesh_zero, hw0, sub_zero]
  -- Step 4: the second family has a single term.
  have S4 : ∑ m ∈ Finset.range n, (if m = j then (u - (j : ℝ)) •
        (w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) else 0)
      = if j < n then (u - (j : ℝ)) • (w (mesh 0 T n (j + 1)) - w (mesh 0 T n j)) else 0 := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]
  rw [S1, Finset.sum_congr rfl S2, Finset.sum_add_distrib, S3, S4]
  by_cases hjn' : j < n
  · rw [if_pos hjn']
  · have hjeq : j = n := by omega
    have hz : u - (j : ℝ) = 0 := by
      have : (j : ℝ) = n := by exact_mod_cast hjeq
      linarith
    rw [if_neg hjn', hz, zero_smul, add_zero]

/-- **Sup bound for the interpolated increments** (blueprint `supDist_interp_le`, with the
hypothesis `w 0 = 0`): the interpolation of the increments of `w` is within `η` of `w` in the sup
norm on `[0,T]`, provided `w` is `η`-uniformly continuous at scale `T/n`. -/
theorem supDist_interp_le (T : ℝ≥0) (n : ℕ) (hn : 0 < n) (w : C(ℝ≥0, Pos)) (hw0 : w 0 = 0)
    (η : ℝ)
    (hη : ∀ s s' : ℝ≥0, s ≤ T → s' ≤ T → |(s : ℝ) - s'| ≤ ((T / n : ℝ≥0) : ℝ) →
      ‖w s - w s'‖ ≤ η) (i : Fin N) :
    supDist T (interp T n (fun m _ => w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) i) w ≤ η := by
  have hη0 : 0 ≤ η := by
    have h00 := hη 0 0 (by positivity) (by positivity) (by simp only [sub_self, abs_zero]; positivity)
    exact (norm_nonneg _).trans h00
  have key : ∀ x : ℝ≥0, x ≤ T →
      ‖interp T n (fun m _ => w (mesh 0 T n (m + 1)) - w (mesh 0 T n m)) i x - w x‖ ≤ η := by
    intro x hx
    by_cases hT : T = 0
    · subst hT
      have hx0 : x = 0 := le_antisymm hx (by positivity)
      subst hx0
      simp [interp, hw0, hη0]
    · have hh : (0 : ℝ) < ((T / n : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.2 (div_pos (pos_iff_ne_zero.2 hT) (Nat.cast_pos.2 hn))
      have hT' : (T : ℝ) = ((T / n : ℝ≥0) : ℝ) * n := by
        rw [NNReal.coe_div, NNReal.coe_natCast]
        field_simp
      rw [interp_formula T hT n hn w hw0 i x hx]
      set h : ℝ := ((T / n : ℝ≥0) : ℝ) with hhdef
      set u : ℝ := (x : ℝ) / h with hudef
      set j : ℕ := ⌊u⌋₊ with hjdef
      have hu0 : 0 ≤ u := div_nonneg (NNReal.coe_nonneg x) hh.le
      have hfl1 : (j : ℝ) ≤ u := Nat.floor_le hu0
      have hfl2 : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
      have hun : u ≤ n := by
        rw [hudef, div_le_iff₀ hh]
        have : (x : ℝ) ≤ (T : ℝ) := by exact_mod_cast hx
        linarith
      have hjn : j ≤ n := by
        have : (j : ℝ) ≤ n := hfl1.trans hun
        exact_mod_cast this
      have hxj : (j : ℝ) * h ≤ (x : ℝ) := by
        have := hfl1
        rw [hudef, le_div_iff₀ hh] at this
        linarith
      have hxj1 : (x : ℝ) < ((j : ℝ) + 1) * h := by
        have := hfl2
        rw [hudef, div_lt_iff₀ hh] at this
        linarith
      have hmeshT : ∀ k : ℕ, k ≤ n → ((mesh 0 T n k : ℝ≥0) : ℝ) ≤ (T : ℝ) := by
        intro k hk
        rw [coe_mesh_div, ← hhdef]
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        have := mul_le_mul_of_nonneg_left this hh.le
        linarith
      have hmeshT' : (mesh 0 T n j : ℝ≥0) ≤ T := by
        rw [← NNReal.coe_le_coe]
        exact hmeshT j hjn
      have hA : ‖w x - w (mesh 0 T n j)‖ ≤ η := by
        refine hη x (mesh 0 T n j) hx hmeshT' ?_
        rw [coe_mesh_div, ← hhdef, abs_le]
        constructor <;> nlinarith
      by_cases hl : u - (j : ℝ) = 0
      · rw [hl, zero_smul, add_zero, norm_sub_rev]
        exact hA
      · have hjn' : j < n := by
          by_contra hc
          have hc' : n ≤ j := not_lt.1 hc
          have hjeq : j = n := le_antisymm hjn hc'
          have : (j : ℝ) = n := by exact_mod_cast hjeq
          apply hl
          linarith
        have hxn : (j + 1 : ℕ) ≤ n := hjn'
        have hmeshT1 : (mesh 0 T n (j + 1) : ℝ≥0) ≤ T := by
          rw [← NNReal.coe_le_coe]
          exact hmeshT (j + 1) hxn
        have hB : ‖w x - w (mesh 0 T n (j + 1))‖ ≤ η := by
          refine hη x (mesh 0 T n (j + 1)) hx hmeshT1 ?_
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [coe_mesh_div, ← hhdef, abs_le, hcast]
          constructor <;> nlinarith
        have hv0 : 0 ≤ u - (j : ℝ) := by linarith
        have hv1 : 0 ≤ 1 - (u - (j : ℝ)) := by linarith
        have e : w (mesh 0 T n j) + (u - (j : ℝ)) • (w (mesh 0 T n (j + 1)) - w (mesh 0 T n j))
            - w x
            = (1 - (u - (j : ℝ))) • (w (mesh 0 T n j) - w x)
              + (u - (j : ℝ)) • (w (mesh 0 T n (j + 1)) - w x) := by
          module
        rw [e]
        have hA' : ‖w (mesh 0 T n j) - w x‖ ≤ η := by rw [norm_sub_rev]; exact hA
        have hB' : ‖w (mesh 0 T n (j + 1)) - w x‖ ≤ η := by rw [norm_sub_rev]; exact hB
        calc ‖(1 - (u - (j : ℝ))) • (w (mesh 0 T n j) - w x)
              + (u - (j : ℝ)) • (w (mesh 0 T n (j + 1)) - w x)‖
            ≤ ‖(1 - (u - (j : ℝ))) • (w (mesh 0 T n j) - w x)‖
              + ‖(u - (j : ℝ)) • (w (mesh 0 T n (j + 1)) - w x)‖ := norm_add_le _ _
          _ = (1 - (u - (j : ℝ))) * ‖w (mesh 0 T n j) - w x‖
              + (u - (j : ℝ)) * ‖w (mesh 0 T n (j + 1)) - w x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hv1, Real.norm_of_nonneg hv0]
          _ ≤ (1 - (u - (j : ℝ))) * η + (u - (j : ℝ)) * η :=
            add_le_add (mul_le_mul_of_nonneg_left hA' hv1) (mul_le_mul_of_nonneg_left hB' hv0)
          _ = η := by ring
  unfold supDist
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, Set.left_mem_Icc.2 (by positivity)⟩⟩
  exact ciSup_le fun s => key s.1 s.2.2

section onePathSol

variable {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}

/-- Lipschitz dependence of the one-particle map on the initial state and the noise in the sup
norm (blueprint `onePath_lipschitz`, with the hypotheses `w 0 = 0`, `w' 0 = 0`), deduced from
`VPFPChaos.onePath_lipschitz` of `OnePath.lean`. -/
theorem onePath_lipschitz (I : Interaction) {T : ℝ≥0} (hF : OneField (T : ℝ) E ℓ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (z z' : Phase) (w w' : C(ℝ≥0, Pos)),
      w 0 = 0 → w' 0 = 0 →
      dist (onePath I T E z w) (onePath I T E z' w') ≤ Cg * (‖z - z'‖ + supDist T w w') := by
  obtain ⟨C, hC0, hL⟩ := VPFPChaos.onePath_lipschitz (I := I) T hF
  set K : ℝ := max 1 |Real.sqrt (2 * I.σ)| with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKb : |Real.sqrt (2 * I.σ)| ≤ K := le_max_right _ _
  refine ⟨C * K, mul_nonneg hC0 (zero_le_one.trans hK1), fun z z' w w' hw hw' => ?_⟩
  have hb := hL (z0 := z) (z0' := z') (w := w) (w' := w') hw hw'
  rw [dist_eq_norm z z'] at hb
  rw [supDist_eq_dist_restrict]
  have ha : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hD : 0 ≤ dist (w.restrict (Set.Icc (0 : ℝ≥0) T)) (w'.restrict (Set.Icc (0 : ℝ≥0) T)) :=
    dist_nonneg
  have h1 : C * (|Real.sqrt (2 * I.σ)| * dist (w.restrict (Set.Icc (0 : ℝ≥0) T))
      (w'.restrict (Set.Icc (0 : ℝ≥0) T))) ≤ C * (K * dist (w.restrict (Set.Icc (0 : ℝ≥0) T))
      (w'.restrict (Set.Icc (0 : ℝ≥0) T))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKb hD) hC0
  have h2 : 0 ≤ C * ((K - 1) * ‖z - z'‖) := mul_nonneg hC0 (mul_nonneg (by linarith) ha)
  refine hb.trans ?_
  nlinarith [h1, h2]

/-- Measurability of the one-particle map for the product of an initial law and the Wiener law.
Blueprint `measurable_onePath`; corrected to the almost everywhere form (see the module
docstring), proved in `OnePath.lean` as `onePath_aemeasurable_of`. -/
theorem aemeasurable_onePath (I : Interaction) {T : ℝ≥0} (hF : OneField (T : ℝ) E ℓ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (W : Measure C(ℝ≥0, Pos))
    [IsProbabilityMeasure W] (hW0 : ∀ᵐ w ∂W, w 0 = 0) :
    AEMeasurable (fun q : Phase × C(ℝ≥0, Pos) => onePath I T E q.1 q.2) (μ.prod W) :=
  VPFPChaos.onePath_aemeasurable_of T hF μ W hW0 (I := I)

end onePathSol

end interpFormula

end VPFPChaos.Girsanov
