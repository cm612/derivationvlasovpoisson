module

public import RieszChaos.ProofsB.StrongProfile.SFFieldMapContinuity
public import RieszChaos.ProofsB.StrongProfile.SFFieldContraction
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# A fixed field for the short-time Riesz field map

Using the Banach fixed point theorem on the complete space of bounded
continuous fields, we construct a bounded Lipschitz continuous field `E`
with `E = T(E)` on a sufficiently short interval.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace BoundedContinuousFunction
open Classical

namespace RieszChaos.I1

open RieszChaos

abbrev SPBC := (ℝ × Pos) →ᵇ Pos

/-- The class of bounded continuous fields in `SPBC`. -/
def spFieldSet (M L : ℝ) : Set SPBC :=
  {F | (∀ p : ℝ × Pos, ‖F p‖ ≤ M) ∧
    (∀ (t : ℝ) (x x' : Pos), ‖F (t, x) - F (t, x')‖ ≤ L * ‖x - x'‖)}

lemma spFieldSet_isClosed (M L : ℝ) : IsClosed (spFieldSet M L) := by
  have hbound : IsClosed {F : SPBC | ∀ p : ℝ × Pos, ‖F p‖ ≤ M} := by
    have : {F : SPBC | ∀ p : ℝ × Pos, ‖F p‖ ≤ M} =
        ⋂ p : ℝ × Pos, {F : SPBC | ‖F p‖ ≤ M} := by
      ext F; simp
    rw [this]
    refine isClosed_iInter fun p => ?_
    exact isClosed_le (continuous_norm.comp (continuous_eval_const p)) continuous_const
  have hlip : IsClosed {F : SPBC |
      ∀ (t : ℝ) (x x' : Pos), ‖F (t, x) - F (t, x')‖ ≤ L * ‖x - x'‖} := by
    have : {F : SPBC | ∀ (t : ℝ) (x x' : Pos),
        ‖F (t, x) - F (t, x')‖ ≤ L * ‖x - x'‖} =
        ⋂ (t : ℝ) (x : Pos) (x' : Pos),
          {F : SPBC | ‖F (t, x) - F (t, x')‖ ≤ L * ‖x - x'‖} := by
      ext F; simp
    rw [this]
    refine isClosed_iInter fun t => isClosed_iInter fun x => isClosed_iInter fun x' => ?_
    have hev : Continuous fun F : SPBC => F (t, x) := continuous_eval_const (t, x)
    have hev' : Continuous fun F : SPBC => F (t, x') := continuous_eval_const (t, x')
    exact isClosed_le (continuous_norm.comp (hev.sub hev')) continuous_const
  have : spFieldSet M L = {F : SPBC | ∀ p : ℝ × Pos, ‖F p‖ ≤ M} ∩
      {F : SPBC | ∀ (t : ℝ) (x x' : Pos), ‖F (t, x) - F (t, x')‖ ≤ L * ‖x - x'‖} := by
    ext F; simp [spFieldSet]
  rw [this]
  exact hbound.inter hlip

lemma spFieldSet_isComplete (M L : ℝ) : IsComplete (spFieldSet M L) :=
  (spFieldSet_isClosed M L).isComplete

/-- The extension of `spFieldMap` to all bounded continuous functions: if the
field map is bounded and continuous (which holds on `spFieldSet`), we form the
corresponding bounded continuous function; otherwise we return zero. -/
noncomputable def spFieldMapBC (α τ : ℝ) (F : SPBC) : SPBC :=
  let raw : (ℝ × Pos) → Pos := fun p =>
    spFieldMap α τ (fun t x => F (t, x)) p.1 p.2
  if h : Continuous raw ∧ ∃ C : ℝ, ∀ p q : ℝ × Pos, dist (raw p) (raw q) ≤ C then
    { toFun := raw
      continuous_toFun := h.1
      map_bounded' := h.2 }
  else 0


/-! ## The explicit small-time constants -/

noncomputable def spM (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  spDensConst * spKernelC α hα hα2 + 1

noncomputable def spL (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  max (spDensConst * (2 * α + 6) * (2 * spPowC α hα hα2)) 1

noncomputable def spQconst (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  ((spDatumDerivC * Real.exp (1 / 16)) * (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)) *
    spKernelC32 α hα hα2

noncomputable def spTau (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  min (1 / 4)
    (min (1 / (32 * (spM α hα hα2 + 1)))
      (min (1 / (max 1 (spL α hα hα2) + 1))
        (1 / (8 * (spQconst α hα hα2 + 1)))))

lemma spConsts_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spM α hα hα2 ∧
    0 ≤ spL α hα hα2 ∧
    0 < spTau α hα hα2 ∧
    spTau α hα hα2 ≤ 1 / 4 ∧
    spM α hα hα2 * spTau α hα hα2 ≤ 1 / 32 ∧
    spQconst α hα hα2 * Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) *
      spTau α hα hα2 ≤ 1 / 2 := by
  have hM0 : 0 ≤ spM α hα hα2 := by
    have hk := (spKernelC_spec α hα hα2).1
    have hd := spDensConst_pos.le
    simp only [spM]; positivity
  have hL0 : 0 ≤ spL α hα hα2 := by
    have hpow := (spPowC_spec α hα hα2).1
    have hCα : 0 ≤ 2 * α + 6 := by linarith
    have h1 : 0 ≤ spDensConst * (2 * α + 6) * (2 * spPowC α hα hα2) := by
      exact mul_nonneg (mul_nonneg spDensConst_pos.le hCα) (by positivity)
    simp only [spL]
    exact le_trans h1 (le_max_left _ _)
  have hL1 : 1 ≤ spL α hα hα2 := by simp only [spL]; exact le_max_right _ _
  have hQ0 : 0 ≤ spQconst α hα hα2 := by
    have hk := (spKernelC32_spec α hα hα2).1
    have hCg : 0 ≤ spDatumDerivC * Real.exp (1 / 16) := by
      have := spDatumDerivC_spec.1; positivity
    have hpi : 0 ≤ (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (div_pos Real.pi_pos (by norm_num)).le _
    simp only [spQconst]
    positivity
  have hM1 : 1 ≤ spM α hα hα2 := by
    simp only [spM]
    have hk := (spKernelC_spec α hα hα2).1
    have hd := spDensConst_pos.le
    nlinarith [mul_nonneg hd hk]
  have hTau_def : spTau α hα hα2 =
      min (1 / 4)
        (min (1 / (32 * (spM α hα hα2 + 1)))
          (min (1 / (max 1 (spL α hα hα2) + 1))
            (1 / (8 * (spQconst α hα hα2 + 1))))) := rfl
  have hMpos : 0 < spM α hα hα2 + 1 := by linarith
  have hLpos : 0 < max 1 (spL α hα hα2) + 1 := by
    have := le_trans zero_le_one (le_max_left 1 (spL α hα hα2)); linarith
  have hQpos : 0 < spQconst α hα hα2 + 1 := by linarith
  have hTau_pos : 0 < spTau α hα hα2 := by
    rw [hTau_def]
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hTau_le : spTau α hα hα2 ≤ 1 / 4 := by
    rw [hTau_def]; exact min_le_left _ _
  have hTau_M : spTau α hα hα2 ≤ 1 / (32 * (spM α hα hα2 + 1)) := by
    rw [hTau_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hTau_L : spTau α hα hα2 ≤ 1 / (max 1 (spL α hα hα2) + 1) := by
    rw [hTau_def]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hTau_Q : spTau α hα hα2 ≤ 1 / (8 * (spQconst α hα hα2 + 1)) := by
    rw [hTau_def]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hMtau : spM α hα hα2 * spTau α hα hα2 ≤ 1 / 32 := by
    have h1 : spM α hα hα2 * spTau α hα hα2 ≤
        spM α hα hα2 * (1 / (32 * (spM α hα hα2 + 1))) :=
      mul_le_mul_of_nonneg_left hTau_M hM0
    have h2 : spM α hα hα2 * (1 / (32 * (spM α hα hα2 + 1))) ≤ 1 / 32 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hM0]
    linarith
  have hKtau : (max 1 (spL α hα hα2)) * spTau α hα hα2 ≤ 1 := by
    have hK0 : 0 ≤ max 1 (spL α hα hα2) := le_trans zero_le_one (le_max_left _ _)
    have h1 : (max 1 (spL α hα hα2)) * spTau α hα hα2 ≤
        (max 1 (spL α hα hα2)) * (1 / (max 1 (spL α hα hα2) + 1)) :=
      mul_le_mul_of_nonneg_left hTau_L hK0
    have h2 : (max 1 (spL α hα hα2)) * (1 / (max 1 (spL α hα hα2) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have hexp_le : Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) ≤ 3 := by
    have h1 : Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hKtau
    have h2 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    linarith
  have hQtau : spQconst α hα hα2 * spTau α hα hα2 ≤ 1 / 8 := by
    have h1 : spQconst α hα hα2 * spTau α hα hα2 ≤
        spQconst α hα hα2 * (1 / (8 * (spQconst α hα hα2 + 1))) :=
      mul_le_mul_of_nonneg_left hTau_Q hQ0
    have h2 : spQconst α hα hα2 * (1 / (8 * (spQconst α hα hα2 + 1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hQ0]
    linarith
  have hQexp : spQconst α hα hα2 *
      Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) * spTau α hα hα2 ≤ 1 / 2 := by
    have hQexp0 : 0 ≤ Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) := (Real.exp_pos _).le
    have hstep : spQconst α hα hα2 *
        Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) * spTau α hα hα2 =
        (spQconst α hα hα2 * spTau α hα hα2) *
          Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) := by ring
    rw [hstep]
    have h3 : Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) ≤ 3 := hexp_le
    have hQtau0 : 0 ≤ spQconst α hα hα2 * spTau α hα hα2 :=
      mul_nonneg hQ0 hTau_pos.le
    calc (spQconst α hα hα2 * spTau α hα hα2) *
          Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2)
        ≤ (1 / 8) * 3 := by gcongr
      _ = 3 / 8 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  exact ⟨hM0, hL0, hTau_pos, hTau_le, hMtau, hQexp⟩



/-! ## Behaviour of `spFieldMapBC` on the bounded Lipschitz class -/

lemma spFieldMapBC_coe_of_mem {α τ M L : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) (hL0 : 0 ≤ L)
    {F : SPBC} (hF : F ∈ spFieldSet M L) :
    (spFieldMapBC α τ F : (ℝ × Pos) → Pos) =
      fun p : ℝ × Pos => spFieldMap α τ (fun t x => F (t, x)) p.1 p.2 := by
  let E : ℝ → Pos → Pos := fun t x => F (t, x)
  let raw : (ℝ × Pos) → Pos := fun p => spFieldMap α τ E p.1 p.2
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := F.continuous
  have hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M := fun t x => hF.1 (t, x)
  have hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖ := hF.2
  have hcont : Continuous raw :=
    sp_fieldMap_continuous (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM
  let B : ℝ := spDensConst * spKernelC α hα hα2
  have hB0 : 0 ≤ B := by
    have hk := (spKernelC_spec α hα hα2).1
    simp only [B]
    exact mul_nonneg spDensConst_pos.le hk
  have hraw_bd : ∀ p : ℝ × Pos, ‖raw p‖ ≤ B := fun p =>
    sp_fieldMap_bound (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM p.1 p.2
  have hbdd : ∃ C : ℝ, ∀ p q : ℝ × Pos, dist (raw p) (raw q) ≤ C := by
    refine ⟨2 * B, fun p q => ?_⟩
    rw [dist_eq_norm]
    calc ‖raw p - raw q‖ ≤ ‖raw p‖ + ‖raw q‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hraw_bd p) (hraw_bd q)
      _ = 2 * B := by ring
  have hcond : Continuous raw ∧ ∃ C : ℝ, ∀ p q : ℝ × Pos, dist (raw p) (raw q) ≤ C :=
    ⟨hcont, hbdd⟩
  unfold spFieldMapBC
  rw [dif_pos hcond]
  rfl

lemma spFieldMapBC_mem_sp (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    {F : SPBC} (hF : F ∈ spFieldSet (spM α hα hα2) (spL α hα hα2)) :
    spFieldMapBC α (spTau α hα hα2) F ∈
      spFieldSet (spM α hα hα2) (spL α hα hα2) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, _⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  set M := spM α hα hα2 with hMdef
  set L := spL α hα hα2 with hLdef
  let E : ℝ → Pos → Pos := fun t x => F (t, x)
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := F.continuous
  have hMem : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M := fun t x => hF.1 (t, x)
  have hLipE : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖ := hF.2
  have hcoe := spFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
    hα hα2 hτpos.le hτ1 hMτ hL0 hF
  constructor
  · intro p
    rw [hcoe]
    have hb := sp_fieldMap_bound (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hEc hLipE hMem p.1 p.2
    have hle : spDensConst * spKernelC α hα hα2 ≤ M := by
      simp only [M, spM]
      linarith
    exact hb.trans hle
  · intro t x x'
    rw [hcoe]
    have hb := sp_fieldMap_lipschitz (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hEc hLipE hMem t x x'
    have hle : spDensConst * (2 * α + 6) * (2 * spPowC α hα hα2) ≤ L := by
      simp only [L, spL]
      exact le_max_left _ _
    exact hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

lemma spFieldMapBC_dist_le_sp (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    {F G : SPBC} (hF : F ∈ spFieldSet (spM α hα hα2) (spL α hα hα2))
    (hG : G ∈ spFieldSet (spM α hα hα2) (spL α hα hα2)) :
    dist (spFieldMapBC α (spTau α hα hα2) F) (spFieldMapBC α (spTau α hα hα2) G) ≤
      (spQconst α hα hα2 *
        Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) * spTau α hα hα2) *
        dist F G := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, _⟩ := spConsts_spec α hα hα2
  set τ := spTau α hα hα2 with hτ_def
  set M := spM α hα hα2 with hMdef
  set L := spL α hα hα2 with hLdef
  set q : ℝ := spQconst α hα hα2 *
    Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) * spTau α hα hα2 with hq_def
  have hQconst0 : 0 ≤ spQconst α hα hα2 := by
    have hk := (spKernelC32_spec α hα hα2).1
    have hCg : 0 ≤ spDatumDerivC * Real.exp (1 / 16) := by
      have := spDatumDerivC_spec.1; positivity
    have hpi : 0 ≤ (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (div_pos Real.pi_pos (by norm_num)).le _
    simp only [spQconst]
    positivity
  have hq0 : 0 ≤ q := by
    have hexp0 : 0 ≤ Real.exp ((max 1 (spL α hα hα2)) * spTau α hα hα2) :=
      (Real.exp_pos _).le
    simp only [q]
    exact mul_nonneg (mul_nonneg hQconst0 hexp0) hτpos.le
  have hcoeF := spFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
    hα hα2 hτpos.le hτ1 hMτ hL0 hF
  have hcoeG := spFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
    hα hα2 hτpos.le hτ1 hMτ hL0 hG
  have hpoint : ∀ p : ℝ × Pos,
      dist (spFieldMapBC α τ F p) (spFieldMapBC α τ G p) ≤ q * dist F G := by
    intro p
    rw [hcoeF, hcoeG, dist_eq_norm]
    let E1 : ℝ → Pos → Pos := fun t x => F (t, x)
    let E2 : ℝ → Pos → Pos := fun t x => G (t, x)
    have hEc1 : Continuous (fun p : ℝ × Pos => E1 p.1 p.2) := F.continuous
    have hEc2 : Continuous (fun p : ℝ × Pos => E2 p.1 p.2) := G.continuous
    have hMem1 : ∀ (t : ℝ) (x : Pos), ‖E1 t x‖ ≤ M := fun t x => hF.1 (t, x)
    have hMem2 : ∀ (t : ℝ) (x : Pos), ‖E2 t x‖ ≤ M := fun t x => hG.1 (t, x)
    have hLip1 : ∀ (t : ℝ) (x y : Pos), ‖E1 t x - E1 t y‖ ≤ L * ‖x - y‖ := hF.2
    have hLip2 : ∀ (t : ℝ) (x y : Pos), ‖E2 t x - E2 t y‖ ≤ L * ‖x - y‖ := hG.2
    have hD : ∀ (r : ℝ) (x : Pos), ‖E1 r x - E2 r x‖ ≤ dist F G := by
      intro r x
      have hdist := BoundedContinuousFunction.dist_coe_le_dist (f := F) (g := G) (r, x)
      simpa [dist_eq_norm, E1, E2] using hdist
    have hD0 : 0 ≤ dist F G := dist_nonneg
    have hbd := sp_fieldMap_diff_bound (α := α) (τ := τ) (M := M) (L := L) (D := dist F G)
      (E1 := E1) (E2 := E2) hα hα2 hτpos.le hτ1 hMτ hL0 hD0
      hEc1 hEc2 hLip1 hLip2 hMem1 hMem2 hD p.1 p.2
    have hrew : ((spDatumDerivC * Real.exp (1 / 16)) *
          (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ)) *
          Real.exp ((max 1 L) * τ) * (dist F G * τ) * spKernelC32 α hα hα2 =
        q * dist F G := by
      simp only [q, spQconst, L, τ]
      ring
    have hbd' : ‖spFieldMap α τ (fun t x => F (t, x)) p.1 p.2 -
        spFieldMap α τ (fun t x => G (t, x)) p.1 p.2‖ ≤ q * dist F G := by
      have h1 : (fun t x => F (t, x)) = E1 := rfl
      have h2 : (fun t x => G (t, x)) = E2 := rfl
      rw [h1, h2]
      exact hbd.trans (le_of_eq hrew)
    exact hbd'
  have hqdist0 : 0 ≤ q * dist F G := mul_nonneg hq0 dist_nonneg
  have hdist_le := (BoundedContinuousFunction.dist_le_iff_of_nonempty).mpr hpoint
  exact hdist_le



/-- Existence of a fixed field of the short-time Riesz field map. -/
theorem sp_exists_fixedField (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spFieldMap α (spTau α hα hα2) E t x) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, hQineq⟩ := spConsts_spec α hα hα2
  set M : ℝ := spM α hα hα2 with hMdef
  set L : ℝ := spL α hα hα2 with hLdef
  set τ : ℝ := spTau α hα hα2 with hτ_def
  set s : Set SPBC := spFieldSet M L with hs_def
  let f : SPBC → SPBC := spFieldMapBC α τ
  have hsf : Set.MapsTo f s s := by
    intro F hF
    exact spFieldMapBC_mem_sp α hα hα2 hF
  let q : ℝ := spQconst α hα hα2 *
    Real.exp ((max 1 L) * τ) * τ
  have hq0 : 0 ≤ q := by
    have hQconst0 : 0 ≤ spQconst α hα hα2 := by
      have hk := (spKernelC32_spec α hα hα2).1
      have hCg : 0 ≤ spDatumDerivC * Real.exp (1 / 16) := by
        have := spDatumDerivC_spec.1; positivity
      have hpi : 0 ≤ (Real.pi / (1 / 32 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_nonneg (div_pos Real.pi_pos (by norm_num)).le _
      simp only [spQconst]; positivity
    have hexp0 : 0 ≤ Real.exp ((max 1 L) * τ) := (Real.exp_pos _).le
    simp only [q]
    positivity
  have hqle : q ≤ 1 / 2 := by
    simpa [q, M, L, τ] using hQineq
  have hqlt : q < 1 := by linarith
  let K : NNReal := Real.toNNReal q
  have hKcoe : (K : ℝ) = q := Real.coe_toNNReal q hq0
  have hKlt : K < 1 := by
    rw [← NNReal.coe_lt_coe, hKcoe]
    exact hqlt
  have hcontract : ContractingWith K (hsf.restrict f s s) := by
    constructor
    · exact hKlt
    · refine LipschitzWith.of_dist_le_mul fun F G => ?_
      have hF : F.1 ∈ s := F.2
      have hG : G.1 ∈ s := G.2
      have hd := spFieldMapBC_dist_le_sp α hα hα2 hF hG
      have hd' : dist ((hsf.restrict f s s) F) ((hsf.restrict f s s) G) =
          dist (f F.1) (f G.1) := rfl
      rw [hd']
      calc dist (f F.1) (f G.1)
          ≤ q * dist F.1 G.1 := by simpa [f, M, L, τ, q] using hd
        _ = (K : ℝ) * dist F G := by
            rw [hKcoe]
            rfl
  have h0mem : (0 : SPBC) ∈ s := by
    constructor
    · intro p
      change ‖(0 : SPBC) p‖ ≤ M
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, norm_zero]
      exact hM0
    · intro t x x'
      change ‖(0 : SPBC) (t, x) - (0 : SPBC) (t, x')‖ ≤ L * ‖x - x'‖
      simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg hL0 (norm_nonneg _)
  have h0finite : edist (0 : SPBC) (f 0) ≠ ∞ := edist_ne_top _ _
  obtain ⟨Fstar, hFstar_mem, hfixed, -, -⟩ :=
    ContractingWith.exists_fixedPoint' (spFieldSet_isComplete M L) hsf hcontract h0mem h0finite
  refine ⟨fun t x => Fstar (t, x), ?_, ?_, ?_, ?_⟩
  · intro t x
    exact hFstar_mem.1 (t, x)
  · intro t x y
    exact hFstar_mem.2 t x y
  · simpa using Fstar.continuous
  · intro t x
    have hcoe := congrFun (spFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hFstar_mem) (t, x)
    have hfixpt := congrArg (fun G : SPBC => G (t, x)) hfixed
    change Fstar (t, x) = spFieldMap α τ (fun t x => Fstar (t, x)) t x
    exact hfixpt.symm.trans hcoe

end RieszChaos.I1
