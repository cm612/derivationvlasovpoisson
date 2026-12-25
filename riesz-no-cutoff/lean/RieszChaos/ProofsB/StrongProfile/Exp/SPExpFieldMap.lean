module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFieldMapBase
public import RieszChaos.ProofsB.StrongProfile.SFFixedPoint

/-!
# The fixed point of the non-Gaussian field map

Using the bounds and contraction estimates of `SPExpFieldMapBase`, the Banach
fixed point theorem on the complete space of bounded continuous fields
`spFieldSet M L` yields a self-consistent bounded Lipschitz field for
`spExpTransDens`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace BoundedContinuousFunction
open Classical

namespace RieszChaos.I1

open RieszChaos

/-! ## The Banach fixed point -/

noncomputable def spExpFieldMapBC (α τ : ℝ) (F : SPBC) : SPBC :=
  let raw : (ℝ × Pos) → Pos := fun p =>
    spExpFieldMap α τ (fun t x => F (t, x)) p.1 p.2
  if h : Continuous raw ∧ ∃ C : ℝ, ∀ p q : ℝ × Pos, dist (raw p) (raw q) ≤ C then
    { toFun := raw
      continuous_toFun := h.1
      map_bounded' := h.2 }
  else 0

lemma spExpFieldMapBC_coe_of_mem {α τ M L : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) (hL0 : 0 ≤ L)
    {F : SPBC} (hF : F ∈ spFieldSet M L) :
    (spExpFieldMapBC α τ F : (ℝ × Pos) → Pos) =
      fun p : ℝ × Pos => spExpFieldMap α τ (fun t x => F (t, x)) p.1 p.2 := by
  let E : ℝ → Pos → Pos := fun t x => F (t, x)
  let raw : (ℝ × Pos) → Pos := fun p => spExpFieldMap α τ E p.1 p.2
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := F.continuous
  have hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M := fun t x => hF.1 (t, x)
  have hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖ := hF.2
  have hcont : Continuous raw :=
    spExp_fieldMap_continuous (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM
  let B : ℝ := spExpDensC * spExpKernelC α hα hα2
  have hB0 : 0 ≤ B := mul_nonneg spExpDensC_nonneg (spExpKernelC_nonneg α hα hα2)
  have hraw_bd : ∀ p : ℝ × Pos, ‖raw p‖ ≤ B := fun p =>
    spExp_fieldMap_bound (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM p.1 p.2
  have hbdd : ∃ C : ℝ, ∀ p q : ℝ × Pos, dist (raw p) (raw q) ≤ C := by
    refine ⟨2 * B, fun p q => ?_⟩
    rw [dist_eq_norm]
    calc ‖raw p - raw q‖ ≤ ‖raw p‖ + ‖raw q‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hraw_bd p) (hraw_bd q)
      _ = 2 * B := by ring
  have hcond : Continuous raw ∧ ∃ C : ℝ, ∀ p q : ℝ × Pos, dist (raw p) (raw q) ≤ C :=
    ⟨hcont, hbdd⟩
  unfold spExpFieldMapBC
  rw [dif_pos hcond]
  rfl

lemma spExpFieldMapBC_mem_sp (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    {F : SPBC} (hF : F ∈ spFieldSet (spExpM α hα hα2) (spExpL α hα hα2)) :
    spExpFieldMapBC α (spExpTau α hα hα2) F ∈
      spFieldSet (spExpM α hα hα2) (spExpL α hα hα2) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, _⟩ := spExpConsts_spec α hα hα2
  set τ := spExpTau α hα hα2 with hτ_def
  set M := spExpM α hα hα2 with hMdef
  set L := spExpL α hα hα2 with hLdef
  let E : ℝ → Pos → Pos := fun t x => F (t, x)
  have hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2) := F.continuous
  have hMem : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M := fun t x => hF.1 (t, x)
  have hLipE : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖ := hF.2
  have hcoe := spExpFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
    hα hα2 hτpos.le hτ1 hMτ hL0 hF
  constructor
  · intro p
    rw [hcoe]
    have hb := spExp_fieldMap_bound (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hEc hLipE hMem p.1 p.2
    have hle : spExpDensC * spExpKernelC α hα hα2 ≤ M := by
      simp only [M, spExpM]
      linarith
    exact hb.trans hle
  · intro t x x'
    rw [hcoe]
    have hb := spExp_fieldMap_lipschitz (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hEc hLipE hMem t x x'
    have hle : spExpDensC * spExpKernelLipC α hα hα2 ≤ L := by
      simp only [L, spExpL]
      exact le_max_left _ _
    exact hb.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

lemma spExpFieldMapBC_dist_le_sp (α : ℝ) (hα : 1 < α) (hα2 : α < 2)
    {F G : SPBC} (hF : F ∈ spFieldSet (spExpM α hα hα2) (spExpL α hα hα2))
    (hG : G ∈ spFieldSet (spExpM α hα hα2) (spExpL α hα hα2)) :
    dist (spExpFieldMapBC α (spExpTau α hα hα2) F) (spExpFieldMapBC α (spExpTau α hα hα2) G) ≤
      (spExpQ α hα hα2 *
        Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) *
        spExpTau α hα hα2) * dist F G := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, _⟩ := spExpConsts_spec α hα hα2
  set τ := spExpTau α hα hα2 with hτ_def
  set M := spExpM α hα hα2 with hMdef
  set L := spExpL α hα hα2 with hLdef
  set q : ℝ := spExpQ α hα hα2 * Real.exp ((max 1 L) * τ) * τ with hq_def
  have hq0 : 0 ≤ q := by
    have hQ0 : 0 ≤ spExpQ α hα hα2 :=
      mul_nonneg spExpDensDiffC_nonneg (spExpKernelC_nonneg α hα hα2)
    have hexp0 : 0 ≤ Real.exp ((max 1 L) * τ) := (Real.exp_pos _).le
    simp only [q]
    exact mul_nonneg (mul_nonneg hQ0 hexp0) hτpos.le
  have hcoeF := spExpFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
    hα hα2 hτpos.le hτ1 hMτ hL0 hF
  have hcoeG := spExpFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
    hα hα2 hτpos.le hτ1 hMτ hL0 hG
  have hpoint : ∀ p : ℝ × Pos,
      dist (spExpFieldMapBC α τ F p) (spExpFieldMapBC α τ G p) ≤ q * dist F G := by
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
    have hbd := spExp_fieldMap_diff_bound (α := α) (τ := τ) (M := M) (L := L)
      (D := dist F G) hα hα2 hτpos.le hτ1 hMτ hL0 dist_nonneg
      hEc1 hEc2 hLip1 hLip2 hMem1 hMem2 hD p.1 p.2
    have h1 : (fun t x => F (t, x)) = E1 := rfl
    have h2 : (fun t x => G (t, x)) = E2 := rfl
    rw [h1, h2]
    simpa [q] using hbd
  have hqdist0 : 0 ≤ q * dist F G := mul_nonneg hq0 dist_nonneg
  exact (BoundedContinuousFunction.dist_le_iff_of_nonempty).mpr hpoint

/-- Existence of a self-consistent bounded Lipschitz field for the non-Gaussian
datum `spExpDatum` on the short interval `[0, spExpTau]`. -/
theorem spExp_exists_fixedField (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    ∃ E : ℝ → Pos → Pos,
      (∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ spExpM α hα hα2) ∧
      (∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ spExpL α hα hα2 * ‖x - y‖) ∧
      Continuous (fun p : ℝ × Pos => E p.1 p.2) ∧
      (∀ (t : ℝ) (x : Pos), E t x = spExpFieldMap α (spExpTau α hα hα2) E t x) ∧
      (∀ (t : ℝ), t ∈ Set.Icc 0 (spExpTau α hα hα2) → ∀ x : Pos,
        E t x = rieszField α (spExpTransDens E) t x) := by
  obtain ⟨hM0, hL0, hτpos, hτ1, hMτ, hQineq⟩ := spExpConsts_spec α hα hα2
  set M : ℝ := spExpM α hα hα2 with hMdef
  set L : ℝ := spExpL α hα hα2 with hLdef
  set τ : ℝ := spExpTau α hα hα2 with hτ_def
  set s : Set SPBC := spFieldSet M L with hs_def
  let f : SPBC → SPBC := spExpFieldMapBC α τ
  have hsf : Set.MapsTo f s s := by
    intro F hF
    exact spExpFieldMapBC_mem_sp α hα hα2 hF
  let q : ℝ := spExpQ α hα hα2 * Real.exp ((max 1 L) * τ) * τ
  have hq0 : 0 ≤ q := by
    have hQ0 : 0 ≤ spExpQ α hα hα2 :=
      mul_nonneg spExpDensDiffC_nonneg (spExpKernelC_nonneg α hα hα2)
    have hexp0 : 0 ≤ Real.exp ((max 1 L) * τ) := (Real.exp_pos _).le
    simp only [q]
    exact mul_nonneg (mul_nonneg hQ0 hexp0) hτpos.le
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
      have hd := spExpFieldMapBC_dist_le_sp α hα hα2 hF hG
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
  refine ⟨fun t x => Fstar (t, x), ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    exact hFstar_mem.1 (t, x)
  · intro t x y
    exact hFstar_mem.2 t x y
  · simpa using Fstar.continuous
  · intro t x
    have hcoe := congrFun (spExpFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hFstar_mem) (t, x)
    have hfixpt := congrArg (fun G : SPBC => G (t, x)) hfixed
    change Fstar (t, x) = spExpFieldMap α τ (fun t x => Fstar (t, x)) t x
    exact hfixpt.symm.trans hcoe
  · intro t ht x
    have hcoe := congrFun (spExpFieldMapBC_coe_of_mem (α := α) (τ := τ) (M := M) (L := L)
      hα hα2 hτpos.le hτ1 hMτ hL0 hFstar_mem) (t, x)
    have hfixpt := congrArg (fun G : SPBC => G (t, x)) hfixed
    have hpt : Fstar (t, x) = spExpFieldMap α τ (fun t x => Fstar (t, x)) t x :=
      hfixpt.symm.trans hcoe
    have hstep : spExpFieldMap α τ (fun t x => Fstar (t, x)) t x =
        rieszField α (spExpTransDens (fun t x => Fstar (t, x))) t x := by
      show rieszField α (spExpTransDens (fun t x => Fstar (t, x))) (spClamp τ t) x =
        rieszField α (spExpTransDens (fun t x => Fstar (t, x))) t x
      rw [spClamp_eq_of_mem ht.1 ht.2]
    change Fstar (t, x) = rieszField α (spExpTransDens (fun t x => Fstar (t, x))) t x
    exact hpt.trans hstep

end RieszChaos.I1
