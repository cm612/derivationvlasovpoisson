module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Open-domain parametric primitives and integral updates

Clean `ContDiffOn` versions for a primitive `r ↦ ∫ t in 0..r, G t x`
on an open box `Ioo a b × U` with `a < 0 < b`.  The proof uses the
substitution `t = r * s` which reduces the variable upper limit to a
fixed-interval parametric integral over `[0, 1]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos

/-- Substitution formula: `∫ t in 0..r, G t x = r • ∫ s in 0..1, G (r*s) x`. -/
lemma integral_zero_to_eq_smul_integral_one (G : ℝ → Pos) (r : ℝ) :
    (∫ t in (0 : ℝ)..r, G t) = r • ∫ s in (0 : ℝ)..1, G (r * s) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (f := G) (a := (0 : ℝ)) (b := 1) r
  simpa using h.symm

/-- Joint `C¹` regularity of a parametric primitive on an open box. -/
lemma contDiffOn_paramPrimitive_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → Pos} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Set.Ioo a b ×ˢ U)) :
    ContDiffOn ℝ 1
      (fun p : ℝ × E => ∫ t in (0 : ℝ)..p.1, G t p.2)
      (Set.Ioo a b ×ˢ U) := by
  classical
  let W : Set (ℝ × E) := Set.Ioo a b ×ˢ U
  let H : (ℝ × E) → ℝ → Pos := fun p s => G (p.1 * s) p.2
  have hWopen : IsOpen W := isOpen_Ioo.prod hU
  have hmaps : Set.MapsTo
      (fun q : (ℝ × E) × ℝ => (q.1.1 * q.2, q.1.2))
      (W ×ˢ Set.Icc (0 : ℝ) 1) (Set.Ioo a b ×ˢ U) := by
    rintro ⟨⟨r, x⟩, s⟩ ⟨⟨⟨har, hrb⟩, hxU⟩, hs0, hs1⟩
    refine ⟨⟨?_, ?_⟩, hxU⟩
    · rcases le_total 0 r with hr | hr
      · have : 0 ≤ r * s := mul_nonneg hr hs0
        linarith
      · have hle : r ≤ r * s := by
          have := mul_le_mul_of_nonpos_left hs1 hr
          simpa using this
        linarith
    · rcases le_total 0 r with hr | hr
      · have hle : r * s ≤ r := by
          have := mul_le_mul_of_nonneg_left hs1 hr
          simpa using this
        linarith
      · have : r * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr hs0
        linarith
  have hcomp : ContDiffOn ℝ 1
      (fun q : (ℝ × E) × ℝ => G (q.1.1 * q.2) q.1.2)
      (W ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hlin : ContDiff ℝ 1 (fun q : (ℝ × E) × ℝ => (q.1.1 * q.2, q.1.2)) := by
      have h1 : ContDiff ℝ 1 (fun q : (ℝ × E) × ℝ => q.1.1) :=
        contDiff_fst.fst
      have h2 : ContDiff ℝ 1 (fun q : (ℝ × E) × ℝ => q.2) := contDiff_snd
      have h3 : ContDiff ℝ 1 (fun q : (ℝ × E) × ℝ => q.1.2) :=
        contDiff_fst.snd
      exact (h1.mul h2).prodMk h3
    exact hG.comp hlin.contDiffOn hmaps
  have hF : ContDiffOn ℝ 1 (Function.uncurry H) (W ×ˢ Set.Icc (0 : ℝ) 1) := by
    have heq : Function.uncurry H =
        fun q : (ℝ × E) × ℝ => G (q.1.1 * q.2) q.1.2 := rfl
    rw [heq]
    exact hcomp
  have hIce : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
    Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have hF' : ContDiffOn ℝ 1 (Function.uncurry H) (W ×ˢ Set.uIcc (0 : ℝ) 1) := by
    rw [hIce]; exact hF
  have hprim : ContDiffOn ℝ 1 (fun p : ℝ × E => ∫ s in (0 : ℝ)..1, H p s) W :=
    ContDiffOn.parametric_intervalIntegral (μ := volume) hWopen hF'
  have hsmul : ContDiffOn ℝ 1
      (fun p : ℝ × E => p.1 • ∫ s in (0 : ℝ)..1, H p s) W := by
    have hfst : ContDiffOn ℝ 1 (fun p : ℝ × E => p.1) W :=
      contDiff_fst.contDiffOn
    exact hfst.smul hprim
  refine hsmul.congr ?_
  intro p hp
  change (∫ t in (0 : ℝ)..p.1, G t p.2) =
    p.1 • ∫ s in (0 : ℝ)..1, G (p.1 * s) p.2
  rw [integral_zero_to_eq_smul_integral_one (fun t => G t p.2) p.1]

/-- Joint `C¹` regularity of an integral update on an open box. -/
lemma contDiffOn_integralUpdate_param_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → Pos} {z : E → Phase} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (Set.Ioo a b ×ˢ U))
    (hz : ContDiffOn ℝ 1 z U) :
    ContDiffOn ℝ 1
      (fun p : ℝ × E => integralUpdate (fun t => G t p.2) (z p.2) p.1)
      (Set.Ioo a b ×ˢ U) := by
  classical
  let W : Set (ℝ × E) := Set.Ioo a b ×ˢ U
  let V : ℝ × E → Pos := fun p => velocity (z p.2) + ∫ t in (0 : ℝ)..p.1, G t p.2
  have hV : ContDiffOn ℝ 1 V W := by
    have hzvel : ContDiffOn ℝ 1 (fun p : ℝ × E => velocity (z p.2)) W := by
      have h1 : ContDiffOn ℝ 1 z U := hz
      have h2 : ContDiffOn ℝ 1 (fun p : ℝ × E => p.2) W := contDiff_snd.contDiffOn
      have h3 : ContDiffOn ℝ 1 (fun p : ℝ × E => z p.2) W :=
        h1.comp h2 (fun p hp => hp.2)
      exact contDiff_snd.contDiffOn.comp h3 (fun p _ => Set.mem_univ _)
    exact hzvel.add (contDiffOn_paramPrimitive_open (G := G) ha hb hU hG)
  have hVuncurry : ContDiffOn ℝ 1 (Function.uncurry (fun r (x : E) => V (r, x)))
      (Set.Ioo a b ×ˢ U) := by
    have heq : Function.uncurry (fun r (x : E) => V (r, x)) =
        fun q : ℝ × E => V q := rfl
    rw [heq]; exact hV
  have hprimV : ContDiffOn ℝ 1
      (fun p : ℝ × E => ∫ t in (0 : ℝ)..p.1, V (t, p.2)) W :=
    contDiffOn_paramPrimitive_open (G := fun r (x : E) => V (r, x)) ha hb hU hVuncurry
  have hzpos : ContDiffOn ℝ 1 (fun p : ℝ × E => position (z p.2)) W := by
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × E => p.2) W := contDiff_snd.contDiffOn
    have h3 : ContDiffOn ℝ 1 (fun p : ℝ × E => z p.2) W :=
      hz.comp h2 (fun p hp => hp.2)
    exact contDiff_fst.contDiffOn.comp h3 (fun p _ => Set.mem_univ _)
  have hpos : ContDiffOn ℝ 1
      (fun p : ℝ × E => position (z p.2) + ∫ t in (0 : ℝ)..p.1, V (t, p.2)) W :=
    hzpos.add hprimV
  have hpair : ContDiffOn ℝ 1
      (fun p : ℝ × E => (position (z p.2) + ∫ t in (0 : ℝ)..p.1, V (t, p.2),
        velocity (z p.2) + ∫ t in (0 : ℝ)..p.1, G t p.2)) W :=
    hpos.prodMk (by simpa [V] using hV)
  refine hpair.congr ?_
  intro p hp
  rfl

end RieszChaos.ProofsB.S11Migrate.M7
