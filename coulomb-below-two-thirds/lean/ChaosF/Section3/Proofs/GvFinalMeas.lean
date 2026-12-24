module

public import ChaosF.Section3.Proofs.GvHit
public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: measurability of the visit sets (helper of `group_visit_mean`)

The sets `{y | Hit₂ (y i₁) (y i₂)}` and `{y | ‖(y i₁).2 - v‖ ≤ R ∧ ∃ u, Hit u (y i₂)}` are closed in the
vertex configurations: a visit is a time `u` in a compact slab with two closed conditions, continuous in `(u, z)`
on the slab (the reference flow is jointly continuous on the padded window, and the path of a test is continuous
on its slab by `Ok`).  The existential quantifier over the compact slab is a closed projection
(`isClosedMap_snd_of_compactSpace` on the compact subtype). -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The projection of a closed set whose first coordinates lie in a compact set is closed. -/
lemma gz_image_snd_closed {α Y : Type*} [TopologicalSpace α] [TopologicalSpace Y]
    (K : Set α) (hK : IsCompact K) (C : Set (α × Y)) (hC : IsClosed C) (hCK : ∀ p ∈ C, p.1 ∈ K) :
    IsClosed (Prod.snd '' C) := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun q : K × Y => ((q.1.1, q.2) : α × Y)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hC' : IsClosed {q : K × Y | (q.1.1, q.2) ∈ C} := IsClosed.preimage hcont hC
  have himg : Prod.snd '' {q : K × Y | (q.1.1, q.2) ∈ C} = Prod.snd '' C := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1.1, q.2), hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(⟨p.1, hCK p hp⟩, p.2), hp, rfl⟩
  rw [← himg]
  exact isClosedMap_snd_of_compactSpace _ hC'

/-- A set cut out by a continuous inequality on a closed base set is closed. -/
lemma gz_cont_closed {α Y : Type*} [TopologicalSpace α] [TopologicalSpace Y] (S : Set α) (hS : IsClosed S)
    (f : α × Y → ℝ) (hf : ContinuousOn f (S ×ˢ univ)) (c : ℝ) :
    IsClosed {p : α × Y | p.1 ∈ S ∧ f p ≤ c} := by
  have h := hf.preimage_isClosed_of_isClosed (hS.prod isClosed_univ) (isClosed_Iic (a := c))
  have heq : {p : α × Y | p.1 ∈ S ∧ f p ≤ c} = (S ×ˢ univ) ∩ f ⁻¹' Iic c := by
    ext p
    simp
  rw [heq]
  exact h

/-- The window contains `t₀ + u` for `u` in `[0, 3s]` when `3s < pad` and `t₀ ∈ [0,T]`. -/
lemma gz_win (T pad t₀ u s : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (hu : u ∈ Icc 0 (3 * s)) (hs : 3 * s < pad) :
    t₀ + u ∈ paddedWindow T pad := by
  have hu0 := hu.1
  have hu1 := hu.2
  exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩

/-- The reference flow is continuous jointly in `(u, z)` on a set of times `u` whose shifts lie in the window. -/
lemma gz_ref_cont (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad) (I : Set ℝ) (hI : ∀ u ∈ I, t₀ + u ∈ paddedWindow T pad) :
    ContinuousOn (fun p : ℝ × Phase => ref φ t₀ p.1 p.2) (I ×ˢ univ) := by
  have hmap : ContinuousOn (fun p : ℝ × Phase => ((t₀ + p.1, t₀, p.2) : ℝ × ℝ × Phase)) (I ×ˢ univ) :=
    ((continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd)).continuousOn
  refine hφ.joint_continuous.comp hmap ?_
  rintro ⟨u, z⟩ ⟨hu, _⟩
  exact ⟨hI u hu, ht₀, trivial⟩

/-- The path of an admissible test is continuous on its slab. -/
lemma gz_path_cont (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad) (N m : ℕ) (τ : VisitTest) (hτ : τ.Ok φ t₀ N m)
    (hI : ∀ u ∈ Icc τ.start (τ.start + τ.len), t₀ + u ∈ paddedWindow T pad) :
    ContinuousOn τ.path (Icc τ.start (τ.start + τ.len)) := by
  rcases hτ.path with ⟨z, _, hp | ⟨hp, _⟩⟩
  · rw [hp]
    have h := gz_ref_cont T pad f φ hφ t₀ ht₀ (Icc τ.start (τ.start + τ.len)) hI
    exact h.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun u hu => ⟨hu, trivial⟩)
  · rw [hp]
    exact (by fun_prop : Continuous fun u : ℝ => (z.1 + u • z.2, z.2)).continuousOn

/-- The norm conditions of one visit, as functions of `(u, z)`, are continuous on the slab. -/
lemma gz_norm_cont (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad) (I : Set ℝ) (hI : ∀ u ∈ I, t₀ + u ∈ paddedWindow T pad)
    (a : ℝ → Phase) (ha : ContinuousOn a I) :
    ContinuousOn (fun q : ℝ × Phase => ‖(a q.1).1 - (ref φ t₀ q.1 q.2).1‖) (I ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Phase => ‖(a q.1).2 - (ref φ t₀ q.1 q.2).2‖) (I ×ˢ univ) := by
  have hr := gz_ref_cont T pad f φ hφ t₀ ht₀ I hI
  have hA : ContinuousOn (fun q : ℝ × Phase => a q.1) (I ×ˢ univ) :=
    ha.comp continuousOn_fst (fun q hq => hq.1)
  exact ⟨((hA.fst).sub hr.fst).norm, ((hA.snd).sub hr.snd).norm⟩

/-- **One visit is a closed condition.** The set of `y` with a visit of `y i` (through `x`) to the test with
path `a`, on the compact slab `I`, is closed. -/
lemma gz_hit_closed_one {Y : Type*} [TopologicalSpace Y] (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad)
    (I : Set ℝ) (hI : IsCompact I) (hwin : ∀ u ∈ I, t₀ + u ∈ paddedWindow T pad)
    (a : ℝ → Phase) (ha : ContinuousOn a I) (x : Y → Phase) (hx : Continuous x) (B C : ℝ) :
    IsClosed {y : Y | ∃ u ∈ I, ‖(a u).1 - (ref φ t₀ u (x y)).1‖ ≤ B ∧ ‖(a u).2 - (ref φ t₀ u (x y)).2‖ ≤ C} := by
  obtain ⟨hF, hG⟩ := gz_norm_cont T pad f φ hφ t₀ ht₀ I hwin a ha
  have hmap : ContinuousOn (fun p : ℝ × Y => ((p.1, x p.2) : ℝ × Phase)) (I ×ˢ univ) :=
    (continuous_fst.prodMk (hx.comp continuous_snd)).continuousOn
  have hmaps : MapsTo (fun p : ℝ × Y => ((p.1, x p.2) : ℝ × Phase)) (I ×ˢ univ) (I ×ˢ univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hF' := hF.comp hmap hmaps
  have hG' := hG.comp hmap hmaps
  have hC1 := gz_cont_closed I hI.isClosed _ hF' B
  have hC2 := gz_cont_closed I hI.isClosed _ hG' C
  have hC := hC1.inter hC2
  have key := gz_image_snd_closed I hI _ hC (fun p hp => hp.1.1)
  convert key using 1
  ext y
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    exact ⟨(u, y), ⟨⟨hu, h1⟩, ⟨hu, h2⟩⟩, rfl⟩
  · rintro ⟨⟨u, y'⟩, ⟨⟨hu, h1⟩, ⟨_, h2⟩⟩, rfl⟩
    exact ⟨u, hu, h1, h2⟩

/-- **Two visits are a closed condition.** The set of `y` with visits of `y i₁` and `y i₂` at times `u ∈ I`, `u' ∈ J`
with `D ≤ |u - u'|` is closed. -/
lemma gz_hit_closed_two {Y : Type*} [TopologicalSpace Y] (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ paddedWindow T pad)
    (I J : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hwI : ∀ u ∈ I, t₀ + u ∈ paddedWindow T pad) (hwJ : ∀ u ∈ J, t₀ + u ∈ paddedWindow T pad)
    (a b : ℝ → Phase) (ha : ContinuousOn a I) (hb : ContinuousOn b J)
    (x x' : Y → Phase) (hx : Continuous x) (hx' : Continuous x') (B C B' C' D : ℝ) :
    IsClosed {y : Y | ∃ u ∈ I, ∃ u' ∈ J, D ≤ |u - u'| ∧
      (‖(a u).1 - (ref φ t₀ u (x y)).1‖ ≤ B ∧ ‖(a u).2 - (ref φ t₀ u (x y)).2‖ ≤ C) ∧
      (‖(b u').1 - (ref φ t₀ u' (x' y)).1‖ ≤ B' ∧ ‖(b u').2 - (ref φ t₀ u' (x' y)).2‖ ≤ C')} := by
  obtain ⟨hF, hG⟩ := gz_norm_cont T pad f φ hφ t₀ ht₀ I hwI a ha
  obtain ⟨hF2, hG2⟩ := gz_norm_cont T pad f φ hφ t₀ ht₀ J hwJ b hb
  have hS : IsCompact (I ×ˢ J) := hI.prod hJ
  have hmap1 : ContinuousOn (fun p : (ℝ × ℝ) × Y => ((p.1.1, x p.2) : ℝ × Phase)) ((I ×ˢ J) ×ˢ univ) :=
    ((continuous_fst.comp continuous_fst).prodMk (hx.comp continuous_snd)).continuousOn
  have hmaps1 : MapsTo (fun p : (ℝ × ℝ) × Y => ((p.1.1, x p.2) : ℝ × Phase)) ((I ×ˢ J) ×ˢ univ)
      (I ×ˢ univ) := fun p hp => ⟨hp.1.1, trivial⟩
  have hmap2 : ContinuousOn (fun p : (ℝ × ℝ) × Y => ((p.1.2, x' p.2) : ℝ × Phase)) ((I ×ˢ J) ×ˢ univ) :=
    ((continuous_snd.comp continuous_fst).prodMk (hx'.comp continuous_snd)).continuousOn
  have hmaps2 : MapsTo (fun p : (ℝ × ℝ) × Y => ((p.1.2, x' p.2) : ℝ × Phase)) ((I ×ˢ J) ×ˢ univ)
      (J ×ˢ univ) := fun p hp => ⟨hp.1.2, trivial⟩
  have c1 := hF.comp hmap1 hmaps1
  have c2 := hG.comp hmap1 hmaps1
  have c3 := hF2.comp hmap2 hmaps2
  have c4 := hG2.comp hmap2 hmaps2
  have c5 : ContinuousOn (fun p : (ℝ × ℝ) × Y => -|p.1.1 - p.1.2|) ((I ×ˢ J) ×ˢ univ) :=
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × Y => -|p.1.1 - p.1.2|).continuousOn
  have k1 := gz_cont_closed (I ×ˢ J) hS.isClosed _ c1 B
  have k2 := gz_cont_closed (I ×ˢ J) hS.isClosed _ c2 C
  have k3 := gz_cont_closed (I ×ˢ J) hS.isClosed _ c3 B'
  have k4 := gz_cont_closed (I ×ˢ J) hS.isClosed _ c4 C'
  have k5 := gz_cont_closed (I ×ˢ J) hS.isClosed _ c5 (-D)
  have hC := ((k1.inter k2).inter (k3.inter k4)).inter k5
  have key := gz_image_snd_closed (I ×ˢ J) hS _ hC (fun p hp => hp.1.1.1.1)
  convert key using 1
  ext y
  constructor
  · rintro ⟨u, hu, u', hu', hD, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    have hm : (u, u') ∈ I ×ˢ J := ⟨hu, hu'⟩
    exact ⟨((u, u'), y), ⟨⟨⟨⟨hm, h1⟩, ⟨hm, h2⟩⟩, ⟨⟨hm, h3⟩, ⟨hm, h4⟩⟩⟩, ⟨hm, neg_le_neg hD⟩⟩, rfl⟩
  · rintro ⟨⟨⟨u, u'⟩, y'⟩, ⟨⟨⟨⟨hS1, h1⟩, ⟨_, h2⟩⟩, ⟨⟨_, h3⟩, ⟨_, h4⟩⟩⟩, ⟨_, h5⟩⟩, rfl⟩
    exact ⟨u, hS1.1, u', hS1.2, neg_le_neg_iff.mp h5, ⟨h1, h2⟩, ⟨h3, h4⟩⟩

end ChaosF.Proofs

end
