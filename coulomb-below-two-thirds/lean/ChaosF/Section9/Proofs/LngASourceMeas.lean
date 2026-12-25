module

public import ChaosF.Section3.Proofs.GtEdge
public import ChaosF.Section9.Proofs.LngAVisitGrid

/-! # Part F, Section 9: measurability of the two-time source relation -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set

def lngA_source_rel (φ : ℝ → ℝ → Phase → Phase) (t₀ H K y d : ℝ)
    (L : Finset VisitTest) : Set (Phase × Phase) :=
  {p | ∃ τ ∈ L, ∃ u' u, d ≤ |u - u'| ∧ τ.Hit φ t₀ K u' p.2 ∧
    u ∈ Icc 0 (2 * H) ∧ ‖(ref φ t₀ u p.2).1 - (ref φ t₀ u p.1).1‖ ≤ K * y ∧
    ‖(ref φ t₀ u p.2).2 - (ref φ t₀ u p.1).2‖ ≤ K}

lemma lngA_source_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T) {N m : ℕ} (hN : 2 ≤ N)
    (hpad : 3 * sc xT N < pad) (K y d : ℝ) (L : Finset VisitTest)
    (hL : ∀ τ ∈ L, lngA_GridOk φ t₀ (sc xT N) N m τ) :
    MeasurableSet (lngA_source_rel φ t₀ (sc xT N) K y d L) := by
  let H := sc xT N
  have hH : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hp : 0 < pad := by linarith [show 3 * H < pad from hpad]
  have htpad : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let I := Icc (0 : ℝ) (2 * H)
  have hwI : ∀ u ∈ I, t₀ + u ∈ paddedWindow T pad := by
    intro u hu
    apply gz_win T pad t₀ u H ht _ hpad
    exact ⟨hu.1, by linarith [hu.2]⟩
  let E (τ : VisitTest) : Set (Phase × Phase) :=
    {p | ∃ u' u, d ≤ |u - u'| ∧ τ.Hit φ t₀ K u' p.2 ∧ u ∈ I ∧
      ‖(ref φ t₀ u p.2).1 - (ref φ t₀ u p.1).1‖ ≤ K * y ∧
      ‖(ref φ t₀ u p.2).2 - (ref φ t₀ u p.1).2‖ ≤ K}
  have hclosed (τ : VisitTest) (hτ : τ ∈ L) : IsClosed (E τ) := by
    let J := Icc τ.start (τ.start + τ.len)
    have hok := hL τ hτ
    have hwJ : ∀ u ∈ J, t₀ + u ∈ paddedWindow T pad := fun u hu =>
      gz_win T pad t₀ u H ht ⟨hok.slab.1.trans hu.1, hu.2.trans hok.slab.2⟩ hpad
    have hpath : ContinuousOn τ.path J := by
      obtain ⟨z, _, hp | ⟨hp, _⟩⟩ := hok.path
      · rw [hp]
        exact (gz_ref_cont T pad f φ hφ t₀ htpad J hwJ).comp
          ((continuous_id.prodMk continuous_const).continuousOn) (fun u hu => ⟨hu, trivial⟩)
      · rw [hp]
        exact (show Continuous (fun u : ℝ => (z.1 + u • z.2, z.2)) by fun_prop).continuousOn
    let B : Set (ℝ × ℝ) := J ×ˢ I
    let W := (ℝ × ℝ) × (Phase × Phase)
    have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hvisit : ContinuousOn (fun q : W => τ.path q.1.1) (B ×ˢ univ) :=
      hpath.comp (by fun_prop : Continuous (fun q : W => q.1.1)).continuousOn
        (fun q hq => hq.1.1)
    have hflow (U : Set ℝ) (hw : ∀ u ∈ U, t₀ + u ∈ paddedWindow T pad)
        (s : W → ℝ) (z : W → Phase) (hs : Continuous s) (hz : Continuous z)
        (hmap : ∀ q ∈ B ×ˢ (univ : Set (Phase × Phase)), s q ∈ U) :
        ContinuousOn (fun q => ref φ t₀ (s q) (z q)) (B ×ˢ univ) :=
      (gz_ref_cont T pad f φ hφ t₀ htpad U hw).comp (hs.prodMk hz).continuousOn
        (fun q hq => ⟨hmap q hq, trivial⟩)
    have htarget := hflow J hwJ (fun q => q.1.1) (fun q => q.2.2)
      (by fun_prop) (by fun_prop) (fun q hq => hq.1.1)
    have hsource₁ := hflow I hwI (fun q => q.1.2) (fun q => q.2.1)
      (by fun_prop) (by fun_prop) (fun q hq => hq.1.2)
    have hsource₂ := hflow I hwI (fun q => q.1.2) (fun q => q.2.2)
      (by fun_prop) (by fun_prop) (fun q hq => hq.1.2)
    have hsep : ContinuousOn (fun q : W => -|q.1.2 - q.1.1|) (B ×ˢ univ) :=
      (by fun_prop : Continuous fun q : W => -|q.1.2 - q.1.1|).continuousOn
    have k₁ := gz_cont_closed B hB.isClosed _ (hvisit.fst.sub htarget.fst).norm τ.B
    have k₂ := gz_cont_closed B hB.isClosed _ (hvisit.snd.sub htarget.snd).norm (K * τ.U)
    have k₃ := gz_cont_closed B hB.isClosed _ (hsource₂.fst.sub hsource₁.fst).norm (K * y)
    have k₄ := gz_cont_closed B hB.isClosed _ (hsource₂.snd.sub hsource₁.snd).norm K
    have k₅ := gz_cont_closed B hB.isClosed _ hsep (-d)
    have hC := ((k₁.inter k₂).inter (k₃.inter k₄)).inter k₅
    have key := gz_image_snd_closed B hB _ hC (fun p hp => hp.1.1.1.1)
    convert key using 1
    ext p
    constructor
    · rintro ⟨u', u, hs, hh, hu, hx, hv⟩
      have hb : (u', u) ∈ B := ⟨hh.1, hu⟩
      exact ⟨((u', u), p), ⟨⟨⟨⟨hb, hh.2.1⟩, ⟨hb, hh.2.2⟩⟩,
        ⟨⟨hb, hx⟩, ⟨hb, hv⟩⟩⟩, ⟨hb, neg_le_neg hs⟩⟩, rfl⟩
    · rintro ⟨⟨⟨u', u⟩, q⟩, ⟨⟨⟨⟨hb, h₁⟩, ⟨_, h₂⟩⟩, ⟨⟨_, hx⟩, ⟨_, hv⟩⟩⟩, ⟨_, hs⟩⟩, rfl⟩
      exact ⟨u', u, neg_le_neg_iff.mp hs, ⟨hb.1, h₁, h₂⟩, hb.2, hx, hv⟩
  have heq : lngA_source_rel φ t₀ H K y d L = ⋃ τ ∈ L, E τ := by
    ext p
    simp [lngA_source_rel, E, I]
  rw [heq]
  exact ((Finset.finite_toSet L).isClosed_biUnion hclosed).measurableSet

end ChaosF.Proofs
