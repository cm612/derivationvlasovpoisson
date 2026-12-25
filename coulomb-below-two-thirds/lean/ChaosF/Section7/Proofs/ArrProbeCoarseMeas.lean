module

public import ChaosF.Section6.Proofs.CoarseKernels

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6

/-- The enlarged coarse tuple test is measurable by projection over compact time. -/
theorem arr_probe_coarse_meas {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad / 2)
    (b T' : ℝ) (Q' : (Fin (n + 2) → Phase) → Prop) (hQ : MeasurableSet {w | Q' w}) :
    MeasurableSet {w | Q' w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
      ∃ t ∈ Icc F.α F.θ, b - scRf N / scBf N ≤ t ∧ t ≤ T' + scRf N / scBf N ∧
        ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N} := by
  obtain ⟨k, _, _, hke, hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let W := Fin (n + 2) → Phase
  have hhor (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ F.hor N :=
    ⟨ht.1, by linarith [ht.2, h.ok.length]⟩
  have hα := hhor F.α ⟨le_rfl, h.ok.order⟩
  have hvel (i : Fin (n + 2)) : Continuous (fun w : W => F.E.φ F.α s (w i)) := by
    have hp : Continuous (fun w : W => (w i, F.α)) :=
      (continuous_apply i).prodMk continuous_const
    simpa only [Function.comp_def, hke _ hα] using hc.comp hp
  have hspeed : MeasurableSet {w : W | scBf N / 4 ≤
      ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖} :=
    measurableSet_le measurable_const ((hvel 0).sub (hvel 1)).snd.norm.measurable
  let I := Icc (max F.α (b - scRf N / scBf N)) (min F.θ (T' + scRf N / scBf N))
  have hI : ∀ t ∈ I, t ∈ Icc F.α F.θ := fun _ ht =>
    ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hcompact : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let d := fun p : W × I =>
    ‖(F.E.φ (k p.2.val) s (p.1 0) - F.E.φ (k p.2.val) s (p.1 1)).1‖
  have hpar (i : Fin (n + 2)) : Continuous (fun p : W × I => (p.1 i, p.2.val)) :=
    ((continuous_apply i).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hd : Continuous d := ((hc.comp (hpar 0)).sub (hc.comp (hpar 1))).fst.norm
  let D := {p : W × I | d p ≤ 20 * scRf N}
  have hD : IsClosed D := isClosed_le hd continuous_const
  have hvisit : MeasurableSet {w : W | ∃ t ∈ Icc F.α F.θ, b - scRf N / scBf N ≤ t ∧
      t ≤ T' + scRf N / scBf N ∧ ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N} := by
    have he : {w : W | ∃ t ∈ Icc F.α F.θ, b - scRf N / scBf N ≤ t ∧
        t ≤ T' + scRf N / scBf N ∧ ‖(F.E.φ t s (w 0) - F.E.φ t s (w 1)).1‖ ≤ 20 * scRf N} =
        Prod.fst '' D := by
      ext w
      constructor
      · rintro ⟨t, ht, hleft, hright, hdist⟩
        have ht' : t ∈ I := ⟨max_le ht.1 hleft, le_min ht.2 hright⟩
        refine ⟨(w, ⟨t, ht'⟩), ?_, rfl⟩
        change d (w, ⟨t, ht'⟩) ≤ 20 * scRf N
        simpa only [d, hke t (hhor t ht)] using hdist
      · rintro ⟨⟨w', t⟩, ht, rfl⟩
        refine ⟨t.val, hI _ t.property, (le_max_right _ _).trans t.property.1,
          t.property.2.trans (min_le_right _ _), ?_⟩
        change d (w', t) ≤ 20 * scRf N at ht
        simpa only [d, hke _ (hhor _ (hI _ t.property))] using ht
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ hD).measurableSet
  exact hQ.inter (hspeed.inter hvisit)

end ChaosF.Proofs
