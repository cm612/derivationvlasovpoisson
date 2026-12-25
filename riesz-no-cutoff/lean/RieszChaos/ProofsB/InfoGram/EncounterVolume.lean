module

public import RieszChaos.Proofs.TbVol
public import RieszChaos.ProofsB.InfoGram.CosineMass

/-! # Encounter volume with arbitrary velocity slices and a varying normal -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped ENNReal

/-- Geometric encounter box at the crossing time. The normal may depend
on both velocities. The spatial fibre still has the same volume. -/
noncomputable def infoGram_encounterBox (X A B : Set Pos) (e : Pos × Pos → Pos)
    (r δ : ℝ) : Set (Phase × Phase) :=
  {p | p.1.1 ∈ X ∧ p.1.2 ∈ A ∧ p.2.2 ∈ B ∧
    p.2.1 ∈ closedBall (p.1.1-r • e (p.1.2,p.2.2)) (δ*r)}

/-- The varying transverse normal does not change the spatial-ball volume.
This is the fibre calculation used with opposite cosine slices. -/
theorem infoGram_encounter_box_volume (X A B : Set Pos) (e : Pos × Pos → Pos)
    (r δ : ℝ) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX : MeasurableSet X) (hA : MeasurableSet A) (hB : MeasurableSet B) (he : Measurable e) :
    MeasurableSet (infoGram_encounterBox X A B e r δ) ∧
    volume (infoGram_encounterBox X A B e r δ) =
      volume X * volume A * volume B * ENNReal.ofReal ((δ*r)^3*tbW) := by
  let C := infoGram_encounterBox X A B e r δ
  have hh : Measurable fun p : Phase × Phase => e (p.1.2,p.2.2) :=
    he.comp (measurable_snd.comp measurable_fst |>.prodMk (measurable_snd.comp measurable_snd))
  have hd : Measurable fun p : Phase × Phase =>
      dist p.2.1 (p.1.1-r • e (p.1.2,p.2.2)) :=
    (measurable_fst.comp measurable_snd).dist ((measurable_fst.comp measurable_fst).sub
      (hh.const_smul r))
  have hC : MeasurableSet C :=
    (hX.preimage (measurable_fst.comp measurable_fst)).inter
      ((hA.preimage (measurable_snd.comp measurable_fst)).inter
        ((hB.preimage (measurable_snd.comp measurable_snd)).inter (measurableSet_le hd measurable_const)))
  refine ⟨hC,?_⟩
  let V := ENNReal.ofReal ((δ*r)^3*tbW)
  let g := X ×ˢ A
  have hg : MeasurableSet g := hX.prod hA
  have hfib (q : Phase) : volume (Prod.mk q ⁻¹' C) = g.indicator (fun _ => volume B * V) q := by
    have hpre : MeasurableSet (Prod.mk q ⁻¹' C) := hC.preimage (measurable_const.prodMk measurable_id)
    by_cases hq : q ∈ g
    · rw [Set.indicator_of_mem hq]
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hpre]
      have hqA : q.1 ∈ X ∧ q.2 ∈ A := hq
      have hF (v : Pos) : volume ((fun x : Pos => (x,v)) ⁻¹' (Prod.mk q ⁻¹' C)) =
          B.indicator (fun _ => V) v := by
        by_cases h : v ∈ B
        · have hE : (fun x : Pos => (x,v)) ⁻¹' (Prod.mk q ⁻¹' C) =
              closedBall (q.1-r • e (q.2,v)) (δ*r) := by
            ext x
            simp [C,infoGram_encounterBox,hqA.1,hqA.2,h]
          rw [hE,Set.indicator_of_mem h,tb_volume_closedBall _ (mul_nonneg hδ hr)]
        · have hE : (fun x : Pos => (x,v)) ⁻¹' (Prod.mk q ⁻¹' C) = ∅ := by
            ext x
            simp [C,infoGram_encounterBox,h]
          rw [hE,Set.indicator_of_notMem h,measure_empty]
      simp_rw [hF]
      rw [lintegral_indicator hB,setLIntegral_const,mul_comm]
    · rw [Set.indicator_of_notMem hq]
      have hE : Prod.mk q ⁻¹' C = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        change q.1 ∈ X ∧ q.2 ∈ A ∧ _ at hp
        exact hq ⟨hp.1,hp.2.1⟩
      rw [hE,measure_empty]
  rw [Measure.volume_eq_prod,Measure.prod_apply hC]
  simp_rw [hfib]
  rw [lintegral_indicator hg,setLIntegral_const,Measure.volume_eq_prod,Measure.prod_prod]
  change (volume B * V) * (volume X * volume A) = volume X * volume A * volume B * V
  ac_rfl

end RieszChaos
