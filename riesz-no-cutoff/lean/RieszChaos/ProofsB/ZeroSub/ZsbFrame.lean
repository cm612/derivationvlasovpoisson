module

public import RieszChaos.ProofsB.ZeroSub.ZsbDefs

/-! # The common flat frame transports every row of the mixture

The uniqueness argument follows S9/A4VlasovFrame with the field
Lipschitz estimate obtained from the clamped flat field.
-/
@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB

theorem zsb_forward_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : FlatProfile α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T f Ψ) :
    ∀ t ∈ profileTimeInterval T, Φ t 0 = Ψ t 0 := by
  obtain ⟨L, hL⟩ := FlatM4.pr_G_lipschitz hα hbase
  let K : NNReal := max 1 L
  have hK : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith K (vlasovField α f t) (univ : Set Phase) := by
    intro t ht
    have he : vlasovField α f t = CoulombCutoff.vlasovField (FlatM4.pr_G α T f) t := by
      funext z
      simp [CoulombCutoff.vlasovField, FlatM4.pr_G, vlasovField,
        flowClamp_eq_of_mem ht, velocity, position]
    rw [he]
    exact (CoulombCutoff.lipschitzWith_vlasovField hL t).lipschitzOnWith
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  intro t ht
  funext z
  have hcont : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ContinuousOn (fun r : ℝ => γ r 0 z) (profileTimeInterval T) := by
    intro γ hγ
    have hmap : ContinuousOn (fun r : ℝ => ((r, z) : ℝ × Phase)) (profileTimeInterval T) :=
      continuousOn_id.prodMk continuousOn_const
    have hmaps : ∀ r ∈ profileTimeInterval T,
        (r, z) ∈ (profileTimeInterval T) ×ˢ (univ : Set Phase) :=
      fun r hr => ⟨hr, mem_univ _⟩
    exact hγ.contDiffOn.continuousOn.comp hmap hmaps
  have hder : ∀ {γ : ℝ → ℝ → Phase → Phase},
      IsVlasovCharacteristicFamily α T f γ →
      ∀ r ∈ Ico (0 : ℝ) (T + 1),
        HasDerivWithinAt (fun τ : ℝ => γ τ 0 z)
          (vlasovField α f r (γ r 0 z)) (Ici r) r := by
    intro γ hγ r hr
    have hrS : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.le⟩
    have h := hγ.deriv r hrS 0 h0 z
    refine h.mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hr.2) ?_
    intro y hy
    exact ⟨le_trans hr.1 hy.1, hy.2⟩
  have huniq := ODE_solution_unique_of_mem_Icc_right
    (v := fun r => vlasovField α f r)
    (s := fun _ => (univ : Set Phase))
    (K := K) (f := fun r : ℝ => Φ r 0 z) (g := fun r : ℝ => Ψ r 0 z)
    (a := (0 : ℝ)) (b := T + 1)
    (fun r hr => hK r ⟨hr.1, hr.2.le⟩)
    (hcont hΦ |>.mono (by simp [profileTimeInterval]))
    (fun r hr => hder hΦ r hr)
    (fun _ _ => mem_univ _)
    (hcont hΨ |>.mono (by simp [profileTimeInterval]))
    (fun r hr => hder hΨ r hr)
    (fun _ _ => mem_univ _)
    (by simp [hΦ.identity 0 h0 z, hΨ.identity 0 h0 z])
  exact huniq ⟨ht.1, ht.2⟩

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem zsb_frame_eq (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    Φ t s = zlgPhi hα hf t s := by
  have hΨ := (zlgPhi_spec hα hf).1
  have he := zsb_forward_eq hα hf hΦ hΨ
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := FlatM4.pr_zero_mem_interval hf
  funext z
  calc Φ t s z = Φ t s (zlgPhi hα hf s 0 (zlgPhi hα hf 0 s z)) := by
        rw [hΨ.inverse hs h0]
    _ = zlgPhi hα hf t s z := by
        rw [← he s hs, hΦ.composition t ht s hs 0 h0, he t ht,
          hΨ.composition t ht 0 h0 s hs]

theorem zsb_density_eq (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f t (Φ t 0 z) = f 0 z := by
  rw [zsb_frame_eq hα hf hΦ (FlatM4.pr_zero_mem_interval hf) ht]
  exact (FlatM4.pr_density_identity hα hf (zlgPhi_spec hα hf).2 ht z).symm

theorem zsb_row_eq (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (g : Phase → ℝ) (η : ℝ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    zlgF hα hf g η t (Φ t 0 z) = zlgF hα hf g η 0 z := by
  have h0 := FlatM4.pr_zero_mem_interval hf
  have hΨ := (zlgPhi_spec hα hf).1
  unfold zlgF zlgG
  rw [zsb_density_eq hα hf hΦ ht, zsb_frame_eq hα hf hΦ h0 ht, hΨ.inverse h0 ht,
    hΨ.identity 0 h0]

#print axioms zsb_forward_eq
#print axioms zsb_frame_eq
#print axioms zsb_density_eq
#print axioms zsb_row_eq

end RieszChaos.ProofsB
