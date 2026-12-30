module

public import RieszChaos.ProofsB.VarSup.LocalOperator

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

set_option maxHeartbeats 200000 in
private theorem varSup_velocity_slice_log {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hg : IsClassicalVlasovOnInterval α T g) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Phase) (hpos : 0 < g t x) (w : Pos) :
    g t x * inner ℝ (velocityScore g t x) w =
      fderivWithin ℝ (fun p : ℝ × Phase => g p.1 p.2)
        (profileTimeInterval T ×ˢ univ) (t, x) (0, (0, w)) := by
  let I := profileTimeInterval T
  let G := fun p : ℝ × Phase => g p.1 p.2
  let J := fderivWithin ℝ G (I ×ˢ univ) (t, x)
  have hG : HasFDerivWithinAt G J (I ×ˢ univ) (t, x) :=
    (hg.contDiffOn.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  let B : Pos →L[ℝ] ℝ × Phase :=
    (0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)
  have hB : HasFDerivAt (fun v : Pos => (t, (x.1, v))) B x.2 :=
    (hasFDerivAt_const t x.2).prodMk (hasFDerivAt_prodMk_right x.1 x.2)
  have hMap : MapsTo (fun v : Pos => (t, (x.1, v))) univ (I ×ˢ univ) :=
    fun _ _ => ⟨ht, mem_univ _⟩
  have hSlice : HasFDerivAt (fun v : Pos => g t (x.1, v)) (J.comp B) x.2 := by
    rw [← hasFDerivWithinAt_univ]
    exact hG.comp x.2 hB.hasFDerivWithinAt hMap
  have hLog := hSlice.log (show g t (x.1, x.2) ≠ 0 from hpos.ne')
  have hScore : velocityScore g t x = (InnerProductSpace.toDual ℝ Pos).symm
      (fderiv ℝ (fun v : Pos => Real.log (g t (x.1, v))) x.2) := by
    unfold velocityScore gradient
    rw [ite_eq_right hpos.ne']
  rw [hScore, InnerProductSpace.toDual_symm_apply, hLog.fderiv]
  change g t x * ((g t x)⁻¹ * J (0, (0, w))) = J (0, (0, w))
  field_simp [hpos.ne']

set_option maxHeartbeats 200000 in
/-- The logarithm of a positive Vlasov profile, transported by a second
profile's flow, changes by the velocity score paired with the field difference. -/
theorem varSup_log_characteristic {α T : ℝ} {f g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T + 1) (hΦ : IsVlasovFrame α T f Φ)
    (hg : IsClassicalVlasovOnInterval α T g)
    (hpos : ∀ s ∈ profileTimeInterval T, ∀ z, 0 < g s z)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase)
    (hi : IntervalIntegrable (fun s => inner ℝ (velocityScore g s (Φ s 0 z))
      (rieszField α f s (Φ s 0 z).1 - rieszField α g s (Φ s 0 z).1)) volume 0 t) :
    Real.log (g t (Φ t 0 z)) = Real.log (g 0 z) +
      ∫ s in (0 : ℝ)..t, inner ℝ (velocityScore g s (Φ s 0 z))
        (rieszField α f s (Φ s 0 z).1 - rieszField α g s (Φ s 0 z).1) := by
  let I := profileTimeInterval T
  let A (s : ℝ) := inner ℝ (velocityScore g s (Φ s 0 z))
    (rieszField α f s (Φ s 0 z).1 - rieszField α g s (Φ s 0 z).1)
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, hT.le⟩
  have hD (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt (fun r => Real.log (g r (Φ r 0 z))) (A s) I s := by
    let x := Φ s 0 z
    let Ef := rieszField α f s x.1
    let Eg := rieszField α g s x.1
    let G := fun p : ℝ × Phase => g p.1 p.2
    let J := fderivWithin ℝ G (I ×ˢ univ) (s, x)
    have hTraj : HasDerivWithinAt (fun r => Φ r 0 z) (velocity x, Ef) I s :=
      hΦ.characteristics.deriv s hs 0 h0 z
    have hPath : HasDerivWithinAt (fun r => (r, Φ r 0 z)) (1, (velocity x, Ef)) I s :=
      (hasDerivWithinAt_id s I).prodMk hTraj
    have hG : HasFDerivWithinAt G J (I ×ˢ univ) (s, x) :=
      (hg.contDiffOn.differentiableOn one_ne_zero (s, x) ⟨hs, mem_univ x⟩).hasFDerivWithinAt
    have hMap : MapsTo (fun r => (r, Φ r 0 z)) I (I ×ˢ univ) :=
      fun _ hr => ⟨hr, mem_univ _⟩
    have hComp : HasDerivWithinAt (fun r => g r (Φ r 0 z))
        (J (1, (velocity x, Ef))) I s := by
      have hG' : HasFDerivWithinAt G J (I ×ˢ univ) (s, Φ s 0 z) := hG
      exact hG'.comp_hasDerivWithinAt s hPath hMap
    have hSplit : ((1 : ℝ), (velocity x, Ef)) =
        ((1 : ℝ), (velocity x, Eg)) + ((0 : ℝ), ((0 : Pos), Ef - Eg)) := by
      ext <;> simp [sub_eq_add_neg, add_left_comm]
    have hEq : J (1, (velocity x, Eg)) = 0 := hg.equation s hs x
    have hRate : J (1, (velocity x, Ef)) = g s x * A s := by
      rw [hSplit, map_add, hEq, zero_add]
      exact (varSup_velocity_slice_log hg hs x (hpos s hs x) (Ef - Eg)).symm
    have hLog := hComp.log (hpos s hs x).ne'
    rw [hRate, mul_div_cancel_left₀ _ (hpos s hs x).ne'] at hLog
    exact hLog
  have hsub : Icc 0 t ⊆ I := Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn (fun r => Real.log (g r (Φ r 0 z))) (Icc 0 t) :=
    fun r hr => (hD r (hsub hr)).continuousWithinAt.mono hsub
  have hright (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivWithinAt (fun r => Real.log (g r (Φ r 0 z))) (A s) (Ioi s) s := by
    have hmem : s ∈ I := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    refine (HasDerivWithinAt.mono_of_mem_nhdsWithin (hD s hmem) ?_).mono Ioi_subset_Ici_self
    exact Icc_mem_nhdsGE_of_mem ⟨hs.1.le, hs.2.trans_le ht.2⟩
  have hInt := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hright
    (show IntervalIntegrable A volume 0 t from hi)
  rw [hΦ.characteristics.identity 0 h0] at hInt
  change Real.log (g t (Φ t 0 z)) = Real.log (g 0 z) + ∫ s in (0 : ℝ)..t, A s
  linarith

end RieszChaos.ProofsB
