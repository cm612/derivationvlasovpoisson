module

public import RieszChaos.ProofsB.ZeroSub.ZskPropDeriv
public import RieszChaos.ProofsB.ZeroSub.ZskDuhamel
public import RieszChaos.Proofs.HSell

/-! # Hilbert–Schmidt stability of propagators on the same space -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

theorem zsk_compare_propagators {μ : Measure Phase} {a b M δ : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {K L : ℝ → Phase → Phase → ℝ}
    {G H : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U V : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Icc a b) K G U)
    (hV : IsLinearisedPropagator (Icc a b) L H V)
    (hGc : ContinuousOn G (Icc a b)) (hHc : ContinuousOn H (Icc a b))
    (hGb : ∀ r ∈ Icc a b, ‖G r‖ ≤ M) (hHb : ∀ r ∈ Icc a b, ‖H r‖ ≤ M)
    (hD : ∀ r ∈ Icc a b, ∃ h : IsHilbertSchmidt (G r - H r), hsNorm _ h ≤ δ) :
    let C := ∑' n : ℕ, ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * ((M * (b - a)) ^ n / n.factorial)
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∃ h : IsHilbertSchmidt (V t s - U t s),
      hsNorm _ h ≤ |t - s| * (C ^ 2 * δ) := by
  let C := ∑' n : ℕ, ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * ((M * (b - a)) ^ n / n.factorial)
  have hC : 0 ≤ C := tsum_nonneg fun _ => by positivity
  obtain ⟨hUn, hUf, hUb⟩ := zsk_propagator_bounds_derivs hab hM hU hGc hGb
  obtain ⟨hVn, hVf, hVb⟩ := zsk_propagator_bounds_derivs hab hM hV hHc hHb
  intro C' s hs t ht
  rcases le_total s t with hst | hts
  · have hi := Icc_subset_Icc hs.1 ht.2
    have h := zsk_duhamel_hs (M := C) hst hC hδ
      (V := U t) (W := fun r => V r s)
      (fun r hr => (hUb r (hi hr) t ht).mono hi)
      (fun r hr => (hVf s hs r (hi hr)).mono hi)
      (hGc.mono hi) (hHc.mono hi)
      (fun r hr => hUn r (hi hr) t ht) (fun r hr => hVn s hs r (hi hr))
      (fun r hr => hD r (hi hr))
    simpa only [hU.identity t ht, hV.identity s hs, one_mul, mul_one,
      abs_of_nonneg (sub_nonneg.mpr hst)] using h
  · have hi := Icc_subset_Icc ht.1 hs.2
    have hsym (r : ℝ) (hr : r ∈ Icc t s) :
        ∃ h : IsHilbertSchmidt (H r - G r), hsNorm _ h ≤ δ := by
      obtain ⟨h, hb⟩ := hD r (hi hr)
      have hneg := hl_isHilbertSchmidt_neg h
      have heq : hsNorm _ hneg = hsNorm _ h := by
        obtain ⟨ι, e, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
        have hh : hsNorm _ hneg ^ 2 = hsNorm _ h ^ 2 := by
          rw [hsNorm_sq_eq_tsum_basis e hneg, hsNorm_sq_eq_tsum_basis e h]
          exact tsum_congr fun i => by
            change ‖-((G r - H r) (e i))‖ ^ 2 = ‖(G r - H r) (e i)‖ ^ 2
            rw [norm_neg]
        nlinarith [hsNorm_nonneg _ hneg, hsNorm_nonneg _ h]
      simpa only [neg_sub] using
        (show ∃ h' : IsHilbertSchmidt (-(G r - H r)), hsNorm _ h' ≤ δ from
          ⟨hneg, heq.trans_le hb⟩)
    have h := zsk_duhamel_hs (M := C) hts hC hδ
      (V := V t) (W := fun r => U r s)
      (fun r hr => (hVb r (hi hr) t ht).mono hi)
      (fun r hr => (hUf s hs r (hi hr)).mono hi)
      (hHc.mono hi) (hGc.mono hi)
      (fun r hr => hVn r (hi hr) t ht) (fun r hr => hUn s hs r (hi hr)) hsym
    simpa only [hV.identity t ht, hU.identity s hs, one_mul, mul_one,
      abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)] using h

#print axioms zsk_compare_propagators

end RieszChaos.ProofsB
