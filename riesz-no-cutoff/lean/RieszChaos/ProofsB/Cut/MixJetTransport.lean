module

public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.SoftVisitBounds

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_mix_generating_transport (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {t : ℝ}
    (ht : t ∈ profileTimeInterval D.T) (z : Phase) :
    D.g t z = D.g 0 (D.flow.Φ 0 t z) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  let Φ := D.flow.Φ
  let hΦ := D.flow.characteristic
  let w := Φ 0 t z
  let P := fun s : ℝ => (s,Φ s 0 w)
  have hP : MapsTo P (profileTimeInterval D.T)
      (profileTimeInterval D.T ×ˢ (univ : Set Phase)) :=
    fun s hs => ⟨hs,mem_univ _⟩
  have hc : ContinuousOn P (profileTimeInterval D.T) :=
    continuousOn_id.prodMk (hΦ.contDiffOn.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ _⟩))
  have hsub : Icc 0 t ⊆ profileTimeInterval D.T :=
    fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hcont : ContinuousOn (fun s : ℝ => D.g s (Φ s 0 w)) (Icc 0 t) :=
    (hm.classical.contDiffOn.continuousOn.comp hc hP).mono hsub
  have hd : ∀ x ∈ Ico (0:ℝ) t, HasDerivWithinAt
      (fun s : ℝ => D.g s (Φ s 0 w)) 0 (Ici x) x := by
    intro x hx
    have hxI := hsub ⟨hx.1,hx.2.le⟩
    have hPc : HasDerivWithinAt P
        ((1:ℝ),vlasovField D.α D.g x (Φ x 0 w)) (profileTimeInterval D.T) x :=
      (hasDerivWithinAt_id x _).prodMk (hΦ.deriv x hxI 0 h0 w)
    have hfd := (hm.classical.contDiffOn.differentiableOn (by norm_num) (P x)
      (hP hxI)).hasFDerivWithinAt
    have hcomp := hfd.comp_hasDerivWithinAt x hPc hP
    have hV : fderivWithin ℝ (fun u : ℝ × Phase => D.g u.1 u.2)
        (profileTimeInterval D.T ×ˢ univ) (P x)
        ((1:ℝ),vlasovField D.α D.g x (Φ x 0 w)) = 0 :=
      hm.classical.equation x hxI (Φ x 0 w)
    rw [hV] at hcomp
    exact svb_hasDerivWithinAt_Ici_of_profile (T0 := D.T+1) hx.1 (hx.2.trans_le ht.2) hcomp
  have hh := constant_of_has_deriv_right_zero hcont hd t ⟨ht.1,le_rfl⟩
  have hforward : Φ t 0 w = z := (hΦ.composition t ht 0 h0 t ht z).trans (hΦ.identity t ht z)
  have hzero : Φ 0 0 w = w := hΦ.identity 0 h0 w
  rw [hforward,hzero] at hh
  exact hh

/-- The sampling density is exactly invariant along its generating
characteristics, including when the generating density vanishes. -/
theorem cut_mix_transport_density (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (N : ℕ)
    {s t : ℝ} (hs : s ∈ profileTimeInterval D.T) (ht : t ∈ profileTimeInterval D.T)
    (z : Phase) : D.F N t (D.flow.Φ t s z) = D.F N s z := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  obtain ⟨G,_,_,_,_,_,_,_,H⟩ := hm.mixture
  rw [H N t _ ht,H N s z hs]
  have hg₁ := cut_mix_generating_transport D hm ht (D.flow.Φ t s z)
  have hg₂ := cut_mix_generating_transport D hm hs z
  rw [hg₁,hg₂,D.flow.characteristic.composition 0 h0 t ht s hs z]

end RieszChaos.ProofsB
