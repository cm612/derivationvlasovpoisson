module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.Proofs.BeChar

/-! # zsp_6, part A: integral form of the initial-time equation and the chain rule along the
particle flow (TeX eq:backward, L580-600). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Fundamental theorem of calculus on the profile interval. -/
theorem zsp6_ftc_le {P G : ℝ → ℝ} {T : ℝ} {a b : ℝ} (ha : a ∈ profileTimeInterval T)
    (hb : b ∈ profileTimeInterval T) (hab : a ≤ b)
    (hd : ∀ x ∈ profileTimeInterval T, HasDerivWithinAt P (G x) (profileTimeInterval T) x)
    (hc : ContinuousOn G (profileTimeInterval T)) :
    P b - P a = ∫ u in a..b, G u := by
  have hsub : Icc a b ⊆ profileTimeInterval T := fun x hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hcont : ContinuousOn P (Icc a b) := fun x hx =>
    ((hd x (hsub hx)).continuousWithinAt).mono hsub
  have hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt P (G x) (Ioi x) x := by
    intro x hx
    have hxI : x ∈ profileTimeInterval T := hsub (Ioo_subset_Icc_self hx)
    have hnhds : profileTimeInterval T ∈ 𝓝 x :=
      Icc_mem_nhds (lt_of_le_of_lt ha.1 hx.1) (lt_of_lt_of_le hx.2 hb.2)
    exact ((hd x hxI).hasDerivAt hnhds).hasDerivWithinAt
  have hint : IntervalIntegrable G volume a b :=
    (hc.mono (by rw [uIcc_of_le hab]; exact hsub)).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont hderiv hint).symm

/-- Integral form of the initial-time equation of `ZspBack` at fixed phase points. -/
theorem zsp6_P_ftc {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} {P : ZsbArray D F χ} (hz : ZspBack D P) {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z w : Phase)
    {s r : ℝ} (hs : s ∈ profileTimeInterval T) (hr : r ∈ profileTimeInterval T) :
    (P R hR N hN).P r t z w - (P R hR N hN).P s t z w =
      ∫ u in s..r, zspG D P R hR N hN u t z w := by
  obtain ⟨_, hcont, hder⟩ := hz R hR N hN t ht
  have hG : ContinuousOn (fun u => zspG D P R hR N hN u t z w) (profileTimeInterval T) := by
    have h2 := hcont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun u hu => (⟨hu, mem_univ _⟩ : (u, (z, w)) ∈ profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    exact h2
  have hd : ∀ x ∈ profileTimeInterval T,
      HasDerivWithinAt (fun r => (P R hR N hN).P r t z w)
        (zspG D P R hR N hN x t z w) (profileTimeInterval T) x :=
    fun x hx => (hder x hx).1 z w
  rcases le_total s r with h | h
  · exact zsp6_ftc_le hs hr h (fun x hx => hd x hx) hG
  · have := zsp6_ftc_le hr hs h (fun x hx => hd x hx) hG
    rw [intervalIntegral.integral_symm, ← neg_sub, this]

/-- The physical backward characteristic is `C¹` in phase at each time of the profile
interval. -/
theorem zsp6_phi_contDiff {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) := by
  have hcd : ContDiffOn ℝ 1 (fun y : Phase => Φ 0 s y) Set.univ := by
    have h := hΦ.contDiffOn_backward
    have hm : MapsTo (fun y : Phase => ((s, y) : ℝ × Phase)) Set.univ
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      fun y _ => ⟨hs, Set.mem_univ y⟩
    exact h.comp (contDiffOn_const.prodMk contDiffOn_id) hm
  exact contDiffOn_univ.mp hcd

/-- The chain rule along the particle flow: the derivative of the pair statistic of the
physical backward kernel at the initial time `s` (step 1 of the residual). -/
theorem zsp6_pair_deriv {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ} {D : LinearisedData α T f}
    {P : ZsbArray D F χ} (hT : 0 < T) (hP : ZsbRegular P) (hz : ZspBack D P)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) T)
    (ht : t ∈ profileTimeInterval T) {y : Config N} (hy : IsCollisionFree y) :
    HasDerivAt (fun r => pairKernelAverage (zspPhys D P R hR N hN r t) (S (r - s) y))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then
        (zspG D P R hR N hN s t (D.Φ 0 s (y i)) (D.Φ 0 s (y j)) +
          fderiv ℝ (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2)
            (D.Φ 0 s (y i), D.Φ 0 s (y j))
            (fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y i)
              (0, RieszChaos.rieszAcceleration α y i - RieszChaos.rieszField α f s (RieszChaos.position (y i))),
             fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y j)
              (0, RieszChaos.rieszAcceleration α y j - RieszChaos.rieszField α f s (RieszChaos.position (y j)))))
        else 0) s := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2]⟩
  have hneigh : profileTimeInterval T ∈ 𝓝 s := Icc_mem_nhds hs.1 (by linarith [hs.2])
  have hΦ := D.frame.characteristics
  have hsd : ∀ i : Fin N, HasDerivWithinAt (fun r : ℝ => D.Φ 0 r (S (r - s) y i))
      (fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y i)
        (0, RieszChaos.rieszAcceleration α y i - RieszChaos.rieszField α f s
          (RieszChaos.position (y i))))
      (profileTimeInterval T) s :=
    fun i => bi_char_deriv hT hΦ hS hs' hy i
  have hZc : HasDerivWithinAt (fun r : ℝ => fun i : Fin N => D.Φ 0 r (S (r - s) y i))
      (fun i : Fin N => fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y i)
        (0, RieszChaos.rieszAcceleration α y i - RieszChaos.rieszField α f s
          (RieszChaos.position (y i))))
      (profileTimeInterval T) s :=
    hasDerivWithinAt_pi.mpr hsd
  have hG := (hz R hR N hN t ht).2.1
  have hPint : ∀ u ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      (P R hR N hN).P r t z z' - (P R hR N hN).P u t z z' =
        ∫ v in u..r, (fun v => zspG D P R hR N hN v t z z') v :=
    fun u hu r hr z z' => zsp6_P_ftc hz hR hN ht z z' hu hr
  have hPc : ∀ u ∈ profileTimeInterval T,
      ContDiff ℝ 1 (fun p : Phase × Phase => (P R hR N hN).P u t p.1 p.2) := by
    intro u hu
    obtain ⟨C, -, hC⟩ := hP.2.1 R hR (1/16) (by norm_num) (by norm_num)
    exact (hC N hN u hu t ht).1
  have key := bi_pair_sum_deriv (G := fun r z z' => zspG D P R hR N hN r t z z')
    (P := fun r z z' => (P R hR N hN).P r t z z') hG hPint hPc hs' hZc
  have hfull := key.hasDerivAt hneigh
  refine hfull.congr_deriv ?_
  simp only [sub_self, hS.zero]

end RieszChaos.ProofsB
