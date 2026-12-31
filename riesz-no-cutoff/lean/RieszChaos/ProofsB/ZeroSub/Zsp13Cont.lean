module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs

/-! # L13 continuity: the pieces of the corrected likelihood `zspF` are continuous in time -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The pair average of the physical kernel `P_{a(x),b(x)}(Φ_{0,a(x)} ·, Φ_{0,a(x)} ·)`
is continuous in the parameter `x` along continuous time arguments. -/
theorem zsp13_pkavg_contOn (D : LinearisedData α T f) (P : ZsbArray D F χ)
    (hP : ZsbRegular P) (R : ℝ) (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ → ℝ} {Y : ℝ → Config N} {u : Set ℝ}
    (ha : ContinuousOn a u) (hb : ContinuousOn b u) (hY : ContinuousOn Y u)
    (hau : ∀ x ∈ u, a x ∈ profileTimeInterval T) (hbu : ∀ x ∈ u, b x ∈ profileTimeInterval T) :
    ContinuousOn (fun x => pairKernelAverage (zspPhys D P R hR N hN (a x) (b x)) (Y x)) u := by
  have hΦ : ∀ i : Fin N, ContinuousOn (fun x => D.Φ 0 (a x) (Y x i)) u := fun i =>
    D.frame.characteristics.contDiffOn_backward.continuousOn.comp
      (ha.prodMk ((continuous_apply i).comp_continuousOn hY))
      (fun x hx => ⟨hau x hx, mem_univ _⟩)
  have hK : ∀ i j : Fin N, ContinuousOn
      (fun x => zspPhys D P R hR N hN (a x) (b x) (Y x i) (Y x j)) u := fun i j =>
    (hP.1 R hR N hN).comp
      ((ha.prodMk hb).prodMk ((hΦ i).prodMk (hΦ j)))
      (fun x hx => ⟨⟨hau x hx, hbu x hx⟩, mem_univ _⟩)
  unfold pairKernelAverage
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finsetSum _ fun i _ => ?_
  refine continuousOn_finsetSum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact hK i j
  · simp only [h, ↓reduceIte]
    exact continuousOn_const

/-- The pathlog-ratio of a collision-free configuration is continuous in time on `[0,T]`. -/
theorem zsp13_pathLog_contOn (H : ZsbFamily α T f F (rieszField α f)) {n : ℕ} (hn : 1 ≤ n)
    {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S)
    {z : Config n} (hz : IsCollisionFree z) :
    ContinuousOn (fun s : ℝ => pathLogRatio S (F n) (F n 0) s z) (Icc 0 T) := by
  have hs (i : Fin n) : Continuous (fun t : ℝ => S t z i) :=
    (continuous_apply i).comp (continuous_iff_continuousAt.mpr
      fun r => (hS.deriv r z hz).continuousAt)
  have hl (i : Fin n) : ContinuousOn (fun t : ℝ => Real.log (F n t (S t z i))) (Icc 0 T) := by
    apply ContinuousOn.log
    · exact (H.trans n hn).contDiffOn.continuousOn.comp
        (continuous_id.prodMk (hs i)).continuousOn
        (fun r hr => ⟨⟨hr.1, (by linarith [hr.2] : r ≤ T + 1)⟩, mem_univ _⟩)
    · exact fun r hr => ((H.trans n hn).positive r ⟨hr.1, (by linarith [hr.2] : r ≤ T + 1)⟩ _).ne'
  show ContinuousOn (fun t : ℝ => ∑ i : Fin n,
    (Real.log (F n 0 (z i)) - Real.log (F n t (S t z i)))) (Icc 0 T)
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.sub (hl i)

/-- The observable `C_s(S_s z)` is continuous in time on `[0,T]` for collision-free `z`. -/
theorem zsp13_C_contOn {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {C : ConfigObservable N} (hC : SmoothSymmetricCorrection T S C)
    {z : Config N} (hz : IsCollisionFree z) :
    ContinuousOn (fun s : ℝ => C s (S s z)) (Icc 0 T) := by
  have hSc : Continuous (fun s : ℝ => S s z) :=
    continuous_iff_continuousAt.mpr fun r => (hS.deriv r z hz).continuousAt
  exact hC.smooth.continuousOn.comp (continuous_id.prodMk hSc).continuousOn
    (fun s hs => ⟨⟨hs.1, (by linarith [hs.2] : s ≤ T + 1)⟩, mem_univ _⟩)

/-- The corrected likelihood is continuous in the time variable `s ∈ [0,t]`. -/
theorem zsp13_F_contOn (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (ht : ZspTrace D P)
    {N : ℕ} (hN : 1 ≤ N) (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (C : ConfigObservable N) (hC : SmoothSymmetricCorrection T (S N) C)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht' : t ∈ processTimeInterval T)
    {z : Config N} (hz : IsCollisionFree z) :
    ContinuousOn (fun s => zspF D P R hR N hN (S N) C t s z) (Icc 0 t) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht'.2
  have hlog := (zsp13_pathLog_contOn H hN (hS N) hz).mono hsub
  have hCc := (zsp13_C_contOn (hS N) hC hz).mono hsub
  have hSc : Continuous (fun s : ℝ => S N s z) :=
    continuous_iff_continuousAt.mpr fun r => ((hS N).deriv r z hz).continuousAt
  have hpk := zsp13_pkavg_contOn D P hP R hR hN (a := id) (b := fun _ => t)
    (Y := fun s => S N s z) (u := Icc 0 t) continuousOn_id continuousOn_const
    hSc.continuousOn (fun x hx => ⟨hx.1, (by linarith [hx.2, ht'.2] : x ≤ T + 1)⟩)
    (fun _ _ => ⟨ht'.1, by linarith [ht'.2]⟩)
  have hm := ((ht R hR N hN).2 t ht').1
  unfold zspF
  exact ((hlog.sub hCc).sub hpk).add hm

end RieszChaos.ProofsB
