module

public import RieszChaos.ProofsB.IndCMom
public import RieszChaos.ProofsB.Mid.MidN2Adapter
public import RieszChaos.ProofsB.MshPairPhi

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Globally defined physical centered annular force, clamped in
time only (not in phase). On the relevant time interval it is the
actual N2 centered kernel transported to the physical time. -/
noncomputable def midAnnulusClamped (α T : ℝ) (χ : ℝ → ℝ) (c B ν : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z z' : Phase) : Pos :=
  midAnnulusRaw α χ c B ν z z'-midAnnulusMean α χ c B ν f (micClamp T s) z

/-- The precise joint measurable integrand needed for the physical
mean. The parameter-dependent density is integrated under fixed volume,
so the remaining parameter integration follows from standard Fubini. -/
theorem mid_annulus_mean_clamped_of_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {c B ν : ℝ}
    (hm : Measurable (fun p : (ℝ×Phase)×Phase=>f (micClamp T p.1.1) p.2 •
        midAnnulusRaw α χ c B ν p.1.2 p.2)) :
    Measurable (fun q : ℝ×Phase=>midAnnulusMean α χ c B ν f (micClamp T q.1) q.2) :=
  (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

/-- The actual triangular impulse globally clamped in the time
arguments; identical to N2 A for 0 ≤ s ≤ T and L ≤ 1. -/
noncomputable def midAClamped (α T : ℝ) (χ : ℝ → ℝ) (c B ν L : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : Pos :=
  ∫ u in (0:ℝ)..L,(1-u/L)•midAnnulusClamped α T χ c B ν f (micClamp T (micClamp T s+u))
    (Φ (micClamp T (micClamp T s+u)) (micClamp T s) z)
    (Φ (micClamp T (micClamp T s+u)) (micClamp T s) z')

/-- Joint measurability of the actual A follows from the displayed
clamped time integrand on the whole time/phase product. This isolates
the remaining physical joint-composition interface. -/
theorem mid_A_clamped_of_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {c B ν L : ℝ} (hL : 0 ≤ L)
    (hm : Measurable (fun p : (ℝ×Phase×Phase)×ℝ=>
      (1-p.2/L)•midAnnulusClamped α T χ c B ν f (micClamp T (micClamp T p.1.1+p.2))
        (Φ (micClamp T (micClamp T p.1.1+p.2)) (micClamp T p.1.1) p.1.2.1)
        (Φ (micClamp T (micClamp T p.1.1+p.2)) (micClamp T p.1.1) p.1.2.2))) :
    Measurable (fun q : ℝ×Phase×Phase=>midAClamped α T χ c B ν L f Φ q.1 q.2.1 q.2.2) := by
  unfold midAClamped
  simp only [intervalIntegral.integral_of_le hL]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 L))).measurable

theorem mid_A_clamped_eq_N2 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 1<α) (h : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {c B ν L s : ℝ}
    (hc : 0<c) (hB : c ≤ B) (hν : 0<ν) (hL : 0<L) (hL1 : L ≤ 1) (hs : s∈Icc 0 T)
    (z z' : Phase) :
    midAClamped α T χ c B ν L f Φ s z z'=N2.n2A α f χ B c ν L s Φ z z' := by
  unfold midAClamped N2.n2A
  rw [indc_micClamp_of_mem hs]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hL.le] at hu
  have ht : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hs.2,hu.2]⟩
  have hs0 : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  change (1-u/L)•midAnnulusClamped α T χ c B ν f (micClamp T (s+u)) (Φ (micClamp T (s+u)) s z) (Φ (micClamp T (s+u)) s z') = (1-u/L)•N2.centredKernel α f χ B c ν Φ (s+u) s z z'
  rw [micClamp_of_mem ht]
  unfold midAnnulusClamped N2.centredKernel
  rw [micClamp_of_mem ht,mid_N2_raw_eq,mid_N2_mean_eq hα h hframe ht hs0 hχ hc hB hν]

end RieszChaos.ProofsB
