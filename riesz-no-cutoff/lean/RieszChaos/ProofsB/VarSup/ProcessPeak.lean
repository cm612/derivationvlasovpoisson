module

public import RieszChaos.ProofsB.VarSup.ProcessSweep
public import RieszChaos.ProofsB.VarSup.ProcessPrefixFTC

/-! # A measurable envelope over terminal times before the stop (TeX 605–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

variable {n : ℕ}

/-- A measurable majorant obtained from countably many derivatives.
Its sections need comparisons only along collision-free trajectories. -/
theorem varSup_sweep_peak (hT : 0 < T) (A : VarSupSweep T n)
    {X : Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : Measurable X) (M : ℝ)
    (hc : ∀ z, IsCollisionFree z →
      Continuous fun t : processTimeInterval T => A.F t t z - A.F t 0 z) :
    ∃ B : ℝ → Config n → ℝ≥0∞, Measurable (Function.uncurry B) ∧
      (∀ s, ∀ hs : s ∈ Ioo (0 : ℝ) T, ∀ z, IsCollisionFree z → ∀ b : ℝ≥0∞,
        ((X z ⟨s,by exact ⟨hs.1.le,hs.2.le⟩⟩).2 ≤ M →
          ∀ t : processTimeInterval T, s < (t : ℝ) → ENNReal.ofReal |A.G t s z| ≤ b) →
        B s z ≤ b) ∧
      ∀ z, IsCollisionFree z → ∀ t, VarSupPrefix Prod.snd M (X z) t →
        ∀ ε : ℝ, 0 < ε → ε < |A.F t t z - A.F t 0 z| →
          ENNReal.ofReal ε ≤ ∫⁻ s in Ioo (0 : ℝ) T, B s z := by
  have : Nonempty (processTimeInterval T) := ⟨⟨0,le_rfl,hT.le⟩⟩
  let g := TopologicalSpace.denseSeq (processTimeInterval T)
  have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq _
  choose H hm he using fun i => varSup_sweep_version A (g i)
  let u (s : ℝ) : processTimeInterval T := projIcc 0 T hT.le s
  let V (i : ℕ) := {p : ℝ × Config n | p.1 ∈ Ioo 0 (g i : ℝ) ∧ (X p.2 (u p.1)).2 ≤ M}
  have hu : Continuous u := continuous_projIcc
  have hV (i : ℕ) : MeasurableSet (V i) := by
    have hp : Measurable (fun p : ℝ × Config n => (X p.2 (u p.1)).2) :=
      (continuous_eval.measurable.comp ((hx.comp measurable_snd).prodMk
        (hu.measurable.comp measurable_fst))).snd
    exact (measurable_fst measurableSet_Ioo).inter (measurableSet_le hp (measurable_const (a := M)))
  let B (s : ℝ) (z : Config n) : ℝ≥0∞ :=
    ⨆ i, (V i).indicator (fun p => ENNReal.ofReal |H i p.1 p.2|) (s,z)
  refine ⟨B,Measurable.iSup fun i => (by
    simpa only [Function.uncurry, Real.norm_eq_abs] using
      (hm i).norm.ennreal_ofReal.indicator (hV i)),?_,?_⟩
  · intro s hs z hz b hb
    apply iSup_le
    intro i
    by_cases h : (s,z) ∈ V i
    · rw [indicator_of_mem h]
      have hsu : u s = ⟨s,hs.1.le,hs.2.le⟩ := projIcc_of_mem _ ⟨hs.1.le,hs.2.le⟩
      change ENNReal.ofReal |H i s z| ≤ b
      rw [he i z hz s h.1]
      exact hb (hsu ▸ h.2) (g i) h.1.2
    · rw [indicator_of_notMem h]
      exact zero_le
  intro z hz t ht ε hε herr
  obtain ⟨i,hit,hi⟩ := varSup_process_prefix_dense hT hε g hg
    (fun t => A.F t t z - A.F t 0 z) (hc z hz) (sub_self _) herr
  by_cases hfin : (∫⁻ s in Ioo (0 : ℝ) T, B s z) = ∞
  · rw [hfin]
    exact le_top
  have hmono := lintegral_mono_set (f := fun s => B s z) (μ := volume)
    (Ioo_subset_Ioo (le_refl 0) (g i).2.2)
  apply le_trans _ hmono
  apply le_trans (ENNReal.ofReal_le_ofReal hi.le)
  have hder (s : ℝ) (hs : s ∈ Ioo 0 (g i : ℝ)) :
      HasDerivAt (fun r => A.F (g i) r z) (H i s z) s := by
    rw [he i z hz s hs]
    exact A.deriv (g i) z hz s hs
  have hdom (s : ℝ) (hs : s ∈ Ioo 0 (g i : ℝ)) :
      ENNReal.ofReal |H i s z - 0| ≤ B s z := by
    have hsu : (u s : ℝ) = s :=
      congrArg Subtype.val (projIcc_of_mem hT.le ⟨hs.1.le,hs.2.le.trans (g i).2.2⟩)
    have hs' : u s < g i := show (u s : ℝ) < (g i : ℝ) by rw [hsu]; exact hs.2
    have h : (s,z) ∈ V i := ⟨hs,(ht _ (hs'.trans_le hit)).le⟩
    exact le_iSup_of_le i (by rw [indicator_of_mem h,sub_zero])
  have hall := varSup_process_prefix_ftc
    (show (g i : ℝ) ∈ Icc (0 : ℝ) (g i : ℝ) from ⟨(g i).2.1,le_rfl⟩)
    (fun s => A.F (g i) s z) (fun s => H i s z) (fun _ => 0) (fun s => B s z)
    (A.continuous (g i) z hz) hder intervalIntegrable_const
    (hmono.trans_lt (lt_top_iff_ne_top.mpr hfin))
    ((hm i).comp (measurable_id.prodMk measurable_const)) hdom
  simpa only [intervalIntegral.integral_zero,sub_zero] using hall

end RieszChaos.ProofsB
