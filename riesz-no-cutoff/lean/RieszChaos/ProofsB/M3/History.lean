module

public import RieszChaos.Estimates.MicroDefs

/-! Extending causal formulas from admissible histories to arbitrary data. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology
variable {ι A : Type*} {N : ℕ}

/-- Evaluate using any admissible continuation of the observed history. -/
noncomputable def mthree_history (L : ℝ) (data : ι → ℝ → A)
    (P : ι → ConfigObservable N) (g : ℝ → A) : ConfigObservable N := by
  classical
  exact fun r => if h : ∃ i, EqOn (data i) g (Icc 0 (r+L)) then P h.choose r else fun _ => 0

theorem mthree_history_congr {L r : ℝ} {data : ι → ℝ → A}
    {P : ι → ConfigObservable N} {g g' : ℝ → A} (he : EqOn g g' (Icc 0 (r+L))) :
    mthree_history L data P g r = mthree_history L data P g' r := by
  classical
  let Q := fun (b : ι → Prop) => if h : ∃ i, b i then P h.choose r else fun _ => 0
  change Q (fun i => EqOn (data i) g (Icc 0 (r+L))) =
    Q (fun i => EqOn (data i) g' (Icc 0 (r+L)))
  congr 1
  funext i
  exact propext ⟨fun h => h.trans he, fun h => h.trans he.symm⟩

theorem mthree_history_recovers {T L : ℝ} {data : ι → ℝ → A}
    {P : ι → ConfigObservable N}
    (hloc : ∀ i j r, r ∈ profileTimeInterval T →
      EqOn (data i) (data j) (Icc 0 (r+L)) → P i r = P j r)
    (i : ι) : EqOn (mthree_history L data P (data i)) (P i) (profileTimeInterval T) := by
  intro r hr
  have h : ∃ j, EqOn (data j) (data i) (Icc 0 (r+L)) := ⟨i, fun _ _ => rfl⟩
  unfold mthree_history
  rw [dif_pos h]
  exact hloc _ i r hr h.choose_spec

/-- The comparison input need not satisfy any regularity hypothesis. -/
theorem mthree_history_transport {T L H r s : ℝ} {data : ι → ℝ → A}
    {P : ι → ConfigObservable N} {g g' : ℝ → A}
    (hLH : L < H) (hrs : r ≤ s) (hr : r ∈ profileTimeInterval T)
    (he : EqOn g g' (Icc 0 (s+H))) (S : ℝ → Config N → Config N) (Z : Config N) :
    mthree_history L data P g r = mthree_history L data P g' r ∧
    particleTransportDerivative T S (mthree_history L data P g) r Z =
    particleTransportDerivative T S (mthree_history L data P g') r Z := by
  have h (u : ℝ) (hu : u < s+H-L) :
      mthree_history L data P g u = mthree_history L data P g' u :=
    mthree_history_congr (he.mono (Icc_subset_Icc le_rfl (by linarith)))
  have hlt : r < s+H-L := by linarith
  refine ⟨h r hlt, ?_⟩
  unfold particleTransportDerivative
  apply Filter.EventuallyEq.derivWithin_eq_of_mem _ hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with u hu
  exact congrFun (h u hu) _

end RieszChaos.ProofsB
