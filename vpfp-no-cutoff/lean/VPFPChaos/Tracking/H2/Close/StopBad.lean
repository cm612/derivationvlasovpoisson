module

public import VPFPChaos.Tracking.H2.Identity
public import VPFPChaos.Tracking.F3.PathContinuous
public import VPFPChaos.Tracking.X2.X2MeshStop
public import VPFPChaos.Infra.Dynkin.Hitting

/-!
# H2 closing, step B1: the space-time bad set and its hitting time

The stop conditions of `trkH2_bad` are read at a frozen configuration `z` and time `t`, with the
field clamped to `[0,T]` in time (so that the set is closed in `ℝ × Config n`). The stopping time
is the first hitting time of this set by the regularised process `(t, Zr t)`; on the initial
condition failure the set is all of `ℝ × Config n`, so the time is `0`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin

/-- The field clamped to `[0,T]` in time: jointly continuous when `E` is. -/
noncomputable def trkH2c_Eclamp (T : ℝ) (E : ℝ → Pos → Pos) : ℝ → Pos → Pos :=
  fun t x => E (max 0 (min T t)) x

/-- The stop conditions of `trkH2_bad` with the configuration `z` frozen in time. -/
def trkH2c_badAt (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ}
    (t : ℝ) (z : Config n) : Prop :=
  trkH2_bad φ m N b (trkH2c_Eclamp T E) (fun _ => z) t

/-- The space-time bad set `{(t,z) : trkH2c_badAt t z}`. -/
def trkH2c_space (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b T : ℝ) (E : ℝ → Pos → Pos) (n : ℕ) :
    Set (ℝ × Config n) :=
  {q | trkH2c_badAt φ m N b T E q.1 q.2}

lemma trkH2c_Ka_continuous {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) (N : ℕ) (hN : 1 ≤ N) :
    Continuous (trkH2_Ka φ (trkH2_a N)) :=
  VPFPChaos.Tracking.F3.trkF3_Ka_continuous φ
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩ (trkH2_a_pos hN)

/-- Each `c_i` is jointly continuous in `(t,z)`. -/
lemma trkH2c_continuous_c {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} {E : ℝ → Pos → Pos} (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (i : Fin n) :
    Continuous fun q : ℝ × Config n =>
      trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E) (fun _ => q.2) q.1 i := by
  have hKa := trkH2c_Ka_continuous hφ N hN
  have hEc : Continuous fun q : ℝ × Config n => trkH2c_Eclamp T E q.1 (q.2 i).1 := by
    have h1 : Continuous fun q : ℝ × Config n =>
        ((max 0 (min T q.1) : ℝ), (q.2 i).1) :=
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk
        (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))
    exact (hE.continuous.comp h1)
  unfold trkH2_c trkH2_D
  have hsum : Continuous fun q : ℝ × Config n =>
      ∑ j : Fin n, trkH2_Ka φ (trkH2_a N) ((q.2 i).1 - (q.2 j).1) := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact hKa.comp ((continuous_fst.comp ((continuous_apply i).comp continuous_snd)).sub
      (continuous_fst.comp ((continuous_apply j).comp continuous_snd)))
  dsimp only
  exact (((continuous_const (y := (N : ℝ)⁻¹)).smul hsum).sub hEc)

/-- The space-time bad set is closed. -/
lemma trkH2c_isClosed_space {φ : Pos → ℝ} (hφ : trkH2_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (m : ℝ) (b : ℝ) {T : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (n : ℕ) :
    IsClosed (trkH2c_space φ m N b T E n) := by
  have hcomp : ∀ (i : Fin n), Continuous fun q : ℝ × Config n => (q.2 i) :=
    fun i => (continuous_apply i).comp continuous_snd
  have hpos : ∀ (i : Fin n), Continuous fun q : ℝ × Config n => (q.2 i).1 :=
    fun i => continuous_fst.comp (hcomp i)
  have hvel : ∀ (i : Fin n), Continuous fun q : ℝ × Config n => (q.2 i).2 :=
    fun i => continuous_snd.comp (hcomp i)
  have hA : {q : ℝ × Config n | ∃ i : Fin n, trkH2_B b N ≤ ‖trkH2_c φ (trkH2_a N) N
      (trkH2c_Eclamp T E) (fun _ => q.2) q.1 i‖} =
      ⋃ i : Fin n, {q | trkH2_B b N ≤ ‖trkH2_c φ (trkH2_a N) N
        (trkH2c_Eclamp T E) (fun _ => q.2) q.1 i‖} := by
    ext q; simp
  have hV : {q : ℝ × Config n | ∃ i : Fin n, (N : ℝ) ≤ ‖(q.2 i).2‖} =
      ⋃ i : Fin n, {q | (N : ℝ) ≤ ‖(q.2 i).2‖} := by
    ext q; simp
  have hX : {q : ℝ × Config n | ∃ i : Fin n, (N : ℝ) ^ (trkH2_J m) ≤ ‖(q.2 i).1‖} =
      ⋃ i : Fin n, {q | (N : ℝ) ^ (trkH2_J m) ≤ ‖(q.2 i).1‖} := by
    ext q; simp
  have hP : {q : ℝ × Config n | ∃ i j : Fin n, i ≠ j ∧
      ‖(q.2 i).1 - (q.2 j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)} =
      ⋃ i : Fin n, ⋃ j : Fin n, {q | i ≠ j ∧ ‖(q.2 i).1 - (q.2 j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)} := by
    ext q; simp
  have heq : trkH2c_space φ m N b T E n =
      ((({q : ℝ × Config n | ∃ i : Fin n, trkH2_B b N ≤ ‖trkH2_c φ (trkH2_a N) N
          (trkH2c_Eclamp T E) (fun _ => q.2) q.1 i‖}
        ∪ {q : ℝ × Config n | ∃ i : Fin n, (N : ℝ) ≤ ‖(q.2 i).2‖})
        ∪ {q : ℝ × Config n | ∃ i : Fin n, (N : ℝ) ^ (trkH2_J m) ≤ ‖(q.2 i).1‖})
        ∪ {q : ℝ × Config n | ∃ i j : Fin n, i ≠ j ∧
            ‖(q.2 i).1 - (q.2 j).1‖ ≤ (N : ℝ) ^ (-4 : ℝ)}) := by
    ext q
    simp only [trkH2c_space, trkH2c_badAt, trkH2_bad, mem_ofPred_eq, mem_union]
    tauto
  rw [heq]
  refine IsClosed.union (IsClosed.union (IsClosed.union ?_ ?_) ?_) ?_
  · rw [hA]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (trkH2c_continuous_c hφ hN hE i).norm
  · rw [hV]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (hvel i).norm
  · rw [hX]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_le continuous_const (hpos i).norm
  · rw [hP]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_and]
      exact isClosed_le ((hpos i).sub (hpos j)).norm continuous_const

end VPFPChaos.Tracking.H2.Close
