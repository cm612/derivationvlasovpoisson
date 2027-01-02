module

public import VPFPChaos.Tracking.H2.Close.FinG2
public import VPFPChaos.Tracking.H2.Close.FinH
public import VPFPChaos.Tracking.H2.Close.AsmSlab

/-!
# H2 closing, FinM: joint measurability of the pieces of the integrand

Times are clamped to the horizon `[0,t]` by `trkH2f_cl`, so that all functions of `(time, config)`
are defined on `ℝ × config` and are measurable there.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- Clamp of a time to `[0,t]`. -/
noncomputable def trkH2f_cl (t x : ℝ) : ℝ := max 0 (min t x)

lemma trkH2f_cl_mem {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : trkH2f_cl t x ∈ Icc (0 : ℝ) t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

lemma trkH2f_cl_cont (t : ℝ) : Continuous (trkH2f_cl t) := by
  unfold trkH2f_cl; fun_prop

lemma trkH2f_cl_eq {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) t) : trkH2f_cl t x = x := by
  unfold trkH2f_cl
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- The test-independent `Gfun` is jointly continuous after clamping the time. -/
lemma trkH2f_Gfun_cont {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (ht : 0 < t) (hB : trkH2_Backward ν t E u Gfun) :
    Continuous (fun x : ℝ × Phase => Gfun (trkH2f_cl t x.1) x.2) := by
  have h := trkH2s_Gfun_continuousOn ht hB
  have hmap : ∀ x : ℝ × Phase, (trkH2f_cl t x.1, x.2) ∈ trkH2s_Sl t := fun x =>
    ⟨trkH2f_cl_mem ht.le x.1, mem_univ _⟩
  exact h.comp_continuous (((trkH2f_cl_cont t).comp continuous_fst).prodMk continuous_snd) hmap

lemma trkH2f_E_cont {t : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) :
    Continuous (fun x : ℝ × Pos => E (trkH2f_cl t x.1) x.2) :=
  hE.continuous.comp (((trkH2f_cl_cont t).comp continuous_fst).prodMk continuous_snd)

lemma trkH2f_A_meas {φ : Pos → ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N) :
    Measurable (fun x : Pos => trkH2_A φ (trkH2_a N) x) := by
  have hφ' : VPFPChaos.Tracking.Interface.trkH3_Mollifier φ :=
    ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩
  exact VPFPChaos.Tracking.H3Close.trkH3Close_A_measurable hφ' (trkH2_a_pos hN)

lemma trkH2f_ite_meas {β : Type*} [MeasurableSpace β] [Zero β] {α : Type*} [MeasurableSpace α]
    (P : Prop) [Decidable P] {f : α → β} (hf : Measurable f) :
    Measurable (fun x => if P then f x else 0) := by
  by_cases h : P
  · simp only [if_pos h]; exact hf
  · simp only [if_neg h]; exact measurable_const

lemma trkH2f_sub_meas {n k : ℕ} (hk : k ≤ n) :
    Measurable (fun x : ℝ × (Fin n → Phase) => trkH2_sub hk x.2) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (Fin.castLE hk i)).comp measurable_snd

lemma trkH2f_coord_meas {n : ℕ} (j : Fin n) :
    Measurable (fun x : ℝ × (Fin n → Phase) => (x.2 j).1) :=
  measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)

lemma trkH2f_drift_meas {φ : Pos → ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos} {t : ℝ} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_drift φ (trkH2_a N) N E k (trkH2f_cl t x.1) (trkH2_sub hk x.2)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold trkH2_drift
  have hEi : Measurable fun x : ℝ × (Fin n → Phase) =>
      E (trkH2f_cl t x.1) (x.2 (Fin.castLE hk i)).1 :=
    (trkH2f_E_cont (t := t) hE).measurable.comp
      (measurable_fst.prodMk (trkH2f_coord_meas (Fin.castLE hk i)))
  have hsum : Measurable fun x : ℝ × (Fin n → Phase) =>
      ∑ j ∈ (Finset.univ.erase i : Finset (Fin k)),
        trkH2_A φ (trkH2_a N) ((x.2 (Fin.castLE hk i)).1 - (x.2 (Fin.castLE hk j)).1) :=
    Finset.measurable_sum _ fun j _ =>
      (trkH2f_A_meas hφ hN).comp ((trkH2f_coord_meas (Fin.castLE hk i)).sub
        (trkH2f_coord_meas (Fin.castLE hk j)))
  exact hEi.add ((measurable_const_smul ((N : ℝ)⁻¹)).comp hsum)

lemma trkH2f_H1_meas {φ : Pos → ℝ} {N n k : ℕ} {ν t : ℝ} {E : ℝ → Pos → Pos} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      genK ν ψ (trkH2_sub hk x.2)
        (trkH2_drift φ (trkH2_a N) N E k (trkH2f_cl t x.1) (trkH2_sub hk x.2))) := by
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hc : Measurable fun q : (Fin k → Phase) × (Fin k → Pos) => genK ν ψ q.1 q.2 :=
    (continuous_genK h2 ν).measurable
  have hd : Measurable fun x : ℝ × (Fin n → Phase) =>
      trkH2_drift φ (trkH2_a N) N E k (trkH2f_cl t x.1) (trkH2_sub hk x.2) :=
    trkH2f_drift_meas hk hφ hN hE
  have hs : Measurable fun x : ℝ × (Fin n → Phase) => trkH2_sub hk x.2 :=
    trkH2f_sub_meas hk
  refine Measurable.comp (g := fun q : (Fin k → Phase) × (Fin k → Pos) => genK ν ψ q.1 q.2)
    (f := fun x : ℝ × (Fin n → Phase) => (trkH2_sub hk x.2,
      trkH2_drift φ (trkH2_a N) N E k (trkH2f_cl t x.1) (trkH2_sub hk x.2))) hc ?_
  exact hs.prodMk hd

end VPFPChaos.Tracking.H2.Close
